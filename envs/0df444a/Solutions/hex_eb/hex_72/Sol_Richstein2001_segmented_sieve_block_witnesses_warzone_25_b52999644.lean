-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999644
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:32:08.881532+00:00
-- url     : https://prove2.me/submissions/dfd42ae4-fe64-4cb4-bbd1-deff7f5bd404

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999644. Every even n in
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
  0xbd798400480801cb70019248028080085d011fc480180800c610036fc804801b06c000805e5940016080003b4cb300801e080277307cb3c80080646940042821e90002412810800a0081e70700007880263530fc002a0801b250a8908802808000672956088048c752e8012e080d15700142c823e373fb000500800445007910868a081b9170007c4804637143000420801d7500264c80060800125bef380803c080959f0040c880260800dd300ba64801201b5a800ac602040001408085f9002048800c0812653000700801c327b88000c2167b000060485940002080017f026e60800608052ab00050c801e08018d718c398808210b35400060824bc90000d88072081e35500009c801a09c410005405c3a80010080034709a0c880320fd40c0006081684d0002088082922aac0020b31db4002408044f90005cc801e07e2f000600b1d10163c,
  0x800c771b7ba881f42005a0004c081c579000138802608001a5053f2c801e0539000064176a480078086dd80002080062f17d6f4807c099ce400d8572c4c0036029eb000720801529002e8c815208d7f11000028822e0800f6b0029b48016080017b056d60808007df60000ccbb9e80384080069d8e300081440634a80054080067f0196308034080275f0054d880e00818cb9001e58804008004a3080061f005329000e08006ad2b54fc800a0800e272146088042065afc001e080406d000dc88014080e700082081380100042c8006080089b1218008036027d8c0048080021d0272f4800c846b94001a01faa800400800fa71713d8803c08000e5080048b00ffc106a457a7c800425c4a840028080062b0067ec80a20b7de00014190708001208073e7004a4480040800aab00e3348024806fdc02bed644a8002a08009490665ac80560989380018132cb8001e,
  0x8003d141b918801c08027a7085140800c01ba380032036d04006c080027701508c810c085b6af0000b4804408000b3022a6c80100304d40026036aa000580476d0004e0800f95009d5c812c29eecc01ee08035a100056081b001a3800210081bc910010a080640e6da8005c01e02000a0080078d017d60801a0800481a07bfc8070028f44001409f2ec00305e386401ec081e2870000c4802e080095f001e90803e08043c7001e8c802a05d100003a08eeded00003c800c0803b2300258c8012080011511265080a8080da71001500805a35b4f400fc644e5c00500800035b76344805208002570800329029c1104581ed0a0000a07f1c4003c08f0b8d000024804e05d108002602f864001c08006f12a7794804a21d0600048265b5000180800959005c60805a080fb8f00216480be080022300e610808c08056b1001138804c08043bd005580806808011a70021108154,
  0x804e1700e72c839041a68c003c059cec00120806d270114b8801c08000711a68b080540807b2b00145880560809e530002ec81ec5fa26c000a08008ad0bde7080541d374800180801e3d002598805c0800c73784a60807279916c0040d5c1bc0018bd7944007408091ed00dd44805208079250003c080b4080fb75000d9880020802ec3002a4c802e0801a7d1c516880320805fc500100c8046024438005a08000e503513c801e03ceb800a4080026b00ab1080280804dcf022e0080c80805f63002ab0808a062e1c00fa0801e2b01beb886b0dc7428010c08000ad08002dd014cd10002af68a4000c0800d8b0cfc94804208000130d70f080360850d05000194801008001d308008f9007b0d000c054c84006e03ab700010476bb000ae05ca84001e08002092da368804eb37324000ed85aa0001008000b5080011919b541001e0b2b240018082f5510002f4800608c525700007880120800b290e3a3c8056,
  0x8015c5021d98806c10ff5000060805d6d00e82c800204f7e0001609267c014c08248d50000a4805a04bf380036067ed4005208275800120e8fa400724a75d0002608003f50261c4802208019c700e400846e080238f000c0c81880805c4d01d0ec8012080055d69f2508006bbf58c0058b97264008c098054000a08000a702dee8804e0800af146c1ac807a084b42700005880c40806d5d00ba30826c080a10500092880540c0e5000a0190bf000383df940000c0c9518001e05ee34001608003b30129c080320800b470013b4801c03348c00140804fa90010cc802208001a56267d8803242e42c0042080995300c3508028080026b0393008126080058f019d94804e134a1800200801145091fa880c40629d0000229374400a8080013d017fd4807608090b9003210803e046dd400b80806a3d0018cc8030025a7c019808025e100551481b8,
  0x808c0b00026480182bd0dc003808001cd04e524803c08027d1000994802a080040f050cf8801c0b172000780802519039810802053633000223da634001402a3f4009a10f650000c09ad58005008048970011a88118080046301e16883cc0803af30009f0800c08107cb0029588068080539f020f4880180803b1b0105f88046080f4db00069c804808005650057548014050c14026a23d560016e035a4400481f10e40016080122300ae188014080006d0329e08010249fc000b00806db10003a08010080008303cb408012095454f00000c8018080230b001c8c803c01a9c40026080085d03e4688252080139d01b94c81da083a577000710814476b1d80070080421f01a508807808012710b22188072194f04001e28c3f8000c080003b0b6940801ea540ec00500826cef0003d4808e08014e70020b8805008030df00f38881b603ebfc005e08002591be8808012082b199000a5c802a,
  0x80642b01b07880720800d8500f954819208008330844e082fa673a4c0336080083f04a280806e047bcc003c333194001808006490c653c800c1f06e400220801319003ea080260807a59012b3c809c08015c5048584801814665c000601c3600130080149f0862808080914380000c245908003008016e1011648807c08001c9080026b016ef1005608000c5080020b0a8afd0022080088306f960801208008f500eb44803c0c6054002408b89c025e080dcb7000480803808681a70000508028080036d71ebc08020d6a08000060853e3100011c80040cde0c001a103418002426477000881b8460007a080406d0005ec80e8081a0fb00228c806e0832ffb0002c0850a07a77c002208029f300055880681249a8009c080020b08004d50106a1000408002590607f88026abea8c014e1bf75000140800a810031288136c26c04002cd5e21c002e2179c8005410000251af100801e,
  0x800e950015f480161e3ff0000206358c005e08014a10d72508066027114003c2634b4000e10e3b0001e0b8d41f000004802208850a900003080020800e2f5a1dec801208017d50b7c6880346590a000140b6698000c08001df02b5a080c00820135001420803608475df00029c80460800a219e08f88254080472300680084c208015370967dc82644cdc44009a1a3280000204ed540022080031d05b788804e0827f4d000354803208003fd0eae688006080004308008e103a415001808002a108002d70378050052031278002c0800e8f0ae2008042081415500022c8022081cc130016988048023d48003e95fb940016080008908001192a24010006040434002008c626b00001c80280800d55008274801201dc400018138a50006008001a31349d0803c038658003c43a76000362b40ac004e2e40880006062004002402c28c0018abd28400b0080299b07ef348046,
  0x305704000a080006708005e7027cf100120794dc01880802f810023fc80e4080150518644c801808004cd00300480c40801885000ec48014080184905db7480226735300024022b78002007cbe8001e05d2ec003c08007cd013da4809c0808c9900bffc801ec4ed600036050c2c015016f11400a202e8b003967187a4008808184310010ec80180801ca501332c80d8076efc00960800125a11f48800e08f12dd00001c800408043070082a4807808002695816ac80140286dc001e167f50001608002ab03e67c808008012c1001dd48012315ec000700499e0006e62ed54006402feec0020080149f001bdc804e0803229002860804608004ff047cf48114022644002002731c036a08000fb0f67c8810e22b89403fc08504d70003cc8006b06d78005a08003b940d1fc80146c659c0048080878f00d39480760800e4b012a2080140833e6b000208801e,
  0x80a97f0005dc806e02e040000408001eb095d488126518f9400926ccf0805860800e1d05d9b4802a080001d373638800e0e0c84007e01ba30000408008f903ece8804a0801ee3003d94800c0800ddb006d9c80300920d930000448040085abcf0002ac801e0800c6d002a008044084715f0000c880049d8390001e38f3f400080e9e64007e0827013000098802808005bf05a0d88002ac0d140004688fa4001e0802239002010800e08016a90bfddc80881cad24002c04afb4000c080004308005db05a105005ad2884000780800b93057a30816278036405a40800cbb0b41d4804a0fe030001e48659c002e02968800c2080011508001250523e5001201f450000a08013070407f4802008004930052b4800a08005b34a7768800c4d58300024050e3800180cd81800600800679005f28806e1d2dec008a08038c9001718805e0832c83000084806cc9ab6c0098,
  0xce3e4001213ff40006c0803127015838804607379401da08064390054a8806c0daeb0029a0800b156726b48320080064702f024800a08002b3036f78804208021e507d97c800e63d3a8002a95860c008a081da19000bc080100800b5103c7e080740802a5f02e29880641be6d0006c58ce780018080adf50002b88020080023b06fcb880a8080015101ba18802e22dd6c002411205c001a080007f3b920080040ed5b800507053b8025201f76c00700802a6500cc24802a09168000e4080187707b5e880203cb84801f2080197901d59c806c08001bb00c0d4825e82c00000cc080247900212880461806cc001e043c20001a07546c004008011a5204ef4807804d0c400180800dc70013a4800208012730eb31880361ba48c0010081693f000114801208978bb00001880241b36f0007a2b75b40022081c0fd00019880540802fdd05f850802a,
  0x51f92400566d6100002e28854c0038084dfc300026c80a20806d730002f0813cd118280042080062f36fb9480ae029d48003e080bee70045ec806408001850e00c4826a05da80002a08a3cc000e23b030003a080c8cf00017480a808020e70045248086081ead3000ac08090080b61b001ee0801003ba0000300800f5350d3608032080085d00f28c80240856f930001248004039294000c18ef040014081025900046c801c080082900242480664f2678002c0800bf517d53080b808028490070e0808c0800065030938804296a1b403422582c0033a08000ad140cf48006033240000608044f9004074802010853c018408004bd166b9c80185e008c007e080015d19794080b40803e2f02f9b8800808002a50079e8800c08000b508001b105de31001c02cfb80054022d10002a2ca2c4002406bb5c000e1833e80040080074f10d5f88014dd74100006,
  0x800fa300151c801810c2ec00820800f31001ae88014080c37f0004a081381098b00024244028000a080165502d03c811c6d508c059208003fd0e4228804808009d908c8c8801e0805705022a7c80d20ce808003e080289702462c802208c41800fe3959b4001608004d516d5e080601417200066080169f02d98480600801e25006c9c80020a0cd0000a0800097943734808a03cc48001408029a1001e80803608004c70c87dc80284cb99c000204a0c0001005bfe0001808b59000080afc600066080187700ffec8012be47b00028077760001a057d4c005a08923db000088802808642cd0000a88048080e1bb000528806240b454011811c784011c4e796c00880ea33c0188bf705c02820801eef006cb880d0238908000e2360840040080110500573c800e080143b05e7f0806008181db00013080100bc1300012,
  0xfded8006e0800445010024807c08006a30dd93480540817cdd00009c8012080006b08000fb023e3900360810f3f000234809c36edcc008c080014b1bcd948012080b8bd001a38801608001374392fc805408003d723999480140801b6b01df0c80102d94d400300826a130009e4802c05375c000a01d550004208003a101a7b480320863491000268872a0800b47005cdc807a393700004c1034e80018792528003273774400900396ec006458347c0006080040781af2080600800dc7004920806c08009a9002a7880aa2561fc002a0800137080028304b321001e0800a9768df1c800c082c825000214801c588fcc000c1bbb44001474e144003408002a1080048b015e1d00ba286ab8038c080132d06256083482e93f000a2080c7630001f48070226b6c005a09bb98000c08004fd1262a0803008000c106e70080de0809c67000aec8014081f3a900128c80464774b000420800b114994f48008,
  0x800355071a3c80020815fa7000aa08004081774f0005b880420800f5b356a24819ebcc1a800180f6e8800180800ef9001a2880920801feb04d34480d60802cb3056268830e099252d00001c803a0823f6f00022881d6088de330000a4804212eac80018237e48002401a57000882b9f200006047e8c000e09d5e800240800e87004e7080a826a1a000a210205c00c006d8a402e67dc1f00018080033d364fe0800c08003010701e88008294358000484aef000080235a0005e08000df08001b703104500e404d7cc0012415b180044090783f000010816c08dbba10000188060085bc7b0000488038071708004278aba401020802a730228e0825c083fb690000a8817008001f708003d1024bf900644446c0000e0852f6300007c80cc08001af06c5448138080015108004ff0200e500c012e35c00b2082fa3b0000788026080a795005204800a8263f80020080076d629fa88040,
  0x80191b0a6fcc805a2c6a50001811c7a000041fe768004a29da3c007008056ad014a9c81760800d79390ea880e8085cecf000078806c27093000240388f8003c3fa29001942a39e8002e088edef0000248060093c82300003c80a47f402400c60800a31035768804608001c900fbc4818608001b701722080e499dd8800020812f71001514803006b3140022080005908003fb0567f1001808000670800101361ec1001408002a11846a880422905640046080413f02cb68806208053ff004144803c080480100988480be274ef0004408000a708002091d00390030080184d002c08827ccb749001d2686dfc02301e1e6400b4087f82b0000dc803a4d9370003c2519880084916950004a081808b00091480c610feb000d098805000440274880022081104d0001148042080019108001bb016501002a01af7c004a0800b9326c2d880601abc88002a08965510000348010,
  0x33a700001c01cab80014080a475003d60804e36b08c005808000ef053244806e0c18e8000c0803d97023d20801e3d41f40028080083301a25c803c08005770035ac800e187240008802481000a4080085302a668820840b22800060803a4b05e434805a03c0780102099c12300000c8050080143b079c2480a2080119b0ceb3080043000003a2d0b8c05008104f9000148800425ae800086080552700064480601b4c6400540803ae102c0e4802805853c02be02d840022e3ed06c0006994ea800a20800b5d2354c480440800f251422a48006080010d02750080240807ded000398801c0815fe9000180801e08606550000fc80420802ccf02f4c0804a0801a11001da48028044364013a0800aa90014d881020806a070029a4807003acec023a0c6f90002408011a7032e6880c224148c00062ace08003605283400780805975013354803c08000830937548210,
  0x8029d500167c802e0c3d98006c0803b8100ae00802a0800101080035b026995000e13ce1000d60804a4100044480ba328710001808002a1008dc080060417fc001a56c2000022173094000e3208a000040808a410007388012080fa9d00030c802c51014c004c0808fad000dd4800e08113e30001a880064fe674007c0525b400c602db58000c08006b9470ac0802637754c00100882f8d0000fc800c0846ee30004748036080065b5a6e708024080244300a2a8806c05ba1003660807e6b00126c84ca0804409002ff080100800407008430806e1c438c0070080080f00f60c8074080047f2c979480340800e7500cfe4802c0b0cbc0028031374000602a990000e8471e40088080023b080041b011e2d008415a8840056080bc8300acf0800c0800b1b018128800c3202a0003c0b22feb0000088006092522100002c805a022988008410000491db9608012331bc4007e,
  0x84430000608146f5000a2480160800727057fa8801e4495440044085f6c001e4264d800b40bd310007c1e9ac8003c32d780010e0800d0145479480080800c730bdde4803c0800e1d003c64806403053402b2080d265000e1082706dbd50002c044fc8006608001c1026ad48058147b1c002c08002f50096ec802480e83400c008d19402d012dbbc004812a99c002e0b6f700014021ec8000a08000c52816ac805409657db00000c80600607a40048080035f0065f48008075b8c007c0809af30004bc80200802be7070d54809a08b620002c067fa8001e02fffc002ec45ed001ee34e4f404b0085486900007c8058080136d0125ac801443d01400160800593321b10808c5518a8001c080089b0aeba08002086aac001608e294f0000308012230de400d208003b9004cc8807408003010a22c08006,
  0xe9988000cc07ec0000e03d69c009a01aaf00020080c24b007030810e08cd8b9000064813e08037df000f388262052374026c69ec3c00160b04f00066389cc400500801003000f7c801608000c508001c91b430900180802285011538819a08001851bae448006238dd800a808092210116c8801042a72800421920240018080370305b9748032080570500bec080100803cb50025e0806008007bb850b60806251fcf4005e080402b01812081ca44bed4001c080159b001524800608017a5000a68801a0ccc0400cc100026b01013c83a85ba48c000a6b3208004a0802441000c6480880801da701e30c8044030d64005e3850500066080017b0679ec804e080363b0013f8805a080022301899c803208dedc70000108016021cfc002c080150500326c804c0475ec019a080008308000df0c6c21007e08110b1002864810608006fda512188060028d28005008077d50011488054,
  0xcd91400e4222024010408016cf005d14817a54a9c0002211c874009e0820fef00124081ce08050b70336a480d81ff0f4000a0800d0f00d020802a0801afb016e2480087023bc009409bb7400060ab348001804015800505c897800b808468910000a883b606360400280800c310c8f348008d0b6dc014245967800b008cb8801743296f00030021f100016080065511ae04800c0fed84002a0802a25001c68812613d694000c08005810050dc802a843e40000c080071f031578800e0fd864004c0854a7f00006c8050080293f00118c8202080015d08003d700c571001a04e10400120803f0d002338830c08041150007a080e408052ab005ac8800a0824e95001194803e393c98003408008c323d5a0800e38ec540052047d6000aa0805d6d0019dc80161f52a0008c08067e5000b4880769e3b44009e0365e00064,
  0x245a0015008001f70800313029b81007a122bac000a0202680596b42df4003a080058f0270d88032190fdc00124f80100034080e7d70007f880143be0c000180800f4d264d108094081de8d000558804412c0a0006c0802333000a4880420a597c0012083c6430006208042031454004821828400400676d400260800905013280806a780dec00780234fc002c17dd8402563e4f1800501aa9c80094080326b016ef0804a080195100199c802a06bf180022080135d00408c8060080044901472480500822c2100010c803a080142106a230802408004bd03628880060803edb00540c80443193b4033c08001b1013b14802a0a2da8014a4354fc003408028490006b480560817c170019a0801601d45400600903c5d000024802a024720001207755c00064cf530001808002330597008066085fa4700029480147b4ea40004,
  0x80207d0042b480e61fc1c0042a095145300000c80380f08b4001226c3c80058081307f003b88805408004b102718080cc0817a370000a8807202e0ec004408014330024a4800409313e900000c8026088369b000038800c0800fb5003f10805a0800cb500304c8006ce50900082080e1fd003ffc8096886620005047ab8000be0800e710056f48018a5c5c400120804b07006cf085ba080a72d00083c811a0622280138074848006003d4380022081008d000b948026026098000c0f187000280c9c60001a0805f3b003ba4801e0808aa3000ad0803c08106af00335880a605612400ba080024b0138a880300546d8001e080065b02c2d4805c02b5ac000a53bbf00036138aec003c3b60f4003608013371ec1808086080145900884c8012086294b000230805e0332f4003c020964001a08033fd026228802801eca800c610b81c00f6,
  0x66d1d0005a04113c018e1de340001e0804859019a14801808007bb0bef9c80300800ad944fbfc8016080007f01e3a880260e8c64002e0292e000143c69380024085ff0900007080d00aa670005640f88c000a0837e25000330802a140ba400900800515af9eb4800e0800c9504ce40800a0803173010d9480f04f9974001e08004a90081f0823aa48374047608000a705dd90c016081c69d0000e4800208001b77604008006080127336fa4c80900801d23061d6c823462fc540034147b34003c0803a6d000834807a080694f000688803c083ed7f0000e0800a0800139080015d0879b5000208008f504e66880127ccf24001e0fdb08003a71ff340032144b50002a7cc63400280806631006f6c807e0800dab011910804a08081590153dc8028d61f94000608038990006c0800ec714d4001c043ddc003c08003b30044ac80f012ac8c002a0800883017640805a,
  0x800ec3011cdc80080801999000a3c80047334dc00720801a03159a98802c14efc000ee4de98c017a08000ef9f1c5080e00811fcf00347081ea08016db000dbc843e080f44b000120801a0801edd004b1c801e0801f39001790809408127f7001698800616b654001402129c0040080153700225c806208044830009b0808a080085101a1dc802e08003ad04662080140801241002a288004080127d0431108032032d4c000c0ecedc001201cff0001808031d500db20801c0a97b8009e08012710032cc82044269ac004c080079d00d41c806c08000c103e31c80545738040114080c7ff004404801e08008c300f4f88036080069d11d71480380218e40066080006b05a8c0801c22645800ec022f70000a0b23bc053008005d5be6d2c80460800edb006e70804808000ef14fd60802608008ad005dc4808e0fd038009e0801915005a5c80120a7be8005402d6700078080074f754fc08058,
  0x80013751a7c4801a071f00001c02416800629e53f4008e6375a8003c0800dd5019bf080ba080033702c7fc816a097701700002881720413ac0048080348b044694803208002ef0f4b70807e18675400660801cb500bb5883340809b95001fe08168080019109d170803008174fb00297080200801ac90043308072dabd2c0054057554005208037f704308080c60826dfb0008c4802a023820003008011fb027e40800e0d409c001e6709480016038f34001e082f8930004808008285d300066080009710f4fc800a080015d043230804e1396d4001a5900c003d60801d6300d7dc806e080438d00516880c0080058f0d59e881aa4bca3401140800ceb00613c814e0803209001b608098021bb00016080259f00c474805031bd1c002e08149e1000288809c080035b007bf08006030a5c000801bcac00ae0819991000628802a90661c00101d89a40048,
  0x8005bf0718c0801c082ead500007882645034c002e201a784004a06686800180afe553000008805a62455c000c080251900e984818408007ed07bc5480966b45e800c215289c0016080083f513dc88044020d80001208117ad004e34802a05c8b80046080801d000c248014091d8c003003e7ec001c0802bf904fa34801e08000d3020280800e08006f1024a94803c080033d007394801610000250a3440801a080e73d000f14803c0801ab10075948066082ddeb00032880a21abb4c00821000017383400803c15064800680801b230064888028086257300004881d608bfcc02325d42d801e227d67c00940385a4007a42dc78003a08000890239c48014080094302edec80183a135c026808003fb6d37c4800e08002e7026ec0800a0e5c440050081b347001b64801c0800515697494806208003df0106d0801608072cb00084c809ed34bb80034080001d6672c08006,
  0x3363c000c0806c050036cc801a0801b4f0016a8801c0800ce388740080860800a31001c3c80120800557007f308004080013d080017b00b5c900420800611124e54800e0820c77000218800a080023331e6b48036c87f1802280800047131988822a13e68c033c13bbe400f608029470baa608042080085d006164806a08012b343ab9880d40ae620011408068ff002708804221d154002808000f101a37c8050083f11b0004f480120803e5701b02080343fe20800120805b3d016b248030080055d2eaacc803c080072703b40c80260242f0002808037f107e2a0801a19ff0c004608000e3015060c09c080002f0800283062a4900120a17cc00ea081f16f0001508138dc968002b810000474ec690804a18820c00e2128b08001208026270bfe74801e0803029001758801ac0953c001e081c7b10006e8800427e9a000b005f38000240801ea101bff8801c080db91000300808c080474b00041880180800049273c58803c,
  0x2e222800445cbeb00018080a9a300d0608012080035f0099ac8066030a90008e08039a700045c801a05fd20007802d050000c0804db10005d8806c0818800034080a4ed001a5880ec0800853208f4082580800b8d094df0833a080003508000ad08139d00e40801ce10017dc80420919c5100003080ae08007f70c6ec4800826a674000c09e4ec001208008ef037708801e080062f1facd4800c0802417009d64803a3670e00066080684d00eba480500801e0700149c804808044510005ec80360800f5b1fa21880d608215f50000e4800c0237cc00060800335004998806c12eeb0005008003c70233b080340812f5b00016888960800b3f0164bc800607d8300030083b02f0003d080940800d01436098802a09132c004203ba30001a080094d0b422c804c0800359294e4c80540a005b100000c80148119cc000408000e308002390106d5004203afc80006080307100146480540a5cc6700000c806e2043c8003a,
  0x800257db82c0800608007eb007d54804e0330f8002423ddd000180800185080062f00e7a10010184b00000c080037304a8f8818018fbe80038085c8c1000028801607eb040020a361fc00460800d2d087d8080ea01a334002004b80c00280732e400984c2844002408110d70000ec865a082c700006080055103e404801e07b868000a02655c004e689148000e08003f500f7ac808e0983400050082430500112080400804c21004e60806808015cd1383b0808202e014000c08000ef073f4480260a8c08005a0805a29009a84802a13b520004c04d7d8011c080819d0025f0803c080443b007c18809a18f41401320800b15366a8080420810e530004ec82e20824d75000e5881500801ca501df58821c08dc60005603226c008a082a0f70001a0802208002cf0347f4809c080305b001f44802a04f47000200be750000c11b2f80010,
  0x9b9d0002c4fbb48003c1186600082b082240002083ca80196175d7c001e2a03f0002a080033bb663dc801403427c008a0803d37002620807c0803bb7053268800808001f74d43e88064080089f0153908032080078d002ffc800a08003970539e8800808014a1001bf8807802ece8026e296bbc015e10d680003408000f108001bb096469000e0802f4b025154806ac2d10800bc152f30000c0800a7f27ef68804208057a900215c82bc08125d70001a4801e080af27001c2080f004e480003601e45c00ce080025f04724880120419fc0040086bbc008c080312100bf44804c114f0c00320804b490023c08040643ec0001a03e2cc00700800b9b0013ec800e080052900ad508040080384100141080501678f0005e2ffeec001e15b7780240080492b0037f8810a04d87c05622002e0004e080a82900030c802a08047cb0093f08038,
  0x800577019c3080a0080118d1c9170802602012c0016080002508001676d0309005059ba7800a29cea9400be080594b0106688006181464002a0a29180078171df8000c084c10900009080021ad994006401b36c0018080425300141c803e03d798004807d2b8001e080663b01e93482640c841c004202ada0003c08004ff3a0048800408040db000f6080263bbbec006410b48c01d60801ee300e720837808000e9080061f0254910022097386900000c8018080178d02468480240800de7001ddc803607a718007201c3d4012c08004459eee24812e0809085003170800a08000430800097568eb5002c02350c005a2d29b00046184d340036082b31f000918800808015d70012e88016080043f00806480062271f000184fa52001ac080018d083ba8805e08001b100d5b48164341a340126320408000408005570ae570838608013d901471c801c18192c001e,
  0x8000d30c74648240086b77300002481828bdfa80004080038f008b2080600a64a00008066b50002e0800a570132fc80622c903000420800139011084800c030764005e08001f30348a88018080546d0229f881a0080854f00150882ee054284001e0cc350005470cec801c80a4eec7000008800408000ad0fd3b0801e04137c001e080082900907880de080047f899e8c80267fb01000fc082f9ad000848826a1cdecc002e229e480038046a78000a4d1714005408002d7006f3c803c0807d1d001d04801e0801e3d0229c880307c9b4800480d98180026170434000a2f647800d83252480054080022d00f66082f4a0c3980002080077901070c81a80814da300249c805a0806aa300dfb08026045034000c08000b308001016399c5009a291798000e08014b101082c8006080095f003d708042253394013c080030116d58c808408018850aa28c845e,
  0x801b4f0179ec805a49c828002e9b454c008408046d300483c81040810d1b0011fc806a068388008c6993e000360808c1d002bc4813608024a10883688084080150b011a00815e04a05c004c3d3524001466eb6c000a0800607006f9080181800c0001e412464000e0801a930015c88052078b7c05a20801a89027e00819608058a30019d4800e4544d80046b1462c00141c1a1c00940805bb1005424809e087dabf0000e08010080f35900018080120a95bf500000c804219fe18012692f9ac0008080027700a564801c080103f016e3c804a09f1d00010083a30003808c3e000600822da700046080ac080caed0041e8800c0800067048510807408059b10198e8801608050b700140480500f4f540030020ddc001c13299c00560805d5b00054880b8359e3801bc0800be9096ed0809808020b9169de0806401eeb8000860dec8002e,
  0x800e5d103f6c80a85768ec001e03a1f0004e0c074c002208004d5024ed080320831bfb00098c804008696b900002480e6080022d0069208118067d7001a4021a6800320349940006264fc8000609333a900001480940800bf5005214801e3ecb68001a080065b1330b48046080019108003e50207a9004e080022d1cf3bcc04e080002508000c11fac7102660800d2d00203c8054080098f0737d480821bb17801a0080025f00dfd8813c34062000323db184000416e42c00aa080036d06d2a08028080095909d5908012080bdcd0006b4802608011050b37e0802a41de8c00c6080067902ddc081a218bb1401c80a90ffb00000c8026612760003448f1f80042cb172c004e03ef880014080fa6d00017080ae025e9400060802033007f28803408008a5259c2080e0055f6000280804e3702223080ea3f1a94010a08005b300bcc882b80810f61004df880be08011270131dc8068,
  0x85896f00003480360a9d27500000880160ae084000602b89000020bf5c4000a0800ce512ed188020080fd0f001c58805e5277e4002a4ae4580012c1ab14000602d2b8004a080bc4100223c802e680fe8001409608f10000208012095e0b100001c808208002bd080047f00d789001e033864000608007ed003a50800c036fd8006c180480003c28e408000e4dcef4001c08000fb067674803c0801183009f2480900878ddb000084804208001cd021d6880c808001c9091d9880a201f08402e62d2c58025e080612d00065483920804efb0044d8800408234b90001b080480800061080016114a78100661a77ec00020800c9500c5b08054cac318001e5371840034b0c5d4008a0801367006cf080360f1f5c000c02d51c001804b18c00200826f4000a1635780020043808002406c7c000284e31b000181cd9400002,
  0x485a6c001408ba6bb000014802808010a51b948c80c0085d5ff0001d4807408009fd15df1c80a2080990d0001b880040800b57501000803c08005c98cdd088078080031d34c6988080085394b000038818c08003dfac2e8082b808000a7080045d024e310072080038f00c0ac8322081320b0007f880f20801b91000d4c804c0893a8100002480180be0a4002408000c701c2cc80420801edd0015f0800808051c101f060801c042e28002008011a5005ba88058098b98000c100002519d2e0803c08044a102a7988026020d6400040800a6f00408c8060080041b0a1cac800e0a0260700000880dcd88ac00164032de8010268dc5c000408000e525d2ec812e08059db0210d08180080cc2300043080284b1ec000060e43fc001a080121f0041008040080004f118980806208010e701da44806423c6f4001e0806f65005bf8804208061f100e91c805a08009a900a080805a080da15003ef4802a09a128019a081a7a9001324801c7ecc6c026c,
  0x90b8a10000188162b3ca6c0132080026522d160861e0801d7d02fdb48014081d365000b548016080023900ca50802a01a3940006a97c700002080045d699be48006680ae00054080024105102880300801499002d288028080003d0d4418808c0ae0b0000c0804be3017b78800c794ec0004c10000d3038bf8802a01b354007a0800c0700b7e0802408029ab097e28806c0842733000040800a08001eb00edcc80d4080b3ed0010f48130080900d0013bc822a0a168110000108060080b599000290801e034ab4000a080005308000b302e441001a273544007c112cd4007208001150c54f0803237011405a00801bef0184cc80462e5c00000203fa0c0034c8142c0062082e5050000508016080009708001a303dcbd001e502c6800382b5248009a0800a130095dc804e03c9d800f80453e8002e08029110beecc801a0800b990032c8805a080e5850071d4802208019970155d0803808042530323c0800a,
  0x80127d02ada88006029c74001001fcd4004a080074500ba58803a0821f4700033c80da9256d0001208104cb000bbc800c080023300b3ec80540800cf7005fec800a0923b8008008018fd081db8807e037504016e08308000b208050ed00081c806c3d7bec00da073330043202020c001c085da6300003c805a08005cf008ac080181d4870006e3a1e54000407f554000c0800f59558804808a080006706d8008042080064702b11c803803e31400120808c7b004f58802401e26000400800949002e20804808001a303ec10803026bb9000a2022f74004808805c003808001c100c73c804608003d78b6da0802010432000520800679003474800c9b30040036080644900088880ae034c5c00141696640030080112d01f07c800a42db000012080480100093c80060832a9d0001b0807855dbe000300800035053b808032c6c43c00ca,
  0xcf2700024080e7dd0060d8807808018df000d08809c0f49e003c608522a70001a480c20800e350e5490804e129664001c0802ba3009eac8098080ac7f00022480f618a0a000240a2d9a100000880220866d39000084806e02ea480034080ba55009e70806208024b500061c800a1da1f800ba23fcdc0008023ad4001008072c70082a480ba0806155000720804408000c7103028801e081c26d0000f4801608064ab00333080062758bc005c0843d8f000524801c08002e70698348242106bd004a80807efb0001e0800c088e2e300004880140801e4f03a420800608205ed00007c800c113cbc000416e8040014085682100004c80c608003a90056c0804c080010702fc58801802293801aa080097771bcec80d208001c100de0080069699cc000816aa4c00600802b3d003094807230c5c00076bb227c003c08001992d4efc804a080c8030020188024815600007008001c90095a08074,
  0x8077030008a4801e022ca0007c0800295080031300a369000e0801b3b00f2b4805a0acd8bf000008803408e9e69000030803608017cb00101480140800b1b0048ec802404a26400b4af52ec026a07a6080546080095544ba1480520e2548001808000a30387a880028e74ac00940800da3418a94801e02f130001408007cf02b1a88034080214109d800802a08009ef00174c803c08000ad6489848006083ce27000048801e4e962400b602a080000408034010024d880f6029d9c001e08122ad000a5080620f32e40046080029300660080240800d010028688026080afd5000b84801c0805a850003fc802a64b1e0003c08013c31e0d088006080314b0161948006080048b0086d08104080006d08000c502a44901200b0ee7f00000880780800e57001a08802e20f91c0056080102100d810804c0803d9100dae8818e080103d2021bc800a08041b702e638802005f938009a7a784c005608000536fe7f880580849f8d0000488054,
  0x800047036a0080160800be9222a2c8176032cc807540801567031ec0800e082824f00007480120310000010d339e0006e076f3c0004080358104656c801408046790009d4800a0255c0003208e9bf700001c802ab89d98003c0861700046082959900006c80260806a070002688028080253d01153880120801d3f027d44807a08013570021d080101145d0000608001d3034d34801a0803c35036970800c08001e70216f8806408007bb0e7ed0800c900e88007e0800ceb0013ec802c080026900e74c80360800c5b001ad880c40800b23594c90804e0e2e5401040802159003424841863d044022ecc228000062a6e3400a805c13c002a08006c52aeeb080bc8b66e80030469f8800a231e58c001c08eb19300003c802c08009f5079354801e0804625033d78801c03e3d000620a8e6c002a080634f00053880480801d71001ac88006080069d005e248084080189d02ab74800c,
  0x808d5b00c4948024c5860c00460801ca501f2f0801403e60800047bbbe0001a0d15b400161c3680002008000b50590c08030049a2000180a6139b000010803c039bf800a802c5a8000c105b500046080055d03576c802617588800109979c800367b0c6c02a6ad6a60010e0800233021ad4803e083e39f0001a8860a07023c000e01b2f8002a65893c000a18ec10001408019a9008be8801c16551000200805db9025ff080ba0800551236cd480220b08c8000e2bfbdc0006080012500f61080464612a4001a076610000a0d9b84000c04abbc00da080049d0072b080460803eff00102c802a08004eb5c565080aa081b4e700032c8006084f9af0000b0803608029a105290c80fc031bd4004e080188502dcb080246ef6f8003402dd20005008007c30409c080400800f2900ffc08050025f600090,
  0x82326300048c821c100240b000e04800c092f16700003c804e080010f012a08802c095300009608837c014206b070009603df5c04a00802231000e54802a08003fb091e108046086f9590001a48048025fd4001e0804b3b00064880d2b0cbbc00080247340004184c5c00740819f2700017c80360805e39000f38801e0c4ea40012299218001208011c5001784803a0805bf3000510800e076f4c000c084b140036080ad5d000470800425b738005c08015830e27b0805802496000ce4d368c0054092f73300003480d20807bd3017ff8800a08001af12c7d48074080f0350001ac80b808005b3002b4480447a7574000a0d91700012080040723b1ac800e081a30f0001f08010082a8450005708048080085f838ec080f0080003d07f9e0804408d6cb7000038802e08015430098ac8054083219b00018c80b40fc2640372085a12b000168826c08601550000508046037a640020,
  0x417ab8004608002a508003a100d31502040801b650348b4802a0800047063000802408004493226c8804a62d6ec00300808a5f00eaec80040ffa5c004e0800a670c5460814a08006cd0020ac81c80af314018608051710084f08254080025719e72880360806b93005434801e08003b301436080ae0802419000c7c80840800eb9065584800610f6d000a80805b490041e0800c08eaa8000403c9c0008615d594019009b945d00000c8024080083302d0e48014080491900c8a4801c08008db0527ac803208cda9f000038800a080b16500b8448062080473501031080ca058af4000c0802fdd079434808a048390015c08066610025f880bc08229c9000f40829a0816f2d000e1482f8080035f0054fc803808036ad012034800a140d480026080010108002b307a265003601d5a000304dda00001608003fd1894148050027b2400660819b8f000098800608b22a100001480488db744004c14f10c002a08001eb08002f9018ba1004e,
  0x4e670001008acf00008080247f0450e0800608025070200b48118080017f03b78480140804e850321bc803a0a4688022e0438b4002c14743400603ff23c00480dcd9c003042e01400b8163d4c004421331c01b408016a900a70480fe080215f009e6880340b3460004a65dd0c0052080392f013e4880e475b760001a080801500880c802e85683000200871227000110802a093b9c00900803199000914808e08003ad00ca80817002eca00004021768002608016970083a48096080028102c560835a080548f013094806a08007bb00dfc8803c08009350020a0809c0835119000078800cb12610002a116a24001808047c3017514806617868000f01d5560012e080058f12b374805a08d190000c0801567009cf8814401ea300016080220f005a3c80620801c3302d80080a6080035b09015c8030080422303aca48014080026901d91480a2,
  0x52d5c00012082591500071c8018082f609000094809a1d93e800062aae9c005608001f709880080760802cb302874c81f40804eaf00fac480fa152b9800c207693c006c081a2f300067c80a8083aeef00043c806408008dd8c20ec800e6395c8006403b52000200800427023920804608844cd00009c801a08002cf080034700bae1030c0e9b88003401a82001a6080351d069cd48010080015108007570156e5000e080010f0800463040149002808c67d5000018804e080033b78d2cc80080806a4b00a1548034080f455001dac8032a4e690007008052a5001710809c0805aef01948880c00800f7f25f758837a20de14010e2c039800280803b810154088014080330700c0508010330ed0000601af64002413c4dc00265cba30009c08081310105288064081c85b0005d081c808000c11daf60800208001cf0152e48048a3eb140060080bdb30007e4809a080030107dbc880380802209075ff8802a10e55400a2,
  0x800427063ab080de080be070004d480060811fa5001c0880240803a03000c008074080103f0169188004080002908004a30a37710032080074b010204802e084058f0000f0807a04051c003c09e54c0010412284003208000957fc9a08036080d91b00020c805a08004fd1384c080fc6670e8001e0977bc006acd86d803e60cc644028e02a5b000d0080063d036e70801205c64c001e080124700105080020801a7b012dcc802a952f7800ac0814b7b00012080140a04a2100000880120801b4f0008cc804e0802a83002cd8809a0885ebf0000fc806c05accc01f261c99800d4080118100bb60800a02b7ac001e0a56f0005012e650006c38a51800460801c330f4614810e080033b0089d080c608745a300006c8360083788300006c802008002a50488ec8078080402501003c801c385a4c004e082cf1100096080504d5940000c43f618006064c1f8001e0ccab40036,
  0x80509f011d0080c209ed34022c09b3ac006e08161830000c8801808004cd406a08800408501650001b080180d0da0009c0810639000d38802a0800dd501494c81080807fcd0014ac804a0802f09015b9081684eeae000282d057004dc30a798002e080012500c7d4803c080085925db4480060805e13003168802c08051a30034a0800c14c7880058080c1e1005dd8800604c944000e0804997001d3080061e71b400400261b4004a3979f00294080dcd500735880fc092c2590000108010080002b080003507aa31001e0a8b4c006c79e87c005a08073ab00094880c008001eb1cc668802cd63d30002e08361c000c7eab54005008001390ec09c802a080eb63000508803608021e503806c802808003d17fbfb4802008002e308005d100e86d003c0a21f4d000014807c080184d001b548086080484701cf3082282c588001860801741001acc84a808001373c773480380c20073000004801824a894003a,
  0x80588d00836080781cae9001080802ce1000ca080be18c084005c080006d0597d48082080033d00eb3880920802d9d0230b48004080028100cfb4808a6895f8004e48ba0c00ae08027ef0110108008080abdd00722080061a0594002435e0dc0040149f3400741efc1400060802581028a788172080a3b700bacc857608017b906a3088020080166f026728807c0800ec34b5010801a080067f1688fc801c23c25c00140ce7dc001859c77c00280424d4007e08001a326ec808066080094f001e3c817a064440002442511800380800053048ff88048184448001008003c708008ad004699006e064c4c001e080134f0128c080240403b8000603d07c001241c2e80028c8d648007e7c2b6400f60810bd7002a3080bc080009d26981880060802f6f0ac3e4802208001df00f678805408001c10b5aa0801a26e8ac00c009f103300001480fc080759d002734803a,
  0x87fc400006080028db578c4800a080e657000120805c080035b025be880280800c6116d118800c1c2900006208004c700be3c80362dc59000460807f3d00c72c80063705780044033bf0004008016a900909080740803ebf00072880607dfc48001213544c00422912e00028080ee4f001890809c08004190e2f08806275c0bc039a295920002c080cf7900050883c60800185c62c9c8042080062fa61c38802a02541400120800025080062b084581001e7664d40028080013d2f3d0c803009f03c00140da984002205779800620800a675404ac801e207448002808003fd248088813a080170f0b140c800a080121d0238b0804208000c17a4dec8054cfd8e400c6080246b003cd880c00577c8007e0800161022c2c80b61d7a70013608002d707611c80de0cbf88003c1a2770001a080028700634c8078081da0d00193c80e41c1864005e34b1980344,
  0x73974001408516550003ac801c0800a6300789c804a0623a8015408030d106705080200837fbd0005b0809a151fd40074080033b07e77c83c01aa8840004039fcc007208001c90176588006080028703cb6480145947940028080004908000713a2175002a0800029080006110fef100020802fdd07e7248058080016f169194822a0a94c800ae49ba04009ab9ac18002a06420c003c36255c000e83c99000a011e410000216dce40046080050b00c12080800801a3f005060800a3f1734009808001671af84c8052080025f0335888008080486b008cc8801c0802f11037a70803e08078ad000ba4802810000176aabbc809e080044500a59880180329780082035574006e080195100a79881720800dbd3d688483f02f10fc015608e043b000018824008406f70005b880200800d8d00246880460801f75121d94809043a4e400242f1c3c002c0a0ef40024129ecc002a,
  0x80022d13cbf88022178fd4005a08000431012208086080181d014594820410616c02b278db5800e4080b5ab000220811a081132700043c802808099cb00fd8c80060800805044f7080722980bc008a0800d130038288006328f14001e08002932cbb30805a08080e7004f8c80183ef22c017004935400ae758950000a0cea0c0074080006b08001d30b20850034080249b05fbec807e0612f0001e0801807030954801a08003051790e0800402d798003608122270006e480300800a93001a7c800c08009a9006d5c80440804b7700e8948016bf0dc0005a0800617002f34802408a75c00142c959400668f2e100028080006d080009722b0010018080028308002dd0235b100180808bdb00d260802a27c144003c08009d90556a4810e08088fd000d98808a0bfe5c005c1ed82c01d408023f9008d8c803c0803d3f003904814208250db000528800e184d6c001c086abe3000144806e0800827006f888076,
  0x1d65b0043419dc3801c612edcc00ce08817a3000020802a08001df03553481ba080f7690001c880de506cf40044082ee9500022c800a02be00001a08017f302590c802e081280b001b90801a080010f1090b480221822f8001408013931a0c90807255e5a4000c08006fb005014801c1176540024028044007810113c004408003f101b5a4813e080141b083ae08202726bac001a080492b00d778800a0801cc9005dfc800e0800977002998801008268cd00025880320708640058080028102031c814603237800ba080065b136474835e08004c1bccef8813408035b700a0a0801c026298000c0f1d10003c080001308000ad7d9f89002cb073800042080446f000b2c8036080e6630004908012dc18dc003a08007f70af938802a081531d001764801208000c1138a80801208186e500009c804a08009ad0e8618806cbb45900082103efc00508fe684020aaf36e80030,
  0x80153d0ba18480d801e01c005203e940004e1b1554004a08051230003b0802808001d30bea40801a29baec00ae08003fd01f69080dc08007db2371f88236080152b131c0c80ba081b01f00009880060ec5f400640825eeb000294808c05f014001c080353b0011dc800608000e3153318803c0804511003090801202a0240008d7fe2400ac09cda5500000c83c284ee60005408036cd005188800408007d301b870804e1c884c015608004a339f61880380804423000aa88034080108700ad70803e080119b00c0c4800c0b3fa400a6080006d4e6ab081e873462001560835a4f0000dc81920231500010082d30100063080188e8fc00024dadd68003c080c0bb001c80802a120f0c000e19a390000a0cfe94009e0800ec3004940801606de24000e0380c80016080c8e300191480120d6458010808002e708005570087d9002a06c0e400740ab89c0016,
  0x800f7f00110880048cffd00032080e0400760ab600011a0820ab5000cb48068a420ac006a1f4fe80300080023b136c9880d2145ddc0030080268f000bf48186185088005a085d3f700003c800802e8f4002a038e0000820800d130039e4801e08007eb321cc0805c08001990dee4880c6080051b01f48c814e6011a0000e0800ed14af4a4805208023b10ce9a0800809f0ea1000010801808010bb129d608052c6156c0036080c99d000d50802ca625f8008408000a70195d080ea3c844c00047a6b5c00320801d6301d030803a022bb4014054bbcc0532082349b0003488044080ff9d0002b080247ebed8000a08001b7014b4480120804ee902559080120e58e400da08029c306e7988022080127d069e3480022dabb0002210e27c002409438c001e0802cad00073880e60a51dc0046080060d002d90804475aa9800b2081ba51000b7c8188,
  0x15ac10024c0801bbf022c1880048e8ab0001a0252ec0030025ccc005e9853e0004e0800cb565b31480aa08002a108004d5008cf1003a080156701e0848086080011505e7b080a208005776bc1d480220802a4f0022f8800c0800ceb14c0d0803cb8a268003008004a900abd880660802ccb00164481b803724400b27f324800202c9b880108ad465800ee08ed92b000054802a0377e8001494261000600c9e50002239bde4005a0800b2d00bb3880420800859005eec801408057b5002e048148081af6900009c82fc0e74c401c208004493005808034031e18001a080ce7d0003d48034817df40042a00c68002a0800599157df4800c08575b900015c8096080074f0152a0801a020e9c003c082a6af000764802805126400067082e800685dce180004080094906828080b684b89c0004080dcdf00068480e607bbc00156080420700602c801e,
  0xd4280000808006b91bb450813ea24a54011a081ac0f0005c0860c0802a9d004c1880ea08023ad001ad48010253bcc00184f5dd4001853e344003c32e194002c080527301858480162973d800240801ec111b890800c0800115449fe880441e5c300046080043f00b964803c08001b709054c80260800af107fea0802806a6b00090080177702a270800843c420001608053450082d4802a08035bd071460803843db90000a69c684000c08004cf00894c80bc08003fb0048448186080195b00140080160802c87005f4c801e08006bb01681880320800083054ddc804e083abdf00011881a4080595700c71080346976f800480831f0d000108807228845c00380f417401960800301496e4881380801a1716d4a880380a02b80324080bf7b002ff0806a0812779002fdc80600352a4003cdca184001408046e500428c801008006fd370e9c801e11bb60008c080004908001330c9fb900fc,
  0x19fbc001401ddec0012bc5298001008051a7002928802a02c6dc00660e2c38004e08036cd000924819a08016e500822880283973f80002d29a54003c9244e4006a0a2d0800ec300140006a080467f00990c819428252c002e080085d0261d8800c080134500183080bc1e4268009434e4b0001a1849ac001c1d4dbc005c60c5b4001008004c702c22c82600221a400720805bfd0196588070080759d000318803c081a479000ed0804a0c3f74002a080176305afc880360800a8b001c4c800608000290789b080a839aac001b413d4780134080089f07da708030085750001e1165340070080fa9700063c800c0c6bf4004e0375c000b60802b4b001bdc80225ffc100066083421d0000b4805408118ed000354802408538bb00003c801e08030e5003b88800c080061100ab00809c6832f8001a379714000a,
  0x182124003208532990000e08018081406f000130815408054df006708800c28b810000808013571861a0803425654800320b28040018082e9750001848076080796700b988804844cd18000e087821b0000c481260801a111348c0800a1f374c004808996a7000024800608398e70000f080620800f7f0020748016080153700db6082969e93540174bc013404d208000838d6e2880660802185000a148012bdb538008c080059917fd20800c097ce80022bc84ac006c0802173005484805c080092b03059c801808008f500854c80480f7814001208ca70002e09a854000e0817299000338800a11e1dc002a60b490005c24a918001c08001f75cbd40811c1ec0980004080da7d00018081080800a9f002010804808001610ca020813a0800a9301a5b4817408038d7019eec83c0080094d01016c80405c78ac0024080183b00189c800e0800623b052a0c022031c740024,
  0x7b1d7c0008080011b080035f0190b5001c08018d90010ec800e08011a707232880300d12b80018020db800405f6958003832094800dcb11b3000380800a8b010360805201e9e400380800167057c44803609dbe000123bb21c0036080060722f430800a01adfc00800351dc006a080169f08c4488150080649f0049f880c80800d3f07d0d8838e15a71c019a080006d08002e7047ca9000a08007730020c4c01e5da6f800240808c9f001d10804e080417b03fec48074186e44007e08017090d6ab0805e0810e2b0036cc801a080023b120020805a03cfdc001c0e324401be15aa0800120247cc002409bcd2d00001c806608053fb0089808040080329f074a00805443a2f800661000013080008b2b61dd0008065c24001eac21c0009040daa0000a0802e97047e448150168fcc01b00802065079fa482a8080738500079481cc08000351b36cc806c08215ad0001bc8024,
  0x8007eb5c1bd8805a01ed0c00120300e00078080094f002fb080c0080006b0c689080d60800b3f6f39b480ea01a730007a08002b369c18480160800bcf1644308056561a34005e0800493051fa8803e08071ef0095fc8180069acc023401ac6c008408046a9006d54801808058ff02345c80100800b29001dac80360802b4b032580800e0599bc000a0806179020d90802033809000880800059080022d04fb01005408044ab00e1a880140387100046080b10500027c80182bed2c005009564401802da98401d804ae7400120800043080012551a80100600285c0001808b4457000030802a08006fb007584809e0800371068c808208080e3630048f0803cbe9f9804bc0802f05021780802cc2e508000c08039bf000f50803608040a900817c801008002d70f0dd4802a053970002607b3040030080127d00100c803c08000b5043d0c802e0800be1015210803208008ad1557748018081596b00075480b8,
  0x80154900673080060800871002b1c80840d771c018a0808b5d0006d8818e63ea7c011a6300280088080043f0b137880021b445c001c208d340008162ee400900ebdec002e08061870002a0802c0800b5100975880120800ffd0db7048172080025704c680809e082cb970009d480961bdee8002e9a296c00540804789000cb4806009fc6c003006d3a4008c095aa400b404d0cc00880800611025194803c080018d08002a500be5d019e0806ae702217080a8454f20001408007c900f02880dcb57e8000020812b3b000464801020bb6c003e08003fb02026080160801369003024847005dd1c008808001cd69653480f62b77a80018080075703cb888008080008b081de880424825fc001650872800140ace40000a0ea36c00263a5460001e9b5204011414a634002e08018eb22f5608002917e0c0006279830000c,
  0x80043f1327a480240c152400060805f330026e8801e02bc8c009008006f70021b4800e023d50001e0d5c040004080049d08115c8008080092b009d94801608006d32497b0804e08a5e1b0000b4803e0806629002228805808d46f9000078802a080475100093c80120800517003ed0805a08030d100cbac802a2d95e800120821a310000b4814c12f15400060250c001f020e3e001ca083c7510000f4805208033cb001c0881c20800503003c2480d80806a2b000474800c080c839001a4c801e8140e0002006532000240805a5b001f18803c080031d028be080520803f4101ca1c80742682a4008e0800c0b012f488072080007f1d6814804a4bad800040082c239000600808c08012230091a8801c080933b00ef10832408012b3001b788012410034001a0800d0100fcb0806605a5b400a209e800008e0a7c9400142580a4003601e95000724dfaa4000c1aa4340012,
  0x8119e7002cac805405d144006c08006fb0032dc801e072b280008082334b001358804208004452fc2fc802e080890900214880660844bc00928b3c18000408b623f000060803e611c74003608002330231f8836a05163c00ce01bfe8006003f118001c080051105bcb08006081037f005184807e141948001ab179340030095559100002c80c0160fe40004080276d04ffbc803c081437d00024c804208038dd000c308008080028100aea080ca08029210893dc800e18581000060800bb93794848066080024b8138d8802a7351ac021a05ed100084616158015e59df0402f20812487000648804209f3540030168414000609a6f8001406f91000340b42580002080003d8a6a1c804208001c9093520803c0802e970064d8804808b089d000028805e0803dbb00c3248218019e4c01ce0801aad001510808a08003cbc025c480b808006fd353dcc8018,
  0x80010f018f1c801c03bfc4003608019fd099828800e02fc540028ab4284004a080144d0013e8802e1069ec02487ac8f400e4080050b551824805e08006b901af288134080eacb00038080a608008837287fc8302080035b184ff0812608082070002cc816e1ecd48000408001014c53008030080052fbc4c608084088fc890000488002080100315b7bc8010177dd4002617e2680028080e135000498808408002a1161070802a08006a1627dec804e0234600048129ff00020080161b009b9080360805c2900c19c8010080011508001e709138d00cc1de62c002a0800407008688803c03a020001e4d5ecc0050080020b5911cc81bc0886333000074803008048cd001ab480de8dd1b000ba03328400e40803d40022886dd0001e0804ec100a764804e082acdf0007f8801e080009508000a301953d006c0d380c004246ac400258085e06900003080ce9acf7c000a0800029732c60804e,
  0x8004e101f2b081ae0804c0100324c80de080031d00da88813427a6700366080099b00230c80c608077e90003e8802808fa480032080079d002fe4800a823e300030260af000d49d50f8001c08016ed002b50805a0a326c0068080c28900031c8208084075f00005480300800d1f0eefd4805a08678190000788044071000001608025b100c1d4801402353c0022082db03000138803c38b5f00014080b69b00a228804e185f6c003c0801345013f3480b20800cc705721081d601f9dc030608002c500b9d880fa2387940018297894001e080464300ece880508ba348002a08822eb00006480460805d67025e1880500801ddb0008988310983c88008c0801e2b00a660801c0dfa280024242a60003808001a5c12a308046086e1400120801c810299408006068b2c001e053928000e0802b6d03afdc802e087127b000180806e02b1d4004608001010d5678800e,
  0x8232510005f4800c080004305dd2c80c01286ac00d8080ab710045b480a2080019902ea40802a080033d0306fc802030e294004c0804d6500c42c803e08003a130ba988030040d080028080042d155b08801e4297440032086850f0000c8808a08017e101454c800a080004f0dabe0801404b008005403dab0005a0736fc00760800e8f0bcbb0803c08000bf0a4ad8803c08000c1168b40817c08001cd01673881a86b9028028e0800cb90029c4804a0db778001208020c5001acc80360800d79002948803c7a59c000580805cd10271b0800808ae8000ae1d750c0024080103f52574c808e3a26c003a40800e9500c308802208008210229148024080110b0060e480140f18bc000426241c0006824670001a080116f3afebc813604b2d0006808005d50cf5c0800a1b216c00ce0b92d0002a756014000a083adf50004c8801a0263b40046080051197ba38802c,
  0x99734007e0812deb000320809401c6080002080f5b100125c802a08b9b93000020801008015f72876408162080051b0131c480b0be5b8c00400951c3700000c802a05a3a8006208278b900052c81320800acf00aee081ce0a085430000148084080032b00cb6c802e0800049063ea080660801bef1181f480ae59fd4800060a4e5c00180800e1700c0cc80242d281400200801c1300462480be08c456b0000188008090f607000028814e4d6e8c024e411050002212579c00380881cc002206595800480851f35000168803c080059f00447080082718e0004c08f1ea100004880440827c170001c0801c0802bf308ad6880c6080253d02cfac80241bf8f40014080151f007d6c8036bc22a0007e0800b6f0081d480420846e0d0000a0804e08000df021964828e63239802a6080016101b10c810202d8c801120802ce105f55c800c0806745000cfc800e080f7ff00044080ea0801ca505383c8010,
  0x807d77003084804a041b580036090e9c002808016450236c48002024a1800a8083805d0004e8801808003590043288010080ac9d0002888174080f0d90022b0815263af1c000c0e8a6c0082080015d022dd0800e080796700047c801808003d1014a1c80040f1a4c00028c4458001092cef8006e08006f1014d5c80940811eed000a4482a00802507079d4c81f408000efc23a1c800a766308000c0854a0f0002a080e4080044901d448806e14a71c0012054fb80024024b90000676eecc0052080062f044b208056080227f00088c8018080009702c78c80dc0805213001ac4805a0801433005a18827c1a3ee0015e080df670009a48006028fd8000a0a4b74004a08010c90015b08010068df0002c12cab8000408006cd062970803e021364001008072cd00021c804429b4140072206f08004e080040f02c6b480280d0944012c0801ab1147ef48284,
  0x88a209000028801c080160702298080246ed1f8003c0804d6b001bc08006080384100111c804802ea6400600801d750d046480380813aed000314808208003471501b0803c48fe58001861eca800360c2ab400240820a950004148006387fa8008a08023590091d4804808005fb008f94807e080029500b56880681b1828001208008531ec3c48070046914004a08004b11b638080220805ca700fabc8014040b2c00280540fc002022df8c00d20369a0023e52e17404ee0762c800581da8b8000208007730045ec80a008000df08c49c80260800935001df8805208007e10169a480360800139011718803089c9880020080051508c908802201e0e4001a080009d3bdf20801804f490002210f8fc00fc08024d901182c8044315c8c003c330c0400420802d07007a508078087ba8b00004080dc088f380272081c1b700037c804678f9780006,
  0x2327c00b22622a80008080dac3000508805a9cb21c0046021618003643e3fc005a0807dcb00514880088cec18000c080134300b470802a0802c350b5364800a080011b0e3718801208016b500393c83e410635c00a24ba39800125240ac00200a027e1000014802a3e2b40000c081300f0038c8802803010800500803b1102a9f880063737b400b21d6e68006e019e5c0016080259d0b0040831a08001c90961e480a80801885082cfc808208d2b800620802cdb00850c80940807d7500039c800e080116f003cd0801008001cd023010805408001512d0c1880627772fc00e461089400dc11d3cc0042080006d08001010434a1005a07f0740008080dea1000f2c8204095ee40162080ae9d0004d080420800bcb39b9a4800a6208c8004202733c001258bb10002608011ab00157c806608016af14739880f602b97c02fa080013d013bc882d0,
  0x1a0278006c08021c70016d0802808136070003c080a4079418013e05753c01740800059050eb48028080238f000f54807e07393801220800e6b2145448334043f440026077ed000100801229006570808a89c85c004208039bb057978801e0803a4b018d5c80020803f8b045308800a517d7c00120857c110000608056053e3400880800287008b74817608029a70006e880300801a87000aa88016084685500008480062df5a000a201a58c004216c938003c08039950209a0803c679cf8005044fc4800721d78d400100e1a5c00a40c0754002eb383e0005415670800560802239001214802e0800443028dd080440816e9b0001a8804808065f3005728834c02880002ea08001610786dc800aa8bf28000e0b9bac0042294d580006020d140036080177b04eb00807690f57c001208023f30eec5080320825b130002bc80c0,
  0x81b4af000d8080140813db3000e98801e779f3c00780366c40048a19fcc01720d06c8010a1293dc0130d230240026904928000c0800709002320817a0801cb500165483dc08000fb0eac54802a080546d00066080320806695003b5c800c1e64fc0004084b13700005480181e644400060803a13007f2080d208002ab010c8c800e925d20001008019ab00114080500ee7e00060080d85500376080063b167c01240a5c2ad00000c811408001b70f4224803e08a313b000028801e0888ec0030080016f71aecc8028080af7f00060c802a080096b030e5880bc0839811000110802ec26ed4005495fea403ea0803199032a788018080019906382880d23af0bc002c094874500002c803604b340008402ffc800d0078b580042083df430000cc80ce22bc88005a0b8e291000004804c0418d4007204af5800440c8fc0004808041bf0579b080e4,
  0x80064900d41c800214a3f8001c16a760000c034458000802e568004808700f10000388042068e540004080017b026b2c824e083770900010080640800de7028998807a080ac45000914809a0dc950007a080016f080043f0105a500640800089080013705319d006e08003a1435ff88424080204d01d010806211e58c003671720000160800f311a2cd48038080214f0b741c8058081d503000174812808003f107c1e4801e0802a5500ae28803605c41c0022024d98001208003fd6be3ec80300814aa9002b8c803c08002c50800371019e0d001e2f28c00060089b8003ce01eb0c001e2efbe800282de058001a080115f02b33480101ba38c006c08000e5014fac832c0800aab1dd97c8036080074b007028809a081ad130001148066028488000202ec24001e0abe1800161bbcf400a8080041b00a50c8002080e2ab002f48801c080094f002af0801e0464dc00506811ac000a,
  0x3c6f2c00121fa0c0000a41e2fc002a08005170800815002c89003c080002f080004f5672a1006608009f50021b48012081ec43000690804808001a510a2e080d424e1f80010081380100016883480801ea1079f6882a8080011b74a8d88130088a0f10001088012034ee4008c0248d400280800cc700131480a8080bb690006cc804e080226304d220811c080006508a7d880060296d40082080060d003af8801a9500b4006426466c000e0800409003a00800a0802e37001d04800e05f990000c0800ac1005f988012021904000c080f97100463480720800ec3000f98800a029db40056080258d0030388024080019108001a502e45100540805cc9005888816c05193003c208003a901b18480960218e00052403e9c001e080085f482280801ec6d35c00d40800e9b0012a4821a081e9230001388002083b5fd00047c801008082f100b0048044542bdc0082080247f03061880ce0800f9500c304801c2efcbc00e4,
  0x464a9c00680801bf70009ac838e8f17b0024eb5789400580f5cc4005013639c002a080020903ef50801e248cb40010083c5b70000b480b4035d54007a083944b000128801c08002bd28b900801408e1b0f000028801e333e5c007c7e5e5c003208001a3036a40800a092e36b00000c80740800b9b1d84a4803a0801a8702f250807208006530023c480bc080118146c2c480180800dcd001a44801208139150016a080120804e95005a64801e08000531381c0807c080033b1dd1c88068b08f780090080578902d5a88184080032b0800419017071003208016af151f1c817e080003b316350808c080096b01cb28810001dc2801100800dd34172d880d202704c021008990ad00004c8204c988ac0022080db85001668800e159764001e0f4850001c0802821004f38802a08001fd2bcf44801e1ef978001a0f28e40004210edc005008005290103cc803c02326400a6080169702bc388002,
  0x800fad00320880300808a5f00eb48803a080011b0950c4801e08076f10028c880143ec1a000940801b3b0180a88020084dc27000208802223f88c00360836d330001f880567d0434003608143d7001f10800608016e1002e1c8006031cb800120815ac300059c80d6098d6e500001880d20801f9d0e439c80b6082dd801320800b0300eeac80d208358e100005080640abf18001808008bf0066d8804e080fd6700138c807e080248500306080062e4c640054684aec00b60800ceb10ce80806c042a880522080077300ce3c80a008000590eee9c800208018710306a0806c080025908003f1023889001c027c9000800339d00088883e00004e4aeb0c000c0800101046bfc8030080051708007cd004aad003e1580500078101d8000046d3cc8008408013372a9bd0803c080153d0047b882340410d000140231c8000a0801d09043f2c8038155aa4001e0801f85001d3880281eebc8001e,
  0x28b1cc004868f294002248b8c80014083b600052028b540012080548f00973880060910740008790b8c000c1a85d400b2080041b2d360080140801c8b000928800a220764006e0807225000218802e37c6bc00866fed8000307968a000340335e800c63ff084031a04fd6802409e83d800ae3b719c021c1a30e4002411335c001608028db0026108020080032b06c47080280340e0001a080927100652c802a08001cf02b618803c75b5a000100800d03029dc0800608021a10180cc8030080dcc70001748102080060d021750805004afb000f4187818000e0804b310231d480060801f0d177ce0802815de90004a08008332d1f84800c081394007c26d78c001208011c3256668804215737400de08008f9002aa882a609b5af500000c81bc0c30e4001208011ab0010e0842808004630abb50803c,
  0xa36c400b8080038f3d9164806e0800bf5037c70805402651801c219578401326d1c60001c08007c90881e8800808087770002a880220800281016764808608002f500ac48819e02b7d4001c0805fcf000474804e30a068001808133790011e88012020184006e02d4d8005a0800607033cd483c008042890035d48054080d3fd0001fc803a082a0950000a88060281178002a39ebbc004a080002f1ed5508010019f50004ec645cc0024081affb000174805a080112700f948803008fcfd700001880a2083c78d00008480600a7f1c00540a4acc000601a7c000b61f081400660800b9b00284880780800eed0bf48880540b1fb0000a190a4c0006100fb0006c990a08027e08067df01e1f481da03d11800280800313007128804e080fbb700089480260803413026cf08058080001308005111a38e1006808016130022f08256080045d0d9a9481380800e5d028a34808c,
  0x800107080020b00ff91004a020714001008006df2ce794816408002dd045dac81480378b400c8081ef170004dc834e85214800e2082ae470002f4802c020d7c0034220d1c00660801a11005268803802436800ac0800397011b208020089100d000020800a08000bf080016f045ef5002a0803ff100b3e8800e0251b400f608001b749eb308022080064700c4448068290f8c011a0800f31005ba8807e08b4e8900008c8030080457f0113d48022090ce9b000018806208002871f87f480040818f3700009c80185b761c000c08006cd97872c8032080070925b43080640800e1d01b37881740800935039ea082780800bb7003770800a45e934001290bcb800c631b1a400ea080de610001f8807204f6a400420800b8d0363f08006080032b0800823004a4d00440800f5909d564800c12bca4027a16e4b0002c0df918002208014e70071048020080eb070007b4800a0f7aa000121b96cc00500fd8ec0030,
  0x80f5f9002e6c8046080bd0d003cc080ea038ae400b60804771013d00804e0801e1701a204802e40ddd80054080144d029520803208027a7095b54810208028490016a8825208029a100085481e409689400b60614e00090539000016c1eb538001450f90000040807a57000eb8803008002e3009678800208002510e4bb480964130380010080016700e868802ac2a7a4000c080032910497c82f608081af00695080160f0b1c000608008330d6278801e08213c5000d44801e1a51400020080f02b001400802a0fdbd4002e08018b9091ef08090399e7005760801e01003da4811a69da10001a0820f93001354802a0800f4f00a1688012051d7c00040800b7b010164803804178c002e0805b4b01d4908036080179b0009fc8002309ee0002a080011b138ff480340802d610013a4800826e58c016808006ad00610480e28a20400074031598006a080015d35712c808a,
  0x800281018d50802c1205d80006d805b4000a294cd8003008000df04b6a8800609b9f6b00000c802a280fc800020804819003934801c109e24007a0818587000248800a0cba24002a05a0c000080810e7f00031080ac0f9b5800300801f1b045fa880fc08002ef38d48080380804a41002b708198080010d121120801638859c003601ec7800320800e0912f614804c08046390006548002862588001c0815e590000f0802a080254f000f0c802408003710043ec802a080ca0000c4149d8001e084428500005480302312ac005c2b6c1c010e0801ab90012b8813c080ec29000360809c1b4c680014159ec000125b8724008e1a5380007e0800ad90083048158298dcc038e0802b4f0210d8802408001fd011a30802a028fec00388373bc00284cb27c0006143370000e0895f9900007c80100340ec00742bd57c0030,
  0x85b8a000380807cf70115d0801c08002410098e8803e0800a81010234805810000a3644a54811c0aa194003001bea4000c0800d4f1bd93c808a0800a3100fa28801811124800902e30e800b808009c700a03883aa11a31401ba080268f005c40804e0800b51002ea4805405bd1c003208047bf001f4880ba08df33d0000648034091bfc000c08017b30296048090080040901a0c48108080035b008d6c80fc081d219000444804a080999500a8f880105f6cb8000e0b5e2c000608024c5009860806408006bbbc0208801a080cc9b000adc80822524200018082326d0007508024080074b020f58800808003d10800821003c99000c080010702620080040801a7b009b588018098629f00001880aa08111ad003c7c853409437c0016149160019a08000bf9586f482b80805551000664802212721800320810349000a1c802a08504000120d3f9c0034080079f00dbb4801435d5fc006c08006d30e04dc8052,
  0xaae1fc0018082f2810002148004c833dc00060800ad908f8b0814408000c51ad198805c64cbb000ead02c0403ea19e178000a0800de7035b7480360802b690132a88036080147503ff3c80aa080013300ddc880cc082065d0015b0826a08015bb000fdc800a0250080050215188005a080007f36b1f48198080016702df1c802e080150b00454880180831f2b0001f8800c02e860002a08003b94ddb3480065fe680002a080751f000564801e080040946c170802008006bb0056f08034080017b696ac8807e080005308001e7045ead00660c678000061249d4006ecaecf8000408009430650708014086e780046426054002a08183b30007688012afd33400920b4f400112646704043a15072800645eb120001a08013692b76cc80b411c4d4000c0815bfb0006ac802e08007cf12c9908036182754019808565750000b4801e080032b00ab18800e080782b00f4cc80be,
  0x267174009007f11c001e080011b118200800606eb5c000e08050830165988058080586d000ca8805c0803dc1005c90864cad1ac801be188774000a080220f12c5288032313e04000a12d9500084084325f00040880020c34125000004810cd5df8c005c080006d0296b48018305aec00067579a8002408001990518b08004286b1800420b48340012080149f00e1c08002080153d037ba48046080033d1491f0800c0800463039768803806c218006608006b9032adc8046080009d080015b27885100ea0800407009d2c804208026f501a388800e080071f004c0c80ae080023908878080180418d002b2080c9df00109c813208024fb0016188084080028368e4808022abbba400c2022d1800400801ad5001ea88042080d98b00135c80d20800c1100ddd080540806b570015a880c60806b9500459c81220810fd900020881862272ac004608002f5066300806c7521a80006080ff5b002d248014,
  0x84aa3700006480d606c420013408021350b096881fc08001199cc840812208002410157ac8046448d1000540328f8015005f028000e3c935c0058080076101baa4815e152ae0002a08004697c9b8c8046080096b00f6c0806c08000530800059048409021e080103d1035048036082707100034080340800049080007f06d4e90050894fb80094061c50000602535c004a0807759000d90803c80d77800520218f4002a248400000256cdac00dc1473e400c8086e3c0042022970008e08002e300a8b48050621a0401664de8d802481af2d8002e08000493e351481800824a4300009c80bc689aa400f60d61380154085cf2900003080c81341e00018022b70004804406000180817b8700245080c008003c7006e50801639e6dc002a0c843000384b2e40003a08004c716a004802a09e4a8003c0802011008e808012,
  0x801cc9012750802c0aee1c3000008804e086fd3f0001ac801008087cb003e648014080f7790003a480163d33080014024220001c020e08008608006551cd3bc80484cfb14002209325800180800a491488788002a576e40010080122309ff9c802a08072e30013e0803e736564017a19c570009c08756eb00003880ac08005d109d62081760813129000d0486ac41f304005a0805eb70043c8802a08006070354848008098203900001c8010700ee4003c66243c001401bf1400520800557026ca0801808007730150f080060dd69400302ea49c0002080b173000c80800a27d74c000201f3780046080069d05e734805a0801d7d0634f8809c045e10000e0cd144002a01da800012ae2c6c006c8d6904000c082a15500013c80120446d8008408001070800713010ac10024080130d00447880642f3d3000b4080098904d65880140378e0002a,
  0x80136d0048c4804e080543b000880805a023d1400420938f2300003880fc080017b0a505080d286a844001208021e5000698800605c174001e0800c5f0b5b4080b420a1a800460c67a4001408015d707be3c808a080038f02e91080ee0800ed10d1b1480ae0800b93001bd8803029260805c4080044307c410801a02f054003a080348b000a988002080102b0010648012086676d000160802a7c363c001c08027d100489c80480823417000174800643e2e80018080da15002d4880503ecd680012034e7400280802b2701761c803e6d74b80006081267f00010480121d64580006085cd1d00005c801215e048004e0802303008f5c807c0a905c001a2000005d4cd108058086c9d7000060804201a064002c08002ab080095f005e0d007ecca2c800580aa44804a4778cb0018e0801d211c050481d20855fd90001508062159b6c0048324014004e08003290052608058,
  0x8cdc43000078805408079cd00117080260807c37007b1c80121038800040080299b083d008012084503700024c806008003c7017364800e080009d28ee00805a15a20400600ea874009a0203e80078080204d003ca881500800101080016f03f4390164aa8300022c3ba1c803ce10243c00364e8960000c0815bef000988807808004a90141b880b80800be1010578803208023d500e1ec8036095eb8000608017770031e4800a2bb7c800180aba38000e0800f7f020dec80340815145001104803008000c719c1f48024552d5c001e08022db049aa0805004d9000018080004316f31080282ffb80005008013450079a080c6080988100150480fa0800095021a2084ce08002099ca3ec80c608005ad414ca882940fdf5000320800e9b01970c8018287be400760701700066a5eba400483e5fd4001a061d0000049b60280038021598001c521970001a,
  0x91e4400d20e8090014a2717ec000a081dd610000d88042083c88700027c80320804fd9000e0080600221c000540357580022080024101a19c801a08046cf04e860800a38253c00ae11bd10000c080a93100940880182b4868003c08030a90072f0801e080bf5f009a44809682f338002a27e19c004808778c02000961640136080102530367882701e4788000c6c4bc00062087b29f000184802205d5b80020020cc800180804f070048c8800a2035ec003608ba7a3000018806c080001d0ebd70807a08021c002e08007274cdfa0800222af7400fa08009fd00bb08802c0827a370001d0815c4d241800ac03894000386a06d0003608000ef0338e480ea294010042009d5211000010821607e7b4002e090a903000018802408030fb02ee00800c0802d4d014b08803c080817d014d30801a02d3940022876ac80030,
  0x40740002008002870cc580806c051ab800280800f0d00dbd8803c2b21e0001804ae5000a40800859381178801e08058c700040480b40806aa3000c8c804208064030002c080420800167b06594802a0801105150f58801e067e7c000c0805d130003c48012083fbe100011080240bff78009c08004a901b5b082e009c27000c86dcd6000820800313dad84c80360800ce576aaf0805008f47fb0000108022b8bb64003208010a509fe1880220802069000f0c80621005e0017465cd0800a8080011b01d6c88082080001f08000951922c5400c4ec24c005a080035f008448801ab83c0c00540280fc003a06385804b8095e8800700800281080688802c080b7d300026080d0a75ec000060800029411894801a08007452ebe80809a0e406c0054080059f00a464804418ce3c0012473758007c2ead00000c082f831000408802408000d308000fb0c8821009008309ef0001808026,
  0x8020ff0d33e4801c080028d12203480020a24a800ee0800649025af48044c784cc001e0a2a58003059d638002a03742400f0080394d018d948544082801500018c8054080f35b000d44800808208c7000154803a0828e050002a080ce0803b2100c07c805a4c1450000a08075d9000b4c804e080034701d160805c0cc5a8010008006df004a8880147ad64000481bc1d0005a0fa39c000a580308003e080259d0029ec808a2674580084895370000408042e3002fe88006080008302520c806c176bec001e0802e570024a8804e0803a51000b04800c01f0140026080094d1535d8801606be4400620819d9b000e38801c080031334d40081da055fbc025808004cf1fe3e48420080146f00141c804a080028108fd3880343c8d60000e080138b01dc24802a08036370075d080780814b870005008004080079f00256880360802b3304097480203f0e6c0016080009d080026904b7210030,
  0xac7b000b2030bf40060051ccc0092579748003a120d8c01dc258734014e080b4650003008042080013703df44811c080445300362c82200839c1d00006c80508f62b4001208010690da5c0800a100005306999c801201ce18002c0800595089a708006080286702fd94806408a4c330000848078d81464027c57af14004a0dec20003c08003a910f3488034080008302d7808018080003b07f830803208016070abfdc802e0801039160e9080621ed8ac013c84d40405eec74c8800241057b00018085e00001a0e20c4001608000a304ea208032035e6c00180c3fa400060800295080031d03bb0100480800a1f0fcd70807e16a9d4007e8df7280036080097125ba6c80ea0a87737000008800c2cf620000a2062ec004a396968004c0800047040620806228f684016601d010003c08001150423d8800c08000fb0800137018541003e,
  0x800fa71b3c2484e802cf5c00220821227001038800609e809f00000c805a08024170058c88002c9593c000c055d9c004208023630008f8804c0800b99007e608008080b5ff000850801004893000560c09d4000a070f50031e02accc017a0800f4326a840802a080016f025cbc8026126a60001601c0bc003e06c4e8004e56d98c001e34d7e0006c08b2a770000288090020708000608024cb061544801c029304000e084389d000068800c08020a100c370801e14dca4003a0803f79000a8080269892fc0012ae1cf00060095424300001080be2042dc004e0801a5100e658800604a874003208016e121488880fa08037f3013e3c80020800061080011baed671002a040bac0006a99370002808002e3004fe0801e17d294000c046c4400320800191080048101137900d0082b6fd000918803e01b79c000402550c00084d97440012,
  0x80563900e5c880241683600012d8b8ec0002102ba800100800ce3031d5880120800647002bbc801aba4ac0009a0fd2240018190ecc000606a410001e08007eb038a2480ae9faed8000c0803cc7001020805608009490116d4805a0801af30152c080f40c655800140827ae10001f08004082d1f7000198802408006a10128a0802c087c2530000b880dc080023b030330806e7afe3400b8031be4010e08000fb3019c88452485d340072080177703f86080700800b5d008a00802408103370008e88020110948001c080e8bd0003c0804408530990002d880fc048bc001800801a4d000ac080940ec2080020126e180028291c1800600800067053778800e0d511c0046080102b003720801e0b90f40012cfe4c000140800d2d05de68815c0871f3b0000a080e808ae857000090800801ce80001c024c18000c0802405008250804e080349d022e6c8054,
  0x8003fd01fa00814a443d8c00dc08020a10d160480b60804969045ad8821404a3a0003c19d5c8002004aa2800e20801b6b01550480e49e7f6c004a3f6d780006054f7c00885ccf64013a0805d47000838821608023290da30c80de0242f0001008018f5036ab080080801297000ee0805e70419c004208007c35cade0800c18e688004808002390064f8802a080307d0200c4803878788c026e08003fd00d9688002080036d00755c809c0804f6d006e3c83660e1d70016c1e9738002c73592000b408bb24f00006880100802605011dd8804e31f20c0006080250702ebf080240801d87001ed8803684feac000c08005bf3019d48012080dfb5006e40800e08000c107cae4801c082110900120c802c2680dc006a080041904bb40804e457f7401b87d05fc016e5975a802e82a1a080264035d40003a080101f212d2480a208839810000788030,
  0x80085920f68c80940800d1f018c54811c8edcb4007608003b90ea5a081e008005930091e08056081504300077c80360851887000088806c080094f009010806608016ed003e24803a080042d052e90806e14936c03fa08038a706c7e0802408006550087d8806e080a83b00629c801e080551b034b80801008009590050a08008080336b08c570802e2ef38c000e19cee8000c08022630044c080a0080008b01ab8080540801a230089e8819e0802a0100d6d482de04ca2000281595d0003202ff2c0006080247901ffa0802e08020fb00108c800608014e302a37880440801565002a10801e080244d000f7c80f605cf38002808092ab006b2880b4081ffe100009080320482fc001808006fb0de5fc8024095a6c700001c800a08048130086a080960359f4007e0801c8b012e58805c099c8000845005e8004c2796600044080169f27e4e8800608062d7002a14803aafdc88001a78eb9c005208001f74137008080,
  0x80f4090007dc81181a2a64001208006fd13981880780818cdf000ac8806c065430035631245400fc8c194c018c080016f06449c80960807967000f2881fc080c4570008d080025e414c00840800ac1004534802804c53c006c080003b1a4a8c800c080321d002034802a0870663000030802407de3800080800f59412ad8800403fab0006c02e7e800660800d7900252c801a0800065048568808e080183500b8ec806e080052f0102208054080064916e728807c303fc0006e0807079001bf480340808c99000474800c02e56c00020802dd304942080961c6d9c012a080359b03ee20818e0800c070074cc81c613615801940804633005bd08034080016f080022d085ae90002080060d04c09480602ceed40178080c5db00654c817a32520001380800083080008b0d01d1001a0800f0d005b04804e08009a96361c0800a02bc7400420800c0b043c98800804f8c80024a311d00018091956f000020805a,
  0x2781000325efdec01240801a3f003a74803001e9fc00500807b77004094800c887a6400b80ac0cb700000c801e3c0180005ac56a6c002a080103f0c96a8801408001af00dbb0803c080059f002eb88048082ba6f0000e88052080b2810003248086933998021610000678b7c3c802a65f728003678a37c00be15fc90009608006b90b02448048777234002c0829803000c1480963a6b1001e0b076700258387080001c080011b08002f904a389006c0314700012080019100e88c807e085390b000030808a08008330637bc800208083e900be488004131f100018043200002408003730c0858800608003fd0434c4802c6788d4001008005fb2bb06c80d81974cc004812b45400120b6df000ae084e85f00033c800e080020902534880043304b0003808012af15f0a0803cdc89b80006aa42bc0102168268001e4206140078,
  0xc79cb000085307a0005a0801633044174804838ad7c00600802d4302e9c48006193870001808013d500562080186fb650006a3b1f0c007a672a2800220a923c02600803fcd00ce14824a2f1db0003808011ab03b7a0807e08052e50041b480161ebb38002608002510545ec800c0bd9c4b000004802a08023a7027d4080d835683002700675b001b408001e7020aa8804a2942fc00400800c8315dc74801e026658002008041ab0003e8804e061aec001e0800da3034ba080180800293151d30800c346438000a080033d02c72480120c852000c608000f1031ca48048080fe950005c480b40802ea300057c80f008007b50150248114669cb400200800ec30159dc80760800d690013f88014080f7b100298080d60753cc007e08007db01a6b880ae0801c8100228c83aa142918005adbd10c0036080083300249880a608055a9005d848002041c180064,
  0x101c54017a0800185025328810c0802b7b000f308024032d18005a08002a503cc248060342aec004e90cf78047608013eb0050148154082bd050006548018080011500f62480080268fc001e264088004e08007e1017944801608000c507d4c0802a36ede400060ced600012080064d0027b4800609a3b000080800e590286a081600801d7d0e54a0800808179950008f0806608004c101aa748036426c68006a5f901c000808024df033904800c0cc8c4d000004804e023800004c0800af14d00b8800207f1d4001c0a9a9400060801b59003ae08090b3b200010e082557f00024c847a2520f003d20da3c40006667d40001e0822ccf00036c800c08000c111e02c811a08000f108004eb041c2900560819f9d0000ac800608f000001c7b56580002080b6c009c333e0c00487e0814003036860c00041114ec000e8a75980004,
  0x64e98012c080380500821082bc0802e07003df8802408001a5cb9b508060080606b013dd0802a080058f00f1ec803c080010100f06c808c1d2dbc004608b7ca9000060800256ddf4001e0dd06000040801e07001218802008000e3019c58802208001d30800977008335002608040f70026d880462dc234003205bc580094081e313000e10808608148c3001c7c814e082c7190004c882e8a437180012115044000808047c30019fc80240352fc00a6081675d0002d0802c4d5d98001808020e3023818801003e028015001d3580392080f0a30001fc80b2085e76f000120804403bf3800045c343000182bfaa0001e08046d30326c48048080003d0db81c80320f05500012080866300a04c803608002091bbae0801201bf94005e3e430000140800a3901d398801808ca1db0000588018068e58017a04879c003608f25800040800293042b10800208000b302db548048,
  0x85926700014080040801613017718800e0a0cc40024742e14000a9723c000120801915009e4c807808001b708002a1008d3d00420534d800a4032da0004e080127105008c8046082595b0008e880a8071f8800a20380040032080159b04eac0802808021fb001b30805008002dd03c050801c080052927f8e8807e088a4a9000054804a08fba8032e080a86d0003cc8030147774003c0807f1500632480260414c800100808f2d00e658807488e500003408000c50939d8800603303c00ae1ee85002c408001cf080028103cd99003e082785700064c801c080025f01dc7c80b4100001d4747bc8084182e2c00120828ca50005a0800e772e4c006c01eb44001608001fd015840803808071950009b08004055ae80056028384000c080008b080013d01c94d00fc08011e700b30c801c0800509008f6480e4080005302dec4842e0295900018081268f000680801808015c11648d08034080014b4651688080,
  0x820f0b0001cc801e080326f000640804008005e701f5c0801e08025270c264c806e047bb801b4080062f022740806608002bd06621c82d02a7df40134080eb63000334801c0812d9100054c801e01d4d80014080116f059b9080160800dff0040ec80320801421003ac08036c04184015c0b7ef4300000481840803b11009b6481ec080048b08004a3009fcd0006080010d2536b080b0080442901729080125fb4ec0016095d00003208017b901858480069b4010011a080283101a1ec804609d95001e208086c3009b2c800a082c5a30002e880ba080055d1cdd24816a25fcf000100809f4300b7f0803808040a30003e080061195f40036080602f003cf8806a0811c1d0017ac80320d38b0005240c83c017c77576c00160801e2f16af88804a7bee34002a080006d05bf408004080023399de18806c0800c250b7ae081f405460804980800b6f005df8802e24f4a4001809321c002a15fd380014,
  0x31f5f807500fe49800340818ba70004e080240803ae1001cc8802c03bc80002e1a77d40002080303b000be0804008008db017fa0803c0800d8b0d8cd8801808037f703f618801431dbd000ca081737100021c80800809dc300663480520801a11048918806608015f7001014802a0800455010b188054080017f08002a10210f100060800199010c8c800615ca98000e641e84001e088131d0000e0801c08116ad0001f8802637add400340942f4f0000248074081548b00275c81d204dce801460791e400960818143000af084180df50000140803d9701e63880180801445023b28803c01b3d000100800dd5002190801aadecac0030068d8c014a054f68001008009490059b8804208008f50112d4801208f2c05000060801236603c001208853690000a880a404a7d0002a08003710093ac805a081bf73000c3880a608000e3049ee4803c0800b3f0044ac817408015910a5b1c81563bb2f0001a,
  0x58f4c0030c4dbc4005a81d310001e080445900112c80ca03b94000ba37f08c003008002cf00c804801e8f48d000320802bf3001834803c52b62c000c0ed4f4000a0801069005d4880f8080340100054880161f4e740090080010f080017501df7d000608060bb001c20806224aaec0006080404500a9f080640800f530092e8801a1a4b54004803d934026a08000251233b0804002f550003c2cda980054b3cb5000b60801885006cac83ba0802b3100059081620ab28c01aa14ed18000a01aeec00240801af3007b84800c081bb510000e4806e08130c10009288046086a0c008009ffa150000148028ce3574004803fc6c00080822d8d000334808e65fd9000a80816a09000d20800c080023300661880d82c9f88000e0803a67006c04806c080401b01444c801c0f849c00420b3fb8000808001f70090b8802a08298cd00012480ae,
  0x8f83800ba026e44000c0803f8b00b55c80d408002650290b4804c0800c9d01df4c801e0800493232170802a041ebc004e0800191c880208008080096b1448b08018080ce7b000e20801208459bf0002bc801c0f222c009081ed24000c080026b0c51cc809c08021e501d8bc803e09009800300800239757268808a08f800f00001c837e080585501e26883ae0802b6d003064805802cab400440923dc7000014804e08271a90000888010c24b28001e65eb6c0044d1a35c00460820f27000c7880300802a0102c71880860800fd303713c815008238e5000fdc805a08013693479988058095d7800060800e2f000ffc804a080bb61000278801618798c002001d3140064098840700000c8020a0267c003a080122901b390802a08023450a4d3c80360804be90023d0801e47cf04000c08001150bafcc801e029f4001740800eef08ac48854c081f2a90000c080020846bb900033480400800e7524834c808c,
  0x8050930108e480180823e2d0000fc80020800ae7003ab880400649680006028704001a08000a70800469018f3900225032bc00120a3a4000c80801ddb007bd081c0131910003c44c2f8003682a004005008031610058f4800438abf4005c0800653002594809608007db0a0dc083de13c07c00782505bc0012471f7000100801181002cd08036080013d2e72ec801e0fcf78007815e17800204ed4c800280802e3707ee28808a08511ab0000cc80720800107038f10803e082ed1d0003ec802808000e910ff8c80801cf45c00a6026f2800c205ef540172080014b084ff080e60e519c00162a27480006081aee7000294802c08002dd1e730c802e05296800140841501000370803c0801517002648802208004cd03ea9c806c082f6170007d480f80802e1900823c8174c6aaec00c008087a90038848090081435d0001c4834c25abbc01ca0e6e880040,
  0x9b75801720800a4927d1ac800831331c000c48286c005e056ac0006208143690004548046029bb000de06279c006c0cae24001e0801a2302f0a0803819897000460807bc70001d4808601b268019c02b92002a25fb88c00a2630cb8010c080014b0c1440809608023f9002cdc800e02aba8000a040d04003801e03400240e5c340022080383502602880540c6b40003e086421d00013c803c0bcdac003c08021f1005134800a16b6c0002c08040b70029a880b82848680014165c50001c080a1410017e880363992c400cc08061550002c48140c4f42403ea50ce4000180800151028a30804208320c014e026cd000683849a000242d0628001296fff4001c0255e40030070a0400380cb02400220496f8010a085514700003481e039f734007c,
  0x2025c0030080013380d2ac80320872a190000a080520800c113cae0c80da08006f15ef0d8812007a488007e7ab2bc03c0083eb2d000524815c08000e308001cf05469501742df20c0004080006b080018d09675d012c6d011c0002096e70300002880b80800fe900148880120a056c0042080242909c15080180cfd80001e0807e2f000714801e2d00a8006c0801d690546f0801808003fb0a4a008072080042d6c97bc803c08062a5007b3c801406c28400540800101017234807631b8e8000803a018004c0483c00012dc8ce40020080980b00403c809c081ec910002e48022125ee0018e0800bcb002df4806a08002f5027cf0801e0802159013f8c81260a1f58003e03683c00d60800c5b00dec08050020f2001561d3d8c008a0923e0007c084956d0001f8800c08313d300039082cc080058fb700988046209004014c9c21dc00061a97e800040800a9f025c8080bc,
  0x5a8640003c08033eb00cdf8804a08003df09d6b4801c08e1ac00bc080191b01ddac8006bb50280022a3c8540066108c1800021dd5a403de0801e4f0061b8800c080010d3e56f0801253dbcc00a82e21c400a8095f5c005e0cd890001e080016101d304808a080025f04ac4080260801c2d09349c8016080065bc99ac8802c026630000408059bd00a5488018080002f08001fd117049002012f7d8000a0527f40074080067f053674801202034800e20824c830000cc80545b623c006608000a7104be0806c1c7d78002002dd480040080031d01765880428d435c02fa861f900318080352d02e7a0804e02f5a4003e08003730bcff8805e2e241400420800bdd3b1a3880242d12c00020046100002408009e307ebc8801001a02800140a163f700001080120803c710018bc800c08012d1025d2c805e08001af061ab880ce080065b002ffc801c,
  0x805d05000418804ea23d9c00420802d1f00fae8800a1099bc0020080050307de24800c0800dc9002504801e400ca0001007d100002034b340001608000a7016fd4816408148e700091c802a212758008205b464000e2418b80042233f84004e0696c801780800623094ff8801ab2bf4c007208030e502f950806a4d11740104d3591401ea01d880023c985a68001c6b73300002080121d038c2480420802be7003ed880842759c0006c0801543024ad880a6085a5ef00017480181dca840060080044f023c4c8008081215700081481ec08081890017bc80580961bc001e8380980008117628003a8a261c00323427f001a811c52001640800ddb0058a880d60b9964006c4ef53403b60800fd1036f88800a46ab2c00140805dfd006914800c080006702e384800c0bb5b0d000004804e080027739eda08010,
  0x802c0900601c80240943da70000148018b181dc00420684e80052080169709f5348002403c30008208007edbb6ecc802408000f1140d84802a08071ad001110806202d49c000c08002590800595009f7d00a201ff30004602d504005408070270004148006085978f0000308008ae4720004608174ef000eac808a081aa070012c080144249d804b4033570040211457c001408279a1000154810208697a5000080800401f6980074080092f00ad50802810a640000208002c554750480184a6dc400400346ec003c0801b470014ac800e080118d007888803c08001d3027b80804e0800a6f0fdb4c803c08031f706845c801c080565f002994800e04a428003c0b5960007809fef0003a080204d00279c800208007ed0278188078080489b002bb88076cd02e4005008005d508521480121cf198000c0802d07001b80801e0804c7900049c8054189c7c002208157b70010988038,
  0x20b9e0005c029af800ea0800107080076d01982d023a2b32a000e808002f901419080e0afa170009a08976c000c080013935ba4c80aa080738100acd0801e08002951d75cc80b2a4013000863921d4001208073030051e0803c08004d50dd8d880300574a8001608002870c0e04803e080673100052080580802113009c908096200a6c00860802479000ce881fc01f080000c0eeb1800180a38d800360817c030000cc80e602b40003b40802987005ca8810298f1c40064083afeb00042c806604a1000002aa1814001e0800bf50016c08046092db4003e0814f45001078800a5bfee4000e622f18006408001bb0e4240804811eef000300800a633e7f30802a08020b9012ffc8020080e423001f94806608025970222b0803608073e500b36c81c608007f7003ac8818c080001d08000a70d3261419a080089f01a36c811e08000e908000f1047b5103d8080160900c240803e6a3d6c0018,
  0x8023dd00f438803607052400180b4504003204f288002801da4800421067f4001408003297fce94800604de9000341f1bf8014c0811c17000710801c1e2f88006e0818f590004b4803c609814000a0809cd7001e30802005b0f0006c080079d1346c88030080004908001d308013900de080023320ec948136048150001a0816c390005fc80160800a9300da70804409e488002a050ec4006608023c9036cf880583199080078129378008408000970edf008008023c3002e604ffbc034e0806a9100de4880ded960d400c8aad6c40016080136d09b1f080120800355070ecc8078cfcdbc000801b2d4002408000c70c40fc803603ed680006081ff6f0005a480720800cfb23d998806a08021490186cc810e3cc8b8005408967a900003080680801a51003be0809c174218003608085db0002fc801c0800dd50275c48026bcd3f8016c,
  0x8004e16a974480340800107080028703a4ad006208006d300831880f4080018d014b8081d6ba190c00580801471327ec48098080326f08a6f4811808792fd00005480180a09bc009608006a303bc88800e080758b00a484804e03d630004610000050800071d6ff5d005a27957000300811cdb000450801a080094d96635c80126c7388006016e5a801560d53a4002a74415802fe0800b150d5b6481a60800d2b026c508138080793f0005c080160803121007bb480bc33c9d4000a0833a670003788002026a6400360822b890000b8800a08003d700c66c800c0f5c1c00722800003080006b647e99001204640400780800191080021d03fe4d0014233b84001c081988300056480360813d83000498803808005c900fed8803a08010730025ec80020800a570026c080a80800d0f01ee90804872a060012c22b98801cc8af93001d6080179f00e3bc80dc020b5c002cb85e140046080398300c498800e02c1ec048a,
  0x452340062073a500028080020b01ffe0802a13e18c009c080062f11a23481380801ca50029f480545d61d4023a815f58001a081eeb10002bc805410d2dc002e081d7fd0000f08230598a3000369d7bc400366a0258006008050fb000c288030080134302e498804e08000a303604c81de09daa000140800d1f021ce880468d0ec400200800949004b8c8012318458013608000e9080020b01a6ad019a0800989001b2880040802a4f05fee080300800043080006d05fa0100669d8aa40062083a2f1000050800c0f65c8002408002e70448108004080041900bf88804e080157d0c58148002080022d0cb668801008002f50d9578802a0800047cba2dc80980bdff40066080030518b45880dc080b9b70033c08068a0dff000e202343c0116ae4a8001c0080028308003fd011d01018008035ef03cc00805408008cb001a8880aa087934003608017a500df8880067b2174001801ca1400e4,
  0x8063710220e0809608151750000fc800c080273700593480060801ead0121b08072329154009608002f508003770075c1001a0800fb300b7348046080b2d3009d80802608391f1000044802a0d57a0002a02aed40006cddf8000460805d79001c4480743eabb4006009c078f000014802808000c7024f548104024bbc0072080199707a77080f40498d8003e08052ab00044c817e080078b0a2ab0802a080052f12d32c801808041b7000b4c805a0800fa30033a8802a0cd44c00ea0800161049dd080aa0800ffb00afc4812c080260b0147a481803861ec004608163f9000108801a08ca1c0040080021d009a5c800208003df009a6080040800b573f0c48802608009054d94ec82fa2549380126080e45300014c801e08753000d6024f0c002a0805e0d000d50800e119e2400160f0ac8001e0800c8311f01c8054080dca9000444806008040eb02d4ec811c62f0a40004089e3b7000024800e0800aa9002998800a,
  0x8002ab4d1ea081864f5e4c003608a1e7b0000188014080013d00bb0080041a0e68002a4087bc001202118000480838669000330809005d4b000480801f0f01c5c0801475438800540b5930003a0800bcb097a4c8024080160f0d289480061f23d8003612b0dc00fc08008050c6cb4856c826b04001008002b302ce44805409ae54007a081fe8500019080180801d87004580801c08002cf0ff4988042082895d000b3480cc08007cf16c944801e0801e6d0048f080143b1e08004c08015c5095bb080480800515041be0803c034f080078080004f058548800201f6fc0052080c8a10016b080303067b00056091b4ed00003480060fee78001e0800e952b8cbc8036480d10001808489110003a0804e03cbcc010650f178000808000250c717880f0080078d46c8c8820a1d33440510144994003612efc80034483600002408041cb0017e8800c,
  0x8001a51c9f4080040800fa7019d2880060a03ec001e13deb000440800a7f001da88208030fa800087b059800400800665bdade88006b76b64001208128ff0000d8803201d10400242d4f0c00f4083540500011484b618e8f800080800623002db8803002294800820800c2f01c7dc801e080089b1b9c4881f25da82400144db4a4003c3ad17c000c3abb3c000a04cf68003208004bd08004d5005bf50018065ee400040a7b8c00386d4d94006a0d2258000208000c706725c80a8080032908fcb480220801591001bc08006029d9c0032039fd0004604662c00681acf74004c080033d52fddc8134092a1401120a1bb00146082e015000a6c8024080082100cfdc80be02160000da080050308007c900391500b404258c006c07169c00ae0457d0009c037b68010202c32400060a539030000088064,
  0x80319f000a54809008010793e221480701c40dc011cc034ac0130020dfc0074080939500ee24808e080063d20f5f88068082155d000ae8810c0803f3b00054080020804a5700ee9c80fa2c5728004202b49400aa080086901b49081e4507d6800e45f8ce001dc08005b31c19a88084080033d043760802a07958c001e08002570067108028080009508001af0273c1002a2128bc00780800e9b47c004804e9683a000320ba968700000482320804ec1000f1880e008006070075e88006080050900b12c804c0721140066080166d000b8880b608047b100110c801c0801139021a14802a08082cf00a3b0800e0369440048081309f0001f4808e65521801202decb804640839d4f0002e0800603217c003a08039b300f7e08014080755f001b988024708bf00040080c4eb00045080421babb4002408000590bd45c8012080155f002f4080c85f6750005208180d70002948104107f0c0162,
  0x329f2800f808068ef00054880161ac7e400367fef00000e5147fc006004a9a4001008000ef080022311a625001802ee6c002cd5e28400c014601400cc0803bf5011a5c81ba04cb30017c080265902ded8809a41999400aa081f1590000b081203c46100172073494000208012b3016898801c087c65100003080080800c730046008004c018a800240801369000c30802c5bb24800c40800db70bb7108050083ef47000370828857b1e00010080082904da00809610b624001e082dd030001f8803c080694900f2a0846e01ff5c006e0837387000158803c081c9f7000d308028080003d084f60800c080a05b000258806208577400a65a2a48000e39b2540028080c85300264c80e60805045002b408042094fa1700001c800a877d5800181ba608000e08000bf056764800c14af74005e26ee780074075aa000401d9820006e,
  0x124c4400080804ded00cae480126d0220006408077710002b8800603a9a40056055960002a08003f535e19c801004fdf4000c080007f01c32c806e08001b70800295053e59005a0800151080089b00cea5001c71d42c01880800883002f6c8346178a70001e52635c00ea180002b075a20800c02ee48001e7de8b4002c080a75900d24c805208005db07341080444bcc5800280800a97934698805008131ed00423881d208042cb036a2c800e0800409007c48805408007c3192ef08024d163380024080402503e060807e080b07d00035c80b808115070023c480ae08006b901525880060211a4000e08000f100f1d0c004038988001e08041bd004d34802a0814741000378801a46f94c001e080057703f8688036430bdc00d6080138702a2d082ae080019905528c80065bbc38001e080160f00a384802a091c04b000038802e0885240174080006708000e909caa500c80811e2b0038a4811808140d10002948126,
  0x80005904e3b4800e67c048006a08012bf07e17480320800dfd00b21080723fb11c00280800851006174803e01c4200040080177705e020800264f85c001ebdf56000be080172701532483c00dc71c003e0a0b28003a07a5440012080d531000c90802c5917e80042b0242c004007ce6c007408003ad00628c831223e238001008000c5024a6880ea01d19c001239dc5000060304a40032080112d400d20800c080071f00723880180cccf8003a0800de74065fc80620840bc500046080840800bcb00f1d8802a08009a300be9c823e0800649015c18845208023c510661c80400b51ac00664bade8000c080b11d00060080380e62f0000a062f64000601c0b0000606bcc400320800853a6310080de1636dc0010084cb400681e6ae4003a080047f019aa0801414700801ba0804c930058a4805c0804b07009a34801c,
  0x800199080038b03dca500060805873001200801a08001b108007f700ce550040023acc001208000d3018108802a080348b00186c804a0800277ae01408022082c753000174809e08000a70bc0c0806608008f9024344801208010790563b0877a080481300359c806a0806839007ff8807a031144001028a45400360805671003b288014080016f065060803c194cc80046072e1c0008080094d157444802a080065500b0f88034080503f0029d080e40800481ad767880060d9e0c007a088d3800340802fd106b5208066066d2c01580aa59400040826a3d00078c80020801073009748804e08054c50009a4807032ee9c00a401cdfc014e18000132f0ef8816808001eb0edc4884ee08539b1000034802408049630024f4802a080202704f9308016a628c400380c538c00226c45f0007e0390e4001e0800175c643c8800208043eb00a2a4801008002e304818c801e23b1b800fc0800e9b0a014080080e03b00046,
  0xd35dd80106080125300453c8014a3b8ec005a08024bb031040813c0856cbf0000d882900b6a2800880800503029388805012ad18003c02bc000022080986b0001ec804e0a2ea000020808d7900fc7c806a080035f0052f880300802d89000b58804208016ed00de3c800808004690076b48024028ae400520832b25000078804408c297b00002081260cb537700000480580800edb00747c807a0801511003a9080300846ab700005080f00808353001e5080ea1551ec002208002b30b9d1880060801d1b0026c480360800641018120802a6f48fc001e08000a32da410802c0808ca7000268821008001b101e50885560805d950003cc8032080016700c2c8801008009051b02e8801808005a7052ea8802c08c6d01000020804c080047f07c068802c0281b00016080179b004f1480aa080019100ef3081fc08000a708001b701fc39001409e8081000010808a0801091000f6480040802ac50010bc8014080044f00c674800a08a0b55000018802408003710226508012,
  0x800c5b002b98802c18000112a9b00804603aa9400603111cc0018685794005a0800dff025b90801a0d9bac002203da88000e05f234003c080357d043dbc809a08069df000630804401a2480040080007f08001df02df4900560800c9d07c09c800c08008f5017cfc80c408021fb0bc15480200800277080028d05998500660242500316a0839c051c820f8c0008080072704547c800608000e308001390125b10006080202900332c8030ba905c000c0801297001cfc801209f751f00000880220809469000f0c803210b5600010b29740005a0428340002213a18001254d8a40108288f9400460410880020080062f00aa38802205c85c002c0800f0b13bbec801002700c004a60a898002a01ba3c0004082d385000264802c0c4db4d00000480280847b55000084803e080c3ef0001a8805808000e508001cf0495190030080183501e9d8819e0851b8100009c80320888fc90000388330,
  0x372cc009c409494031a080aea70074088018d21778004c0809ca3001a10803208031c3024e6c800608006d9009e20807609be2c001e084f74d00004880600b15e8004e2a7f5c00384ba214005a08000c106b588800c07c06000122bb364000c16fef400b2060780003c080018508002a5023839005a1be72400480801c2b0922d480c2080031d0130c0802e8ab40c032c17b51c03463b0100005a6562ec00440800b5d00169c80100801fb500926480541d6694000e0809a750099e08052080385f024024804a03c7e8007e282bbc0004021384005408805f1000024800621d0b0000e3ef99c004804160c005a080027701d93080880815607000780803e0845c8f000074813c193e9c0042080079f1a4768801a09aa9c003a0800df3068220802a05c5bc00542dd35c02e208031210019e0848802bf90001c,
  0x80c739000284801e08035b703f9b880181b6ed800040876a99000120805c1e560801480804b590019f880441c3db0007607dfc40086081979b00161880480801091025888800a03d0440006080664700124880a80d96f802b80dc9f8016808000e508001bb0c4ae9017c1ed4e000d605118c018c0801aad00219c8026b825b00012b88fbc000c061a14006a20f04000140802c5702f2a880104aef080014180000da67270c05403cae800787900e800227f9ddc000808000bf20263c803076ac9c00846cd52c003a0792d8013ab27a7400d202773000d8080006b12e3c0811e080115f00237c80141bc3d4006408579fd00015c808a095e80006c037488003208f8bc100001480be08005d100b47881340800373018aa080ea1067cc00ba0801d7504e998800c0815d4900140080280807781000ff08026031cac01f0,
  0xc851b8000c082379b00072080080800047045d30801208967610000c480960800095080024b03530100880806343001050806c03b41801860816889001014815608005ab067e6081e808002c508d670803a022d94004a08004b100c0c8828e080ace70021ec802e080b393000630805a06c45c0042d17a68003247eb2c0022082d3410002708044083d09d00005880124d303c006c740dbc00820800a93012fd880660809a4b00021c8078080029306d7f4809839db9401c2911a38006a08009ef1fd82c810a21e3900028080009d71cd00c0183ca830004808001df0191408206a25c1402be0801b2503bb2880ee083490d0004d480c0a4f0c4001208042d3024ee8800e12dbc400463af830002a0830b1d00006c80060806ac901bb70800218b0a400463ff7e000a80846bdf0004b0803208f7f9d00006480042d59ac000636efe80012038fac006e0800f0d0271188042,
  0x80040f5f22cc80de080554f000840827087b46001b0c0b70000440803833002e288022069a74003e080132d028b58805817b548006203ec24005201abe000022f4014004e24530000880800a490141f080a408247090003888060d11e7800362a0bcc00101b780c00145770b4003608000bf01dc988088080010d01b858800e08168ad00190c801c08026f503465c802c1b33bc009c50dd7c00160808c99001bd88152080197901cbec806c084973900003480ae6e43b000d04d229000482807a0017c0b796801060801ca500270c806e1e89c0001003552000fe0801d4b07b06480d208049190013008010042ea000721cc23c00f608000890ef1f0820c49a8d8018008580bd000238802803b8980018080a97f00019880261f2e6c001e210430001e0c754c0070042f6c006e08010c14600e881c0,
  0x78418c009608005ad00992080040803a310034388078080020917b428802408001cf0f10e0804a4818d402c220ef68000e08891010000ac806a0942780054080049d01d7f080ae080086907b60c80ce080ad81009d18810208025310aec8c80a61fc9c800600800d8501d68880380800029080003b06632900220801cb507a51481bc0a6882300000c8230044b34001e081fe470007a0800a080f7d30047dc800e03b5d0003a0800373a48fbc80360804639004ad08012080038b005d3c8024a6563c00f00feeec003e0803599003ef880660800cbb062734806c08026810bdd94817a2114300142080004714b284803608009078a9000806218dd9c00480806d0f00163c8054023804009a08d4b000060800f47006e4c80920875f43000020811204d49c00e00803c29019e64802802586c003e13d33000be0800115080035f0277ed00d244ee3000380800119061ee0801e340b5c00ae02f7f80166,
  0x487c68004e080015b24486c800cac7c7c00020fc3b0003408260c9000138806e080072700ac7c8162b6c28800d8081320b002b5880421f70840012080a4ef000170806abc9b7400440806a7b0004848052080008b080045d03e97100180801b8311e8c0807e185a840096329e08005a01a4e4001a057710001c020fe80084395a30004408011a1062ff88124382b6000e4020ad8011c08068090070a0801c0800191061e188032089d8c000c080011b3858f4808208002a5041f8880e406c660008408030fd0772988228487968004e0336cc0246080020bdcea20804e01f07400440800251de2a4c80729e5b68003c08008ad027620801e5a809c0024084c6c70003d48018a27a4400400800593c16314814a0b8ba8028a469e4c000a08007c3067ef0800203857c00120391d80034080108707c560805012ca00005a,
  0x8000f101bb0c800a07e798002008006fb008ff8803a08010fd04da6c802c080094925359480460800617a6c500807208250970000e480200809b8d00751c823401bac40004080cb9f003a1480180835dc5000084806c31d544003c4c3fec001e08021b5000a50800e080003b0800097609ebd00060800cb939348880dc0804d29000690800c080962f003168809808014750013188262080460301d1848362080446f020300805e080114520ac848072368fa000180800a812b3530803c0807fc3001998800608b1a7300008480320800cb501a198801e02d9ac006002a08c003621bde000543eb58800d003649801e202e42c0058080041b009e348044083832d00025480520800ce507429880620bdf7c00460801f0f003108804a08000bf040ff4803c080015108001e700cb9d00a0a366bc00321b3d5800660774ec001e1a7f1004e6080c51b000374800a05169000240809f95001c3880540800017352fe0800c,
  0x80f7e70001448044087a3e90000648054364ab4000a090ea0013e28c41c002408005fb01ebac8018b11eb400060805c330011a0803c1d2578002a080010d014f64807a080127d01b220802a02d09400120a638b100000880a205d4040010080304003008019db000e948032a48e80000c08004cd0591c8806408025cf000960804408002570261288348087ecbf00005880ae08020ed05f0fc84ce0807d4d0046708058083d60000c0804717006b88801e25175400143d082c00e40809b3500060480b408028d9003aac801c0801f01008ae480ec0898fc000462ed04000608002b3007e30800602ff94000c1a036400080809d2d001dec807208000f102c3c88004080076d003510808408119e9002508807208009ad1c7cf4800685cb18001e09656400481d0904005604b68001cea0e77c009608004b1025eb880de02299400244a74540084,
  0x819c1b0022f0835808030a909bbe0802c0813dcf000b78800a1cdf1c001830e1e400481a241c007a08000b51ab48080dc0822ed700010881b60800241030da4805c35ae24000c080036d74215c8018080097702acd48010080050b00cc6c806215d9a800300808957000488802a20494c006603729800181abd08000c0837153000050803a03bc1c006801f654002e03f9f001bc0800eb9014f8880080429c8014808046790169c883920801feb000d6c801c1d750400020812b6900141880167aa984000608013df0eaba0800e6ead6c003a05649000bc0800d3f01740880220804f67000f9c80b008000c7080015b224b4d002a024620003a08000fb7bf9e480800817d110004ac801e088fbc10001108042080621d0041848054660c8c006008002231aaea4803a08004bd08dff0806226005c008402167c00be080013302f7488224080844100884083bac81cc40094,
  0xa3577700000c80d2080b40b00a7a082d8397d300030d3583000040801163002fe88044040240009a0800709062ea4801e4473300096aefb04004208035bf00a6e080780818af90013b08014080551b0162388126080017b08002ab04e2a5000a3c72a8005408001c916950080fe080ebdf0061cc800a0811519004d7080200801979054730804608006b90289448008176fb4001e0800db70046a88028444228003c489ed00044080d783000118800a080d2a7001b6c804808bdc650000248030080035b00846c80d20806e8900cc6080b612ece4000a08002810446a08030080004f09f600815e0805ea5003a34807c0800d8715d404825408007ed14d05c80901482440058080b26300141c801408111fd00288480307b0d540016068fa00032080137b0bad848058080021d053ebc80080801bd1025a0c802a0800851299ca8805e0f2034006812509c003c081d9e10002b48006060088007c080733d0046e08128,
  0x8034e1014afc837a39f5c8003008065c5000d7880160c28a40030080a309000234801e08007eb04e810806c080247d01f33880a240b5340002d2e270006039c2900030046ed00018040a0000ac3c4758000e0818e4b000e3c8072aeb018005adcee4401d401e3d4026403c55c00280805d190139ec800c04a46c001209f228001a01cbf4000c0800eb12019bc80524713d8006c080560b0004b080da080222b025c0c81260800fef388a90830c08167f9001148803008a03a9000028809408075d1000e70802008099cb00a910801e08088a500b4dc800a0800e5769f0008012080b4350006fc803c692b2c00a2124620006c080ae9b00a4b880020246440004a3289400060801af3026bb0801208002a502193c80200204f40040080003b0f2ff4801a0834e010001b88016080bf330028bc801408003058d1edc80168509980060081762f001ab8802a,
  0x8003c72cd3a081023ee82c009a030678008cb69230017408046010465e880900800bb90d81e882e00800a8101be58801a11f6d40012081fd6b00007080220996cdf00000c80629cc0e8000a08f5bf700003c801e0800241981f48801413529000540e9068002e02f79c003c080035913572c804808032c90085a4801a0804109008d70805a178c4c00960d297000160802f0500120c805a0804c0d02c3d08008080040f01bd60810ed4b7fc0046209c580228080022d09c4c881925022cc00980825a470000748096080018500daf880d608003d102154c80de080d979004380805c0805803000cb8802e08730d5000054801e08010b1358bf0801a090306300001c800608009770037f0802808001190385e08014080f8b70003e8801e0c76dc009a0800425010f38800e115004002e080009d15af50801a12ebac003608000c1560f5080104316100276021bc401a445a4ac0108,
  0x81541f0007bc8008082646d00010c807e0c00e0001e081ffff000254804c375294003e104990002424b528005278fb7c00489b985c002a08001fd00e4008024254a180002080002b080004f0e605d00b20ea8d00014080017f08001df0613790004081d43d000360803c08015491bae78803c0800fa1001e3080300801e950008d080422e0e6c00ea0800f4d029538804e1213bc019abd8cd80066080017b017434806601b73000880800025080002f93a8010332c01db400ba05891802c2080010f250f44804e08018b900097880140809739001ee08004080020b0582a8806e08015f729b18c80100800af10171e480aea6e18000bc080092b0430a88070cef988008401d3a0002623cd1c00300800a753c607c8004200b44009e08930b90000b0800a08970c006e08001390aabc0817a080011b080013d18ccad0018079fb40004080130d27a0a480f0080061f05316c807208003ad0b877080f8,
  0x1ea2c001e08095cf000240805c08028bd004dd880245378c0001c0fdd580006080004f08003e50f05ad003608046d5003c308002082bf0100049c8040080241910e63c803808009fd0600f4800a082baf300007880801cf88800540800edb01d6e080060839f0700065c80241f42f40006080094f281900811a0805b790097fc803c0c81beb000004802a02ea000018080ae4f009490807c0801faf01c7b8808408008a50c597083500808225000250810c08c4d8034a080097705e57c8010023bbc00a408006a322a24c801008000a3018234804a080efe100663880783c2ea8004808006cd01343880580834493000048804e08088ed000474803208000d30386a8801208014cb07352c80040bc4840042056b680038080044f013c28803c08004070fee60801008058b5002580806e082aed5000a64801208000c1080023b070d81004c0560580242080187111c1f480b40c5ea2b00000481ea080013900cb58845e0808e7f00067c800a080003b100008315e2090096,
  0x15a8a000340902e8001a08061c70028dc808e0edb28005008002930059a88010081399100031880186950b8005002af68002e02dabc0038037484001253f3080046080cc89003ccc80266404b0003ac5fcf400242e637400cc238f14000608973000720803d91019e3c8006080021d5349008024080157d000f788014301e700202080a27900338481320226c806260c86037000004804c0800c3109a9d48012080006d042c60803e2144a4001ccf9d44004208083b9004068800e047cec00700803ba504293c800e080042500f7708036069e54000c55eca40048083806f00016c808808011d700543c802c080084124a96c802e5425c8003c0800a7fa315808006080008b03524480e60800d03006598802808191d70010f8804ab495e4017806b8bc079812c534001a087aab3000070801e2aa8a40004080032b023c348018,
  0x80037301014c802408001b101431c806814ae8c007c080006502aa2c8006325c68002408019a90028b080300808f53000ab0803808070bb002b00811e0e0f04001e08169cf000738804408021490068008006085fbdf00011c80060804c5502f218807e02b0fc00400804b49000c0c802c0800cf700117480180bba97300000480640f3e34006c03f0fc007a021f5001ba080080f2b9a34800e07fcc000c00dc640059e095eaad00000c802a09d53001b608013432bf9a4802c024e0c004608591d900006080426477b400200213a4006408002572229b4800e033ff8000a080634f017eec80141a72e400400200340066081eb230015908002351df4006a1a3a1800ce40a39c004608009a300f7508030080e1f7000390808c080010759804880b4080007f0f4190805a6122b4042602ed9002d064c0f000180800829a8a580802207f3ec006e,
  0x80109d00d9bc8068af14bc00460800529020250801e08005bf2af81c801a0800ae7105e00803c090820300002880340802065116b20805c110b8801180802a970007c8801885e5b80050028238004281512c0004080006d127134807406b7d4003c0802d07004a5c80461580d0008007487002466b8da40154081104d00359481c873bd74006c0800df34dff64801e0e78e800181bb2f80008d51178003c0800751040a60804e08019ab001d14807c08019b5011e14801a081b08b000658800c0801475006680805a3e5c4c00460800dc70012c08140080023908002a101cac1002808003d7042db080620259ac0018080035b02a8cc8024c1c6fc001e080089f029df880a02320c8004a081d8cf0001ac804608d12eb000018813e6962ac044c98b69c005a080114500203080160800ad900753c80de08bcc59000048802cd10ff0016c080019108002a1015fa90032080bdeb0022ac8010,
  0x8003df02166c80a2080582b000690800e0801039009584807e09dd7801c2080259d0128a480960800a1f0a4b7881e408332fb0000608042080235303f26480aa18b1b800460804261041a3c801808006c5032ebc801834a5ec00206bc43400487b2e0c006620c5c00022c2235c002a08004cf0800565006b590020080015b0e4ff8803ad47b6404e608005990a1da88008102f08000c08690000180809c7f005c50803403f408002673c90c000602eb1000040800e1723e90880382a52a8001c1862a000021b4e3400a8080132d02415480100814e4300216c800c080052f01b33c800208025e100c590802e08000e9011c0480aa1650a0005496a868010015ba4800420808a23000234807408018c102ddfc802808038b7014334806e0802903000fa080e862a6f005c483a768003207261c0006050588001e6c48c400184a972c0070,
  0x269480022090ec400783ce994025a080c173009e5080a8033ce00166272ff400b60833c3d000058808225323c00420535e000020800e950102ac801c080007f08001610286bd020a0800ad9001ef080480800e5923f040802608000c1080024b022dbd00127e1cd0006aa464fc000e08006110356e08064157de8001a08024fb00086c81320800035080003d0e998100840a56991000008808a084364009a0801f91031110823005f150006a08037c02d20270e8000a080032b0194948038962c8c002e0ed948001808000f108002ab08fd79003e2df58c003c2f545400120805b6700fc708004866598007ec89cac0002080050977ed188054bb888002700800071100de0804605781c004808019fd000a1480120800c89001620807e080065b009714805a080215f0f3a50803c08090850015d880360e41bc000e082803d0005b0806001ded0009a080529700cda48024,
  0x804b65003eb8808008026350063f881480800e3b03298882de080258100271c8094080107903639c801a0829ed50004c0801e0803c430010c4802e10000c701309884c48bfea0002408006cd0709b8806659588c0046080153d313200803c08002330122b8800236e66c001c8be654002a96b178004e3129840006080cd9f0044d0800cac2678002a08000a322dff4803ed78a380024924e600058080064700ae308078082f5c900018080660800abd07b87c81400800061080008907a3150048049d9c01c2097b2e9000020808a0801de10018ec80c6afad80000a08001eb451644811ad21f68001202fafc000c080af33000a148032080094300cb488046080009d765d2c804808022db006b4c805a086d78003ea0e7fc00d04094dc01dc3f270400cc08004ff00e7d48142090516d00001880140556300006080b8c700a6548016081581d002d188024080405d000390802a180000b47fe8c8062,
  0x832c50001e08001011375a480621774d0003667906400421159c000cc80cb28004e08001190131148282bb55d80150080692f000328838a08015cd048d4c801c0811989000144800c50004c001a080028d153290800c06bb180042080aa810014bc8064c39714002a081c883001608804ea96efc002408011f50017f480060800095027498801208006ad72894c80480864a1d0000b480320800b570016d0802a08072f500c98c8028080112700113480265ff5a000229ca80c00240802831001554805407b99c007e08011ef003b10801e3290c403560809bcf0067188046059d0c01d60948a470000108006aab7d4013005a27c02a66d6c3800140800cb302efd0802e080006b08002770aa46d00660813a690013388008396038005408111ad0003d0804ec7caa4003c0805cd100026c80664408700082a1a6b4007808002e30176f48020081b3850000bc800a,
  0x836995000450806202844403040cc08401220800dff045e80800a476934001a0d2028001e408d3c0106536d90001a02a604000a080151100739880320803383000cc4800c081938b0002e48004080269b006e4c80380804577003d5480960800fb50061a880041c608000085fabb002580802597008ec08010080043f6238e0801e08001150800133090fb50042059b20005408000a318fac880320808acb000a4c80281d3964001808041b701cb0c862c08046810123ac80a0096f1fb000024800804cc34000419ac7c001a080326b007850803022a2f000c4023538003808377270003e880127ae15c00160804b0d0260e88096080ab710001a48026080031d01193080163cad34001813cc8c000608031390046c8804e080210d002d9c803c0802eb100cce480cc08027b9004b9c804803b73c000601b8a00020080c6b3001e20803408059b30010c8800e693cac0016,
  0x30608c00ac0c0ccc00260802f6f0005e0803c05fe78003008045c70359f88016427fec004208bffe7000018800e08165bf001034802a080046301a2d8805408003e50089c0811808001a305e9b0801a0800d2b001484804e080b3e3003740804608005090dd19c80120800b5172dad080540682c8004a08003ad08004cd006ddd007cba945c004208002570525188020080bce1005758801803731800ae0803b03000544818c0b04c4027c03019c01b6a24b70003408024f7001428802a080135d0025a4806c080098f0189fc803e07318000100a5ba00006095117700000c805a080107b0280e08030089ac0001408a87800882c0ce80074657da00082080e8bd00020480ea21a968003608016d303374480020807d45000248801c0802eb7065be080663e3db400620c5690002e2363f4007207af100056081b983000134807e08003b90e2b88805e050ebc016e,
  0x123018002aaeb46c008c08008bd3d2a3c813808001af00ff5c81180802735004e9c8018080097702991c80540803401006f3c81a63cafe80112be965c0002cbc690003a08f49c008c0818afd00047c803608048cd04a078801008001a500dfc8805a03aadc0006080069d0800761003e29006201a7c400be080316100067880b00803e09000968803408006f7008070826a080c8d500053482840825baf000cac80780800f530c482c80520808eb10003608014c743a80030a450b800160810ec5000e348006b683200020080118300242080240777380088080107300ac38812c193bf000260200ec000608018c10b7448801e08003d100577c801608015651c7af0802608196390004dc80340804bd9009114802682e7f00034080204d0007f8805a080c94100012c81ca08275d100070080460800463c83b5c833008010b1000e04813a0810e00160031560003e01b2e40048081584100022c80a8,
  0xd6314002602f8f00052ae38c400600839bdb0004bc80ba0802a2f07d328801412b2d0001c4c5258000805f5780082080108720abac8020080018d020734802a08001b1020c90807c08733f300004880540802ccb0007b0800c0de4c8001205c82c001e0800b230014888096058974005cd76df400d6080277f000f4884e6080009502d45c810a4243b80042080334700254c8042d2f32000540813b79002ab8802408000b321caf0801e08009ef01688c802208025730017d0801208001b7080028102c10d00121e6f1801200800b2d03475881ec31335000c01612b0002a080091d045ad4801a30351800180208e80054080629f004c70802a0800d3f002ddc80040801de10036e4800e063b4800106cc828000e082654f000844819c2c23ec0032080017b00c260802a0800a7b070fc4803a08004bd6f4b188062044e9c00ba0800ac10098208204297e080028,
  0x8d84c00306bf37c005c08002a100940c805808001df068a6c803843fd9c007208033cb0005308018082cfd10005c08174080ee490025b88024082791f00023080341730280012080049d00ea9c80180be86c003c08210490002f481bc04fd34003e07cda800dc06a77001ec08003050126a880c80366580024085a0970001008016080035b009b6480da08000c5016960802a01dc5401240800c77001b54801a0801091031130800a11e0bc000e06e8a0038e080f7eb0002ac801a108d7000225a7c140012077268000e0801247001ebc804c082702300012c804401d4f4019e8393b0004c0800af16a20d880500802fab02b53880b8080025f0a0b78804e0800a9303195c8014080017f2e5d9c809a080582700099080b008003350531b08384311ca80030081bcef000218803608003010d36fc801c08011a52b80cc801e190668003c0800095b9bef08002082861500019c8028,
  0x8001c12262e48066080103d149310800c19579800067f3794000c0256ec007801d994000819f604005a6d7cc0002208006cd0a8fcc803c79c7340042080002908000a70f780100960806f2f00111c805a0800b9b052260820c080090500414880d60413c4002c0466b4001e0802c7701d428801608001af00f8f4800608012711d8ad0800c0841c510002b8805034fe9801420800ad90077648060080038bc739a4802c0802263008c7480c60852ccf00007080846d3568018c378f70000411c8680060553548001208005270c0174800c082211b0001a4802c0801fd30b4fc4802e0b4d9802460805b2500453c8014046a740042080048b0078e0800c0805a9d00057880ee0800cf70365dc81e208001c11a9fc88168032b180034080643900a4d080200800209012a30807c041fe8000608000ad017e14800849ee24004c069c0c01760801fe1001b6881002d0fa80066,
  0x80031d00553081500dabd001b0080023984a030804808002dd00ce60825e08001d39b98c480840828ac000c02827401d4080085d176fec801608180e5000c90801e080007f06a1f480da0801e13175700803621545c004c,
]

theorem S0 : RSFrame.seg 52999644000000 52999644997532 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510400400514510114004114100010414510114410114104100014114114410004504410504504100414514004500404010110004500514510410510504514414514100114514514414514504514514510114414514504104514514014014404514510504414114114514104510514514510514514414510510514114514414504500514514514514514514514514514514414514404514514114514514514514514514514514514514514514510514514514114514514514514514514514514514514514514514514114514514514514514514514514514514555454515455550515555515554514555555515555554555554514511414515554514554554510515514555514555555555515514555554555555554555555555555555555555555555554555555555555555555555515555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999643991808 0x0 D0 7608 = true := by decide +kernel

theorem F : RSFrame.finOK 52999644000000 52999645000000 52999644997532 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510400400514510114004114100010414510114410114104100014114114410004504410504504100414514004500404010110004500514510410510504514414514100114514514414514504514514510114414514504104514514014014404514510504414114114514104510514514510514514414510510514114514414504500514514514514514514514514514514414514404514514114514514514514514514514514514514514514510514514514114514514514514514514514514514514514514514514114514514514514514514514514514514555454515455550515555515554514555555515555554555554514511414515554514554554510515514555514555555555515514555554555555554555555555555555555555555555554555555555555555555555515555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999644 * 1000000 ≤ n → n < 52999645 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999644000000 52999643991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999644 <= b) (hhi : b < 52999645) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999644 52999645 RSData.cov b hb hlo hhi
