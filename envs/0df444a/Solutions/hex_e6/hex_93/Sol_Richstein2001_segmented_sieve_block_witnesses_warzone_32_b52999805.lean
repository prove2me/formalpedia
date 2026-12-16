-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999805
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:01:58.455517+00:00
-- url     : https://prove2.me/submissions/e322a380-beff-4930-9aa7-dc226de61a2b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999805. Every even n in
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
  0x827deb000e2c805e03a128000203babc001c080346300695480120800959009c18801408046c7000550801c01cde800b614f38400584ad444002c08190c10024d4801e080078d028d78809408000c708000fb02a301008a080071300aaac80cc73496403020800dfd0020f0804c0d6ae80014080878f005fb080b432e958002e0800f0700149480800802a83001e44807808018b3002744801c564e4c01100800cb3066a5483dc04ac04008a0834159000108801a080031d089444806408019a317d3cc801a2f7178003c08090c5000230801e0800095bb3ba4800409bd9c000e02e9d0000a0f1e84009c02c8a4000808011fb00d4fc8016596bc800269cae94003ad987080032093924d000014801208021950bd7a0800402ef98006001cc38007e2285c4004e0801247028380801e090f213000054800c0a4925700000c80140816c49001354800a025a70163c,
  0x8046450154d0802801c14000200c3280000408012cd001728803c081f363001800808c0b3d44500000880120d6edc000c0800aa90038148006080de0001801fa3000180800b2901c9408016080017508003d100b0f500a4080181d0301ac80720800d0f004fb881ae086399700009c8006080061701e1808078080016701e810806e0801d1b046c3c801008000df0174e4817c080ab7300166c81bc05d4fc0262080267b01152080fe080fa97000b3c80160372a800301d40a801103ae5080094080aceb0017d0802008005db0037f08070080003b080006b15b31100124aa1140026080006d12bc008016080478700648c80301bb72400140800dc701e934801608001c10367e0800884d0d000240a33e8010215b1ec00600800313080060d00d83502d408018fd008f1c817c05e5440058084952b00003c802c0814d370000d4806a080036d04c15880f008098bf000438810e08008db00891c80e6168dc000b408086d70001b88102,
  0x8000650a274c8102080a229001348806a08001eb00e4b480300886dbb00002480120802531014be0802008003b321a2e080c6032ce403ea08036e30004c08064524058000c0807879005ee08072082203100069c800c080085d005dfc80780a72ec009608000c706a068803c6143100008080bb690022c0801005f520000e03216400040800c5b068964805a0e443800bc080009d0db47080280800335013b00806c080007104dec8800608104cb002fdc8054959ba4007e08004c10bbf6880080803a79004dd880ee08118db000ce480200628dc001c08019490635c4802a08008cb0135c08042167c3400380f3a2400d80d753c00362acef000ee0800ffb000e1c81e608cfb804160811c3f00319481f0a3724400a8080077308b5fc802408051c100042c803857092c00120800dd5001010802e08103c300246c80740b264c005249bd3800a801bfa80018321078002c,
  0x800737003444806e080f2770008c08018080041b04f0f0806c3719d8000a1487ac0012080005908004bd033901006e554bdc00280807fc90013ec800c7ca52c00140808095007ed4802a08007d3031e408004037908000e080f86500115c801208002950214a88028080000d215ef8800808091f9000cb88046080038b079c2c8006080d99f00060080740856cdd0000c8801c050b20002a03d0a400200800ac105e684815a083d86100028880f251377c030a672f60003c0b69e800240819bfb0001208270080003d2c400080c0080026904128080440800cbb00aad880521da5c400727dfc1000066a1f94009e08001bb08002e7059a6900903d63a800120801b23001a548046080ef8005a05d4bc000e1ced48002e0806dcf0025bc804401a5e4001e08001fd2427f88006a38814000a09b342d000018803c08003cb43419080628db54c00660800cc707f0c082d0022de00132,
  0x20fc400f008217450000848020080064734563480781714ac000a080059f0fdc50800827d00000d208044db0006748054080121f007b44801c0800af1006dec805a08038cf0089588096080020908002ef03c835004a090b9800880800607d0063880960826f530000b4803c04dc4c00781746fc02c013fc3c02f80800b1b0015b481d603678801de08001b10537cc801a080098526d418800424399000500227500012325384000a0cd848000e0806fd30040648006acd0f0000a04e084007247d828004a08064090070dc80880201e400180821211000a5c80020805c0500c080802a0800281031ec480ac0810df50007a4806008003c7a5111c801e08005b3004e4880621a3d2c004208019fd001f108082a0c9140104080151f00458c87f24b61a00010087237900018080600810bbb0030c0803c080016f0147a8802a08018852386d4801a0800649004fc080460808717011eec800c,
  0x8001fd09be90800a08062dd014afc8030441bf4004208001bb049c98802a188d3c012c0801d7d00137481ce0f1cb005be036774001a089b38100002080a208003df180a4c8004032b14001a0800043080050b03c6e10036080cd57006c04802208001b13d4670803e2ca31c003a0800ef9558a80806e08008050914d480540801087006bd4801e0800a6f0089c0807008074e100066080321c2284001c08003d1007bcc800c04352400264fb7a0002a080150500b45c8006080009d08002b313498100de3403ac00b2080077905e560808c0800337027088809a36a3a4005608006a1003728828808012530030f884200810279001b98800608001d303c2448028084de9900030c80720801105012ee8801898a708007a12eb8400160801ef7000cd8800c0801d75014130803c1153680008080cf4d00272880060800f3101718c80280a17e4000e01aa1000285b97a0001a0802e1f003c44801008750400cc,
  0x80357705c0a0802c08002b32301e88066069d3400520da6b800380441f800a071125800b6189f5c00a208046d3007b08804806c12800180801e1704cbb88046080e9a1006c24800c0a7db400025c641000ba168cdc000a0528d80018080033b05c9e88008083aadd0005c88052080166f031b8480440802dd300eaec80160812c71000f3080780801549158a0080382c62f0032408014bd01686884e008000fb033b088090019ee8004051d938002a452f7c005a08012af04cc208026080fccd00331c803608b402f0000688034180000d1a8bc080a49b7778002e0809c67001f7480069e8950002a0291b4003e0dacc0000a0830ebf0000fc8036b8b840000667545c002608013df0545788034081a2450006008042080011508004ff010915006c080082700e5a4801a080510b01b6d0801002391000446ed56800280e3b6800200800119030fe88054,
  0x3ebac000c0809301004d9c80341a42c40038081bf290006f480120b8580007e083afbd00009480960811e80006ae3904006c08033d301540c8028080323501c254800211f620005408024cb001378800418e1f0001a080024bce995480240807d1b0007e480040800101080088300f32501163cbbc0008e0811525001fd4805008dbfe500002c81801e08e4025e0d622801bc08031730661908010082d92f0002708060082d0e90000f08036129624000603ed7800661d5c140024080354104c65c807201cf80006e0800b0300248c82680801565000c0c8050080933b0035b4801001c62c002402169c002c0ebf0400220800cf1045390802c080597b0003c8802e02b83c000269e588004627270c000e080025792eb108060083df9d0000508022081b7d90005c48132080004315574880c608000830c18b483a808064670002f4826a08007279c436880080800ae50106588004,
  0x527b8800340800007675c00c0184e5550003853d0e000160768fc003e02cd3800d808a94b7000028815403cd2004880a66d000f403e868002c0805deb0060d0800c0806929008db88004080075707a250800e0800f591c95f480b80562ec008002cf9c000c01e0bc00ee080013d08002c5041af101580811d4d0007c0800a8dec0400265e3a60004204b91c00360814e610008b08006080091d00a79c80160800755019848802611be2c00041d8adc0024080015b00bb14803208003a93e1848809a021dd403c608009a30114a8847a080457d044a9c804208009d9807f00800c080871d008808801a36f6a4006a08024dd02b6208014026c48001e4398340018081b3fb0009f4805a795d78000c328e80000c0803749057668802a080016702096c800a0802383000c00808a0801cf90053648008080153d020b0c809603a1b000725a560c009c,
  0x800dd36de3a08052d49514004e56d5a0005c057b7800641495e000087685f000420802e390008b4800608042b5000440800a08012b900d0bc800607dfa00018080018d00e070803608088d30003cc80240800e8f003474804e08017e91cd820801201ab44000823db54006008018d1036314803a08023350e164880a8a59ee80030091d280084080004f080005303a2010002080363700646c800c143bb4003a4fb510008408a0a8003210dd74006479964400360800f17002070804883c34000200b5a00006414f53800a2080431f00039c80aa08d88e900002084ec0969580120080350900a2b88006080738d0074fc80400fcf5400242b01ac0002080022d007f308012107a8c000408004eb00bf4c801208277c30001e08032085bc4001c0806c67000324802403f74400f6034170010e707394014414e11c00c2,
  0x8008e96b21008028080251300b8b0800c057768007e084effd000354802032486c006c08014a100dce48004080021d0095ac806c080121f002a6c80020462e0003003cdc0001e2278c400221572c0000e0813f190003f4814e0b6298003208005cb008914803002e70c0028080303705ea4c802a45cc600012080015123ffdc803608022090633f084223801d4032803087c00080800b65073ffc80067ccbe00054149908000a34c62c00028ebf200190b95c8000bc3d287800e20800167020b4480260210c80012087c8950000dc8040080118d025434802c0800c6d023f74805e08005a741d5408012080160705f8d480c0080013708002f903e605001408068870174ac80064d516800467bc5f40006081fb3100081080080802ccb00cdc0804236b38c00521126c8023c09418e3000020804e05710c024408060ad00495c84b8087b5c0036,
  0x8016e500183c80500a4dec00d21f53c800460802f4b0068f4802058327c001c08017f51170e4803c0800859012dec802a08010a514d648803229ac1c000a0801ab9174390804208076c3000c6c801208027170006a8818cd3dc7000c20802bbd003ecc848c8de5f400060c6a78002a080082301b10c8016518d480044450c4000ac0619c802ae080555b00449c803608079690025a0800c0968d8004caca0d0000289c71400160800515005940801e080201115cb0480360800a630b3478800608211870000e480381800005ddb4a4c0940802149010584803c0804f3f037e8480020800eb70020a8800409520d500003080a40b612800be080263f0f7e0c807e0801bf7002b50812208883b70000f4801008005b31537a4804e08003372b57b082e4156ad803ba80b334001c08008ad16c164808c2c73c4002a0cd4300028080009710ec00804e04662c000e08016450355888024,
  0x80317f00074080480861bcb000050801eb11d2c002230fab0001a0269bc00460800035080009715c571400e11f84c004c08007eb1039d48086080017b022ff0804608011470159fc802c062b04005a081b965000088805e01d24400020a8b431000008802408016330063108030080268f02a590801008076b70006308014050df800722706c4001e5c9be8018a0802c090048248188081417d000b3c831208003fb1ba580802a0810a33000464806a080add5000be88006081bd250001d480805d083c000c0815893000544803026666c0042b151d000167c3ecc01100801b41003eb481240801fbb00105c808a69b7a8000297e41c0006036bc800169d82ac000c08005990030548036486678007e3568a4007ecb9df0001808033d30053408056080050901e01480040802b550008948008d41c1c000a080462700109880124a982c006808115d9000274801c,
  0x8219eb0011148022080006508001b1026461002008005a71fdce080b40803979000c0881600801a2f0310c8808c080170f04a720801e0c07b6d000004808e08035a1006228802601ea4c00460800eb702aff0809808000470800059067781007c08daab500001880780800d850986b8802408000c115b3d0c03008006470121508236080181d00322c802402af74000a08088370002b8805608000a70dc3ac80720805cd7012b988222080016700bf548264043f54011a080a9df0031b880dc045660001e08139bd0000cc8060068e5c003c080cd4900209480cc080325900c0548032087bb0005802fb8000420398f4001408016c30ec92c806a08000e9374d0080060a1e1400bc08005930800655005325000610ccd000247ab86800b8092c0dd00001880b008002cf144808804608012d144d93c8012080040700dde8801808001610e3988802605cf44008208087c70086888162097857f00000c80ccd7f04c05fa052cc80020071318006c,
  0x12c6fc002008921d700009480640eb32c0038bf1f1c00b80801afb0162b48006080052f056a90805c08011451c22c8801008bc9b900004880240812973004530808008019a3072050822206a81400169f61e004ec082a983000078804e0800d03001e84800c0801391000fb480361e2ce800744be9c00018052a50005a0e55bc003619dbd00048231d60001e2f867c002ad96c300006080043f02c0cc802e0800ed5012e888042080031d18e46c8002080dc9d000b20802e15e9dc007246d5e0006090702000480803c890004b0800208004cd006b74806608016750030808024080059521f548801c08009f50cfc0080420812c25000c2480e601ad50001c03a8a8009e08040a90038a4835e055680012801ef100034025c38016a0606f4012c0803f37001f3c8016050250007e08010fd31ac7c801222cad000361109dc0020,
  0x800329dc8078804a0805c4b0008a48088080045557c21c801e08006df0101888072bffed4000608160c9001d28807808000970277f8801e0801885009714802408004d508004fd00321d00069535f8002009ed88f000008800c08001fd0e7d4080401083c0002a08c827500003c809e0826a9b000a30838e082327f00035481820806427016ed0803a0801039004104802a08008292b2f4880120801b4f00b48480f22cf440009ad66f74005c080071f189ebc802808007c95715fc800c0a9d7c00080401b4006c2474a4001e9aca3800d60800dd300f4bc80081149dc001c076f74002a080044f013b0081a4080e695000348822e0802047003fe48108026e8c0170080051144b63c808408074e101640c802a0801bef00a430806c03948800fa30588c00260291f8001c0801087005ac080141b2f780082080e21900057c80600a959f300000c80a809657cd00000c8014d81e14004e080228702e540808e,
  0x800c0b0061608048080018d080030101603100220c42b40030080554f00ffe4801e232d1000de084595f00017480561c8d880118080055d16717880020267d40034080d8bf00360c8038092d07b000014812009366eb00002c819e080033d00d900808208047fb00e6c4800608001cf008a3080183f81c000240791e800562dfd7c00120a3ad310000088030084dd1d00020880460806d250195b48054482d5400300802ab90033b48006be7dd8001e0205d40078a7b02c00ae0816c630008a0805a83da4400421426c8003e0bba6c00d2199c18001605a4bc005a10fae800326de014034808075b500d8ac807608003cb009858801202ac3c005a02ea100038080bc8300acc08004080041913a4788074d3c67000647bbd780006240cfc005a0813a80072ca9f44001408000e50337548210080c2ff004a0c8138067b640022,
  0x8165010002e4801601d9d003aa0893fe500008c800a08002cf08002d701411900300bf3b8026408016e10010e081260800833133be4800e2463b8005a085f62f0002b4800a0264f00002261f4c004e96d150000a08016190018b480320ce4b8005a080e9630001c480040803b9f0005ac8020055bac000402c7840032051a10000617a31400183b783c001823c7a400e2145200019e0801bd900096c802053f02c006a08854330000f080a20803fad05286c8002666ab8003c0a2de6f00001080603facf0003c08037f3002af8801808000a70860088042652214002a0803d3f0013f0808a01d344011808000d3080015104e265003c0ce004000e5c56580058083fb0f0002b8807e01d70c018255716800300807b0100761881e660925c03e407c85c0024080e7f1000adc801605e140004808031210682b080540e83380014,
  0x85fcbf00025c8006080f2bd000f68800a01fd94001e0805ae5017b6880960ab1a1100000c801e0821ce5000fc085fa298cbc002c07d65c000611382800a8080121d001eb8801008001390800269012559002ac871d40036365f2800800800617004a9880420422ec00ae04da98001e54dad40132080141b000bc8816e03e27c00301f595c000a039888002455db20001e0800b3f07f494801e10e7c8001e24e36400502d962c0034819264001217d0c00096080015b2fc124842e4fd798002206bfdc00020207d000061d266c00220331200030080008b08844080b008055270024a08352080017f08002330148a50024512544001477fb0c001208013430067a8804808004c101e12880100808153001d888018082ee07000408806c2903d0018c08037a30005b881a609191b90000148022080406d00de18801409d3600042,
  0x8000f10133988032080c491000ac48052034ce0001e5761d4000e041d38001008d048002408290ad000d20806606774c006c080002f08abc4813e0800b6f08fa00800e080629b006cf48076795978002c080125f0217608094082ce4900040883bc08007b505e000804839a0d000b2230214006e0643f0002e32ca3c003c3709d4000e080da0500044081320c667c0010216f9c004a29d6f8005e049044005c2aed74002a080582700ae20803408001250265f880563aa08400280800d6901d4fc80c003fa7403a478539c00d60807a150010c882a8080813b00a718818019ac9800161205dc0006080001f10b300806c0802c170048d8807e080003d0800335105e7d40440822df500029c80100801e17012114803608009e39c21a8800808084e30002f880340800a3931d6a080080acfd0004e080030100b0fc8018080004708000957b98fd00060a7638005a,
  0x802e3901d678805424c91000760b48f400563453980048080005308001c9043289001e09cf0a900001484180800551155cc4800c08127a3003cb4807208000ad08002e70f2dc1006002aa80006e080077900251c83c43705240018196bcc00b4080b82100a8b4800c151e54001e03fed0002c0806989001f7880180801e49001c78800a9080f4000208002232822b0803a04fdac000e082db8900020080160803b7100051c804a04a0c0003c0808bd9000f38800a7fc91400141112cc003c081d9b70017a480100a697af00000c802c01eafc008405fc6c000a08000f10800139020581000e0d5104004608030fb082998810408073c90092b084fc080038b034d288002b646c40012106670005a0811d8300085c81e4193374002c1f38a4000c02cd1c0096306b78006602f4bc0064a924bc001a0240d000b8080103d007c208012084086100003c802a,
  0x801cb7002ed480140810d8900074c80ee08008211a6a7880da089abc10000dc8046179e6800f21fee6c010e08001df01cf1880641ad00001860ba5ac02100876fc300003c80480803d0d000bdc801239d6e0006e0800d0100ce2c801c0801d9900303c80ce10001f705e190804e7bf25c00060e2df800a23ea90400760805707000d68807408000df18089080c4080002b0a7f5882b4080386f003a4080d0080be070005a080261ea8a4001e0800199050a58800c080074b007a808072693cf40004080047f0a2d5c802a04fec0013e0800959020eec811a0bbad0021ec1b3ac003026b7a4001c52ac7c001403c6ec00f408004eb01af1c806c08050ef00155480ea03810000381cd0900004080378d007038800e3926540004080064d01b8948080023e9c003418c92400420802531001038809031b4f800020805d95001c94807208095f900025080fc,
  0x3f764006608007c3087958804608004fd13e4d4817c02251c023a08029ab04a26080060804a870328cc80420828bbf00007080460800151080018d02298d004a08000bf08001cd0802d1000a14469c000c08003475960dc8008084af4b00034c8022dc5390008a3d96a400500806fe900035c804e17cae000ea2cd9c4005804b92401d48a132c00a4084d24011841d9b400b41fb23400fc01d58c0042080d84d001ba880142b5bb00040467790004a14ae84001e080402100d360828604b50400f608003972fabe88054080060d314640803c08063c50007c88060080074f45de18800e0800c6d8ede0480880f684c00141782ac006ca410ac000603553000180806443000b6080666aee9c00ea3cb080013e12ed7c004808026d500093481020ad65001060800dd3003eac8042889aa0001e0205bc0086782b280046,
  0x804ea1001e0080080902169000010805208006c57a772c805c0806c7700223481d444ff0c01ec44bce400340801de1096b94819485e86c01920631a0000408020a10cae78801808006659f1458800208003a100c3148040039aa40042064aa0004ad9ba24000a0808ec70004f8804221c21c004a0fe8a0003a45869400420801b9101ab388066080fe5f00056480980803c4f0032fc8016096fc0005a024a74004e0fa170008c719d6801980806b0f005258807c08000b3049050829c08ae68015008002770800463005b5900060801df90058c480220800293006bb8800c0802f4b001590804e0800e750afdc480c00801c81000dd4809e08008692b3508805e157d94002a1d70a8001a572eac004008107d1003b7c805408080c90028bc816e0f363001021a1dd40050020aac008e097a7001800a0fb000480800713966180800e22712c0060,
  0x184e480006080003b080020b0553d54002cb6708001c080e2ff00069080260800d2d38c4ac83760826f210000a880442690b0009408bce87000078802632a0040036080663b003790802a08148f300104c8022040ea800ce0803a4b000e0c803a08003d71e10c8800c08199a50023d0802c18573800180801a23002a388058080007f080016f02eab9002602b97c00289b1ccc0072337788003c4a298000420c9d1400384477ac012a026bc8031201d814001a50b120000a0800c8932c0c480600839e750005dc80cc080715d00131482ee080036d012fd8812608cb76d000054806e08040b1020e10800c0f84080058080007f08000ad063b59004a1297f40042a7ed300036ddf8340006080299b005b2880543aebf00042080637d0011d480a643836000363060fc0002a8ccd00066d5f77c001c08002a10bc55c804a027f28004201f52c000a,
  0x87262f0000a48072027478006008018e504cd1881a8282f7800f21c46b400e408008bf003064800a0633d8008a080358d006054805a24c840006608004e100429c80bc080150500277480220804c55001bd882fc08000594c7e4080c0080181300ab40807c474468019864045800602b0f08002ad053cc0020b07e9c000c047bb400126ce3680094ab30600080339260005402cd28003a091f1400bc080413500072480820818181000498803c286a1000421949940026083243b000100807e08001d300a90c82760801ca50259e88048080365900a4d8800404ba80001a0805a9500094c8052080035b02c98880060ec76c000e0800ae700f6808156080018d08002ab07b77d0012283c100070080080f003090808c40a828001c057480003c08020fb05ae58806c08003cb00d89080d40345c8035a0863bc01ea08003d1004b008054,
  0x752d00002080008b080015b039cc500040a4ea400443371440048080868700d79c8030082d7070004f480480817daf00049480cc080ea2f000d6480dc08163d9001494814c02ab5c01980800053131d1c814409137c00b40801e2b0077548076080010f046ed880fc35f67000300802ac5001b3080840806e750076f880780e5f6800ba01f8b40264080279d019f8c8008080f5db00023c803461d85c006c080086900eb2c80200801cf9013d6c801c1d92ec002002218c0076080202d0067c8801a2520dc003014aa0c00120ee43000540801ec700e4b8805414c320020427d9a8015c08003cb0044e08136a06d0400080804e3700035c803aa6e0900020080078d53f39080167b9c3c00bc0811cf9000974813008011c300135c8134056f24008e4cb8b80038088a3d90000c88046061cec00080a5eb4008e0800509002d00801e2f12640044,
  0x8019b500ef68800c080032b0d34e08010074400006e21e7ec0046c7a53800680808a5f000838802408011d1003e808058c32310003c026da800360800e35011a248060080412100039c81c2083a3c100013881dc080838f0033b0808217ea0401680802c6901a09482ac08000e90692f4802c039334002a08f848011407ed100046080288100c51c80080805df1001de4802a0800647004100801c080aac9004c0880240818929000a80803808000ef0800595017ed100340c93180012080006b044cdc80ae082364d000138801408004b140b800805481e258003c08d16ef000020802e0857bd10002ac8008933d9400480800aa90149e4803c03563c023801b174062a28a2080018026358003c6bac000024026e08000e028f540022080127d10ddd880aa08000bf0c2c2480a032f5d400f02fc1cc0014080045d581dac8006080025902a7908018080c5d70018808028,
  0x100130001824d820001008018d9004380802c0800445043478804c0804fff0011d080b408019a92071c8808c0801bf70052d08172080024b034ddc80680587bc060408000a301d0948008086b0e30000bc8016da21e8000808002a1012e98801c098c1000120800239080029500df2d005408016d3002874805c08042cb000394805e082fbfd000510803c047e38000694a33401042a42a4005e08074fb0002288014be77200024080026500a2b8804008015430583988092d206d400240803ab700166c809a080052714d7f88180031de8006607c8e4000e2790b0001801a560002a43f6fc003408000470800175056ea5003c029c4c018208269ed000ab8841a08201bf000134803417f12400780d5bc4000e0819f6d00074080069e7794001c08016ed04848c803e0805e27007300803603d72c00b20526500078038940004208187d90000fc80ae4d3d600014,
  0x8055070002c08048080082749061080040800c41027a68800e08010c103d5d4810608000299f330085520816a230001bc8012080121d001608800e080792b001294801ccc2bd400a2080006108004cd042c61015c082a8450004c88104224ba000241ae6780028023328004802d52800440803055001210801e0801a050ab154802a080df5b00046080580381f000de080047f0289ec804a0801f0f085820805e0f9c24000e0501580048a4fcc80042080059f027d1c809008023e3001d3c8064080006717d47480144f2e84003a080010142b7908056081097f0007248078081042900011c87a2233670003087c21000840810c19000138801e08008f9054e048006080067f064ce0802c08006d902798880060800b57019dec801615ecd0000c0800e2f05d5b8807407f2d00034080102b1d035880661cd7cc006c08051170092f480e609c068003a080006b0800185036c3d005cb9bcfc000c53adb40012,
  0x8005c96f3f608008080157f0042b0800a0800065028ca480060800a2100579080360800ae78c376c805c0802ea30066bc80360800e75002b6080820800b1b00d8e4809008000c749f7ac810a084a0710001a8822c0db6f0027842272001180788d00116080bd6b000c94808e08049b501dec8802a0596ac001a951be00018181d50006c7b9c080030705418000c0c48a00046080013310ab74800608005e7004608801e25148400061542c000540668e80006080933b001adc819a08064c9000568807c080050300432081280808fb3002b1082c4080564d0006c8801e0b83b4004803a01c001c0802047008ed4801e081ca8000601c98c010e08089d10004e0816a4e3f7c00ea080438d0007e8816e08492d3000104809a03edd8000808d7e0700005880120802e93008f0c800a08008c3001fe0806c0804e17005b98801a0800e3500119c804c080887b000744808a0800eb1162eb88014,
  0x819dab00029480180a8653500000c80240c6d2c00661b7e60004408238eb0004d880580801319036a688036080051503ee74802a08e0435000018803008015251469588134080002516b160805a08148af0001cc8004080560b000e6480300f009c003c1dfd0c000c080023908f49c804208006a100a9b0801837d40000060800095080043f045aed000c08a6111000024803008015b501638c803608059f5004d70800e0800f470038fc803c0f235c007008011fb1c05fc800c1036ec0020083c52f000074804c0452f4008a286cc800aa08154d3000ddc804607312800c8080226703bed8803408994000720800517016554818e08000651a23c083f02552600120728f60000401dc880084080f9250005d0804e0800757067794808401eb4c00b0080348b0007e48036083853f0001a0800a0800a135a1efc80bc4e17b400ee080264b01cae8808c0f78a0002808007d3758eb08044c2afc80034,
  0x8002830d5eac80060806d7b00381080360802627000d8c80140e04f40034086d9ab00015c8042020850000e0801b3709f46c80280800aab763c8c807421f5d4000a3bdeb8001e4aed7c0096080004910000c1058f2100360800ffb01f79481d4080157f01260c808ad6bac8060601b4d4001a10002f5007b28803602f234003a0806ca9003138800e08007450080bc8036865c70000408016390020e88038136e0800c4720a500032070c6c00580810843001ddc80260405b00018080013d080015100c70100060801517000ab4801c08001fd12fd448014080118d001354800a02bf80000c0803c17006e28800891c52800ba01d80c00ba8eb110022008005ab03c1b0806208148d50001848060080f5b10034dc80ae08052190012b0842631ddec0306080179b0042088040080147539b7a880060800ae508dd44801808016bd004f14804203a218000208000d302bd54800c08119e70000d4801c,
  0x8001f3068bc8801e0828c4b0003fc80081139e4000408be65d00002480082de27c0030ba9824000608079070005488088391cc8003069190800b0ac3468008a0912c40064081e84b00009c849457fac4042a080026b5816a0801808008ad320df08044ce38d800120804b43006dc480b4bf01bc000a08d344500007880125e3f5c003c73c4dc0006082f36b000060801e08000434c6ac480300243fc00020804a570419808018055e70001e59d394007862312c003649f928001095d5e8000c08011a70016808050080043f036920800412ad280038b1302804b00a6bf803c00802a5500c3c8801e0803d1f00409c8040080352d001224809e0830f0d000070800c1035f8001c0705c0002a1e944400541d0094002c080038b1a884c801e08041210148d0801e9d45ac00a6195948002c7919f0000a,
  0x827ed70004b08032080009508000c124377d00040800641004974801e081484f0002b8801a07bb9c000a0800241323ca081f2059cc4034408030cb007a5c80723f6410002a080e7e900080c801e0800653108380800c2998b8001608091f10003e480780931a7100000c80141c59f4001008000fb02ccf4803008000b3080014b02031d01940828463000824817808000e3080028101379501320800ae5020c58800e08046010208f4808e0202b0001e051cfc001402f8dc00462fee00003e0800af1001984802a079ab000100801bd71c10108032080035f03d84c8090083674b0001848150080079dc512b4802a1a67080012080368b00f5b4803c08054c5003c148004026e74004a06a120004c08020b90017588014080f0c500056080ba08016cf00ea4c810608028d90a2a20845c52fde800f208004eb1284148058080051b0031d4800c02333400260801d2303b6b080220800c119ca0d480260555a000360817a1d000524802e,
  0x47f41c0094080107b0206348008080042d0484c480e8626e5c002a0dafb800200a8b6bb000008801008054350019c880260906ac008e2d6f90007a045104017e080024b0329a0800e080031d0775f4846c08058df00102c809e1cf5b0015070ad100058b303a0003e479ef400040808acd0109a4803e0801d63000820801c2fa978004a084f3b10003bc8052a87a10000608307ab00021c80961957f8008a1769dc00420837c69000060807408000591ede58807c0768c0011c081d1970005d88124080048b23604080e008000b3017300815c0806917007a38804e49168c00588b34c4002008bb55500008c803a16f818004a08010fd07460c8214083131b0004bc80960800329c20ca0811408ba2270000788014080161b004790800c0a2778002a4a20b4006c0801583002264813224f668026208167cb00287480020800869cfb2a080160fd0140012,
  0x8000c103258080180800a7505bc50801a09fb9c002a082ca801862d32b40118080622100099c804a087d2c90000b880782c68a801840800175537c008024080138b006948802c0889647000020803c830a080064ba1ce0003208078a1000d9480c4bef05c01740802333016a9480fc053a6c02fa0404a00008082c4d1000070803c08120df00102880700800269024fd880080ef438001202cf740012a10420002808f239900003081f40f9ef80018248f08001c08002593057008020081caff0001c080060800bf5096dc480180e32b4000c080de7d0001dc801c045e940042080145900435080180801a2d07fc8081b001f3e0015e080115900188c8144022264017e08001d308003770230a1021e08011051412e48030080157f0096dc801c0800af1006a14806e0800b030089508022081b211001b5480440462bc0058079efc0024080165504bcb480aa053af80012,
  0xba99000360800fe9007e3c804e08010bb0074b8808a0800175009f6c804a0810c03000160806c085d757000028800c0800053098ef080463e898c0026080406d0372088012080048b0031fc804c080169707b21c8012080230b00988880c6037d340080021d8402a402becc00620803497002560801c080110b00cdc880320808c53000b2c80041656b4001a080006108002e302fa5900dc0800fb53aeb70803e9bacec0120612434003a0807b710008a084b617375400260b48d1300000880060511dc004808000ad080017b025c25003415c684002608000a708001191de4a9001e0801e2505b52c801e02c060002808018df0011d0800c080e1d1004d888014080b215004310802a080031d042814802408040870012ac801e080156704323880660808d91001e7c803a08028ed000618807a09c5ec500001c808a08002a1007df080d2081c049000794817ec03d50010a3f65e40048069334001c08235c700014480380c34ac0022,
  0x8147dd0027fc806e0802e790079d8805a0801df50019ac81e403b6940048aaaf3c001ec6ad4000f008000711d42a0803c0800b1b002d78805c438c100048080c197003c2080180800bfb0f98f080160800d8719968c8026080016f22a278805ead11a4015022dc1c00f202cf380288aad878009c98f33000c6067b1c00960801a7d009c288016080b9a70019748092080083f003db8800a0c213c002a0800edb186a8080660d554c00086e084c001605b218001a23ba540112080e98f0003608024080150b20c9e8800291fb94004608009ad581bf88006080582d00cdd480860800115a1b75080480825fcf000f20806a085986d00003c801405a3ac001c054a8c00c00d55ac002a0800d4f0059588102082ae6b00012c803e045a58003a08006fbb57e4480e609c7e8031608016190f380483b026632c001208000a71aca88802e081458b00018c801e,
  0x803be100173c805808002a1059d84800c080e90f000354801a06ee880012080040707246c80d207c7f0027628145c000c0800337c718ac803608a6e000220800e9502cc34801808050fb017064809c08005770239f48020080070901c5d480180809e270001dc8030080474b004874804e0800527037d98805e283cbc00187452cc0018080030500b5d4803c0804bdd02d6fc801a080079d00f700807c0800b7b00d75880b408000f105a66081a618740c02400800e8f030ee481a40809e2d005ec4801c08000f10728348042d5e430001408026cb00cae8802806e83800540803a2b001230807a1653640058080696501ec3c83da236e48002e08000b508002570c1e6d002a083e6bf0001f88060c94008001a0800685079384804020f0ac00060813a59001de88006038784004408013df0e1fd4800cd322b400520800419005808821898b65800060322dc004c22cf2c0066080733d006348802a,
  0x8012710f61c880842e95c0004213e084011a08000c1b14ae88006080166d011b148020169b440046080ea190004b0816808006d97bd4a081020800119d80e7c828a17a338014216605c002c2c902c00280b4cb400383aabc400520460f80008026bd8003488d6100006080982900018c805608001330171088030054fb801cc0800a21093ba0801a08108a7000124802a3535b8001220003c0018420f4c00582d594c00360801b730118688006093566b00003c80a40813af500019c803608145c90018c88072160714028c0a101c002c612b5c00b89d9e6c006e080ef9500015880e80802e190012a880c608001eb0432548152081a353000e38803008295610008d880042cb1a00030080008308001250af141003c08003ad017868806e08058150013c4802808000613a9134800e08000c5046880806096b2c002264868f4038c08003010288148024,
  0x82a5ed0001b4816c01dafc00420805387019980809c08003b9bf67d880021a272400062d4618004003a0c80078080c0b50007688006080100f000ef4800601c17000141f1618001213730c0046080028308002f902d799006e1b7e04001c0f5ab4007a7f5310018408001751819388008144388002802998800183d45980078080f341006768803c0808dad00051080120801d71007b0c803e0800e5704873080242062d800f4080177b0024008140080028d080059900ec81020465d8c804ec081e5890009e08036080ac4001003f9cc000c3da8740030081b89300017480180826db50001d480246d3f5c005a4813b0007e374f640012061d7000260802a6b006c3480160800c0b06d548800298d55c00040ef274001a0804bdf005f9880d86da858001c05d3f00068085a5c900016080941f4d480116048fac0022,
  0x801bd701588080e25eeffc00aa0caf5800360303ec009a1aac18009208019a90008ec8178b0d4d4003c080015d19fbcc800853ccec003c0baf1c007c23b404009c08001a306a9a482be0800d2b37ea3880a2080199718779480fc633fb4002c0fc4640072115d30000a08000c70800779016fd5003e08081590004008108080249b00b410811217b794001a0800c831edd48804c0817a5300030080ce080a985001ff4804801b59c00ac498fe400bc0801d6300532480fc08004ff0219ec80cc0800e1d04b3f4829e0800e5d0085f8804296318c001a0804a45034a808022080016f0b4a5c804e0dfc20000608e38f1000024801a1143a0001e082eff30001e480f0080d3930064ac808808000d31003ec8096082ccbf00007880180841459000108804a021f040016080715901afb8802a08000670422f4800891648c009a98bf8000b008085b7003ca0849e06f1640084,
  0x2000007397e3c8006080058f0079208054301968003008008a502e608801e08008e10056f480bc0800a7b03899c8004080125f38766c80b008029870018dc80360b731000a6081675d0000fc85a0081ff2b00096c816208003a100d2c0804e080195b014dfc8062081a7f500022080a008000b3c94da081048b475800247c7650000609f401b000014802a04cb70001c080002f0bbff8805c0800acf74ee80801e08015c50d81cc802a411a300006a432c40048080377f00c844802808000e509f96c805a02799000381544200016173d24000e567d480082a32894001a08000350d3ea0801e2d238c00340800e7519a9dc80600a3a7c010e0808e910002a080c211faec02a601da10028e0800fd100acb4802e06d5d8001808000c508001190fd1b900740802345080480805a026b24005e08002f504f2f0801208b44eb00009c8008080089f028514802a08017a50c38d880160717cc006e,
  0x80033510ede0801a0820af1000514801644814000d202f2bc00e4049aac00500800b5711998c8328080048b0644f4c216041658005c030880001e238b0400300800fa7001db4808a0800dbd30c37081ba1ef5ac01be03e360001608023510013ec8002946f90005a086970f00018480240800af10015748066a8603800640804255033360800219e634001c189084001e080016f140028802c0801a2d0100708060048490003a08051110004a480540801f910059f480020802065019630804c4fada800c603927c0066080008b7f4b8080020fbce40348089dc7300003480e80802a1300078c80967278f00054080c739000408803e290edc0414143abc00f605f8480018080004908003fb094bc900040805bf3003a808024623898000633d2540030b7a0440014080025f03f49c8048139624000a0be5000002210c340028,
  0x800e3b0138c480160801087006ae0803608011d10164c4801a1264c000fa215ebc00260877a31000080808e0800dfd08901c8032080092b0f640080188aeff000fa01b8ac000e09c140007e08003b301460c80280800bcb00b9948224a132dc003a092b080078038fb8004a047c8c0012080247900b4d0801c08085fd0014288026080014b0a7c2c80967e116000660804d3300215c8022085ef00050c8c3b0005e09f7ec00561051e80018034358001e0828af3000bbc805208002dd09a5d88026339ff4037e080a057003d70824a080a0b50008c480183df854001e0801c2d0950d080801795d002b20964c40156098bcef000020802e08002f5017fdc800c080982f0077c4801e23bd10000c0f1758001a0801b9d0014248022039720000c08035410379f8806e071c5400100802a73005d0c8008057cd400040e0b44002a,
  0x1dd184031e0cad4804da080004311f47c80660812ea7000c9880100806fd7001128802a035994000e136658000a2995d40018080009d080013d01c4ad002a6ed5700002231d6c003a080122918f858804a02f43400be0fded8001808006fdab751880420b21dc00240803cdd006aa4801e080001d509b50805408bb50b000018801acc9a0c0066630b98000c03ebd00012059c5c003401ce24003208ac4000e45702a8025008a0b23000018806c08024b5009300801a0801e010037848052080013d29a6a8824c080017518a89081fa5cdc7c01480804dc900095481504ebd3c003808000b5023a94803a0343f80006080060755902c802c4b925c002a9c935000180800c117b76a0801e08333bb00072480ac081396f0005dc80c8080009701a3248078ae60dc001e080d855001db0825c084ef8b0002b8800607ce84002608024fb0011c0805a,
  0x800419012d4884843723c001024545cc001e080713301278080440809bc5000848803c1821800028080033d14c6708048306360000208009f5106894801808013f31387848048080038f00808480120ad0f8002a42142c0072089380002408016ed000c088004082090f00027080c20776bc0042318ec8003c08149530001d0802e0800b7b00263480120f7d70004208121570003548036080080f011f40803202563c005a01c378004608001b1803c7c809c3d46c404e808005572b1aec80d0046134006608002571730b88044080019920c7a0801864d7100006d6a924006008cd56700005c80041d7d14003ed1bfa0005808005c9002d9081380800c31001e0080440cb858007c0800233186180809626211c0080084dbdf00008c8084037afc00a20806e29003988800a229b54003008000e90a1ebc8038081fd6b00007480180804c1b0437848030,
  0x2238840008080139f11bf848084081774f00023c80480800c9d009c748042086d1bd000028803c080062f0327d0800408018c7003a38802408000b3cbb560800c3fcdc80008080e2f30004d88022080031302811c801e098b4a9000018807e0b41a4000e08058f10292a0816e358b440022080637700dbc0807e080553900030c806208001d3010c00800cb532b80016bd9924035c08016eb00787c831e01c868010c0800821b892908006d1481c004e2766480012080094f02b6ec8050255094006620e7080042080010118c0d480481d8774003002c104000a08045ef01f4d0801e20f4b4002c080149908c02c8006080074f5fe9f080480800eed436fc0800408088a50001c880240808d91008610800813406000dca041180066080007f08000a7022a4d0050b546cc0046080457f002a30807239197400782626440080080122900b45c8076080fdc90000f0812003441001f4,
  0x8004cd0cadb880660851d0300036c820c797e84010e07b928007c0801bd909f4e0833c079ab8021c080138700b310806808002f911afe0803c0808a1900a628802218462c0024080043f2f3634805a1a25d800680800f47006e688006082e0150003448010c4278c008a080007f08cf58801ebc48ac003e080048b01a4a0802225d10c0050033364007c23d89400320b2f60000c1e83180022025b9c0042080034708004a9008e8100680812f910004308054673a38004c56c49000da020d5c004221bea8034e080326300adec80ba08012410c7718849c0803145000690802a08039eb0372fc803c080281f00485480600800257162774807a0800a990158b0801c038208004a0802f4b00ae1c802e080276d03127880060800047080032b0520750068080a6f100082c800c92633c0046080826f0008e8804a09e8dc00040b192400746c0724003a08826bb000030801e,
  0x2c6e0002a2e85d400040801393264b1c80380803fd300097c806a08000c5049d4080960804b0b03852c80ae1b6cd80090038688001a176d74004c02529c014a08023f9005b6880866b0474007608003370479408014877b880048080063d0047d880c408003b9040b00803e057334000c9aa99c003a9303a8000808002932546a88004080017f080027700ff610026080501b001cdc8268045f5401500802fa501de4482ba0a0095700001080e202c82c000612b5e000060215ac0014ac8f8c000c082ec4b0000c48012bf0f90005a080771b01511c803a080004309955880605273b8003208048f700833c805407b454000c0800e5d007c9c80b40835f9b0003d4802a08644d1000038806c0801843002cb0803a082963300033c80060d5ab00044080517101a72880160c49d400120821e290000a88060171e28000216eeb4005a0800bfb019a008034,
  0x2d773c017a08040bd0015688166082ff230001d480563635200024080ae8f00458880460800eb702d8ac80308a2e44003608761f50000c080420318fc000608009fd0023108024080348b0092b880260c98bc00c008014d50bd7cc8244080041918cfcc800c16a73c00960805fe3000b10801408008ef001fd880424f62a400186a5d0c00760801d9f0063d8823408229c9000de081be322d3c008a0307300034dc273801108b3a48001c96ab90000e080217304a744809a08001615556008086a94a4c0016665ad8003c080210d00141080140803f910060c8801c04f890009e080018d009f74820a0dbc2000060803eb9003754806a0802e9700ffc0803cce7c4800aa080a3090001ac804605c0e800360804357005994802a080020b0d64e8806e080373f0107d480c60800191080047f022e41009a08017271826dc813208fe0230000488318080d6030047b880da080029519330c8072,
  0x6522b400c003b1e402b808160b10024fc807e0803b53003690808c01e3c8004e08008a5002f24806c661994004e719758001808097930030c8804c137fa000320800d6900c8ec80de08001f798fbc08028080156510db50800205fe540016371340000e0800df3014164807e0800b1b71ce4881c8049138003a08001a519491c8048080189b014c9483560312e8004c0805aa3001770802c0a89eb3000008803c0800d8b00688080b20aeb94024c080082700567c811a15fd500062080914f00b1bc807008402400500804ccd000e14802408011390c032c801608001371e9fd8804e03524400601967f40026080007108000950db8b1001ea50a4c004e037f780058087cd8005014e0a8000a074c4c006850578c00ba0800a63799570803c08018ad008038802a0800a610dd414803608016f9005e2880dc02808000a40a55a8029a0800ddb022504815c,
  0x8002510093e0805a759974000612aca000c653236400ac46ee3402be2f2e00005c41c8e800060802089006c348036080541300419080180800047080007f060da1003c0800bc3013528801636b334001e03ffc0006c080224f00220880baa9896c008a080349d08c220801ac2172400640802f7d00c504803201a30000060603d40004080050b01418480b608005b3004d808282080c7310025f480c00800edb00444481120800665009a688024080048100df5080060c26dc000c0800e4b3ff63c805c08016550023248252082d289000170838e1cfefc001a1111c00042232bac009a080078da4cf88801e0da61c000e3b0950002a0800a130049ac800446f3bc00121d25f00026080299b00760c801c29918401da602c88008c18cfa0012aa55eec00020807e6b01730880820654fc00420802047001800800e080c1090037848094,
  0xdd553c004808001a301bc9c80f8080dfa3002024806a9c2f400078080028d0324f0804a0ebd3c014e08073810002a0835a17f19c005c08c6d8d00002c801001f65c0002557cb00046080016101287c800208000df1294008028397c50000808001bb0730a0803cbb3078007608002ef09d62c80860802ce903a8b0800608002410067dc80241fd17c004202802801ae05efec039c08039a703330c80440800ac1822ebc804608005575afe7080140800b11002128803c080092b003cd0801222fa240054080f28100142c800608005bf370078802a0800283043804801c08002230e298c817a2fb248021802b37800545a652000640800823079ae8802a24d70400260efb480060374168000a080648d001344805a08002f900f930800e35a02c0028d05b34003e3483e8056e178af400147a074c00160802afb0130988032582704002a,
  0x80060d529020802a080022d080040f00fa15001e0818467001770800c0811a1f000558813208000d302a8c4809c8b593c01be0805209002da0811a0800d13015cbc82583ce0e40028604674001a020618001003214800180d2b8800420800833003aa480240806ae100e754802a08754ab0000a8801a6b8c8400463da958007249863c0020266c7400060812faf0000c8805e080e85100095480120800dfd0b4468800608036230007a480960800cb900144080240807b5f0003a8814a080122304f23c80aa0801c991142f080cc089802d000088813801d76802880801b05020528802208060ad001b0c801e01a088005a0801d39000bac8024080006b08002e303c9e500b00835cd10002ec811208403450001f8802c080009d0174e0800a0d6e2400380802ec101af148052080006bd841b8811c0800eb10827c0807e0801ead00143c80fc08cc24021a080008906b1488030102738003201df440018081d28500022c8088,
  0x1fb440078604a8c003608083ff001a60809c0800053080071f04a129001608005cf00e96480c82ceb7c00100a4d3c000e080020b01c210806608068110014a4809c08000e508004fd03bac5007648f540002a0800233a9338c81ac1d4a2402ca080019100bf0081960cd86c000c1e576c0020080254b000c048006098909700001080100802965003330803c080055d3b90b8810458973001c20c619401000800067080030502798500aa08002591939588018051758002e0800af102547c801808051df000cb480a804620c0062080045d01f92880340800fe95da2c080666d481402f608001d382cca8801c08001850685b0802a0813f3f002ff4803e3a3f0000300818bef0001608028bd3db00056081f46f0002748046a975f800e09b4b380064080044500dbf0815231865c013810bafc01140801ee300137c800608045af001238801e957b5c005406860c00700800959002f948012,
  0x804f1900064c800a080051130bbe08036306aa4003826ee1c0042231e00004e2ff73400040894e400d20801183008d48800203838c007c62b1340032414a2801c6970cbc010a177068010830fd5804600864a810000d8801202a7ec0012080f82100426080243a2f4800540800b3f00d710805c0ed418000c08012470162a0801c638aa8000e0d061c002202566800200800cf701790880281869d8002c08173b10004a080d8472070010208005b3067d74802a080015108001e7084d79000a08012400c208025f700cac080100803a27033ae080fc03253802d008005290923b88516080340f0090e480321bc4b800280800f4300d128802c080035fd1e630805e0517740014080357b026e0c801097da84002a1ebb08001477d71000463082d4006825a09c000a4850a000563a06c4003c,
  0xb32d000d20818b930016ac84026339580016080df9900012c82c6462df0003a12d944002c02a95c0006080089b0047d88034049c50002a181d4c00120802d7102cbc88008080059310b5d8802201c11c00020800bb7005260800408a1ffb000018801806bc58000603d104005408002ef28d04c80963c538800ec95a1700016a07a6c008a0800dab008a90805a080292100d0bc80200800f7f019654800c08077b9000d4c804c08004d501b84c80420803ea1001c3880e6081188100288480300800bcb00e824806a0802cdb0878288018080edf5000eb8801e080334100447c835c0812bd500093480b204f380001818000118e9410803c6cc3a800d202352c04c80801db707ea4480781186d4000c08029bf0733d480260fcd90000c044318001c08007cd0f2a008006084256b00006c80263344c8006c081357d000cd0801808012310017e080240800ae50061588072,
  0x3f5d4c001205474000540c080800540800fad221e7080520800a9700ec7c808020a95c002208051c102b3f880144d6060004e08263cb000ab480c6035c98001e666fa4001e08007bb007040803625d31400300548bc00120934f00010189c30002c08031db00d5b880fa08005cf3eb98c81aa0d4f7003c00800313139fb08162037c5c00501a587c00660806c97003520805434df380036080179b007d74800633d8400012263ce400ba0801337007a48802206ab540038083dafb0001e4801802a64400c00852b2b000194801e0f3f2800460802077059ae4802c0c2094f000004806008000a302f5dc8010090b71900003c800808754fd00004480040800511419a6c806c08006cd3ce22c80bc08cc14500004c800408001af3d914c8030a5936c00860806ac10011688042084a38d0002e4801c0810ed90031a48020080020900961480460804a89002ee08188,
  0x81c1b700012880360800161015f8c80be082c96f0001b081d4082328d000168803216736c00a025cefc00480253a4003c0800f6b002154814606c950001e080021d013b7c80d60ded3800ec8796b001a4876968021c095a145000010804c0803857052158802c63e8a0002a080073700265c801c06d2e4000e0802d9d04f3e8801c10000050800017bb5d81403c08005f300bfb8801408034c90055a08096085fe690001cc801608000fb30f82880320808e6900075480340800301d02f24803c1a718c001a080009d07819080160f4f440014081a9bf00160481660805a9500771080ea0876fc02160800aab00db90800210000259b6504800a082c6c5000438808a08000fb080033705130d053408065f30008ac80120930ad7000018807e0800509007c44806c08003b903695480120800a8500e4c08026084e04f0000bc807227edd000060828ad100010c805a0c05f0001808002ef0315e0800ca63a0800060803191015d9c800c,
  0x80025900ff50806408006ad0070f8801202e674002c0801c2b027b8483f009f069d0000148022751c680042043b0c009e083d0bb000068805e110fc4021008002b3013e8480f8a4196400a00803d8501281c80722667a801e009c438007408005a76dfc30800408021f5047328801475c44000342291e8000808002510231f88006080026b2c816c802a0804ab100a078801803e2780036080046949b88c806008071ef0003c480b80800089026004830c1a2b0c005c0800a9900d4e480460803e2302184080360805701002d84803208013c301019081f20800373567d0c826a0804771000fc8803674f6740018080028d06ada4802e020dc0013a0874b310000a48064a0e03c007408003ad040f1c8004080ae23000c3c800c0801e170026348018080052900b814800608344710003c080180804dd703f330803601d43c00060822ab7000d388012080f52900060c804e08003370170e88032022a24004e,
  0x8000df0800445030321035a08f4bc000a36c6a8000c08000b5080025901584100440800841018bc88004088b41700009080360801a4d1212fc801a08004273a2df0803c125ed8002e8ee234001802a024006c0a00c3500000c800c2f65bc000608000613e71508030080637d00bd30806607f92c00f80a24840286498c7801f4080258d0200008010036060001e080327b00bff480506899e400480800ffd16d7ec801e0241480082080112700252c80020805d4100275080361e01e4008871292c007e081d08005408002b300b3d080b4080283100178880e04b1d0801a8080856f0028988024080756b0138908006136dc400260c9db8003c08457af000080801e08029a101a4948034113cf40042b8c428003c080006d06ebe080aa733264011201cba800ba08055b70004ec80680800955865bac800608001a308002690755a900480800517004a9880300802cef016288803c,
  0x639c7800084070380024110570004e08002590e396c805808008db004ca48014080153700599c803a4fb918006e189724000a0800c0b37d44880060800593028cd48030083c8d50003cc803807a5540010080025f08003f1008b150122051fc800b20b1294008a0a8840008401f7b8001a080215b0284fc805a0802429002770802e080061f006684800e080570b001cd8805e0bbd0405c609457000040595c800148bec2000120802c2f01288480d00802cad03aaac809808a5a010000a4803a036498000e09dc6c010801db4c01060800335021fc080a81667d0001a08025270006d480068deff0003a080065b0087fc804a0800db7281708804e080010d08001910ca1d5000431a1fc00260800b1b0019b8804608020e30bf13c8032080bae3006c38804c1af7f00056105ebc002e0814b490001688054080033b033f00812608039bb00428480181717140032,
  0xc01e4f000004802e049008003c08008bd0031e0802a0800517009204800c080615b0022a4812e08549af0001288088239088000e03f8bc0018307c4c0028285c240020082379700008c801e1d8850007c2d4368001e085e10900014481ac080017527ff64812a080538100069081c41713e8015c042d10021008002cf1ea25082040b391e7000008800408043270007e0804204f6bc007208091330007988002023dac00280842d6d00003c804e0806155001a888024080228502fe808074080094910e938802a080cc1d00094480600805975000fc48028080024b021e64809008001b1122a54801e0800a2109fe58805c08089ff0010a08136063a44001e0265c800300808eeb001ff8801408009a30019108012080227f00152c802a08f42804861a802404920805dd70034a8801c081a8850002708018057f60006e63d064003453b6d4005608049e70045b08004080122901a8f88060,
  0x683c4007a0800301d44d888066089338300004480242f1f2c004805682400d20802c5705573080640800d3d04d7d88078080038f00ead88386080035b5e62f4801205c64800120800bdd2a121c800648065800960a1fb4007e08002830f3250805a08f72e90000148022038d780078631cc8006c08003370bbef0814c080033b11ebc880f6053bc400be08013df00843080b60810d1b0011cc804c14df3c00ea0800b57017e988014b35c7000700800053080028703f8d1000e0812acd00020c800c0800fd1086894801c0800b5100573c802438dbc400124267f80048070c6800540a9e6000487a9a9000260800925cf6b3c80ac08004450111848086080038f13ee2082440803f3b02f1a88086351d9c0018080dd9b00097c80ac08001c9015b7c809604c4b802247ae8d0005215c6b40018081bacf000174803232ab38000c080007108002c50634c1005a080b827001b1c81ec,
  0x64dce8001208003291b156c80b6b61ab805860800ce50ea3cc800c060d7400360802b6f032dd8800e0314cc008205fd78007408006f705660080400829c2300018080249a97e800380800265908dc8804e0802b4b000c4c801874decc00520800577026838804a4398ac001808006fb007a9c806c0974925000014803a0800b5d00c168805c13399000040806737000678803884ef18007008c987b000018804e090facb00003c804e0800aa90522008006080963100d3748054080adff001d1c807a0808041009178803c25fc6000a00800e9b1496a081bc0dfb4802ba0801d7d0173bc80480801c55001f6c800a08002cf0763b080080800527002f0080d20801a05001cb4801c0b069400120c39000056080043f1a740c822c0410dc01f88c0afc0006080003b080013904ce01000e69dedc0046080155f1ccb78801808029470ca3f88020ad46e8008e09f48ab00000c800c2a07a40054,
  0x85b8eb0000f48006100f180030227168001608545ed00012c801e080004708000590a05f10014194d58000a2dc2c4005437e95400361a9940001a46a13401000800be95d933c806e0802593021c50805208001c90800257007fd5006e0809805008bd080101040d00014080119b0104a8802407b860000608009230a06f4804008011c330822c827e080374500ba88812a0802b69014b2c80800206b4005411e514013c0803b1102834483da0809c65004cd080240be7f800280cf918001e080017546b05480442c1e0c01420802ba90a2210801e082085100012c801408027af0dc924801e0800067029b308012082daf70000a4800a080007105cd188036088947300011480020801471003d78805408993a10000e080c4091ba8000e080064d0031fc800c0818edb00024480480800a6f0e4a7c80640d7f3400440814f15000a64810e0800bcb6f501881428efbb400420586e0001e1f11b4007e,
  0xb5b69400be7391b800c819c08800a6080ac150078fc800c312fcc006817584400180809ce300299c81900800989001ac480180415d4007e080a4ff00c1c8802a080046322f9d480620800119044d108034080067fcf5508802c3e93900024051fb8002a080050b0050748012083569f0000508064080051b0039a8804e08083530163d4803649ff80003201f66400240c40dc075a08083b10001e0800e0931b4001808051a300514480d608002e306fa988038b194e80006080315d00069480d60801c1302f400809035d1e00048080023b00f150805009e690001c128358000c84a7a000140b61ae70000088040080028d007578800c2000003ddf860803601f4c4005a082571b00048080260804e91000494801202143000460801d7b01604480c20816105000700801c08019b50061c8826417b8000330aa29e0017008fec0016c6d0a280002,
  0xabe7d500000c80080801633001f34804e08009eb562ac0808e021f3c00026cb8a0002808013af003ff08008993ac0006608002b397fbdc8036245948007e080682d00829c802e08009e33934b0812614abc4000e5cff98000c080698900fb90800a0807e9b009aec807201ab68003c2c454000445b26b80034025230015826daa0013208187b70001648204080159b01807481a8080040f0c2f34814a0800f670116d0803808024430042e080580801a23020b50804204548c00ba08005e70cd578801e0807d4d002db4801409754a1000014808e08001a3044028806008023bf000b58808608002592f393c80a00b1d74000249cad8003c14c630003608002d7081ee4807011943c006e08de1db000028800c29849000dc0e4f78004e0801d3900ede4813e080033b013260842803e450001208008233383e4803c0804e8b00067c80300801607000e0c80100a3c3b100000c8008,
  0x1dd6340004080fdc005008005a741b58c807231428803c4080010f07c9b0808a232bfc00782703e4005c080e7fb0006ac803a080083f006720820008053f30201e081f0263ac001380803835000a5080440888e8f000068800c31493000645616480002047d5c002808005771f3c5c80080804b7700206c808e0812c2f000f18801e7dceec002607472000520a2504000805f62c006c1a46ac00520801d23004290800e080c4cf00809c80220f783000020805551007ae480128f5ad80096080159707409c80220800623002598808a080026b9ab6cc80f008559c700003c84440805e9f000bdc803c08007e1014ebc83442c7d7c002ad64458000c9d2230000a09a9a400327f653800340d6cb0000e0805b4b000574800a080021d00c0c080500801d7506dbe080780800bb70024d080ba08000a731a774800402c5d4001a0803b1b00e300800a,
  0x73f0f0001e08026ef040c04802a01f8a0004c0808e69000a6880325928ac000608a6c8002e08dbe4100003c807a02b918002e08060bf0025d4807406a2a400884cf7ac01ca080015d0fd9a0801e08021850c32fc84ba080002f16ca7080de0803c6b0008ac804e08001bb0c4a58802a0801877029acc800208000950509c0801c08002b30800373007ff9003c122af000260833065000524800a8c08b0000605f3040024080127100738c80d2080010f080059f01cbd9002042af7800102f78b8002a0801fff08424c8078080802300c3b4808629b1a800544850e000840d61c800126e654c000a058320002008002570898a08162428bfc0112096ec7900001880c21b7954004e1b659800485c9c18002a5e570c001c037314006c084440500003c80081071a400ca608c40000c2819b8002a09dee400140802c8700136c8024,
  0x3e2cd8009c084fc55000040806a5d4014000e054cb000040fdb48003e0fe8dc00a80818c170000d4821acfc58800545d88e000aa08b86402e00595ec00861cec80001c0804ecd02d5b880380846f21000178802407f9d0003c08036f70008a88060080006b08d0b88058141d0800362a111c001e080040f18b700800808002a5017ed0806c082acc70001a8801604610400c20809ebd003118802e0800d0101c85480120a3b480042080a0f30060b4803008022f700df448294080001d08002bd0b0a25006e04af0000c60801147002a1c801e08029f3021ef8801208023830010648018080927d00077c800c43a68c010c0a8d5c04340800b933dfb5c801808001c1020b0480481b46cc00220800b9b0d5648805a8a66cc002a023dc0000e080beb10061b4800a08035ef0051f0805408000b5080019106517900b07a57f8008208003470800397005a6d000603eb980104,
  0x8026c900682880800802b27000668802209de71100000c8036021768001e9a0a94016e0800043080027703db01009e3b50fc003008005a700ffdc8414080013700b8ac801008029ed01836c804e080009d080082301848100200256c00028080010d010ef0805408001c100dba880500816f930008d88028125f2800140569300018082cd9d0008008022081345100141c805a080004982d9b88006080141b000b34800208002f98b94a8801c0d4c40005c0e5768023208000fb08002810936e5000608115550002b8806808027ef0006f880060802ba300941c8046080b377000db0801a0802d4d049ec480640802813005acc805a39978001a03f9440004e091a22f00001c802206e520003008003d731ce00802a080184915978c8378089c28f00003c82a20b465ef00000880820cf8940008221524003a080002908005030ac8f100320807bb3001e14809a08002592be798806c03a3800026085146700006480840b069c003a08016f70103388020,
  0x80062f0385ec800802dab40052080064105e63880480a09f80078226f68000608008a500c8dc80080722e4009c747344019e080bb4f0009288066037bf4001e08004eb0800679005c31000a093fd6500003c801e132cc0002a081ba2500063c800215ced800040812779000120804259ae6400540800119059afc80969253c8000623351400600800fa100387c81ee08002e301ace0803608018f50010fc84f23d61f001f841a5e00006080340100130c807e080094f657868801c08128cb000360800c08004270800463007969000caec0f000320689cc000a08001fd007fc8802a08d7a4001a080071f06ac70800a08a8f4004e058b0000240847e6d000138801a4cd18c0072114fa0005408177e900069880a26ed14c000ad9cce000a80800d0f0045f0803628401c003c5cd33c002a08336c700022880600800a1f8f89c8803208001a515bfe48016,
  0x8449930000c08032080007f023a1c8082067ff8004e08005db0815dc801224916800a4062f300076080043f081da480b40a3cbc00200800a7501870c806c06e48c004c95ae64007a01d498003610830400100802027019c448078084b28300038480020800cbb0064588094021b100026080357100656c81265805b801de2c54ac01d00800da32fde2c80880808509000474803608065e3004440806011670000843faf08017cad3f000082c51b04009e080003d048bc080120800b89001e2c803605df500048080045d042520804c0800cb5902928804808058ab003558820a08763610001148042684a200002432694002a0800f29005828800a097c6e300000c8042d5b1f00030080019902bf5080742cbd78001208000c1027544800c083e25d0000bc80b8080087101c53c807e08004cd00cf0080c88fee100198088587900004084e00a52800052,
  0x5ea88008a080056502f25c80663db37805a201ba8400300d1f9c003a08000ad015240802c0808927001a7880602715e800540800c91036700820a0bbaa4007208053470030888034042720001e080aa5d0003fc801e0801d710008e8803008006230027a88002092a83d000014801c0292a4000208014d500566880580573180060082c5ff000288807e08019990d82ac800c08327e300005480122eed2000080804603000590800408046e5000378801a023444007c11411400e608163250012b0821008000b508003f5085071002821e76003141899380046080d495000114808c7b78dc00286965640054080075500843c8062080fc61000118808208002f580a87c802c0800bf5618224802e08197690005a0801e5549ac004844c2ec00123790b00086638eb4000402576400560801bd1002890801008013f9111b1080c00817b310012308012083be8700003c8036,
  0x80023300e044800a34b120008408ab2db000018800808001e70a8e9880ca080009d01b90c800608021f101a6588066080214f068f04820a0800fad00c3a88036059ea400420802ce3022818804402eb50003c0275c800060804ac5000344800608131ed0004408036cff1f4001008085fd002f3480060800f9540cd88801e122fdc001823826c001a0274e8013e084aa4d0000f480160829ec70001e0802c0801e49009ec88012080091d001c9c802e08019a9016d8880b601cf340048080580f000b3c858e092129b000010801808002b30884c080be0800a7b008d6c801a397fd0002e081961f0008ac80da080208909ff8080ba04a53c001e08029ed001f7080640804a0301b168801a08063c50015a480ea4db000001008002bd1667a0803008011632fcb8080066bf19c00360d375800060832bd90000e48026cc11b0007e01f99c001e0de4a8005ecef81400489b7b9400ba,
  0x129e30002e080401b0149c4801e08006a11895e880b612b88404fc082c2c001a080771b00250080280800083043050800608070e500ae9c803201e140007001faa0000c0800dab2ea8c8803008005174e8c88801a080045d08006f1004a6d004016a07c00b661ef3802340802c090010a08006080b249001564801c0f0a44000c080224f032b44804e1ae6c8003e025154000a080088304fb1880260800503072604801c08000e9080030501971d018e080cc8b0060f8814e0817b5d00039c803c84968400020825ce1000220804e9f2fb400284e8cc400f6080017b0b18b8802a08050fb000e4c8054721b3c003c08018550024e480f03e7d5c00380802db30543bc800c041024003a08009eb002b9880800802e3703023880ba0813729001d2c84d20800cb3596ee080380801b4f00b0308012250c64003002498c00484829ec004e080001d0f4240800c0677a8001c0800e95013fb0803e,
  0x2232b8004c080020904a100803c0800a7b004a888044080033b9d9c008004080127300514880240801ec71901d0801a03232c006a0802597087bb8800c08056830005108032041b64001e0806c31002050804805bee000228664b4007444db2c003a0801b730138c0811008e5e1f00002082bc08325630000488032a4b54c00048c10b4000e0857600028080443b0003f080060802e7f01be1c811c0aff7c00703b23a400fe083e900072548b3c01b4105da402e408013270029e48004080d483000f248042080013913b3f08020535430004e080069d06628c8024477d3c00180804561008dc4807c0b5e2400301615d40030080112700abe480060800b6f19612880380bb738001608000ef080022d00f80501d60a61f0028c080349d020ef88012a30dac0014ce063c000601c04000ba080486b00bf248036080010f080022303202100a2a93cc40036,
  0x8018e510a928803e080c13300031c801c08550030000b48026080280700e738802a08002dd00d91c801879513c0022080010d01ad0080a408027b302d2988094080006d5eb0f081400a5550003029c690006a02078400188792c400928d65180112123ce4037206c48001b67f4de40036d85628005010f7f8004c080021da167908098ad3a40000c0801981000ce8808a080b9990079cc8078625124009a4d75d0000e1bee0c00428a8350000a086604000829270c002471165c0006074e58004008019db001c3880de2699f4008616cdb0002e02ac9c002c08003c70090bc806a08005db0b0ec880140801f0d0029e080f008043e100230084f80a22900084080035906ebd8800654db5c008e08006857840208048154830003608095f9000c54801e08192af0000a8828ec275c4003e031cd0003c,
  0x8078d3001f1080880811b370016e0805008a92f700004080240800101073988800a0744b4004e08255050009a8801a08006070132ac80040801ca500156c801803b184000c0802f5101707c8030080762d0026f4807808010bb00f3cc8014080de3d00495480960e39600198082fb3d00005080ea02cdd4000a13bdf8001e08494830001d4809e0812ab70002f085742449c8000c080004f08008e902e951002c026d88003a0800209b01eac800602d5e8000e1e808c0046082da930002108008080152b005780801e4ba834007808265270010048048080048104d8248052087a2000560802dc70028dc803c647ef4001606f39000080805ea50017c0804605b7ac00180800b8db41b248036282e28006e064e5c02bc080059900609c80201aaf040028080062322f4ac808a08020c306eca080500800191011000807008007373bdc608014080042700692880a20809feb00172480520811e2b0006308024,
  0x11f268000e0ec22400060800d87003740805a045d4c02ac08018df0022f485ac080121f00436c800c08018c70a400c801c0464c4000c43fe24007408003590139dc802a083801b000398806c04e6200004080009d01c1b88012aa588400500803b21000e748034080801d0005048042080351d052bd8801e08035b701f1c480065482e0003c080080f3144d8801202e68c008a0548d000080804d590009208016080026b08003df011f1d00121b44d0000201eab4008422f03400ca190a10009c080d745000168803c080016f00a50080140ddd88002a5d1cfc017a056950008208013c3092d2486ba0800c770263e8809e0830d6100024480120805bd50013e88006083224f000124802408008a53f67cc8034080a3f10003b4807e0d0800002a0800e350bafcc800834e3640022481e78001258d16c000e0800f43230ff8800402b95000481bfa800008,
  0xd2d58005801fab800e608008bf0d57dc8004087d2c005624047800cc080002b0800293153a010166080005908000c50696fd00f07a559c0182d596500178089691900006080b0080057700fa0082c808a660f000030801a08894fb0000d4801e0358000040080260f02088080060800fd13075fcc01a0800b6500cdc080400800071028bc0801e080163d00b3648038097da40072080408702d95080de0802a5502f4a4806408002f59cb97c8036020f4000060800f6b06cad480ae2a790800080800199506cd88436080010f01b4a48036080004f080032b07d671006208004eb00a3c4805808022a30817a4806205696800a0259908004a0803feb00188c815401f68c005a080236b082128805a0800061080010711dfe5007e080563f0092e88086081b6350007ac8010080ea4d0000fc80140303ac004c08003f150b5fc800808011d10131d4807608023b1000a508020080011b044810804e080045502932480543ab0ac00040808af500039c807e,
  0x800be10abb6c850e0800ed555ef188008153b18004e08003b96f5b6c803408000e3080013d04263d013408061cd0175fc800c0419e40034080e4eb000ffc806c0794ac0032043520001208019fd00157c805a0806d7f00039880489d220800fa080a6cf004a64803062d6e4000208018d70064608048081342d0000d0806a0829a830001a48072080074f027c7881140800251080033700c5d1001208012d101ca1c800c080269b015d74804414d2a400660447a0000401f5d8003c0ab5a0001208010e7264384800c08018fd001cbc8006028848001e089f27d00003c805a08010b11a6e6880da0802fdb00e0e4805e4890480354080001f08001b720dbd1016e1e59c40258080008b2f1f84822e0b5878002a080004313914c80120802b550023d08050080489b024010800c08001bb080088300b109003c080011b08001af054c41003c459e0800300ac2105000008803408005e7005280800e02e2040030084795d0000a4800c08041bf005fd48012,
  0x1b3c9401060800f310d84f880380a4f68001e01c3dc0018158c8c004208003fd61ddb88016029964002c5cf7dc00462a59580030929aa8009e08a37c0034080006d0800083114265008033bef4001808b37cd00004c800a0281100036080383307868480781f2c9c00200c3f6400c012f61c0066142448002e0815443000f3c801808013d901cf14804a4341b800220582e40032057f40004c08000c104aa7888a2049844006a08000c131599080180fc7e000185079300014466d18001603da4c00126a40e8006e080eef10006bc802e03ab0000960f40d400746425b4004e02e150000a2f1a74003e0800257061640800608046c700049c80283238a4000e032008001e0821b4b00025c80d8080017f91fd5c80660800d81088a30807606e0dc019208053db0004808026,
  0x17d738002008197bd001478801637de74021241fc780070080090701f84880e408028670a365080240312d80036081fcdb00090c80060802b13001710808c08054b301a9d8805208d8b2f00003c800e077cf80012081330f000f5c805205e3b0000e1c1c5c00180802861000bb4804204a30000220805d05002a2480240371c40054080023302931c809205f7c8000c0a31b0003c080022d012188836a0996b8b00000c80120e976002f0020a4002a6021adc00282b0b6c00c60800ddb0061f8806c0fd7400014060c3800161406040030080074f02892c801e080080f3263d08042080346d0756cc8060080332501f11c8014080026b01ad74800c0800977099bfc8030082d817000064803a080188f0902e8800234f9f4002803645c0008082a5e70001648024089405d00001c809601c3a0000a1c8594020c0801a350e0b1c849c0991d401c4,
  0x800c7300ec60800a080f409000144802c0818eb700021480420800aab099230804e0809535000844802a01fa8000460800a63066e648396081dc8000206c70400460814ab3000738804408072b30003b0801e0800d1f00190c80120b01d000463073d4002608014b108f28880183cf6f801ec1de0900180069fd00010641f7000380393a0005a08001e7059434804008005c90190d4802408f3f4000e0802159000a4880541593e000460800b6f5183c4800c0800d851d34cc800e092da0007c08058c1004fc880140817f21000440810808ccc9700007081fc0315d80126084b7c001408892610000bc8004080010d1e4ddc8002030728003607492c00040d9a7c047002e01c006a05d1b0000201db0c001c0800eb7028a64800c0803edb001944803c20567400784fbdbc00122285d00044430fb8001e080202903aa6c8082,
  0x80421901adac80165ea0b800080806845000428802aba93f4009c0805aa3002abc803aaa5e7800060c5e5c002c0806d5d00077c803c08406b700016480640808baf00057c8024039a14006208ab7790000888084be5f20012c1715c8029a13d06c00341aa954001a070d4800221f3104002a08010910130e080081d8c9000820800d3d002604800c1b5c7c006008072190008ac8002314ad0001e0800b5718fea480ac6a658400740252c40232061d1001745595780006088ab1b00003c805c2721340030081392d000334804801a294007010000c5262164801a5c31e00052421fec00060cbcd00024afb9a8002c08000d308e6d081a80800be901b00081141fb31800cc0801ab9057b4081a40802f7d002a78800604c344002c03e4bc006c08001a3120cdc80540c4652d0000048054169e940006,
  0x1282640042ac437800040807b4f002520804203af1400060802581109530806208080a500ab74827c2c4064047408001f34212a48022080118d02c478802408001df1d23e08006080047f0df77c8032c1de100018081c80b00040080281b8130004803e760004e7d1e9400ec3278ec001011b50c000e0816a090004d0803a08010690046bc806608002ef0800313005131003001ebd00048080065b1c86c0800608004ff75c204805a080358d02c880804e0803f3d0031a480240243cc00503b2924007e08004190f7d008016080204d0020f4802425db4400380837f670000ac8064156b4c0014b8250c00a608015f70126608008081ad230004908004315258002408001510f0480811c080175d0f45b8812408000c507d10080140801edd00b918814e07a24401220813b890000b88022669864003e080ade700303880ee06c0cc01a43ae12c02dc075fb40044,
  0x72a30000a0801cf90054cc807e0800107022e008012c53c64000608bc1e50000308036080028796f33c800208b6a3b000020806a03f1ec002a05a018003008001670254b8800222abe4006c0800bc304af7480ac08001a50d7844813208089110060c0801a0b026400580801fe7000f6c803c08186950008c480928b0840000a9757ec004a08006f7191f48801c03b6a0005059d94000660800653072ee480060443a8002a080cad900085c801c080399102796c803c0739bc009809a5c40046080030108003970233e9003008014751f5528811408004d51e67e080620802467062ef482c4452fa402140800cf7010974801a08e818f00005880ac0800713087d2081881161500258080cb59000620804217dc2c008e080005908001391cdf4100080800b151695d080041bc978003cd81dd0003e1d084c000a0800e2f035ee0807e09234c00080801b4100598c8046d0c4b8000e,
  0x80083f00f304802e08022090058c8800608017f5017994804e1316a000020a9e5c001e0800e8f010ae0801c08005db10f6688050687bd8004807f238001e080051b155b1c8030080ba2900020c805a04a458004c205fb0002c080031d0057e8835e08001070184d4817c08025d9015d248078080061f02704c800a080128f000f00803e0a7ffc00fc167e3c00a886557c027c4a7a3400065f38a8000a26b194001858a4fc0066623478008408004259bc2e0801e081c83d00063c807a0800fa1003650800a2cc9c400ea1568880024080775f006240804e0879ecb0000248002080040f0077208022061524001e039ea0006008000e924b9a080240d2ac800141f24300072080023b19cf3c808202d9780062a58924057008000a701c5ec801c080388f00057c802408c5cff000024802a08023ef000c30801808bf20004a0800be135d124801e,
  0xcc916c033a068268005c23d5b0003008000950203f0801c0800aa9046698806008005e70262f8801e08005cb002d54801e08010b1244800805413e55800020800161020f6c8016080275f0005e8817c0803e29050d1081c00ef97001080f9de0002c0b242c5000008807c080009708001cd018db1000c08085a30009a88060080033700d9f8800e0800a9901e9dc802e0800013080023bc684010026080061701fbf4800a47ece0003c587268002c080008902d59080ee0805ed9000384808a2090a0031a080c1490004ac8024453f2c00480800a3d6525d480281baa940002d36480008e083260b00045c801808006650ad45480060800167014598801a09274e90000148040abe0f400b004e9bc000408297a3000084809c080285b00201c80a20801fb50237f083d20801afb002cc480260801d69020de08010080454100378080740887f4300002880302f45c8006627e3a4005401da440064080238f078024802c,
  0x10d664001e0824fbb000780802a080483d02834480de3c5b500014080017b05901880120804a8701384c858e349618002279914c0024081257d0000fc80182a992400060252c000380800287190190800c028d6800340833409000810801e0801591000dec80608afbc403fe81e038001208022db07de24803426a12c00060800a99019d408002c9e7bc000a080010100f6188002080e8510005d480342f136c006204557801000482b8001808d242500004880060800b037939a4800608000650a41908006080028106156c803c08004e10ace54803608018e5001740801e0c011400b4080083fcb4984800e0800b99015580804c04b138010e1d364c00180935ce300000c809201de1801e644bdbc0070036a1400984404ec00460801445013050801e1ee3dc00320c5b300060080028d05dd90807608031b1000504805c0cb8f40108,
  0x80051702568c801404f5a400fc07187c035a0800223080045d0097d900ba137da4003003489400ac080085d79c9d4804e7bdf50000c0878b80044ac3ab00084046fb8013c0800c4173aeb08014080018507be088058096d021000018802408003f50cea3080561214fc000c0806b9500032c80ac4ed23c006008006491d3f948008080023bae22048088093744001a3d9820007c8d724800120801bd702abc4806c080041b043a9480780800f0b04fefc80200800167023e5480883e64fc0156c13e0003e00821b9b0001c0804808011150053b0801e0800d5500608c800611a8c8000a373854003e0a0525f00000881c008055b1000528806e622064001e08000a308000d3475cc1001eb57df400640806f7d00198c809003e3f4003232526800280801cf3019bd880300800d8b0d8168802a272d6c01860800871003b58801e105f6c009204ac680046,
  0x4707c033e0800ceb2a0b20826433090800060b9edc0018080da59000efc802e08013f905790080481ccf500018021e40001ebd477c007e080035b0046c8805008023c50597b8805ebb81440024080d15d000fb4800c080280d00a7c480d2100003bc2fb9880660801a0302df6c80260800acf0a5c70801c8ad428000e08043930003ec802e0800c9500cc60804a082952b000b9c80d20800b150061d8804608000ad0ab5c480380829f4b0000dc800a08003b9151ff880960805d47003d2c800808025930eda54856408001b12943bc805a1abde001540315780048084618d0004388018067d280014028310004e0814f4004c080051b02163c80500800fa10030048126080042d151ab08030cded30000a01cf5c0012029d18005a0805eb700bb74801e18cbe800c00803d37008c28803e080b047000dcc81a20800b9b56047880a44d9d20001c08001cf0538988024080110b007fe0805a,
  0x8007450028188066080bbf90005fc80e2082ceab00025882e4080486b000eb080940813b0b001908800e082db2d0005e48034080028322f71c80080800f4d0012ec806645a9b8006c0800db70021b082f408051230003b880482bd1f8002822f3f8001201dcdc00380802d3b078ca480280802f11000c0c80320ec260001c081f325000c4880480803acd05eff8801a082e525000ab4801208000353a54c0800408003fb746da8807a73c264003c0235e400106872ac000e0805f0000408003f5004818803c080017b08002230161110356080023909c2e4805a0800ef964723080c4a96b48005a08003050f971480381beffc001c2c859c00da08032c901fc4880280801003006978800e085309500004c8054047c2400460873d8006008002598fc5088012044c4c007808005d10034d480380649ac016c080064d43d4b4818e083aaf3000140802a08000ef0c844480162000007282fc0806e0800d013f9a3c80c4,
  0x80808d00809880280818dc90007f8801807ad4800060800067051144800e79a30000188b7b70004809f4c000940801d7d00ee08805c064fa000280801e251527f0802008001df009130800c080158f000dd880301272c800e20800eed0bed4c80c803475c01d83cf4ec000e08001cd026848804c080024b017520803ea7a964001cd67f7c00680801c2d000b24807803575c000a30aff8004a0f18f4002a083802f000050808208004b104b29480d4090ea57000034801208034910033e08018080fb1b0004f080241b24e800720800aed05bd1480100801e4f036a74800c4b9bf4015c21fb4c000830624400840804f630007948018233cd4009085e8bc013c0800107014c7c8102080619d012810810e48aefc002613a3a8001608000c50849e480440350d400be08018df00b65880500800a7b03e918816608075890100448002084441f0002a880c0,
  0x80020bd5db80801c090d959000018802408000b503e4008008a875b0001008003a901c71080020800137051c3481200800cf702cfa4808e01c4d00108081bc35000720803c08026f500a248811408006a31683c0800e46f094003c0d85b4003c082e94004008006fb02061c8002080305b001e50808e295614052a0800d8101d540826202586c002410f5540002238f10005a0808c1d00029c80420ad9c80052a05384000e08006d3002798800a080483104395c804e12cf180056099394001608002930f5af0803e083ca510001e4800a080229f0119a080a204305c00180808a6d0005c4802008021a10068ec8058080c989002cf4800e084f20006008095270003a0802a080cd09006e148016080004308001333d7b21004e0800e7107f404803008156bf0006b480ea0813af3000270850a797acc02be080007f080010101e181000e0800b2d0025ac800c356704007c02e5fc002c08000df18c91c802a,
  0x800aed001e20813c080007f201dc88180b88d08004808023630215b8802675956c008a0354f8000c08000430846e08016080e9ef00018c8060080055d5efe8480620800f6b0111b0800c093ff8000a081da8f00092480780b214c00720800d0f02a810801a080052965af7c807208006a30104a8819e09069c100001c80ba0bd74800be01c3ec002408e883b00003c802601ece8000c0b360005820843d350001cc81209e5f94002210fd280006945cfc00180802033022e9c803c082fb4f0000e480d40347a4006a081df4500025880366ace3c00bc0804fff00307c8010082c0ef000324800ca9f59c008a081191b0005e88066d56f9c002a180fa80002080036d066d0c80ea19af20000a29d8dc006eafbb90002e0f3c6c006008056e7017a8481160666c8023208090b90017ac807208000590da5e080c80803d0304f21081720815c7300333c8056,
  0x80072704c7048134033a0400b80e41bc00fe0800c2f01b61081360806929002004801408e69400483ee1bc00ac0801ce10777b4804e08000a3440ef8805c4f0c60009608391d500013480e2080064d009ff081dc087408700014880b808cc8a5000018800c080055114cc10802009a686f00001080520806cfd00c2648080508ff40016080019100a0208044a47538002a37541c00040800737b31e04802c08031610023ec8184080065b01ac348248083bbcf0003ec80580802af105ee3c80140801aad0009d48046080058f62aca88014099a00000c08032d108670880220801253002d6c8038080035b031b5c8544212214001467a7440048a581940018d34d4c0024084892f0003f480280801c27051c54806206c4e80060080253d03c24880040242a000240ecaa8003660182400060731a0000204324c00222b9ba8005408001af01ec90802c024f38003c,
  0x8004c70cafd08018028a60006c0854e5300006882a4080012552c2c081b00800971012de0804408020c500c998802808181f700046880540c5be00080086bbdb0000a0800c367ac8004208013ff007c7c806a080011b02ddb0805608005f32cf1dc801c08378fd000144800eb37790001c080082771851884c408021e5000d70800a0800d03008b74800c1125b400380801aff02db4480040800a21015f3c80380801bd900d33c80360559d0006408001850e22a880660246540038083ff770004c481b00804d5900c3d480a815421c00c001a87c00d00800a6700201c80120f7bd80032a5833c00040802e2507be34803c546c8400327ab21000a00800eed0b36d0802a0804f490020c4803008045e30072b4811008039a700122c80be0524a0001201a10c0026037870005e0809de7000204804e0800d211533d8811a08198bf0001ec813e4a23f80002080024b0e9a1c804608217130000a8808a,
  0x7f49d40010080006508001a346a58d002608310c300014880421b7604001c08018c702d894802a023808001e08008db00c7d4806c0800455007884802008016330164e4802e08005fb0062e880e00baa78002209932400ae0da418001211d1a4005079d7f400280f5c940044149e3c00045d897c00120800049041eb080181aad80008c08000df1a9b48800a447534002409171c002017495c00343d1f04015e8f99a8044a08059f300769480640537240060083ba4900015c802a080899b008e0880301460280042082071700024c801201c350004e0804b3100111c8062afa03003ea03221c00280e41ec002608003b3685720800a77ad74004211ddc800a457cc80000a084d5cf00006c80140816493000d1c802a1e09b0003408018671526b880066bd84c00060804bdf001710807405b928003c,
  0x3eb38000c080d9ff0008d080140802acd03f0b88060024fb800ca3bd4440012081dae9001b30803c610a58001213f104005031c5340004081495d0013a480420809b45005c8880140800d2d009980803c080e42b0010a88016083e42b00003c804e035940000c08093d700895880961c5e940018083a91500009c806e48c370001001cc50000e080161300187c80540800f4f02ddf4807c080b7d1003b64808a0800821007800803608000e9011e4481040c970401a206d518001a08001a300c9948006027c88000a1d1084000e080009d01f8f88034080013d142350801203279c003608020e30523208006080546d013d7c802008005bf005ce4808e043d5801740832f630002708008080116f02c680806408967c7000018817c027d40017208064670271d48218080220f0124248072370448003c080025f08002ef0066710052081f03d0010ec805a0816a9f001f98822a032ccc0150,
  0x8099fb0091bc801897f854001208004d503b9708080038cf0000c0800083103da8800a6ed084003e1917b8000c08006d9061150802e08000f115f9b48044028f0400661209800436084384003c080060731e024857e22b6200010080002f0fca8080020840ab10000948034080092b006dbc804a738080000c4d28080090080060d3fd228801c080033d007d70802408006cd01e378800603072c001e0800595004c8080080819b0d000310803a04770c0012130338002a08014bd005eec8014080026b03b54c803c0800151080019902a2ed00040800f2500d1dc80a8080069d240ccc803c0f960c004208104b30001b080a22be4a4011c080143300496c8078ada824003008012fd0413bc82d6122ee80010080051b080061700682900180800a1f01852881220800a3108df34806608016a9018f3881c20800f0703c85c803422326c000c119154007e080015d080062f00c91900180771480030,
  0x835191000390803001bf30000c080023334ea08805c0b26c000462503a4005a6fe88000140812480028080570500ab488050832418001208001bb080051700ca3d0012080008b08005cf01c52100ae01f76c0118d89b94008c0c64c15000004801808fbdf5000044801611fee0006801ce5000363ae074028c080001d080019919d4e50188089c2f300004480ca335f88001e852414005a598c080054080e1ef000390800276ef4400ae08001c908006cd00daf100423bf894001608000bf1def80807a08003a1010684818c080069d00779c801c080254b11894480189e2d7c0012080076d12d518805a08002f509be748122080079f32843080ca080071f1bdb84801a97ef980078080554f0014d88100080008306bbf8813e08d926d0000248056080436901853083a2080b4c700013c80de08002e7005ff080484efc80000a080033500bd5480a804608c001808048b900f9e48038081b655000104801c,
  0x8627bf000248805e2119ec00240800409701a9c80020800a8b06e3c0805a0fd3f4001c08022f70007a4800c074b44009608002ef009e70800815d4000016080006103744c80ae08ba1ff000048802608019a309e9ec809c0c9730b00000480340800137011bd4811608004c70080608082080384b000b94802008171bb00042482980920253000024817008106c700034480486e0c9c01c60801795005f7081820817e970003dc81140801723001e148096022d08001608024df02e6a4804e1df970002c01bcb8002e08011d10054248014080021d150d9c800a0800d3f0140a0803606195c0024cb68bc001e0800c313358b080260802273000a7c808835bfd400541618ec0050081a64d000a848070293e5c002a0804c6701b3a882cc238b80000c08000e50795b8800c080010d0d25b080ac6353e8004e1d63dc01280acf4c020870377c012e080621d002620819c08019db13ac58803c,
  0x80026501bbdc820605f81800a20800425080043f0065bd001c01b39c000c781224004a08004d503bdb0802a840bfc001808006a301b82c800608c500000a080052f01ded48014025ea4000a08004090b40f080f01790d000a20803fcd01c80c803e080a58500b410826a080e61b00031c80160801237007b3084024115f400484f25ac000c0800d850fae3c80f80372ec00300801327000bcc800a080009d3903008068080052f003f50805e08009fd7e6f0c801e08010fd0017b8801a031aa4000430c05400500800c073dcb34800a7bf5280024080701f004800806c1eaf08010e081c26d0001d4801208013f3077448807a0cb400f000004802e3cded8007a08029e9000e74805a08033250014f080662ac2e40024042794005a4b1c180142a9a39400aa839a5005ac10e6380006d9e31400660801607005960800408027b30005e880183196080050,
  0xb83cf4000610000a70b372880180800071034958801c0a9a1000660800d130091a48002081f553000440801e080667d000574804208014e727e480801e0837aed00049c800c31fd9c002a01ee6805d01545e8031608013690078fc8002080010f080016101676900180802197049df880240a7050005e0e09f4002008010850bdf74800a0805ca700348080623e3944000a08000c708003590209590024080058f5398208008094dae10000108010080723b003090801a0800115082f54801e21ed40004c0800fad002b98800e080258d001744801c02631c0026a89a580058a73a18000e08002410078ec812a230b680050080ca9300386880160800c89002d9c802608003a908007c3006a91000a7d6f040012080ee810004c8801e01bfcc001e0a43a00054081cbd90005e88030080c8d50019c882000800e7d00161880640ca4d000121020fc008c080015b00c83c80124d8db0028c05926802ca,
  0x75d8c004e08006f14227308060a45f50004e0805f3500420c80e4084d8d300003c80fc08012471e0d14823a080011542c9c0800623da8c0048080049d5ce824800e09248df000038801808002871efd18803c08043af026aa080d61e687c00264b1b08002a08009770dd99c8006023d38000c08004190118f0800cbbd18800583ef4180026b3baec00240800fb305a8a4804e2e6ad800340800ad903b4f0812c5351e80564080003b2137b08162083142700084c80028a9698005a0980e450000148046cfb688000e08012d1001c9c803a66e3e80006080481900152480202eaf2c006c804d840018ca5eb4000c47f03c00100815bed0009248002080040f018aa8803a072aec003e0807ba1006e9880660804c4b01135c80600c15ac0012668c480072346e5c00421917400042088ce2b00004480103b2554012c6440c40020,
  0x80e7dd000688807e082d64300028c803c0810271001b7c80283526740050082b777000754802e0800fd1002e6880260803701014d7c807086c4b4003008000c50cd4048020080037101474480160800137080013d01fad100604cf65000020801f0106cd54817408079cf002b1c8490080175d0168b4808a09a59000b60812c8f00026c8192084b1b100026080785dbb10002a0801fb511180c80040450b4005c05bb94000c08026ef02ede480fa325770002a0800641b5470c801e1e2100001a080774b00ff64801c081490f0012b4803c086016f0002348006836c700026080014bd7d7f4804c0806cc701113c800208e4180034080080f4625408006322aac002a080080509a92080a2082ff6b00009c818e0808fd5002800818608006d377f90c801c099dec001878b58c007a08002cf360fb8802ec79584001e08000b512ed0080cc080085901c3088018545a180024666630002c1d89d80016,
  0x8006070266408018080016f07b870801ed69fbc024208007c90282d080be08001a556520c802c083b0f300011c80be0803071000600806e088eec004c08002813d476c811c08054f700a96c8046b0080800620800107086ddc80d2283ba00178080041b00423082de0c1e36900000480300806d990003ac8004080170f0164ac8026152600002a0800dfd1c4d44800404fcbc007e08058bd03196880141b4780004008000290800049073801005408b49af0000a8800c08046e503744080060802197010cd480020807de90003508058080003d697080805c08006bb01bf68814802d8e801620411240026082869d000b4880305c375800040801d690249c08030027960001a08009d92300ec80480805bb1000f1480900801d230c684482200840c1f00005482f00810bbb00152c82e808039ef00163c80041751f400540806dcd00264c807863a2e400120801fff048cd88014080b39b008b60800c0800b51003cb880460afaf4001a,
  0x8003b9099d5c80f08e7c640302b8253801ba0800e3b002904809008322c000602b818001450aaf00018c16180000606cb74003610d0f8001c022ef0001e18ee8c002608005fb002648802a080394101292c80103ecd0c002c080bb1f00014c801c29ecbc002c08005d5002704803c198f8c002208000610431d0800c403a5800c671e1dc001a08003773997188006082b6e1000104802a0817f35000568800c08f0600024080038f0040d8827002a06800180e900801ba94b3e400186eb65c02ac081e9ef0000e483560954c61000020806428d1180012084296100030c808006a45400220311700032080580d003f44800608015c11c49c0807203f644000608015c500e4508054080134f0b9c788082091eed9000024801e0e914800480801517108318801a10b044003008017c910ddd4800a080872f0003908078,
  0x80085d0211fc804008007cf14f724801e080035b4729e0803c0809917005ce88008080007108004c7074f6900300390e8006066dc48007c032c4000240829957000c1880140d42f000420847c400ee08017d52a5eb080f004bb7000020818c2b0018ec803a080051780b9f880aa01ac74016c0f0aec01a40800097036e1c807e0800ef90297d881b0136938031a0879b5b00016c801c080006b080009502e4950014080062301450c802402339c0010517dac00420800119029928800e09413c001208024c500b2a8801607d7fc002655bf1000ba0800599c49a6c80700802e39006d748078080013303276c80260801945015380804801e410009408009ad0020b880020803437000b2c801e083951d000118801808002b301f4a8805ea13124008c080116906607480700802303001cd48302080127d04592080dc0800b6f0b8218801208028130f2c348032080026900e0e080220259ec001a08066290005d88046,
  0x34f4fc005282de80001e08015910034448008033754009a610200008c0aef145000008801e08057a10325c4800ab3f4a80020128c68002e0852a9300021c808a301e180090ca6b4801f297296c012c0803a5b0120fc80440cb54bb00000480060800b29050428803c0800a7503de80807c0800d2d00a1e8801a080025904508c802208004c11e4050802a0800095080010f0fe395002c080bbc90026448022080044301d8e08002086d4350001cc80700801e0100f8dc803c080129700813c80f25c1fa000540803f79007d08800408047290008108074080033d0e2cd8823e123a4403781f002c000814f4f4005ece3eb000140800b47001c588042054f940330021f1400240317cc001e10fb80005483b2f800100d1cb8006c0b6be0004a02abb40010081106b0004a4801e9ff63000540801d9900121880060822dcf000864801e080004f0810008032,
  0x8172b7000a808042080100301a9dc816208001eb00de78800e0808c5d00028480282216340020080040716231c803c080f76300035c806c01cab400c008116b300010480d006f7a400b60814477000410803a076b54002c1b622c005808001f70a4c04835605b62800181e819800180801a11000c9880120bd75400126a352000100800925068340804e0801ddb1782cc807e0a3f08001a080427d00641c81fc08009594571ac820604399000046b6e98000808004458ceb98804608095570068ac80b401de2c00020800bdd02cae0802e04b03c002a62073000620416cc00760810967001c808002080541300049c80cc08007130269ec809a080079f008130816a2b960c00962064d0016008000590800115261f3100ce25c7bc002808013d90e45dc802a0801f1b01d97080020802803050054802e0803979000630803c080018500b4188230053f7800d22afa840258,
  0x1f0e0001e08000590399cc801e13d41802821d141400d801cd4c0132123cf0001e1170fc04ec08001b1145a948024080aee90026ac800e1faed8004e069fac002408279f10001dc800641f4c8001c08001251ca67080320806c19006e5c80c0020a64005e08060bb00cdb0801a080009d08000d303b5dd00060801615008390801208003cb00739c800a0800119029148800e01f2f4002407544c000c11bd54008e8469c002a0408900009c08095b90007f8803e9b048c001208368e7000208801808023dd001b28800608642cd00006480fa0803cc70048a8813801da48008a080047f0248c4802a7e79200002a019440006080281300145080120b8aa4000c1178e400340804f070288e4801412ebf4003c0800eb1002084804e08004ff0059b08084080285d00306880fc08014bd0022f08100081aff50002d0800e13b6c400dc04c16402ee,
  0x8538df00017c8054080eee1000274852e0860c05000028814a08129470003ac80785a0884008e08079390031688006778dac000608006ad059820801e0803b9b05a39c80600800d2d0b8b3c803e85b87800a01aa04800503fe9a80066081f6b5000164800a08fe905000048805a5c71a40078027564001408390c5000044813602ce5000065e635c000c080083f0024b480020917c80010186ac80012487b9c00420800089080010109dd4100e008001a301e680812608008150a6ae4852808010fd093df481f2086b00004e23417c002408000c108000ef015365000a080d8f5000198801e0802287000b64803c082a23500081c80600810ab90001a4800e080374f001538800a061fd4002c026a6400220801de100a458802a084b0df0000e4804e082225f000e588002080037300437c80060808e510017488004080114503b940802480a408000c08001a503d9e08074d03028009aab54fc0012,
  0x1c6dec05440801fbb0b1474811608b358007c080035f00b670800e02228c0046025338001e08003c700d6bc8050699db400729064280030082941f0002f8801c08001eb2413b0802a08002650a75bc80622dad0800060800d85002ffc800642d060005ebcb4dc0006081dec10017e8803e31fdfc0070080f071000cb48068307b5c0016944d00000e0f668c009a081ac35001a708056b0f65c04c00801d63015b94803008114bb000534802c8ff3b4005812d2fc00327254e8001c3313800036477dbc0012685dd0001814a54000360ea96c003e08000431e2dc8805208179290001d48156080037747a138803c02a690023051d3100006080013d0bb60c806c9d9484002808050fb00303c802c7097e400160a7178000e08ce1370000348066080023b080028d032ff1003408044fb005ad8800613f05c0020,
  0x255c5c00360ad2c000340803ec3035958804e04476c005a0f23b8003c9bdbd0003c8c113800180924525000018800c08003131c2ed0803008005936825f08024080001d11188880720883eb70000e48032081948f0008e0802abe109c0112080110500193881fe02847c060e39acf0006a08def4001a0a8958000c416e70002e052e9c0056080c8e7007ee8802e02ecd4003608004810269a0802c0802cb300a718800a03bd3c004a0801efd001fa0801c02ec98000c08003b9118ad0804250721c000e080092f08f5d0801e080398b0004cc801e0803a5b014d88808e0800dc9021c24804ebe20c0002003fd00007c9e35f800600801549014e08801208059ed0003548042021f60006810fed0002408039fb00e81880181a5598001208003710119a480b20800cb50027f0800299a37c0072083a31900042880b8081022900091881be,
  0x800cc701b4ec800601bbe8003209b09170000148274081621700239484820d0a08002a08171df001984806c081d9c30000948060080187f0112e480a026afb4001808003352fdccc807808a189f0000cc80209bff0c000a15076800240800133505d7080b4082029f000168805a0e46240002080191500b930804e084724001c095124002a080a987002aa88026230d1c0004080062f3dda54803008003df09b67c808622e20800e472cac0000c08063eb0013b8802e028014005a176718001e151ddc006806c2ec013208035bd00e588821c08038c90049708324188c68021c1f7b9000ae65a724004c81fe4c002c0808edb003fa48010080010d02df5480180227dc00ba15d9e00006c4acac0008082be8900016c80700bcfac000e080134518a2c8809a08006a306630c803632a6780014092980000a080062b012edc8020,
  0x807b2b00d65c8026137428027a091133d00002480c60803dab00eec882cc0801dc51a6680808e0802ccf00288c80620800761049d60813008009d90aecc080de91baec002462f3f4000e1a686000060800d8100bfcc806462dcfc000e0800329053a108030080027700f830800606ffbc002a0806ffd0005508048be95e000100801d9503e040816e0517140050624f640006081d3650000c8801c080006d08000fb0b790101bc08008ad048258810a0d4b6c03ae0825379000b1880640694b0003c0bbc38002c0800ceb04c480801001cb60004a5c630c00100800199080035f04b0b5004e08000897823d0800607188c00320800d0f02ede08054075ba80052080078b014e74800c0831c510003cc80320802047002c08805a0800ad9001d3c81840803dc1002d3c808c0804c1b00553c812a080274d0762308020080018d0424f0803c087ea01000028807c5e4400006e080e3fb002e0c80223aa8200006,
  0x3c1c8005a0802e01041184802c0874d6b0001b480060818fd700017080120865ee70001dc806670b760002208003cb01bd7480740800e9b012d1c802e01d8f80054090b10003008002d701827080380800c410142a0800608705c007840712c0040087faa700008480180801f1b13b6e4803c08002a1080059f00f595001e08000c58e5fc0803c0800a7f02d8588096020bbc002401aae4001e08000bf444c48808c020900001631554c04fe08007ed23fe68800c080004f8a6240805a080077900a80c80860800ed103af0080e20801f99000ec4802c080e4010001ac8010080006d024fcc803e091468001008024d7004878800c03e850002c16c238003c05eac0007c080a3f10005e880389a0118001e053efc0088058ee4003088f164003e080b7c1000190804612260400f20644c00060082171f000580804608d54eb00006c801402f5ac004008005954f226480b4,
  0x816fa5001a1084a0080b579000b308082080083300c29480b62489c00046a4af240002dab570015a0800e7d3133d4800c0801337001a7c8020304f24000c5820ec003c08004cf07e85c801c080e5c001208001c15193488044564b5000480800a3903b7e08054057538001c2d24c0002608122110036ec805408086390011748046027fc000da0542d40208080099b02462484682c6604024627e0a0002602411c00966ed908005408002ef007a008028080065500435080421f6bfc00360bd0c00056854fbc002a23bb40002a0fb9fc00060804ded0330e080120802141002fd4802a01d3f8001c05e9b00006080005306bfc48024a66fbc00260251500006083ed290001848058048e4c001e05a7c8000225d83c004e9b0728003403bfd003e6080015b08f8c48426060c280028,
  0x80a5cb00e498818a080229d00255c82240b7af7500000481e60800199017300822c0800101080014b053c89000e6085fc006a080ef6b0017888024061cb0000e0a3c5400220800617014c70807208003371cc3148012080a26b004128803e0803bad0212d480165acba00042080010f01f7348168080132d0c8ba480620803f590136a8802a03ab4c003a08011a119ea80800e080e29d005444800a080017f010fb0801e08005d103498c807a5171e000904666000220080011b05e2c082f60aab7c003c2f2cf401ce08f24000b407dea800240804045000590803c080078d0099f880100804531008088802408001cdd73bb0803608175f900045c803808003d1051e8c801208008690123d080280800c1107ff20800c0801ef70fb748808408006533e31c0801a0863ca700016c808208038ff0495a88018030ee8000c233c40002c080035b00d1c88018080da050004788046181fec010408002c5879acc81de23af7801bc,
  0x80d0a30009b082821562d4062e08013c3002eb0803208504d9000184800608000f105ae6080340815f910003a8802a31295400240807aa100030c8020045014005a080033b01b988800a4ff91400440d9b5c003c08006477bff5c801e0800de70b682880180603e800100800397033798801208070cf004be480060800d3f0fda2880260854a730001c480164553a000fe156d04000a1615b00092080052708005ab006ee5009402ac3c009c0802fb301e354816e10425003c0083b55700057080ae0802d4d00171c8038080494500b714800a04b45000560c5864000a0c3e10001e0800ffb134e4480140800305412f94805425eb9c0024086485b000064801e08004bd038e00800a8eb5ac002c149b840024b28f2c0046080003d080010104ac4100140b5f180016506fac01d408018b9024d74803c080109102b32c80f2083154d0000e8801c08004270040b080620230a400a2,
  0x6247c003a0801f67029aa880325efc64006a08000530800071045781002a01db14000c839f4c006e0263d8000a0a4d9e100000c802604ab28003c080477d000fa08004179778001a08024fb0021d4801234f900008e0802b7b0010a48018080babf0006e48006080005923d6d880540800329058500806052b0c0005408006bb009ca8800608aaf2700003c802643eac0001816eb90002827edc0002613b58c00180809d5b000f1c804668a6d80036096bc8300000c803679a160004e08005ab0de06c804a08002810800481010c31057c080317301ce8880180807225001768803a0803e0500099c80c64c7e3800183ff378003c0537600132087fc9900002480021cc3e8002202232c001825986c00200809917003a34805a08028d90185b0801c2fec38004a0800d2d03d4e4801608005fb00c2e8801e0800a1f5bec3c80121a2ff800140671300030,
  0x80008b08000a705cd19008a06585c000608006a30021a8801a082243f0000bc801008000290800443087c6d00080b9e9b100000480460b6958004a080143b2e312c80160800137029d4880740801223005e1080300810a0f001e1080220800293168a5c807e30f4b0003608199e500011480da0800071294d70803004c4b0002e786b04001208001cd0a1190807a08000e501682c81a8090ec4021636e0a00624080097700fcd8802408005814b177080080acf0000100800a57006120800e08012b501cde480060fff68007e09eb9c00300a7884000ca7b4e4001808340c9000074802201fe3000240804bb501c758800608097eb00030c801e08000a302c4c0804408567fd0000e880243e1ef0001208337db0003ec801008008cb001e6c801408a0de70000f480481346ec000a25c1a000500860101000140801e6ecef400300dbd2400165973d80554081cd230004708018029020047a,
  0x82ffbf0000708010072db00042080052705a12c80200dab64003a02dd98001e08005091113cc8008080004f07882c803608006a302cfe08016751e3c026c0800e6b0032ec839c0888dc022c38088c018612cfc0000e1e3bbc0022080050b09666080080697d0005a080013708001bb059ead00340801933016e248012075d50001e080c347000384802c08000b514d68c80060275b000160800d0f2886548084719b44006e398ea0005a0800a7f0038e4800608003cb00f8208052080002fce90f480440803a2b005834802a08054b3015920801208bb10f00001480460d02f0003c080f04f000258807a05fad4002a16e710008808004d519f6e0806608d3fc00f808003d708004cf00ef750108080f7e70001ac826a0800b65001f00812cca1c38031c080061f042e1080480804ce7002ee0801e0899adb00003c80b4080011900e5748032080029511c038805a0808a5f003584803a08008e10189f08024,
  0x1df92800020c28c4003a0800c31001cb0800c0801f1b00edd880080cbc18001008023c900199880660214bc007a087077100003880d09c8718000c0554d000420804031000cfc800e546fd000b208001f70376a480200825bc019608006bb0386a080a208044bd011bd481560b0c1000ba01f13404e208731cf000038802a08064150003d48012081dc9b000080801008029ab00a8608044080015101b178803002a788001c2cc1c00128022630001e0802e5b00dc9c80460f80580042082db290000b48008081e60b0003dc801e391e9800160ee9bc002a08003d101dd188012085854005c080356501708c805a0804513000fe8835206d92c04ec0d4cf4008c55d74c001026fd9c000c0805e2d020814802cc0b2f40036084e461000038803c08033ad008540801e4f439c00460c5a48003808029030d48b8805897b7f80074,
  0x82383f00012c802c0819991001e5c8004af8d1400144b9b9c014208002b381579080620d55cc043e0800b9b033bf081668c0fc400c637c788001204c38c001e096017d000018802003045800401f1c5800122c427c0042080166f001f5080020800f530edb5c805408050e300056c8060742034003a26a5100002080043f0054c4800a0800727364db880140802a4f001090800a080002507641c808c10ae3c002a080b27b00bd5080300802755000730802a03cc4c009601bb3001aa080457d00774482ee081495d0000e08444080016f38bbe8803c08016f90341208034080127102e788803c01ecc0002408003f1b526788048080078b001d888036080121d1551cc8032082737f00009880582b98a80014080107b255340803c0829a8006001b1d8004c0c9750007801b1800042900f9c00b4080024100a6a48014037dfc00342576c4001e,
  0x8000df0895c88002080217d000e84802808000b33283bc801ac7d2100022a103f40014d4b4a4002408019a30018ec80300806f8501f994804803785c006604cf00006a08005f300446480f008195130001d4800c08000650285b4802c08024430835e4802e0214800096b5e1a40002082ae4b000070800c0805215000418801c83e20003c0080f6df000180822808005951b327080b0086e65f000050800a97af040044a891cc0048080179f05d5fc803c26044400300807e2f00b77c80164f8120007a047684001008011a700105c80480803d1f000e4c80140a19965000014804e0da51800240800a9900e69080185b73c00042024d9400d60800665760f5080027f21b4000474c43c00380224fc00127ebbf000e8080004f05b0e0803c080021d3f39788050080010d27a088801208001010674d4804c0800557014c4c804a0802e93002a38808e267fb400f0,
  0x80006508001a554b7c1008c08059f50009688010042ca8007e1e126c001808016e10287dc8002083825b000118806608008cb0523c480340800aed0023c480ce0a3e0803060cbb0c0088080025103933c82b408358f10001fc80340803d97013f5c804a329258018a669fb401040570ec005a08006df05d0c8801608003fb0c90fc800e0a5a30001608007cd0080348012938220005c0800d8d00156880480801c8b0f387880469fd1640006368dc0008c0252980046933e34002a080388f0063d880200800871050518806008002f5006938803c0800f0b225110805208005cb5c376c80080406c4010608004ff07e630802a080440900e8d48030080102538a054804808379c0092080fe4b004378820e0805a4d000f6c80180803457006774862673d030001280b574000a08bf8a300007880262381b4008208000e3034db880320331b400101af934004e05cf880078,
  0x3f5188008e080406702bd948006080010108001071b19b1002c042788015605bc1c03e8082560100068480a886c6dc0002c6e728004e3f7f6c00420802335000cb880461f3be4003c0a1de4007a089518b000050800408000a308001370ed1c900741dc2c0001603414c003802b334023203624001fe08003ad82071c8032080002fb40aa0801e0cb3cc002a0800a39003850804808172d50002c0800a080083f36db6c803c01ccd4000e08018711841988018140eb8022c0b1c90003e02db5400b2024b1001824509ec0036347b40011a46254400524a9f58008a089c11f00003c80e408030910098ac8276080d4f50008a080b608003cb2f6f0c804e4c0d68000408009a96f7050806c08004a3050988800e0800139080019903680d0028024894000e08063c1015dd0800608007c301979c8006086a2a90000c88022081967b0005ac80440815e47001d6c8046,
  0x3caa8021c0800dd500205080ae28f0ac005a0803f0d0140608058080000d080006d3158d100360800fb300156c80240806647000564803208002810095d880b208003f1009cfc80d40dad0400480803aa9004cac82aab0b908013e08060110088148042098cf71000018801a08009436b3e1c801008023ef000c6c80260806b2d0063b8804c03f2d00006425d2400e60805d190006b880b2096868300002482be080030101e258805408ab70000e08006a12b5e54806608002cf034a08800c19a8900096080555b01e9bc81e05a3e24016618e59800da07e8b4016008002b308003b30212650018b952b4004e504348001e27087c0048081215d000444802c8ac86c00360803be30005088030080062b0133a8805ac7cc0c00280800989176e5c80e00800fef0099dc800408000b308001b7225cb5000e0800ad9305f00808a052d8c001608782c30000c081b0080084164d6a080320800305006df4805808b47c00da,
  0x6c840000c8080597b00041080c60317e400700801f9100369c804e10570801a0080a0b5006958800a02331c00ae082c9800240806e29000b108014684f2800220812497000c9c80144adf5c0010080015b01d4548008521a7400060297a001aa0804291006ddc81ae82c470036e49257400700801c19007c44801a11e90000280805029000a50801408022db00386880ee04b96c005a0800955005508807a0daee400360875b8d0001a8804c080001113ce008020080002b08003cb05d14102320804f9100519c811c082162f0000d48004080122b003c24800678ad10004a08003f196ac0480d808018f500196c809a030cd8003e10f6b40096084a9050003108096080015d67d5b480dcb7a11c01f40821c010002ec817808168970001a4808401e2c400060800bfb004f20809c08079f30001f8800608103370051cc806808371990003a480761150e0015eb07164007e,
  0x84b0890003b0801c080003d08002bd0997c90026081dc5d0018bc804208003ad00ee78810c0801ecb007a1081ce080027707c0d4801a08032f903fe8082f2049b6c02f409fbdc0008080150502b8c4804003d83c00020801e1717816080640804b13007cc88008081a9a10011c8801e08025b102e78c801e34b790008a08043bd000424805408208430003dc80124ad7f0002a09b204004e08026830e3e00801c0800f5304639880028242dc00f6080539f001e98800a5ea16c00380800c1115b174809a08002330800595006f61019a03426400160bff40003e21d774000a0466b000a203819c00120800883373998800257ed6400545ef3c4007c0a2474005a08dfa99000030805c08011a50f78e882d608006410208b4812604a8c00198337210000a2184e4001e5a7d400006080d8370026c4800c085d12700003c801e0800653035ca0805403ba78006217dc1c003a,
  0x80743f000578803c192080003604151c01ae1001e8005a0801a05000a748026084137d00003883f0080003508000a706b879019272521c00820800a7501a550801208022bd0fec04809608003a900f96080c208338f300010c802e8c3e800018080153700fc908054067038007210001190d239c80200800e8f04309c8042080b047008c008012080f155005ef4805202acd80002080183b00a4a480100368040038081699700061c81300800f07028824801e0649f8003e084899b0002e4800a0806b890008e88068081dfd700008880589eb1e801a483949004da0803c5300087c801402219c0024196dec0048080036d5fdefc807e080377f0031008048a40830005e7c182c00920831553000050810c080085d1ae0388006026b1400740801349000ba4802845c57c002a0fdce0001a080ff71005da480526e8ea8000219f0cc00480800841005f4480a848386c005a,
  0x80101f01e480809c0803d43000678808415b9400036080016119d154808c07c19c00a60800ce502481080f80802eb7061280802a071c3c0048081631b00287c807804e28400a20800de7080108800408009ef007c2080380800b650054d0804c1c2bb80030080181d1133588032c542440042027b3000fa080040f15addc8054081b865000d2c80420b2e90001e08002a11c47fc8018246eac04c8080035500caec816e0490680254b74f900012bb8d94004e0800c6d0052d080040802d490407588036080050905d15c800e2457e000baa1cc5c007002f4cc000e0a381000cc0900c800287d7c780042080207715fe1c8006336828003c0802a6505514080500a4060003009b9c0002408018c1007a388012b14c240096080a9370011d8801055423800020ed044001202042000b4567b68000a080260b0fd0bc80b6,
  0x80187f001dac801e08006ad13627880248fb8600044a2f188004c08019a901e0c0805009926000460264b4001411452400160800097080015d4c89c100020842fc000c08005a70030ec8030153fdc00760800557be31888014045a100064080007102fe68800c019e30003c526ba8048e08024c50c037480ae02f1e0001c0800ec30d0ea88012080065500860480c005b554008a710df0001a029bb40010097734002a0801d530b63b880840817cf3001bc0800808230cf0000708006080295d0673848042bbb860015a080086909699c808475a5b4001a0802051001430815408003ad0054788006080441704c47c804a9abea80034024900001e653cf4001408446210000dc803664c7500054853cb800240802f29055540806a08000adc9032480ea1ce2b800c6239f34007e0805567004950809808000c101bee0827608000430652fc81ba,
  0x7425c00840808c47000354803807427c007c02459400a2592bc002d0603ae0006831eb5000402073f0001208307ed0001a4800e08011ef0058d0804c94e2880026091f60500002c804008004a900507c809e081027d000230814408003e5012b488082080154100dcbc8032080004f08000530e2301003a08031990018fc80082863240016d89630002a090abc00420801c2d001d88805a080051103d644803e01dc9801a402c500004e08084950003ac801c0801c4f001d948006036ea00008093846900001080280e4e4000a80806f850040b085700939ee30000308026080976f00413c80be08006850209b8803008000bf08003d1024469008622f33400462d7b30003e034a2c000403099c002008002a5a43044803a0356e80002083558d000514801e21509800cc080059501b040816e083acf1000064807008004493e778c808a0800955012750809e3fb4c40028,
  0x5a6284000a057b70001e0851a5500003c800e10d9d8002402d9100052080079d487f44808408081430013bc8012083b309000180802008057a90106c0802e0800355041ba48002080202902a0a0801e0809cf1001b5c800a08008410800925001b9100207ed85000460801b3b04ded4801808000b508005a701c3d50054022cd4026c0f2794006a0800c89024b40810a0809c23007c3c803c08001912ccf9c803c0815e9f00037c80240804d83008c8c809a6c774001a008006a302d28081800803b9b0023808240080002bbd1000c0460800dd301fcd480020d7e90000a1789ec003201f16800100819cdb00013880fe0802b3d007a9c804c080038f2399c48006897fa8004a054c640064039dbc007208153e5000138809202c6e4000605852802f40533e000160807d59000414800602a6d80032666a3c002e027c4800540b1cc0000c08026530ff5288036029c1c0024,
  0x853d4d00009c81c4488c6c02ce09dc08005a15dc4400680800175310a3c804808072cb0005a4804e080fb8f001418800601d14c00100802ccb00126c80120480d8000806e168006c08029ab0383f080107761f0000e0b033c000c080110520e9b48034080060d01989c8168080130720e13483ea163ef000367b150c001e0800071027408804a05227c001c08442c000e080079d00aa60806c08024190106b8803c0a2bb000280800c6d2ddc80804e14ffdc000208221470001a08024029038002e0800b3f0c243c800e08097b1008e608006019ebc001e7107e8004eb40584002a0812599000cc880c608001370accac801e01cea000422297a4000c5bd70400169853680008080080516faf88030080e951000148800c18d03000960fca6c000c08795c071805421c02a852651400660801ab1075440801e,
  0x8407c90001448066024df8001a08044450008d48186071548019e1a88ec0120080020b080044f015405005809eebc001808000e3080034705bbfd0006143e8000c01dc700003008038c502c6a080900800cf7260280814a08148550009b480ea1c62a801ee081767d0009a4802820f574004e0ba810002c080183b037418800608ccd8b0000148016122ac0000c08025d903ad88802c6a13900036027f4400241828840156080061f23f5f0816c1e86e8005604fc7c001c0ca344003c348084000e08657130001a080e80515d0015219717c004e866f500096080090731dfbc800a080031303c0f0804e08587b300018c80680d8ba403b82265540012280fb0006203b72c002a0ad558b000008805804a358003c03fed000080800503004400802208005510091d480420800347d6f0c880380809fb3002bd88022081c24f00054c80b4,
  0x2a57c007808003d102fb4480200e0c5401302534ac006e08000b30b0408809408011632b53c080020dc4bc004c081006100012c804a03d3d000102cff10001e2d7e54002a04ffe0000c230598001e082b71d00006c801403bf840040080801d001b54806e02b348009a0800455004ddc80805bfcac001608842530000a880c6080161909081c80b408000e5167cf4802a08001337f42e0808c0ba0f8007604284c01d608006116d80d0813e08007bb191494846e080006b051e08801208016c30024a48064a5e31c00122bb6d80090306d680074080011b016dc0801e0b01f4000c0801949000c94802807a724002c08057d30022ac801e0a5504d000008801c080052f005b50801201fb6c00ea09611710000188062053d1400160747d8001408000c508001f701e44100045083c80042080044308005bf00a2fd003c0826dcb000a5c80da0800713006778800a,
  0x4015580336080017b01cf6c800a0802c410013c88080080cd51000748801c837c000048ba8df00012721e24000c125b2c000c129234001208112ed000108803e02176c000408027c507923c801e071b9800320b904a30000048004080ece700429c8080080139d1f29bc82b0081ce4000c080025f080055100f7450054080553d00132c8086080021d0422e080640800469465e2880140ad0b001248c890801b2d4f5fc0240080006bc174ec803005a0bc0004080698301043480024047b8000a1904dc004e08140d10002b880200800f7f0226e88022a9ffbc001e080257300100880420850c65000054800e0800d79007c78800608004eb22b41c80ea1c9118004008027b300487880241346a0002ad5771c00b4080224f0194c4803208009fd25fe4081300fb8e000c20f368c02700270d402ee08004250459a0808205ccf4001e4382a00006,
  0x80829300885c802003fdb4002208002c564db50803e08001330334b480483ff1b400dccf7c5c01f4190c7c0010279d5c00180800d850e139c807a08118bb0013c0803c080181d0726088004175140001a0802b990069bc800608018d10aca8080300812f8f0006a0800a0800b0300876c800c5df78c003608012b5005f8880180835759000048802c75d30000281715d00084080016701039880143b4f8000100806857008ca08162377bec023a21c6a803b608000a71a52748058080295d001e84807421d1ec000c40298c0046080b61b001680801e08001190218f48068083030d00022c80ae080e0f30001488018080846100033880d2081ae9d0006448016024eb800300c53580032120c44001c084594002612fa3000420bc834008a04065800ba08004e100e28480c42c0a0c00743bdcec001e08000f10800125010839003405d7b0017c,
  0x800d550ecc048030080f1d5000edc806208000d3025c888004080151f002e508302127db400b256131800263e6f0c001e4f204000ac46c848000c080c88d009630802c0275180034086f10002a121c1400260801c730014f0800a080cc0d001374803e704320001208015650091b48072080080f70d308806c0800017080012511e581016817a05000e815cae0037408150f10006288022080179b08556c80020800287074210801009f15000e4080cb9f00103880860800ce32b89a480467cc8f0000269407c00400abc7e300000c80181469c40020081718b000c648004c0b7e4013208000a301deb081e801e7000010047ca0005a08003d7015e0480b60801b05000dc08034080083f60c0d8806c080002908000df08598100bc02f7f802aa04bb040116080044f080058f0083f90250080af7f000348800e08002ab009d9c803608006410072e0801e1d36140042080c9e30070608076,
  0x207cc0001a080062f002e848004ab16740020859d8c03420221c00064084ceb30001f881d408232510001b08186081e00b00075c803808040db001604803408027370f24cc801e080673f0004b080481280a0001408087f7001f78801c0800de50021c082060828ae70003a4801608009f700a488803602f034004213fe4800cc08000470aea8080264d1ed4001c08004250b025c8002080f35b00285880600affef700000880700800089048198803c08186a30001e0804a11318c00a80328dc00a80807ea70044fc80669fb2a000d008248ff0003c0824c21fa0800f00b4eb8004208055f300fb1c8026080161500ed6880ba0800c8300304480100a355b300000c801e3163f800142f3e00002808184e7000210801a12cb2c0018085e60900019c84660800c5b10158080da43cea4003c08223af0002cc802a0805b3d006e0080582952900020080493d0309d0802a09dedc0070,
  0x8000a75fbe008002080107928d0ec8064b06bec00120ae6f0001208004e101d0dc803e08003a1c70b5080787b9f800046082702b00012c80200801a2f1a2b1c81182df6e4001a38a5b0004053c490003c08356d7000048801208002ab00fb04803608001c9103ed88090085217b00004881260243fc001e0800251009360803207a7d4010c080013d02ccf4802c2189cc005e08028bb034050802c04aa98004c02e7a00032080010f2eba3c8096076ff0002208001cf199e5481980edbac03660800af100735080e408105f100013880a4080061f1eb44080660800e7108ff9c808208026290529b0816e08011d11831d48026084d4d9000088800c0805beb0009b0805a03460c001e08007c90e54c080185fda10005e0ed54c00203af87c00a008000e9080012527f3e500e6080ecc900048880220832683000234802602f7b800e4080065b0f18b081b00802e1f003370806a06d02c001e,
  0x1b3260000c0e27a8001c08018850011708006328614001e08003050067c880cc080183500651080140e1608005a9e7b9c004c0801733008004801a0a28881000008800a057ad4003006a2cc00ec08018d700199c81e40801bd919eb9480660387a8005a1f17cc00083568dc069a0af29000080800ed1096fa0802a4e6ea4003a08000d3052c388008080095508e79880a6ac0d94001e360f00002c0556a800042173e000260800acf02047c801e04ca68004803b0a8001208012b9003944802214d5a00008b017f00066080f5b100254c80b805546400864d4b1800dc0582300062d88704000a044fe8001e0808c530005648048bafe1c005c08f1cbd00001c83660800e7d6ba5d880041657200014033cb8002a34781c01f8080037300b74482f460a48c004008005db00615c8006,
  0x8094090014588038380428005e04da0c00246d2edc00083a3e940052068a60002a54294c006208004ff12ef08801c08002dd297ff0800e1a4d1c00ac03971400360800ffb1f7490820008010b102adf080f40855d9b00013880e602a3c4000613c09000460800c07076b9c80f2080c97d00038082dc080c02f0001788046080f67f0018b480060802f7504da308180056bb000da0800b511955cc804e01a0e00022a35294003c2e869c0026db6c38001c08000ad0d8ae0801820763000329cd42c004c64e5c4005c0800469574bd48010572afc006e08024d70e1a40802806c630000208028df000dac800a081fe4f000d9880960801a870fbd9c803c080089b04e354804e475638014a080025100daf48020080138b0bb4cc833c082cec700019c8340080085f07fecc80da083af8100009880f0081f2770012388034bd1410003208000c1080022301bbd50066,
  0x805e0d000ae0813e08000670800191047c350036348408007e083007700021c801408002090191a48012033830002a04d5e4000c0800e350c8624802808105250042e480660efbf800263f2abc00ac07d9dc008651a7f800040b5e9000bc0801aa704008880ea184cc4019008099530002f48162080eaeb000600800e0f202c00109914dc001a08097b7006410819008021350015f0806802ac20000c0814da3000ed880cc2ff2d0005a08006470c4f64808a08000bfa94af88132080538100adb4801616b7c800183d48680036080093500695480600800f0b0807548008031a5401ce0371f0005e206814003c0800445c95c7c800c0808f710016bc80360cb56800720803ba500921c80320805cc3013eb0801608192290000b480962dd09806621c49e4005808003d1181494805608045770005988018080161b00ce48802e48186c002a08004cd0382988018,
  0xbbe2d0001e081fcc00020824a25000910807808032ad0015e08034080680300a7888006080017f080020b09d5cd01464a3b60012a0800a6100c00c80f008083e900345c8288025134003220e798000a5b3d1c00a813f3d400742a733c016c0328bc003e05fbb800780801a7b0292e8806608000ad5764c4806001f8040054080179f03ed4c801c08c11ad00003c8054087869b000024808608040a9006848805a0285ac025008001e710e8348080080ddbf0039ec806a0800869002460805a02da2c004e08013f90086d080140802a830093688024080dae70053e080f0080a22f004b40802e09ab840030080092301349480260805f770258c8801608000e517b9448170056a0401020a7238f00000881e42068200044078f28004657b37c0036080009508000e31d802100720a2f3c000e0af7200046081cce700185480383ff7fc001834becc01ea080043f07d8e081e0,
  0x80c4eb0087b4804a0981d000120c5e42f000004806a708678006e0809665001cf48400047a3c0080077524000a022c68009635316c009808054df02543c808e08024cb001530809e081c41d000ddc80060806e950027e8805e080684d0002c48032081f5b5000e68800c080025100ee90805403b9c800221a44a400480800fb50012e480b009a55470000148022a23750007208003c7141bf4802c080022d00e8cc80120800511318c10803c080285d02ae6880dc0800043409020805a08006a304194c8482482368002408004a9009ce0801cb055a80036085246500009c8024062cf4005040b13c0046080030198e368801e9e0d24001a0801d95049ad88148080166d005778816a080283d00818c807c1157f4000e080568d0018a08012080cf4d002a948066080a8b50008b0801e03056c017408fd14000a0800fa10311b8803601dcc4000c080060d050fdc800c86a2640006,
  0x311a00026170f14003408000b333bdb4804e027b1000360801591028c14802a3d4df0000e0800067080011b0574e500341e99840020080e9e7000bbc800a08013af0042788024080017f0109b0802438c9e8004408102df0001a080106924c0007e080846500b22c806808000efcf4ad4800605e978003601b49400067cf690006a5c493c0030b5473c00cc08008ef0020f48030082ba030000b481089d338c03b034cfdc0096095a98000a080485501508482be08127f70009d8808408017f5000ed08012080ab9d002184800299e1f80024097321900002080400800cb50181e0807a080032904706c801c05507400140800f170024d4804801ecd40076080005308000b58715f1002004d23000a608255a10007bc80b6046d68001008001750119888036080033700d4c48032ae00e800be3beecc0066080035501fb60832604c61c000c2b1594001c,
  0x86723500023883605f753800b4080013d350c8084801034800010,
]

theorem S0 : RSFrame.seg 52999805000000 52999805997656 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000510500104110514114000514110410514410414510104514410004114504114114514114504414510014510504514414010110404110504514414514114500414510500414414114510014510510114510514514414514114504014014114510514514510114504504514514104114504114414114504504510410110514414514500114510514114414114114410014414504510414510504114514404014404104510514014514555150514511554515514515555514555555515555555454510515155555555555555554455555555555555555554555555555555555555555555555555555555515555555555555555511555555555554555555555555555451555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999804991808 0x0 D0 7649 = true := by decide +kernel

theorem F : RSFrame.finOK 52999805000000 52999806000000 52999805997656 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000510500104110514114000514110410514410414510104514410004114504114114514114504414510014510504514414010110404110504514414514114500414510500414414114510014510510114510514514414514114504014014114510514514510114504504514514104114504114414114504504510410110514414514500114510514114414114114410014414504510414510504114514404014404104510514014514555150514511554515514515555514555555515555555454510515155555555555555554455555555555555555554555555555555555555555555555555555555515555555555555555511555555555554555555555555555451555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999805 * 1000000 ≤ n → n < 52999806 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999805000000 52999804991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999805 <= b) (hhi : b < 52999806) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999805 52999806 RSData.cov b hb hlo hhi
