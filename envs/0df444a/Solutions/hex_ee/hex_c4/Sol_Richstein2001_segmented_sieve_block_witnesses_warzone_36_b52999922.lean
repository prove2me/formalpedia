-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999922
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:16:39.363952+00:00
-- url     : https://prove2.me/submissions/9b14ea00-94e1-45c2-945b-e34d3eff25f7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999922. Every even n in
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
  0x80e357003c68800c99ceb000480800a930609e080165af054005a08002515dba008030046c200006080115f01de8c80783f2964001808007eb005f7c807e08154510001f8800e06c004000c1921e400060fe1c80018080031300f7d880420800115107e1c805408372b900004c8064409eb4009c080011b016a948014081ee5700026c80340966f4900000c8008bdd9cc004e0823b3f00092088fe87056400aa0800373008cf0803a080008303cb948018080285b08e9448038a6a30c000a02cb38001808216f50006a8801e08bc59100002480326bd328000c08052930002c0803c0800529006238808a20a35c001c1de2b4004e0803bcb007020803608004c11a6dcc8014083761b0005448006046f400010080cf79003420803601f2b4001844d30c00e40800d816e44d4801e08039b3000780806e080169f00cddc800c0803dc1000d3c8066080875b0077c08036080bd670039ac962e,
  0x8024c50019b4806c084a7c0016167538005408001370ced30800e0273d40048080127d00aba4803c0acbd4001c08156d7002d84807a080042d336620803c1b10480030c612c8000c080002905aeb0805e31bb4c00e40810f1b0000fc80060801091000f60800e081422700050c80240ef01400c40807a5f00285c80c804a40401080800371009d2485b00804fbb0262d480440b234c000c08657590000ec802e0803835038478807a07b6dc001608007518375588008080062f01fc28800a08043ed025a348012080037108004490168f1001408003f50069c88004080008303cf6080308924400012080421f02ec5c805027ba8c000c2c2c64000a08000b308001150412b10006080032903a3bc802a0800191080034705a2d1007208013d9000b9480ec61b304000a080003b08001df05d2a1008c024ce800a808000c1210f58848408014e7047eb080d80807c8b000780838c7a7ed800a20ad2b4002808006070a698c8026,
  0x80361100e71480780805bfd00f3dc804808072b30044ec816698b428000c052500001e08008bd3a22c480060baa68000c08000531979a0800830dc7001f607c104003c03ca44001e0802ff9003f308044083aeaf000578803c60fc70000c08057b500053880b4080c7fd001ab0804808004492ef82080b225d61c003e080118d053300840c1719480026d09b8c005a63e37800060f52dc005808030ef01a04c804408001d303091c80ee01c57801b07d60b801440804465011e20803c08127d3000468800e5c494c00366fcce0006008000ad01e2208004c976c8006c08001fd0b61c0800c08011ab0090a8800808005fb02d938810e0800e870035fc804e08004690045a0802a27ec3c008a04e2f8000a8181e4006615eb6800a40809ac30001f0820e01e03c02ee082a28011a0813af5000ef48020092d340022080169f0355e08002,
  0x80070904f93c80040803b21012894807e087759d000048812608105bb0009e4801408074390038248066080041b029e7882da07281c00969c385801740d7a3002d6113004000e47505800301835f8004e08001e707837480180800b6f03b464800c080518f0003a480580800b5100a434804408004250075948034080094d03cdec803008000d30123cc800808090fd000d4c8006080a10500141880540800373006760814a080cd3f006c4c8078080011b08004bd0113d500420804a870323788006205c4c002204273800c83c7a68004201a93c00ca08d8983000060805c080e0530043d880240800f0b0047e0803c0531880022082040700009c801808001eb08002f502af3d003202ed50004001b2700002080927d0023e4807c08000e9012504809008ef2c006e0817c7500077880ee3da0f4008606f9b00042b82694031e01a6b000dc08022ed0283088104080010101ee90801606156c0110,
  0x8eb35b00007080d80888fcf00004082ca08055fd0007ac84300800a6f0084e4802c07a9b4005408039b30010fc8064080044f00d7ac805a03e3700020048530003613ae1c00040804ecd0243b4803c18fedc000c080116f02547c80c20819945001a488060080011500fa788034080070908009770021610084463938004ea7601c002a0800eb703538880184399980018081293b0001c8802408007f70bb1408006080136900ae54800ebd285800a608001d31e05ac8044089f60b00002c811e08003fd003cd88050082758f00018880420808eff000df4802424908c00280806b2d0004748104080037301750c83660feb78013808004193b808880a8288e0800540801ea102c5f08064081f64f0006d8804e080121f004dac80741e76e4000403c72c007402f3ec002e080b70d00073880120809aeb00b3ac801e08009fd005418808a0802ba5091e24800e084807f000388806427fc6000180803ec300b0d0801a,
  0x80394101aacc80447243ac00480803d4300175c805208a474d00001880480809fc70053b8803808ca02500002880ac08004a3004020802a0368f4001a080350901fa6880360b0d2c002405bfcc0004254dfc000691d9d0005c040198000a087abbd00006c807e0800469004ba8819a066acc0138044bc40022473d600060084cf850001e0800858b2f000ba080654d003efc801c2a5a8400600308ac00ec9d2a6404fe0800f4f013310805209662400805c9954000a059d18001eb9a894007e0801c2b027de080060a42cad00000c801a08002230de760804e080c75700028c805208002515fe1a080120419040042b4eb08000e081f5110006dc802208000df320fb88060d5ac6800541000025080009715cb71008c0b3a98003c0802fed006260803a4136c4000c01ee94014c03fe8c0006080033d1c895080dc08002a1029bf88044,
  0x590ca8005a11c9b401504f40d4001c080009d016e9c80542b608c000608048ef000558807208849b90000e48012342ba0003c04b8e8001801b8b8002c01a02000100d7580000608583c300003c8020080771b007f9c80580803aa501163480a4088394002e954de0015e080026502f6fc80ee3dedf800920e1374024c08000e9080011b206735024c04595c02a008087bb00034c806015280c004211baf00096198bfc001c2176ec004801dbec0006052530004e17a06c000c08000e5013ac4804808010fd0052a4801a19616800822ead6c00240eeb0c005a3ad9e800a80a786800300801ec5004e4880f0080567102a0a8800e080064929518c81140ac97c0144145cfc012c15ec8c03e2080058102ec8080e608070ab006ebc807e17792800400801039298f688098080018da3f138800a,
  0x29db4000c08000fb04740c8056080e3ff000118806c311a20002208006fb01941c8230047f4400120f6478000a080727700b004801813f05c00361015680032080d38700020c8022080009709018080e40800083080037707ba9900d48773100142233334006e08012970098b081bc0404f800f608020b1040c6c806a27508800902300e8003203329c01980802b970007ac81fc0800f290024cc80080a8a94004008b5afb000084800804c9dc0022b805a8008ad9077c001a08000a3164f20803402884800080800829436d388028080e7dd0066d880480802cb700250880140800095049a2080040b53f80132080214900fdd480360800683005418808c0d6f90002e062f3400180b319c004e3c8e3800da080194900341c85f80800371007524801836d8e400420802e57004530800e4dafa400600f727c005408007eb29ea5480a2,
  0x8008f92f829c801a084a5490000e8801604b7bc001408295f10001f4803a0800359255ed0800608005f3012ccc80060801ea100331880a20812d6100237c80d86b29a401c20800923028860801a0800c770014ec807c5b2e040072da66d000300685b00054099ef61000018800e0807ef70115fc802a10e758000c081eb2f000200825e08130d900087480d608d9ac9000018802adb5a84007431aa4c000a08017f518bf28801e263784013808711eb0001d4803c0805d3d01dbd4800c080535d00122480324edbe800120800d1f05cbcc8016080146b335328802c0cce00010008080c900180080442e34080030080042502a4b880400400680038088ec8000c091070023208005d500cb1c81fa08008c3009d5882b0080259f000b8880060801271337efc8032080028700dbc8801e080481d00e4bc80040804a7d00768c80320bd2c0011a080015d080019100c5e500760800985077520801e1c62fc0054,
  0x1000007839b68821004ae680018595ba800300c63180036080548f000414804e08050ed0016b0800801c480001c187e48000c080013d0397b08002baa904002401db24002a05b9f0004e08007c33c3d1c8036080c905002bb8800c080005908000c505605100541b156800041f1c40009c08034d3001128800c0800ac1004830817c6292880190080079d00421883f02fc2c8019e098bce30000248056080428300c6b0803608011ef000d6c804825bf74002273707000020896e2f00008c8070080066501284c80060804ea1001920801aa672c400420800e4b4210a88012080c97900014c805e080a079000738805008019a9000d78811e080010d0559d48018080e3630001bc80020800745143ed8804c08001253b24a0806e080a24300256c8210099bf2b00001c81b408023450007ec824801afe40064080017b0f65c4800c08000f118ea0c802c08011d104819480420beaf003180800ffb001840800a,
  0x80065300518c8022080101f166cb0800e0ce7ec002a0802c87008da0804608003fb06cdbc8032038050004c5105b80002080c0130008148142032e5000bc08002ab00afe880304456d802325200d40008080003d08004c70989cd406c080139f00efb4802e08001b704d5b080ec176948005846f788002a315d4400860800d8d007e28823e08b5dbd00009c8296080008308003f50811010004268b78000e41b174004c08000ef0993fc804e8440f8001a0981dc001862961400160cbcb8001a08004c100394480160929af1000018806e081de550004f4800a2e43b8043a4b817c00187877bc015a0216900018080003b20f7c0802404b0a8006008015b52f79488002080033d00b4448024245dac00604055b4001c16a33400200298b400fa07efc000720802329000684806e08001b100c40082dc5b763801fe08001a302d6a48082,
  0x813aad0015cc81046a052c00360abb34f000008805e0800a31022d7c80180801c73054354805a0860fa700028880120800be1003bc480540800af30272ac800e06caf0002224182400a224d42800240800b99006900808002660000cc08589eb00005880dc475fb0045208e6f1500005c804208009050032a8803c0800fb55a9350803c08002d70273b88046080015100dfec801808002cf08003370174cd004a08029870009c88048082ad790006e88030057658001608055c90215f4801201d2080074080edd9000220802e08002f5007a3480ba08001cd7a67f080660806f0d010a34801e080055100bd7880743915e000220aab5c007e080135d00eb20805429daf80062080babf002ef480de08005d500cf9881de040bb402d2080329f0018f882bc06fde000300801087003fc0800c07b948003e08060650029bc8078080e6d5000e8c801008058030083048020259c04006008017d50015dc800c081fb7d000bcc8018,
  0x801949004540803a02925c015e0800481005ff080820805bf3002724811608030a303c52081ae08024cd0017dc814c0f35d401262cde6000360f3574002429608400780800bdd0014fc805e0ba840003638628c00480809f4006e080075100a59882ac08000b30482508016b4ec0400cc080006b02e14c805a04d0b8001801fd2800480800305048eb8805006eac8003a0800dff0e12ac8054080a2c5002bec801e0322e0009208212db0002b4800426645400020801f0d001c10800411164800c013eb88007808049df0029b8804a1dca640004179cac00320391d800a208014e72a664c800a08000b303732080d4060c3800340800c310d87b0808a2106e4004839ee4401b208056ff00902882dc080023908004ff0094710034080002507de0880120802bcd018bdc80c66618d8000e1ac464006c34c89400d00bcdb4000c,
  0x801c2b0093d080340800943014e688044019fa0000c0808a770003c880480997e8003a0830e8900081c800208005cf004780809c08023c5000a28803c33527000160800071080018d1d7aed00320fcdc0002e081363f00017480500800fe9001c2480220824d3f000300803208016bd000d64804e6c7a0001fe08062ff00aec480640211ec005a08009a92e8c18837a028a3c01600808867000fcc806e6cd82801aa8231a4002e1990f80026208d3c00340800481006dd4803c210984004e08000b508001d3091081002008015970059c080c601b3740052363e7000380812ff50006e080480806779004c30802408000ad076c48804c0800cf10018908054080009d47662880c208623e300002c8046080085f01e0d8804e0800a21018d44801e0801c99000d20806e080080f04359480540805c0902bfe480040800119080022d03b3dd000e477b680070080189b00b628809e08044a500df9c803402eb84008a080059900e4608050,
  0x80177700238480ba0800b5100f84880040801b910052e0802608007bb00851c8046080002f05b9688080080031db984f8800a0be53c00a2080152b113850801ad6bff4006a6b908800a808065c50068b886d40ff1900018080017f0698008022081b87500126c803e109b40003636fdcc0078083131b0004f480640800b8905271c801e0224a0001a0815cb50001cc80040802ce900354c80c808697a500014c8028081112b002d0c801a11977000ee0827f59000c3c803c080080f01035c80243bab34003c8435ac00082da634004808015f700d75c805e083be490004e080027f0bac006608003370533b080480803703047e4080100800025230be0803203ba4c005812d104001408031430036dc802402a58c019614c85000804305b002980802ba50ba3c0816e58feb4005a08009ad0092708194080098900d61880e83e12e800ba086d43500003c81620806c050009008038,
  0x3b6c4004e080028308007cf0062e9004408003ad03a00080700809d2d0014a0806e0cce84002a0800d7900149080100cab90000c080014b014b6880b408002510757b0812008002570635d086ba080d28b00021c803208000bf08001010c2c19000a0600cc00260806fbb0002388028080096b007068802419f2c00030b470e00032024754001e0293c000840802bcd0459f88006476d8c0036285c40003a02b104000640ecc0003e0802e07000f8c80e4083616300016c801e042ec0006a9433d400120800ad903a5d88026354a94003408000590432fc802a080003b07e240c0085f6a1000c00800b65002b30804c0802f4b000ac880d4080841300b3f0864c1e2358015e04b01c001c080072711f73c80140839d6d000254804608055970058b080600802593001a708024080013d2970788018be9a28001e0834c3f00006c80328c9f98002a080bc8f00017c804e0805f110003388006,
  0x8000c508001610c2881003c0800cb36b3f288008080010f0f84b880480800c89002a08803608044bd0011d4801023c1fc001e069960005c0803ca7021e18802a84cbbc00121e257000c408003594a7408800c0808f6900e5b08026080035f01841c8072068e60001c2109a8000808059990074f8800c080a4b900e740809aa79a2400142adf1c007e080011b080013d0c1fe9001c07abb000c0080c7730011d080300814a6d0038108048080153d001a40809808190fd0007f080820804643002b2c80440801a7b01686482a00839aaf0000c485940800599a9a72c800a0800dd529f0b880500c0698000a33fd74004a07f0c000420bbb5c001c0842157000234801a20a050000408023830029e8800c08084610017708036147a74004a1ba090004c080010fcf87d8801e04dc04001a08007451b74488016054dd4000808002570800371027435001c6f3f54003cb332a400aa080fb1b0011788022,
  0xb1ef5400184b0bec002e0803b9b002d00802c50b61800ae080b5fd00b08c800a08003b3010a28801408085d5003050801e0800cb3010894800402b02c00240276840020080594d0003ac809608151db0002a880524399d40030080c8ef00783c8002080015b1d1c7080060800371016ccc805e08001f711c3e88008a85d6800ae0800f9534aa64807e08336001420804bbf00048c8078083a27900005480a8cc43a4033608077f900297082d20590440024083c8e10003348016b89de800260b8b64005812b7b4003601b6900014081718500017880a8080b79500089880960842f0b000064800a0810f61004a888012080648d001f14801a2c6060004c08001018f38388050080049d922598807c080013976bf3080aa0801e1700d3b480460800dc91d6970803604050c002c0d15b40006080183b07dbc0801024a32000920d2b54023e94968005b8080421f003db08048,
  0x8082f90041388060a6a01800180836869000088802e02a0e400200802ff503b57c800a0309d80012080011b0973ec8048083b5c001a08005ab23b4b080f4080029302f92880600801229006138800c0800c61028230800c043cc801860801d71017d2486e608007db0ea800802a08bb9b500008c808a87ac8800640802479058050803c0817f4b000be8802a08005ababbae4804e080cd81000a9880481ada38000208ae82300002c802a01a980006008020650071c0801e08013ff000eec80280803347002274800c08002ab90efdc8002682118002ec4647c002c08000a302b36c805808003130d3d9480020800fad002f9080be0812ea500213c80420f4830000801da2000420801aa7000a6c80240801619035e6c800a0800059080009d1a9dc100140800ac1083c98800a07e66c009e0211e8035e08010730dacdc81764d3920035208001510800295068c1d000808006a103566c8006036520000c0817891001928801e,
  0x80040f01508c80100801543014e7480180813c25000ef4807408002c5015f2c803a08065a1000ae0801a08022bd008884806408002e7526fa4805406ea0c00c008013d90a4fc4801808006f77ab3d480f6080006d0800199167e2100e608037010008d48022287b50015e7230f402ac080093500274480525841480066080336b0021e48048080026b0613bc8024080103d001464800c07ad5400ba15e508002008242cb0000c880f408003b3148e0081dc052a0801725173a40026d1f6a80060044488011408006f70081b0807c0800883019548808616b3740016081c3af001e0081ca08093c700046481380800e9b0abff4801608003771aebf0801e0814b01003324800c036d140006080009501c2f08012080098556d6548024080812f0005f480f002034c0050080077300859482620805f950018c082240808bff00035880760d5e1c00620c6e480088084858001e080475d0358ec80da082349d0007b88048,
  0x805f7b007ad0802c291a7800c40accb0006e0800f0b005104801c080011903e6c480360801e49000c90802a08bc14004202cda8002c13bee0000609d9f81000014801c7339a4003e0800da30128e08076081b26b000414802a290220012001e8a0006e081c5910001b480ea16b4f003ea9e9af40196135ab000aa080733d00229c804e0800bf50091c0803c1fef58007cccd9b0015608020e7071fdc80c60817795000198800c080313902070080080802e1f028e50802e05b7f400021f45f0004608066eb00909c800c3bdf2400600753e400020800647448c48804006073800960801c4b0022a480ae08000d3080013d025c2101940801a03001f88801019bc780068085f79700009884e00935445000028801608057230017f4803e0818bef001ca080060804b0b0163648012dc351000100817143001ad08018080018500fea080380801d53014890808a081295b0001848048,
  0x8003f10220d080b8080001d080063d0932a10204174048017c0d0f6002e80a3bc13000010817e0817df1000a14815e08007377901088016209c7c001406af0c004c123bdc000208003df00d31880544000002080007fd5838140580800d2b02fc70800c08073e700b9888008080bb61001468808e08000df60666c800608074e7001e00801407e748007029197801146c9750000e0802a89028b3480820800ef900bfd0801408016071a95d8815402e9e0004408018eb000d488028080161b10a0b880780800e6b004e4880d409804a900001082a008011a500bfb0840e0803445001cc480280814bf30027e48006085bbcd00004880143d8a700010080db31005df08024080006b0360d880120801bd90195fc8038080358f0009a48004080006d06f36c804803a14c003c080288101098c805c070a9c000a08023c90012a88062050adc0016080460900d3c8802420e38000aa02872c00664fe3e000e8081d7650001b08030,
  0x1c9ba4000608002691e6e688024083fc6d000070807608022630009cc80420800347007fe080320f8b1c0040080108702a7448006048ab0001e0800fd1003fcc806008024af05d9848024080428902619c80320811ca70008488084858a00004209bc72d00001c805202aeb8000e37aa04001e080003b0800137046a810418ca13700506106834000a088eae100009080180ada00006e0803307000674802834686c003c0801aad002cdc801202eab800301dad38000e0810d210001648024083354002ebf6cb8002408000b308000c13680d14002081689d00068c808a088056d000028801c0e3280005c08b5933000028802257f48c00aa2fb91000120b436400060823263001100800c08009a300bd38800410896000ae0800bcf18e4cc802a080215f03f750802a6d8f5400d402621c0028d4da740018033ce400247c1f4c006208b2f2b000038800c,
  0x8013f3006f8480a4080fca70003bc805a08012bf00ad90806404b828003849bb4802d62fe13c02da02bc3800181a9718002a08000e9080010739c18d0014047c840016a07340001470a4c8002408018c100f6b0802a02770400be08000a3086100806e080cd090018ec804824c6a4003002c0740064080df990007bc80a21eee080012089187d0000b481bc08010f1030d14813e08023ef000b1080120802eb70014dc803e0800287010cf0800cafb35800064f02f400540809185000844804210000258fb6a080a00ec9a00230082e771000280807801a59000040272e80056080383502038c8018080013d016784804c8b511400780806dc300189c802c08001b100c14c8078080ae130004ac80641bba24009208002510800971006a9100a0080071f0258f0801e080046900a2e4802002938c0016080f503005b9880180d3a2805540a53bf100001080e8080013904fb60827e,
  0x80016f4655f0805a04b424000c022874009c0808c5d001f4c8016080001141eb00800808009e3084a10806a0800e6b289dc4800864700c000c04e3140018080032b00e32c800c0eb7e40004094bfc0042082187b0001e0800216c7fc007e08005cf00826080360fbad4008408040a300857c8060081254b001c84800c0801c4b00bce4801e080105111ed1880940801bd10555f0806c0805e9f000b58801a080f21b0001ac80300c114570000048064080260f002574828a0800859002ae8830a080097712c12c810e291648004e0fc9b4002008008ad001acc8030049364001610000530854d080800801e07109b1080f00800773014530819e081068b00310480de03ac880004029eb000420803d3300147c80320802d89000b78800a088e835000054801e0801fe70008588036bf04240236080bdbb000520802408001eb06b878808e35b5cc003c28c9d40156137418003208024d9012d4c8004,
  0x57d50003209ec14003c04a1dc0072680ad00022bbda0c003e08001af3ed5f0805e08000d308002a5036e1d00300454440014a3996c001e080f257000e50804e0283ac0018353e0c0006895e68008a0806d270044cc804c080ab110006fc80180810b13000bac80326a1708003c0800aab001b20800408020c3025428805608b2d4d00004c84e6daa86003acb2b978013e043bfc00482db5ec000608004d5adce50801408039010009c8804810fdd8007219a674002e080095900dcc88050048a58001e12cfdc0036d592300012130db40058082595d000384800e0cab8000183a9d3000044500a80012080156500b2d480360806367002e08801a0812a4f00427c805a08075bb000eb0805e0800679009804814408379c00ea0800161083e38842008007ed02b5788366030b7c0006053b20000808203350008f08030,
  0x80017b010a7c80080802a730468bc800a080059f0099908072377b74004208369bf00004880aa59408c002e08011a11634e880f80854e7d000188807001de6804aa5a93540360080110506294c8026080010d308e28807808001bb5afcf8800c080151f00be408078bdaaf0000601a65400340800293080051b006505000204a0f800280804601008238802a3e0574000e01a0d8003c1719e00042261ddc004608017c9001cb0803008002a5dd3c1080b64488dc015a039d5000200459d0001e0503e4002e08b3f9f000048801e0b853c004a058b58004608006f70236348056080191b04c69080180d8580003a08035090006548066083468b0000c08008282fd0002a09a21a700001c802a0804919004ef880288b3338002c08001a50144a085e008010c100e8e082dc0824fb5000cd8804e08000c1020fc4801a0834ecd00035880040800a7504d79080240800b230026b8800c,
  0x14ce40004608028970116ac81b608039dd02977880a40800b5700340082bc8b6c98005a08002d7d14654800208006650436d080f0082af13000530805a080157f00118480ba0800425007468801c08077a7000c9080200891a770000508090083913100071080123e84bc001c0800409989f7c801808009eba6b81c8054080142104a45480020590d80030080769f0166b880700800ddb05458880080800f47017eb8808408492cb0000a0808e2f6de4005c4a094400124200f8001c27c810004e0800fb5026574804a08020e300a340817e03693c0182080035b24acc0816c08337150000a881762abdac018c08031910009bc8300778d0c004e0803335011a58801c065d300006080108506cb1c800e0801f7b043bc88024080356f0106a0801ca4f3e80098892868004008136130019f8801a080188500320c8004080836f0006e480200235b400c60802ea3003e508028080169309cde08042080011908001df09e8150114,
  0x8011470052088206080004308000bf04b6bd0420082f4fd00023c82a67d29d0002e50145c000208043e70011308018108e8000220806a9100027c8078080264b00063c804a08047a5000db8805208072550003cc801a080092516f3a080220803edb0404c4801a70af0800161a00c4000c124cbc00061cd838000c0c2400006667babc006c08a48c00f208efae3000058800608000e954dd14802a0800a4901f4f880163d9584017a080c42d0002e882b8111dc804d40e39a0005a0801867006eac8014911a7400460800511039c7880089f1538001c1ca43000661349f4002617fb880018080f3c1000d788006760f840048084f85b000134800608001390239c080246f0f28005408000a3081410805210ca340008088265500004c80240801b9d02d3f480360801d1b078448825e043d440004081b97f0000cc809608140830004f8800e068ee4004e,
  0x25d58003687956400488d79bc000e0800d1f28c310804243c574007c0801543004cd4809c11aa4400f00800653019f14804ad84f180006176434005808019310333fc8002080074b004c1880660803ee70590a48058084445500012c8174080534700dbfc80840ad44f500000c85dc080033d04be04803250ca400004080157f0f80b88002c0a8640054039d84004608000b3021000800e966f9400780926a4002a0809c6700d52080547af8a8006c403ea0001c080011903f7c880320c414400040807019000594806208001cf08002830865a9006c536420003428ca8800140800d850051b0804e08006f1002bfc800c0800c6100436480be0800dab012420801a02170c000a87a0f800740800101657af0801e0845a670000bc803a08042e3000fc0807e1d92d400060807771002478801802560800180833221000678800201b98c00c605ae6800d0,
  0x54f7f40012095c78007c04aac00012c85c44020607087002c80806cf5008e80800e02e634032e96c10800e00596480034080008b079f2080240804c0f01141880260ac8a40016080306705b0e08054080089f001ed880ba080341b00605480300815bed0000cc80063989e80012080497300de0c80080803e1d004574803c387afc005a0978985000028803033f36800fc0802ec100a460800a07a63400d40349dc01fc0b205c01ec0a48ec900000c803e2663380252827aac03160800923003078802a0817e250003848012080327502c0d0801e6d18bc00540b0d540008318cec00160847873000090805008013af003410800a0850bbb00006c801e24be80000201b7cc005e0800dc9002640805408028bb01dbf880260d74ec009408000fb02fed48002080007f3d37e0801e08084f7000244806c0800c41005aac8036080176326c12080ac,
  0x24751802540801b2f065cf0802a035a5c001c05eadc002a08a1b0003008216af00021082bebabbd401200805afb01ca6481ee08054a9000f38801e528e8c001608000e9039ab0804208005ab411f54802c08030d702a94480300a41bc005220b5f0000e7f879c0010053a3c0014080046304fbd4804008016d3001e5480380813ecb0001ac80061af7700058036cc001620a5c90900000c805008123dd00104c808e08005db2946c081ee177f04027c082227d00025c803c08005b30076c4800408a4740078080010f01c71c801e7b234001220ccb533000004800c080004308000950db8e5000a057f300032acee14003a081610500178880424657ec001e08327230001f8801e083dc7900027c806e0801ce1092ba08036092b48f000044801619f758002008131e70008d8805a0805e8b007edc80120802987051d1080783800002b52142c0040836ea10001c88078080d6c70034688056,
  0x1b5bf8002415f7500014020ae8006a080017f08002870108850018038c7c000ed8e5b8002a380e6c0060080442900a94c8028080b81900021c80020355a0000a0800a49002ba4807e5c6730000c0802593054df8804e01f524003e4043e00036080db8500025c80643021e400aa08064f9005ba880d20931dc0036080ba250006f8855e060d84040e081d1c1000550801c08094e70001c880500eef5800520302dc005408034bb04a2bc800602ee00008a6e781c00180811f050000cc801e26e680000c08004433b7be8800e45c2540016080fda90014a080143408280054080b6d70055d0802e02dd5c000e7fb6980010022f38000e0a786c001c1da714001e04c2d80048080f13700628880140874d0001e748c4c00360617f800780800abd1d9468801602745c012606c1e000e4,
  0x8008ef0040d4810208011834958b8802c0808c8900374080100820a290001e080140879a7d000028807808003b900cd288034080759d0004e08038080139f0051108004080018d031368815e080395b00a904803c08004490056b4800a043fe0000c095306100001880260801d0900a9dc80b20800d2d03b35880bc0806aa300f0e08078080004f05a1d081061ea26c03aa03413001da400b4400a20800a1f00a64880d208077050003a480ae080018d0c5c18809a31995c00307f0fbc002009d692300001c803a08000e90c909080540265f800901993c8000e080055700e75c80300841ccf00026c8016b26fe0004e0815a0d0004ec800e080746b002b18803a60b5740008a344f4003490f7bc0024080078d009d2c8048196be4004e08011e7011a78819a0773d4002a08000110800745132401018a5247e4008a080049d11f3b886e60803fad002d04800c065f54000408313c0008080184d000e2c8082,
  0x22763c0064080188f0108fc80f80802c5700060481ea08001850116e881100800641033c38804c0800d8106f840806008001e7ab2b8081b8081097f00121084360800841001d948032d481c000240802b6f0020d8801008000ad12814880a8240f4800321589ec001208000951dc9008016080c64f00777c8014081f3bb0009448070080099b06558c808608099cd000ac080840841a170002a880280812f83003c788036080f89f0000fc80680800bf5005d1c809a03c288002008116c3001178803a08015bb035244800655b828012e0817cad0000dc806608004557514508052022cd4003808c559700008c8034083444b0001ec801409bb34006c1359ac00c602eda8000411d300004e080011b080026b00de6d00322dc80001f633d22401e60801a050015a88464080080f002780801e0ec71c000a080d98b00081080420246cc002a0802e79000ac88008052fd8005a0800ce501cea48064b2f47c0018,
  0xca374001e0806ff500040880ae0720e400840807e0500030c801408121f700017c800a1eb0b8001402e9a0004832ec30001c080134304db98806e02c3e40016080b56f007d708044021cc8000c08002b3328c30804e080100300526c80960804115041de8803c081b1c3000410804007c7d0001808003550ab9c0803c0c44e8000e088844006a01c668003809bc1800042d1f20002a08004d501e30c803244ff98001e0939c75000014805a1d97c8001608005db029e2c808a544bd8003c080074b7168808012080850d00042c805403180c07a66f51f8004e13e0f400180800b151850b480580744b4005a085cab5000078800c08000119134a080264fd60c00040800071334404801e1e4a70006e0800c6105bc24801e080247f00cbd8800425a370007820da80006e326e240024ba23ec005412b20c0018,
  0x81117900015880d00801b250153d880c05510e800c6b38d64000e6dbc5000101565d00054080919d00aba880240800287036060800808002cf01853080be080025f007af480560800af11adbf8809c080194909b9b080120459440028081439f0008048140ab45d4009a0800c5f002c588122081f25b000cac807e02391803c6c6993400a60812479002850821639336c00e408000ef08004cd02c1e5001a0941fcd00003880040800dc729ee00804408002690255f8800a080289f0105cc80322df50000160d6b2400480800905003e34802c66199c0040c77c7c006e080724301909080e408003a901d3088046080059f02edc480bc0802fcf07299481420804d6b0012c0811617872400220800611a07370809e4481bc00ae764e48028e0803f79002e1c843e5c4b20003001b8c0002807b4b000121d766c000c0cc4a400080801c3300b7ac801c09ae86700000c8024,
  0x1cf85c00100846225000054801831b27c003c08003d7009b34804207f6c8011c0503300252083084005a0800841101a9883340804919000f90801a08015c500647c800a12412800420205ec0032081ab9f0007a080780f8b700076a8a9ec003008003013286ec80800800cbb0054bc817e300000379cae8c04808025cd00565880b6088c54500012480420805cd1006e788004c57a2000500800445028cc08004080cf5f000d08801a08002cf4f853c801008000df014dfc800c2c7cb4003c0802923000e34802a08001c901398080540c26e800742590d001a40835c390000e8809a080067922b57c81a602efb8001e0806a9301309c801c08003cb8b080c805a03ba0000420375fc00fe080092306668080f408006c508b668803806b548042079e5a8002e0645b4000815d9c40022044148002a0803c0d0102b4801408001070695bc80e408002e301f834801e,
  0x5474c006ab3ffb8004808007450074b880360818a2b0005c480140a2a7c00b208307990001b080200d3a50013e8fa78400fc08016d30030bc80300347b40012272e78007c080047f0085e080140c4ad8000a0841fbd0000e4801208004a910a94080506ae2e0013c0801df9000d68802408632fb00006080182334f0000e2bc16c002a080243d007fc080102000005dabce080180800239135b70801a3e812c000a0bd7680078080006708001992c7d39008a29d564003c0ac89c0078084336d0003548516080009d0197d0814a246e7c00320806e170004d880220718bc001808b8ed1000054804a08a6f610000d080300801ca300b770801e2282ec000c75613c0030080970f0006a48036080143b066d7080b807a52000f2080195b000f6480ae763de000040582a8001a2abbcc001c080154904911c80aa0808aa30001a88024080170f001430801e,
  0x3527d4006408005a781a0bc80dad00ad801003f823803860bfdec004e080099b001e4080dc08001f70800241073f39003608009ef0ff63c806e080031d0ebc4080104b786000cc15f678002018644800180677d80024162d70001008168ef0002d08066087bc77000084806c08198e900012c80b608045f7002de0801608278d7000144805003071c001870ada400de0800e3b008458804608028bb007b0c805408030a307755c80140365e402b2086287900006883f0135118007e080944f004e2c80ac425cac006208029a70005b080045bdaa80084bc52600024080164f03aea8802a080055d0048fc80021a7400005e080037101f9ec80d20801b05094fe0803210000b5109e148048085cdc00ae08343a90005908040087763b0000908002080aa3500094c800ac92598001808012cd2c188880182cb6380108080da1d005c88801a08001df1a357c80fc01ab9404f8,
  0x800fb309880c802208512b3000048802a0802afb024fb480060800305009fd88054080d0210007b080e4674898001208016db06318c803208000b308000c50a154100340801273341dd88024457830000206f07c003408028310cb2ec801a0800d5500395080f4080047f55d8f8800608000bf02ea4c8002069c0800a0043c3800b601cc0c012a0800a750022388026080087107a3d48066080096b0028a08004080007f022bd8801a05d50c009a03ff90008a984384000608006d904f1d082ca080b8bd0002c483d40800a6300677c80600815f9100032c804212db1000064cc91c003a0801bbf1e5d908018082667b0002a080140c3038002a04ac5c00220b1f6000560e3a1401720809e27000330803808040f7002c6080be080038f0db54c806c366f840018039b1c004e8c604000120548c400e608004a9187b1080242be4e8000608b35490000148072080078b0076b8805a,
  0x8002f5c9a040805808004fd06b010800c93c2b8006e080028757664c80589f5c4c002a0800f6734a328800c0808ad7008280804808548390000908060080006d080010703c0f1003608000ad01f26c803c08240cd000864803208024410043e8801e0800283020e3480c6043ae000de0309c4009c8c477c00e8080055706decc8030096ce40054080009d08001150c98350054085c3b3000144805c0ae9d4009a08ab400104405ba80258081fe1d0003f881c0080d46900013880a80800ffb006a6880126083dc004212729000420b78f4005c0801eef0e4a3c801c053bec00080407bc003408012af2a36548012080004308002cf0ea48100720354fc001e0800139457020805c081afcf0000b88012080cbb900373481b0080ac402e8081c2170000ac8034039774000237d0f8002808004cf003198805a080023301b234819814588400620be6f0007e186674006a08005f30841208062,
  0x31e268000c080033b014030801008003df190b90803c0800859005b6880780800287480eb88036081a7f500027c80ba0430f800020800527003de4802e231438000e08001e70120ec80240801c8d00835c801e0800b991b944880360801949003d9480340803fad02823c810a082d3850000a0810208467a700003483de08b1d750000208276080139d00d69480de197968000a0c5724000c080083f07833c803814b6f4000a0800115080028d0159d900744b13a00088026f7000300832fa7000630804208008ef07ff8c807206b358000c08006fb017f70803244512400b26ac068005c072b50000c0803d730082b8801c0804ec1026160800c08072c7001d28807408002a508003a10079a100460801e490330b4800e0800089080017b0912e9006408017f52ae0108020032b700132081301900051485ac14629c00662dc5380094047ac0001e08001bb0239f4801408002390179ec80240803c5b001714802208001151694d08008,
  0x83a6a90001dc805408000a307acb480060679d8001808002810a89e880101573f800302bf6f8001402dd10002808000b333c5a0803e08189050002b4804e8099a8001c08009550096f0806808072cd012dc080ba080011b035e94803008029f300076480dc08016f9052674827c080a2b30017dc8258083b84b00033c8038080008904b974801809d0b4005803bdfc03200f6904002810bb4c002628492000040ac4280078bf6718018c0800373048990804a0801837132ab48030289514001e75f9a000280800b8d007650805c080247d006db8804205837c00361919a80010080022d1ffab8803608017b30009e4803212cd1800b208017c90b418c819a08107690026e080060804337001f4c80c4080232907b48c800603a98000f84555d0000601efd400cc0804633000efc80040803d6f00b8a4858808045af00042c80600398ac000e080035908004930116390018,
  0x8adb4009a0801073024408812e0800581080063d00330500640b96f4001808000ad024ad480442afe84000c0801ca308817480100d5ffc003c7a2c2c005403f15c006e05015801667318d4004808000e5080022d04005d00e077c50c00d608005cf004a7084ca0864dc00a2118208000a08007b5002f948050080877700fb5480220805fd50004e080080bb4f0000a066384006e02f720001c080134f008c28803e01b824005a0817aef0011c8808a080044302213c803008025e1038fd4806602b868000a0800f0b00b52c801808012b3027abc80322ea87000880be8c000840804a41000a98803804365800fa080430f018b3480a206dfb000a208497450000cc87080803d4301a55c804203b148001a0808a6d000214805e080258100091880924047d40024029a2c0018046724000a9e278800241e2490003208013af2689b48018,
  0x8005ad6635ac81c4080076110489480d88d368c04c20f1228001e080b26d00410c807c02a5340084081851700009c801e082dbf30000608030080001108001250f8a010006096d2c00020813e37000370804804306000b408daf9f000068806c08001fd219da080ac0802ccf000678805c0800e710e7e308010080005308002ef061351001824954000500804e3d01ade0801c084144d000138802a08000f10556ec80240794dc01e00800a6134065c8108080181d002fac80621ed7f800420804dfb001ea4804808000b50b96cc8004d636bc017c3de14c0466397128002a57d49400780800269044ab48014080074b00ac2480060800bcf001ba0800c080382100098880040826b6d0000c0800e062f14000c092adb900001480340803a27000e1c80060800071080008302d3a9003209b2b4005aa848800066d757e400d608008db03922880bc08248770003d080a0080004f0800137815611009808001b129f260807e644a740054,
  0x8d40001180f735000a40800493012e9881c8080a7230001b881b0037a0801de08001e75aef4c8116080083f0d5f108006080013703f88c805885008c005a070a400038a416b0006a08023530b2d948044080544100727c801608000610372d8801208231bf00006c80246463a4002422d25c00120800971004d10827211950c019e08038d50129b084684e6880004608025cd001554806802b33c00060801bd101d21880280836fc700007880780800ae70026e880e60802bcd06593c80040800ed500bab48018059904002a0810c81001680800e41381c001e0809cfd000bd8804001d8c8016a77a22c003a0802f05000720800e20ae5c002a0800e3b04b170805e08056ff001ca4802a1caca0008a14b044004801e99c00722b0a880050090ae2b00003880d60803e2f02145c801408000c708003df03feb5006408171850001d4804810179c003c0775ec00c0,
  0x8669010000fc800cc2994c005a081c8e90003d8800815f12800780a7b58014a0800de501387c803039506c0154080328d002d3c80aa080be270009388084080002f080032b1519c10016082896700015c801208a0259000030804e01af040078147774007208009a319e4808032089051b00001c8022be6b48000e2c07d4004608001cf010410806604f9a400ba0800c730055508054080001d348888801208005097285148024080050b021abc809201e968031202617400a00815c7300012c800c082571b0001ec807e5451c000424b6bf401940801df503fb6c80520800119080025f010591000802d6a00016080015d0245f4803608025e1019908809cc9aef0002c08010fd004bb88036081271300335c8028080758b00e6c48048199434001401b6d400040804b6500039c80063a2e1000fc0802429062cb88024232fb0008c0832e870004288034db15f000c80800c6d335ae080f0,
  0x800b0300819080960b5d6406982037c400580808aa3005a3c800e0803209021dd880122fb93400240873b8f0000d480063c3fb0001033c570005c08016d92ed888802808002231190e8800808066f5002288802208005e7544434802c080b3cb000fa4803c086aae700016480640800607243ad481401a26e400ea0808acb00dc48811a02628400d0083ae4d000054802a08000a7080062f025681001e08a6fb5000084800e0800355005138800c0820449000230801279c9f40034c9e49c000c080033506d9ec80f008063670094a4805a0801de100079880a20a9fd402a2096affb000010816c305dd800d41548d00040080d321000630801a08086a5000af48042aefd58005e05f39400800816ba9001d5480a6080b327000db0802a08637c100021c801e0ad70000480801693004b308020031370027002731001740803db501e848815c025730000443c7e800b4a8bac0001e,
  0x8128cf0009c0805a083e347000084800608154f100018080808f8e8000941fa568033ca4f0a000d408024d909bac8804ebb8fec001e0237e0002ab3fac4001e1fe730000a026afc002a08105f50002288066317dfc001a72bed8000408194690013208030b1fc00002a08017e900852c802430000034c8fec80782d533400e008007cd00aa548058080012520f004802063d76c00fa080146f00b85080da04ff7c01962770b00002083cba10002bc836404a6c401a60800443c538e880480800d010060c8800a137e74009608006f17279f880802271f80030080185508ddb8800c08009f500a1908040d17d50001e080007f080019135057500c601dfb80042080033704622480ce01da6800fa08005d500c36c802c080161900955c803c03bd1400880800a9f2eae7480320801079002c30802e091870500003c801403cc94000a0223080054,
  0x8016bd1343e080662f706400485a9acc004608030230011e8801808005c98b7f288036086a05b0000248276080bd5f0001b081e808001f302eae080186108b00018cea500000c0800a7f1fd12880728962ac01180231fc00900801bc5000e6480a2075b70000c08004e105a678804408013430216108066078ddc00120805fbd006220802a08001c10160c48060023b1c000a08001a500cdf8803e0845749000334803408039cd002a5481aa362280018208008bd01330482b2080917b0001a8807e0803941009344804683c430004808001079b3a00800c0802345000d3880600800cfb008ef880c60801fb501533c800e088a12d000080800a085b3d5000054802079306c00060800185016c60806c080da05000d78805a9c5e3401800800599003f2c81d8080227509753c801a080038b2b90d08004a1cb680044080035508005a700842100d2080015d00e7c4801c0800a990049d48048081aac5000414808a41c7600030,
  0x1b8f100270080083fb4273080566a258c001e080040936b1f88034c12b40002608006a126d9a480be08018fd03a5d880180839f590004f88008081774f0002a8800a08014d504464c80206edcd4006c9059fc001e0225b00070060690011a0802e0300311480300793bc00142b0b94020408001b1015604813223ea68010c081b8930011108132080599901335c8308d644340010084169900003c8014080028108005a70080fd0064603024000e3b54b0006007733000520800757011c1c802008003fb00c95c80545a301400041a37fc00061420b0003c08263330001f88048319638002a0800bb70039fc809c080002b09d794809c08018d105a0e4807408139db000e748030080254304303c805208002830a4ad8810e02d564000c0800503015e0481741079ac00740800239014adc8292109dd000360a24e8d00000c80020800313c49ca080580800c6d07f0b08008,
  0x800419632654811a080263f00098880b408008dd0078508030025eb0014a080079f00ce9c803608009f7182a70802e073be400720207900032081960f001e5c800c02d1ac006c08014210032bc802e1e83a000ce1889ec004e080098f0083088168084b49f000058800a0451a4002a08008efa95090806e020474003a08005ad007fe0801201e8340072080012503b7d880720800025776db4802a08020110f5460802a080419300bf4c8012080078d0245b8800c0816471002070801e1266cc0032153d70003c055fa802820a7f3c0036135e08006a081ee090012e480060813991000168808c08001a503df90801608001df080028d017755002021187c011e710c2801440803c650266a0800e591f74006a04107002700444f000ae08036e3003a7480080805df100bf54801c0800bb9003144805008001f302333c80c008b247d000014804e0fba70007e080266501639c8202,
  0xdba3401ea0800bb7007de882a20800cb5047404821a082d30b000870804e50ac840018081302b003f9c8038080eb6f000a7c80061b8228009c08f1aad000050801e907dec001cab5bd4002008001150126ec80ca08017d520c83880800801b65003ea88046026e44005c08004490eba9c809c08100ab00016c80343748bc0014080059f06e1f4801208004e10184188096088cae300005c805e2920b000bccc021801180807741000258801855baf802e4068e10040c0800a39647aa8820a0997a400020800a9f00a7c080300cc3200012080024102478480340854dc00063afd88001a04ba04003608018d1120058804c07bdb0002c08286930002c8802a58c744000a2e7d9000020800aab00295c804c08000973528cc80d20809c9d0036f080320892d8f0000ac80220800067039d08813e028f8c00665a13e000302e464002a83ed7300012,
  0x803c43017578816c0896e2d000060804817331000260575a4002208039dd00060080480229b0002c2b2d58000a08006d3002d848002080005902d500800a0211ec000e08086e900229080220809f6d000c3c8162053748004e3b8c74000808021b503b2c48048080035b5fc4f4800a08002a5459d68811007a43801740809733002110801208002651d727480820b26f8015e080052700b4a4845c1d0824007e0910f4b0000388022080163d00e25c802a08006230369c081220456dc00be0800259030480801412fcc8000c08001b108003050220410070080abc10012608018495e100018080033d0414008062080b26300017c801c080146f01202480060ad118002c0240a000480e20900070335250002008118210003d080c4284178005c080011b080018d06c1710006080010d120c7c805ed9cdb8000c0808d710003f081402662700154bc2c98015c080019930dd70801a,
  0x150fdc00ba080139d01623880301a5d78002a08032b300319c802a08005bf0077c08012080031308006d3004e35003a0606480122539cbc034c0807e010010d4809c08083d700036c80180801edd02f0648012080349d0639c080b6cf476c00ee685d580194080dc7b000fb0809c4cc4f8000c0801951159b00801e0807f15000cf48042023540001e080191b001684802a042770001c093fd8d000018802a08024290012fc808c08ea51d0000148016080007109c4e080c028bc600026087a34001e08000ef03f808803406dd7000180d8840002c0803c17001138801c0800209097770801201ed14000e08194810004f08012081b59f00170c804e080c28f0075b08042141cc400762a2040000269c514012608005c906f230804c08033a301762880cc0a344000780924c13000030822acdec4c028c140ae4006214e160000608064850002fc801816642c0336,
  0x8035990015dc807608000c505070080980a7b300006d03b440012080143b0242e0800a08005e7002bec8068081cbc0178080360500b6ac825a058b8800040801655002610809618291c0026153c88000c8e018000cc08002d700d05881da122824004e083a3ff0006b880520804031029ed4801e785b380008080843b0089f8800408e9b39000060801e0811183000cfc8026080a0bd000268807008000a37e2aa880061245e4007808001c10e9afc8014080041b011f6c80460800dd3035fe8837208386c50000848014080006b0800089027f5d0006075d1000160800de500e9ac803e0800f53002578822c04455000185712c00222080013909465c80500800d5500f2cc8006081ba3d000130803c167978014e045b4c0048080008315b63480960800b57141180808008ed80003603bb0c00820804d4100a590800891a500009608004fd06e0b480287c54d40078080f8cb0008ac802c,
  0x802735000f088084030e30001c67a178002a0800da30326f4808c3a028c001c08007cf00c3fc80060800bcf002c2880147a858000180a4810043c080413500ee08803020d618002c064ee0000a081e71b00017480ce08005d593fa3080220e661c006c2115e4002604bde80094285ae00002050564004002e884003801a374004857d9e401500811659001ed480f60801d71000e5080cca8c1d8000a0800b150086dc802a0800119c99e1080480addc00008080040900aff080a2135f1c003414397c005608009d92b3388805819834801dad4163c000c08007615baa0c82ea140c08000cbb77500088080001708004552d0121004a419f54002808020a10a05e480aa08020ab007708801c1c9ad001c20684fc0116080521b034f408070080070946a46080320801981014d3480c60800abd002fb080340800aa90b6148800e,
  0x801ee30d611c8078080b38700014480240844dcb0000fc805608012bf0010908112080180700b2bc810a080062b004538825ca36320008656b21c0034080027704f2cc8044081e46100032c822608005d500715880c00800481048648800c01de80000608012af0cb6dc803608000e3080010f01fff9003808002950057e880700804f2d000708800e54e2ac005e79faa0002c08001670b6498801015ce28006e024ebc0018081784300082480240802e0708935481441598ec00300802fcf014e9c8052080228500970880020c24ec003608079b10003f88564081c5ad001d3080cc227b78003c47ac4000f62029cc00040800115080033d0197dd00507606ac0016080050b020e80807e0801d41110544801e0205f8004e08000a7080024101731d0066080c39d005820806c1d2a28001e039a2c00200807c93000c1c800a08042d3001c9880de0802f750480b4802ab7859800180dc278004808017330021488008,
  0x36fc0001a39c3d4001c080097702a83480c63a2ac8006e0800d8b3a960c8064436584006602836800448d2a70003401ab380152080023b03d84c801608003a1dd4f48803c080006108000b5113761000c0801b3b01f84880060c6f84003e0f0580017208044bd03c414803c0aca6400ba0db0f0000275f044003a5a90a8001e08dd2e70000248018041ea4009c157dac003e041fc8005e084216d000204805405be6c00fe08001c9c3c95884b63c1f6c005e08000ef080038f01323100026f0f640006361780002208ac5400180817d8900015c800c0813bbf00210c807282c290001a0808021001b1c805a10eb6800400996313000018804e2c78ac003e0800a9901b61080221bb7cc008ca351dc006409800400185226840020081cb070000f48054080161500b76480c407b294006cc0e91c0060,
  0x5b124400300800139660594806c08104090025d480600801e8902c46c80a80800745051aec8030476544004e29d16800de0801d5d0f828c802c080715d002eb480040884a1500009c806e27f5e00054024788009c081ac0b00010080240691d8008a08101c900050c80300619040018080872b000fec802e72f858006e08906c0292062118040208001c96792fc8104080905300172c803a0809e3300b9b8803808016db0230a880045952c0004808120d70015f08062705c2c001c03cb0401c408013df008104806402805c0056084c339000038802aa2fcec00307ee7dc000a0810631003e7080c8097a407000020800a01bd2c012611bc8000b6081919b0026b4806008001f701142c803608010870321e880760800371053544803e0a8280051c0bf128001608095270002dc804208017c90012488020080a2af000218800608038d500accc800c0801e13044f0c803a,
  0x81e527000294801e080013d01c7a0806614affc0080956a6400a8503ef4002a08003a9070b708066082fd43000764803c723fac001c08e9a40014a9ad9400120801bbf003428800a0834b5b00009c8066082c0d5000258800808187390000e88054080141b0b0210800608525c500004480d20802777006a60806a084af9500015c810e1fff50001a59f70400761f85d000d2020f7c03261f5160024a4a57f402b4087ee6b0000348078080d71500031c80120800e17019910801c0802975025098808c0801c4502a700800408008f901ca2880080310d800361c83ac002e0806415007620801e02f9f40018080035902175c80563df018002a08007b501fa8480460a777800920803923000b8c800a0800955017490805410a868001e08095e900060c805c178ebc009c080371b029aa4832e9a224003200800d6939d480801c131bc8005a0dda24003c,
  0x80bd19005c34805a08001b7036e28801a080631d02301480401da084003008009ef0f291c801a0b00f00010080059305e1108072077eec00660800509028aa0803003ce400002554bdc00782d777401d408001a504686482be08016070015b8800a080d2e9008cdc802a080bf8d000840801e28641c004e0889edf000078802a080004f08000bf1e57250024080103900ab6c823c08003e5005794813003a0ec00262a606800840800049126da080960803ba704dc8480640801d8700cfb480260ef86000c0080183b00fb60802408005652efe28801e4ecd0c001c0800283911fdc8042082fa9d0000608030923f40000225beec003c03db5c003a0802335058b3080302bc410000c1db908009e080017565d86c80b2bc1f480182081540900064c82e2080055d3741d0801c080064170438883f60801115013be480060800305018240802a0800be102163c80140800ad900a45c8010bab1cc0084,
  0x800c7701b008812408001bbadc520817412c648004403cd10001e080134f002f54803c08012cd1647c4804287054800fa083974900042c801808016eb143e14803c3417e400320805a1100605880129186ec00b208001250ecdf08006297d44002c6c6fbc002e514ad000a86973e0006201f0f4032414d1cc0360080169f00c4348040044eec0012022a100050080ab9d0005f0800401b8e8009c29937000a20cd8e4005c08026f5010b3480421508b00058080201d0007e080380f9130000a08506110002348008d8d784001e08863110000b0802e0812cbf0001bc803c04c6ec00ea080204d02305880560805a2f000f748070080052901c5fc8020080276d09136c80100811c17000c9c803209cb3800ac0bb44003a402fed8012c044960016808001190c127081200803edb000eb0805e0342fc00aa4ceb80000a,
  0x807e05002dc08170091b2dd00002080700809113000600808a0800097019d04805c08368c50000748064415c1400265ae0e000060d1ddc009c1ec76c00461afb5001200299d000aa01bf74017e2694c00356091bb0700002c80060824ead000088800425140000200d82c00018080011503f7708010080002b080085306e731007808002bd05e380801207fe84009608015430381f0807a76c99c00a8080003b23803c827608ba0001a80b70f000327b1154004c1835c4001e08007d31d3388802a072a740002080055700b6e080100803aa9000900802c080094943c7d88010354e28002008010f10014788046080230b07b714800e08032000221439c40020081011100067c807824a144006404770c04800805a0100d4048084080017f16be4c80127f81080080107908008408000bf080019901af51000a080159b0185f48050080563f0031cc808a,
  0x80035f05391c800c08001190786e48006085584900003080560800f4f0042ac802408001b70206fc81380391dc00300827db1000064866a76f00800060aade40032093287d000038803408003b94d0d00803cc8fd48003ea333cc006a08e488000c080e84f0005a080206958a0002e0bcea4002a080008b08001bb01f3b1003008006c51715d080b0080894500067080124f460c00480526c400060309d000b4088418500002880cc0801a210059f0802e08002410125ac8018080e63f000d2c806c021e04004e4a5dd0000c09767f1000018802408008f9002f10808c08005cf0043e8803c0842c0034c0831b2b0000a880ce08de6ef00004c80726aa9f80006080cc4d003e24804c0801565002b2c80c80806557004d548046080909d002d488006080164f077c7c8084080025100f6e48012c582300002080118300124c80160800bc3005580808a0802ba50023f480a80ed594006c4170840042,
  0x802add01c150806405e51804ce1146cc0122082141f0000b8805a195614001208013af00131080760802db50007ec800c0800c951dc00480960800b1b8acb4081800ebd40010e98b35c012808001eb05f3d4805a31c5e0000a0260340012bf8f08004a0805381007444802a0356000046039714000e08020c304dab880540c52d0000608054530006ec80160800ec30251e880129f1ee4001838e32c00020801b650e846080720683ec00cc0800dab01e94484260800373709ad88088080028712aea8806c080004f0cbcd080d406eed800300eded800f408000b508000e50190810038081449d0000d0800c027da8006674c8b400060802627071d20801001aa00000608000c508000e906ef650140088dec00340800d850022a4801ac09e98005a0807dd500048480e20842a0001808001336d4fd080f20e09fc0022080007f287d18804208004b100648c8078,
  0x8013df0012d883ae0801541006d2c80600802c77006f54802c0ebafc00121f0d800034080006702713880060800ed1003f8480a80612cc00020800167100478807008000a705de28803e01dbcc003c43d86400120824d550001c0807e07d0cc005204362000143c2e18001e0800133308edc814a01bd28003c080568d000cd0804e93456402e0b7e49c0008059224002a0805723027670806c25b6b80030064078000c0800053421d20803002c9c00030080002b08001611d7e210016083d62700029480a46d07d401b601cf00020a3f1afc00d6080004708001bb54b7c10002039b84002a2454f8002808021fb000c7880f20553540060082ba5d00044c803c27de7c00345269a4001e095b6810000188006ac34040024080016f0ebaac80780800f4d02499c801e080013d013908806204f3fc003408022f70028bc805a080024100e9588044,
  0x80015d01f5e4801a080026901a0b080c608001cd09aff4802e0803871001cf880020813f690008fc800c4dec9c002ecfc2700060023df0018208311f300015482d008016f9000d848102080217d0cc878829a08068390021448064042a14001e021e70000e0800fef003e8c801002cfac0036080207d01426880540858b35000120801e227afc009c08016750a8864803c4fe29400420809a91009db080780285c00030080152506db6080bc08002c5006fb880123dadbc00461abe78002002b5e8000a08330fb00030c800201eda0002a080100f0017b48166080d09f0081c0805a081bb8100011481e613e9c003e40319f800a40967f0002e080085901b6248062081702d000490810c048dc8003e22fe640012080025701a978801e0f9b14002808000c502817c801e0800035080015d04b691000808001e7016a0080180800e5700fbf08060080399101ef708016080650b0004748066,
  0x80a03900035880964ccd8c00d825abfc017208000d308001670ccb2900a2083a1690002ac81d6130c8800600808f53009388800a080016f0b510480020456a000340b69e800a2084ec3500006c803c0238ec0006080003d08000530728d1001e080214f006504803e1800013b1b3d88394080049d0ca7d080aa0800abd0ae244804c01dc6400d802abac0012189990005c1fff18006c949ac000c00c814000ac0939e430000188002044f14002e4ae18800c0b671380044174080007603df7400a208006a306c570803208025bd007ea4801608159070009c0802a0801f990e0f7c802408000830d578c806257722000060834b7100023c80e202139000bc2cce58028c08001b10800301055501009616e05401100804b2500041c81c0080808d00b1e4801207dd3000140e1a8800662a452c006408005a702bb24800808017b305aa84805211f760013e,
  0x198b80004c080033d08c448807208000f108003e503476500020800167937600805a6ecb3401200b8227700000480787f4b840034080097102e11c8014288e4400521fae980098080a34900d9b880ee0802e3700411c801208019a30047b880800805bb1009e08800608e9d4d00002c80060803d73005aa0801608addf700006c8078080919d000cfc808a0801999007170818804172005200803ff1010ce0812c0800935001968809c080803f00f69080120aa82c00320207b800186b86d8001c08001cd342420808009b0600028080e6c5000150800210537400120801051003a28807e489e9c000608199390000a080401a7ae00054080222107cc08803e0800445486df4801e08072110008c08124116d48000608000ef01cddc80e6067a60007e0800b471a5e4484d20802a1d01758080140800a573a74c88018041878003408024670015c080421749cc00080fac34000c0830a40036,
  0x801ad71b7d84812a080031301818081500800e21003ae080024317dc006608006a103e930802a17b5a400247757a400300800fd101901c80488f6a4c0022029c400060b9c58000180806c6500db9080f0080011901ad30800e08015651681c4805a0809e53000c2080040d5618001e77f01c000c0625140032083d619000260804e0800b2300e4c4819608a9e6d000048857e0803e0501e3a4817208006fb2357e8802621b74c000608704b9000020805a080a45900640c80180547fc004c08692ff0000cc800e7e33b800822392ec00066f8ef8007207ab1400620801b8302db90803a0800185080031d00d8b5001a0801613008e88801008011692ef6f88014081c4330000a0806609c2cc003401f7dc006808136210039d4802808127d3002fac80ba0800c0b004368801408006f700919080b4080b7550042c880b80800241450c78817c0846ca50000e082da080050b0035f4816808000a32a4674806e,
  0xdaa504000608007ed011d308036627fe4011a080161b041550805401b618000806d3e8001e08024fb0cf8bc800c13d75c00723f91400004080051b074fe880bc0802047001cc080be08002dd0303cc8110080af7f0064c48114080082302100480400800241080089f0079bd00ce095558700002080241605880064032310018202650c046008013df00e40c8012025548000c080151f052cb08032025954001c02462400689682540042080008b3a846080041ddf7800d2ac494c001258f890000e08003f55ee8fc801c080017f0293f482220225a800180800119097128805604facc00720806c97003cf8804208004d5059ef4801819bd6c0012049de0004e60e084006402555400de0297c0002a0800b3f04f11c8020080033d27baac80582372640008080cbc300233c808a082b111000068800a3c299402f408003d188b78c8104,
  0x3183b4002a0802225000f6080260c9d24002801cc8c00543cd35c00063c5370002072f3b0003409607d5000018802c4340300060080cb2900211080240800f6b023ca8805808043a5022008805605306c027a080014b0403988122080ae8b000764800a28a9a0000c0801a8906439880680cf3b8003c472f0000120800b29082594802e08000df0800409013081009c08345b90000d88024080002908008f907350100a20802c5902715c800801fedc050e080092f0155108026081b1210000c480666ab20800100800115033c4880982abd08000a0ef244005a0800727048ea080b00379000042b2477c006c4ab664006a0c105000200800fd30acc10805e06b46c000608001010de37880969a743c00a80d5a8c0162085d259000048816a39c98c004c05517c03d803e3340092080031d100b58801608003f508196c80060800751002310805a,
  0x8c854024c11f2c4019008011390031ec80d402702c01ce083f84b000448800a080101f007eb4804e0800ae5a455488038081dd8b0001d88096080653900aa6c802205afd800020800623009b6c803a8eecf0000c2024b800360800e4b1f72448006115740001810000255a2af08048080001f08004d513fb01017c074e7800c0080dfa3000268801c26bbf0031456906800220800a390a55f4828808006b97bf00c801281ab90001a0f5ee4004605eb90004eb516dc00140804d0500236c80dc08019cf009edc801408037610017cc811408076db0024dc800a0812b6b001bf08122105e2c00660ffa00019c0800bf50369d88044030ac000220802543008bd4800e409220002259b56c008008008418cc9cc802a0910b80042085a5a100009480344c638c005c0801bd7015754804c0804327008d3c801a0801a11002e48809c08000e92f58a081ce9305b40328,
  0x45f30000e08177b30005fc806a0825e4900012080d80803e05001ef0802c03471802bc0804ce10013e0819481ac88006437ab5000fe04b6740148081082f00012c819a0800dab001bd0801c080b8210004c88066042fcc000c08089ef00066c803e0e834800180808a5f0047a88052080027700873c805c03ba64004626b2000024d4db28001a0856179000164808a0818a91000e5080780da0800070080555b000f6081460800df3190e4c830008015c1001fdc80782dba7400160801e07001068808a0800a9311309481ee0810639001138802801f75800a808010734b53e88012080164f00e24480020804b310017c080ca08008ef0028d48012080041900dae8800e0b7bf2f000004801e0814c6500359081bc2c9858009a5ddf8c000c080030105f3dc8006026520003e08058c70059e4802a0629f0002208013d92d081c8072030528004408001a5010720803a08d57ed000024820c,
  0x3a80000247b94f8001a080ca8d002abc811814931c053a13afa004020800185080048b01062d00140810001003c2c802408000c10a08ac805208003df00e92880024ebadc00280556d4002cbfade4003608025f9005c9080060800cb301ddf4800c08001bb080023902402d000a080560f00976880022bc0fc00280809e270033b4800c400d340008c29b3400b2080008b6de8b880140804945019eb08054378928001c0898a8300009080500800fe90051b080421061e4000c01ee74006c431374000c091938700001480340801d89003b648020032464016c0800ec300677480e00b5754030a0800137012cf0804e09edb6d00000c82c6b43ce8000a3c0c9c003e08174230004d8805a84fddc0016080066570f548814c080010708001b118f621001c0800751009f78806203a7b4007008005db2af3cc809e0800b29002698803008006230800773002709002a08004bd0177648016266bf8000c,
  0x2c0ec0003c15b96800b208000a3080038b04f19500d412c5b4003cc2c73400fa0f2fd0006e01b044018404a55c02ded9a7d001a20800bfb01046480f80803cd1000e6c800401cbcc00320eb1b0002a08024190f9154801e506a8000282c4870002c2a935800701a0568001408001f3080023301da11001c03aed8003e0800c5f16e61c8046031650001208000fb44eee48056041440000a08005150099cc80540801e0100230480c8d126c4017823e71c01da475ad00002dc4b6405400800377005f0c80120807f130045f8800a0804a7d00174c80388679ac0018312544001608017e90044b88006080c51d001af48086080061100599080100800293009ab0800e0803b2106c8e480dc0924fc0024056f7c007a1832000096050174000c1553e40006048170002233e9340012080013d00ffa88024,
  0x80020903cbd480fa0800ddb0a2f48842808c410f000038807608853070000b4800e0801319000e2080220804ed700168c800c93cc54004e0800515005058805c080116f02df50801605d504005c080076d0293a48042086a8770000c880181de2b8002208039bf05f00480b0080cae5001934806a080035500aaa0805a080058100d9bc80a2080541300a8a8802a081667b0000fc804404093c001e08018fd001730806615814c005a0bf350010c080002508000293bede9032608078dd002ccc830c4cc8dc002813026c00b663d378002201de2c00444c86940166080000d080024185ae81003207d26c001208825470000f8800a90e40c0060440a54001e08175e100022880540819f2700024080240800e2109c258802c0805c1d0081a0800c02bf48000a26dc0c0080080357d00a25c806408004c74d71a4802a1e0168002c0800ae700b5008004080007f08000831525f90014bce250004608054d10014948002,
  0x8c8437000018800c02c6a001d613ef5c00040523a4002408013ff00f74481d6080035f0c942883a21c5c8c001c0f8c1c004a11f888003414e44000060723e4000e111028006a0800e570052448012080006d08001fd37f4a1003608004cf02c4e4801a0844c3300040080460e765400180806ee900a76480840800161108e94806e0800269031220802460849802e208022db008404802e5e04b8002c080024108002c5041261000a211fa400de0809feb00d890802021325001ae080003d2069f480c0080020b16d5bc800808020ed001d5c8060080b8270005e4800c08009ef33e88481360800a638ec1a0817408007615db5f881e044f718004209836a900002480380b8a3c006c080a757001eac80960800065080049d0412c1001604cefc004208089cf0011d0805a08009ad10c6ec80da02c3480088080011902620880fe01e2d4016c1143cc00bc0922e39000014801e169bd00012,
  0x8024fb015b80803c0809017000c0880120817d0d0000f480e26cb220006e0801d9505b774808a05b33000121d8a4405620807d770029e8801e0761ac003e08017e9016210803c08003d1006ec8809a0801fbb015c9c803005688c0044080c85300060480e406cf7c00360837b650004e8800c0295f00018082a28f0000808004031c08000608005cf0442ec800c08003f1003da480301200b40054080281b026d9c817c0802f09006afc80e80a97dc030208097c30053808210034060013808047350004f0802208000d3021ef4807408002a1143b6c80048286cc002404aea400ae7c1bc8008608041f9000de4808403bd4c002439c0c40004071e2c005402a32400187458e400120800dd53cab18807208006a10142d480860800449004018825c0802975001470802408000ad1c92a8805c0800e351fb0d080360803c970005a480b8080db550067a4801408013af02fb04800a,
  0x8016a90598a080480273700442268df4006802d40c0072080443b0027b881e0d4cfa80204080004708000891226b1401005925000622f2acc001608008290075c080381a5db0000a02e02c00440a0984000a4e05a00018080003522aa3080560800be100f86c80600830f8f0007f4803a0800bb9002910801e0807393012ce4806208008330217f0808e2354dc004e0836e7b00007880780800fef046ed8801e080fae700029480846915b400a2080ac1500036080360800d81001d1c801408010c14c7a44801609fba0004409bd6f300000880360806b9300334c8256080160903930080840804c570003d8817001e988007c1d5e6001d408007cd00577881d40801a210e99d0813e08002950399fc803213db9000040b41080008060158000c08000711a0840805890e250002602a8e4001e03bc48001e04d12c0022123d98003c0800b470019b08008,
  0x808ac100116c801c1bacbc000c03fbc4000e4bbf98001c08009d9006a20803039a4400080080a8c70003408070053160003e0801a17040fac80c40899fcd000024801e08045e3003ae08246bad1dc007203693000543f3ac8002c0801d2101097081ae0e8c8c001e08006f7004b18801a54e134005a0807f87001210805e08011390023ac800c26a93c00722d4cf8000c72ff6000504b53c000660800f594f5584806c080675101f52c807208147c700080880ba080163300100480a20800fd92b9100840e0803e090005148154bef53c002008029f3000acc8058080501b0003fc8008080394d000bfc80100b6e74004208418d5000258804a080098503dafc802e08013c30cb4a880c608006110028a4800c03087c010416fa44001c294e1c009802326c003a080009515b0a0801e02163c000c06bea40048b44a7c000c0690cc0062,
  0x51ab0002c0da61800462d34a403380800fd300145c811e080008334e0008032155494004019a544001a20c738002209d909500000c8008593134004e0c225800480800709291f5880460800119019bcc801829a42c0024089ac6100003c80440df72c00284c0764014608033c1003d008060595240022e0ab8fc02863936a8003c0801e4d0011a080780ab870006208ac34003c03a2bc00d20db7f0004c0290880066053c64002a080050b01a5f880380801fa500ccf8800408001c1021d20801e06e4e4003814605c00040801faf0033e480e401a5a4016a23a590006a059124021e0802a9d07b20080cc42eb7800ae081ec4f000544832a0800b3f01dd88802208001d308006d900ab0d00380810b9500410c804c080079f005c648080c2e23400b46a472c004e0825cf900020880ca15447c0008,
  0x41cf4c0038080023b08a91c80160800de500afe0806c0814539000618802a08015970048cc80260567e8001808018430b396880f0080521f00053881ea39fe1c003687b028001e0800b6501014c80320b05c390000088084059fb001261bb17c030c12c13c002204fed8003e0800af107e07c8016084a3950000608096523b24001208001eb228d50808c2b17b80004081c7d1000f30800608004c70032648044057004002e07cd40010278677400083d5694005208108c100514880082542e8034008001f30286f88026a7eaa400360800fb5003dc080241ca04800180801f0d0062a8800a1e0e7c003c0801f4b080c4c802608042530183b0805807b0c0000208482750002ec800ac1d178004809f048007e0c1b24001e0800fa735e9e081d0025c40008aa151d402ee19b730013c0800821145bd880060a4a69300000c801e,
  0x43a74002208014a1003a08805c181820000c042508003408005650111608018442590026408012790107e8804a0807a1500aaa48046099a08002c080080f03e830802a0802b6901c3cc806408016f903f8f4800e052988004e0801a2d0009f48034081ce97000a5c802608088a50130e8800a0801b410108fc804e259ab800f8b3231801fe08050ef000374804c096e5e30000248320d83b0c006002e9dc003a0800265304e00800e081028f001c4c804e0801efd00822880361129c400f408060d9004ddc801e02d88800fc0201c0007a04dc0c008a0800eb103284880520800655009e6480d408016d902e18480420813e6d0001b880460806c5900030c801208000fb017e9881080800241007cc8817c0384d0000a9a3b6c00200800ac100d95481ae0800ddb004680809e39325c001208029d700bfe0839608b04c70000748006084ae8009a08059e9001e0c801e080041b0062b8807e,
  0x800d8d01faf48030739cbc003c06120c0092056480014a0957a6f00002c809c02704c00160801337001e48803c113c70005a081855f000edc8012080c893001158804a080089f0068a4801c4d7e94011408221db000114811c26dafc001c080132708aa5c800808006111394b4805208087590032a0800c08020631256288006080062f0117fc804201e1980008030e48003a10721400f20976100250091801f0000308428080715d0036e08004100578002424fa50004808019510891c08050080089b0d66a0801c03d398005c02b430001e041ce400480948e9700001c80300800101048d3c8018306674001cafed2c003c0805c7d003ef4800c080013913e84c806801e13c00ea484a380394b20ec0003808010fd002390833a08000890c4be48048080008b08005270208bd0026a5dc0000300800f59001e20800c021908002209a6440014,
  0xe79c4013208028070a9bc88004080024b034980807e079af4001808056d500f9b48012a5d290010a0ba80c0006051c5000040801b55001c388018080253111b848807e080078b4f1a24805418336c00800800b990bb9f48016080065b05f4a880380e7a880070145c08001408013d5004e7080300808f8d00329080184000002080009794e70d42147a97d8018605958c00e608002ef0fc1008244080042504ad7881f42cf4b0005e080274d000aec80180569940102084c60014c0ca7780012080392f001e8c80b40806b570060a4803a08009a31b6618800208000c72b5fd48166080008308000df7819f9005008518f50001788004080018d038850805a080597500183c801212e5f8000e08008230195d4804c08043eb000474800c0804f19018d5c803e080abd3006ad0804208026cb0011448070cf0a74001e02a2d0015e082cf4013e028438031e080739f019d8c802e08011631968008042,
  0xea58c02f809b37c00320800175028c8880423be16c003c0817c2f001f9c80520829965000078806e080c7bd004de480040806fcb0008dc80147d0b2400966d6880008208005511c1874c012080224b090738800608007ed12e16c8042bed418001a080044949451c8136080008b0e1bb880e441796001400819f6d0010a084984501d000040afbd8001a0be402500000480420406f00022096f6df00000c8018080022d0667a4806e325ea0001605562c003c08001c104a754801e212dc000307f2660002c022c8800702920c801e8abb128000c090dbab000040801e8e3534001028a514003287028000220682ec00ec1d171c00c0080025f08002b301c01d00ee0bfbf8006c05529001f40808143013ef8800408003d702a3c0800608004a334d43c8002080018d06a090808e081ce7f0004bc81dc0803f3b00fc5c81740802683031ccc8144,
  0x80153d000c6c808059da54001e08129d900087880049b1de00026080064dc0f27480cc0800f25001bc480060803d91003e3080360a9cfc001c061cd400ba08015110361f880687251b8002e0805eaf003b6480600800d0100779480b003703c0040080238300771c803025046400120801a23030a9880f008003130155b880320d424c034801b8b402020800e717635f080ba0800095080009d01c3a500627a6608000a09b2e9100000c800c08003f10104dc8066b9bc8000d2080913d00336c80b608efca7000010805e032d6c000e080080f688cb8805aa01a1400ac0802975020124809c20ccf4000808024fb000ae48028082764003e08005095ba6a8803c07a800003a546594001e080017b11a6908032080033b063c34803c0ae0bc01360800751040d2882c603e174001e0800565378940800c2393a8005a03f05c00de0802753005f1880b2080010f080011512b84500d4,
  0x8265f8003a0923c400b405cf94003c0823b8d0004ec80140800a570074a4803008006418ddeec80160800029552a80800e08043c700068c805407b4ac0042080015b24267880720817e150004cc804616bfa8004808026dd0688f880680806d7f000278807c9563d0001e0b282400020801003027830805e080847700a58480560801039002eb8827008ae6f7000068816c028fb002340804d0f00175880380a3dc8002e08ef5c00724f5dc8015e2f4a3c02083f9b04000e080006d02da70801c027b2800080a6a2e700000880100800989124ba880380801f6703a2c8803a08cac27000084800e0b2fb80012080e8a500080c801c4dc55c0068080009503086c803c0804205037844800c023fa400040800a8b0103a4802a0804f8500951080140836e7100020880581024680006117a1404046fea1c00640801acf00d98c80e62e8110004e142c240028,
  0x819d170002c4800e084115b0001a0801608005db002c64804a0d0720004808a562f0000508022080201b0082bc828e020190006808d3951000020801c68ff88000804f898000cd824800028080004308000e90566d1008c08006d90fdb38804e134f9c00960295300046088756b00002480ec08014452c182c8060154f640288926f2c01ceb33a800094062f88001e08760c000c0800061080016103fe1d000c03d2b40008047edc0280080032b0048e4800808011473d92dc805e9d40700006053ea4000c02d7bc00140522c4001207c5a000400800db755332080f248b294001808000f105ba9c806005eb0400062c9fc0009a096fca900000c80d21515d800ae01b84c0006d25100005008008830a6760825c08004eba210c88428033d48001c080227f002760806ccb2f38002a642d8c0018082004d0005ac809e,
  0x5c8c4000160850c69000234800e293978007801a858000c2f39b0004603cfb400020803d970005608046080d2fb0026c4801e418ba8003e080330702728480a008026f504b84c8056080b8cd000af0815408060650025f8802608000a70dae4c82d60a6c300108080039706cf80800408003a137e048801a080011909863c800c7bfe6c008e0800b65003150802408005fb0c043881380802b99000bb880500c61d8001c53ec80002a100000b0800067b9222500180800fbb040c1480f8080060d2df6ec800c080bce1002f84804c080315d0438b482240a772c002202a8d000240801669001038801408006070183e0804c055b7800446f05c0019c080029508002b30402a900d23ac59c006808031ed01179480221a88f0013e04c2fc0168080a793000dd4801408005fb0b67ec800c080052909c31c80d00803eb900dc8c806e0803d9d001748808408088cf0007c0803c08001fd03c0e8802a0802e01000f44807c,
  0x80093513acf0805e0800b47004b9c825a08018670113808030080c12b001d2083eed8f4bc002a0800e09620d9080e050bf70005492598800280849b590001c88002116bc40064080abc1000384801808004b1011a248074080044f93b00c807c01b8ac000608000590532508054080efc50001c8810a0515cc00b20800dc9094a10802a0800aa9008afc8018080684d009c3c806802dcc400c4081c54f0013a480060831e2900043880786e61a8002ca58900005808021d7001a708038955ee0001e178474000404cca4000c08068e100039c80260a0978009c623c0000061c87b405380601bc00180800199b36fac807808059570012b4802c143f8c0018080158f0052c4804c0800527002c94808c1219cc005401b034021c05eb94004e17db300012080b5df0002ec80160497a0002a080019102334c8078080029308007550081cd00120800c0b9d97e8805c,
  0x27090000c26071800540800713047670803808378fd000080812c0814b87000c6880040805fb30007e080200802bfd0b13a0801608853510000248074082278f00012480460809f910009c08056743ddc000a08005b3004980808acdfd7c001a08032090006e880660800cb50ce464808e08000e5beb0f08026080003d08000ef7d1375007608042c5001488808405bd1000cc555ee800381b50a80742080035b006d44801a050f90008a3c4e7c0010082161700084c8048080074b042234800e08000b508001af06ccd10042126ca4001e08059750034308016082db2900042c80662021b800080801ba700b13880d8080254b0456e880900802e33000968802a1bd2640036b2262800040800a670069308044080106900129880b2060c9c00247f37ac004e583bc0001405a358003a08064090029f48018080a5df000bdc801208acdb70000308024080078d2144288054080003508b9e0802a03b49c000e,
  0x8000430800071913b2500502bbbb400340481740026080040f024e00800c080af090001488066093f0e500001c80602462740016080008908000a7021c310060095e68d000030808c080050b002fc8809cb463a000241de2c8000c080413b012a40803a05d354008a0801eef060c788048080a9fd002aa8802c080ce210048b0810c330078012008002e7080065500502902520800463096a2c80ea08022a3001f80801e02a80401820803c11000d408202081019f0003b480960805da90025b0804808000c108002770c0a8100021238a4003028254400120815265000cc8802ebfffc4004408000a30354ac80c07a0794001016083c002a0925200080081bda30000a0805a52e5cc001e080051b0088908012442e5c0078080045500b12c806a3636a800061a0d9c00f20801549007f8880120800617549a3480b20803437000bd08188080c8ef0008c082ca100002b08000430dc96d035208006df01cb18800e080031d010834805e,
  0x5573a001b00809ab7004c808006048aec003c078d8c001a080096bb5c108805402a86000360808cdd00022480480a9ec4004608037d502b9688006080076d262b54805a08005ad2bd748805c02c6200012080005315197c802a0800565c78ea8803c081db61000110800c08109b70028b8806a05d0fc000804dc1400240741ac010003b31c04f80803eef000984835408002bd02d06c8008141dac0042080244300cc40802a7a20c4001c080011b614bec80320824197000290804813484000460800ffb038c348090080a8fd00068480328c44d0000a08009eb02d9fc8068031c8400521fd178002c080279b001930801008000e5cbab1080300802a9d0051f080325d7504011410000256815bc801208000431c72a080460c693c004809939c0186080507101d2988026080010d01c874804e0802b6d000b908468094e4001c609dd4c000cbac18c0024,
  0x808d230033e8805e02c37c00080968a3100001480364142500006083a71d000064809605d368018001e518004c08026c30666c0800e080d7fb000164804608040a9000378802c084d3a10003408018088570002801d340001e45561c001208000bf08002391220a100260853b7300004480b4496f7c0046cbbc2000909c918005f6080366100695c8078080020b038764801609751800a203f98400801ab33c0018080059f0067c48108081f80d0009dc802a080064d0a4f60800a0807e2f0008ac8014987d1c001605c9e80084a560f00014192d58005e01e5f4002a08015f7007ff8803c0800c91032280803e080f9710001fc806a0801421018c308038141ec000400801b3107a040802a08000ad080041b04f075004410783400046aef240098045994003008008831d327c80420800137305528802e087757b00006c85d208042970043b8808295133c0132,
  0x808f45000f188048076188000cd38db0004207f9bc00140801cc9005cd48060a2c5cc01a20a176001dc0a274c70000088054080266f0025c08058123270010408000a7080029513d3c9031e08e13f500002c806608000ad2b688080040800dab0012a8804445869000466c462c0002080207700182080a008014cb035ee0801e5a174c00780803a27023dcc805a080a93100114080b008105e9000820805a15cc8c0076080059301a340800604fb54005a0b4d80002c08008ad025528804601c59c00a2081ae31000258804a25e7cc002e080085f010158809611ff1c002008019a9001534803008027530025e4807812ee5404ba08018eb0046c8803008007ed7affb8802a8d84fc0002200d80001606087c000e0800f47046c788088080a723005aa880ae4e1c74003c6662340204080597b00033c809c0801faf087b7c800808005111a17348004020c94001a,
  0x527d3c0176221b580084080083f6bde60805a0808c9f00058c807039890400a20803b210635b881441173000014080463d01a008801e0cba2c00ac08000891a36dc80a40801b5908d35c807c1c22dc0002092900000a08eab7500003c8032177208001c08033f1010710803608006df2256fc8026080037100d40880701e4a5800e40806b110004b0804408379f3000658800c5601d003ea080022d080023b06943501aa244a68001e0803b1b031ad4800608040a3044aa08006554eac00d6080010f02b3f8808c2268b0000a1d32a400060800047065e5080840817a53000228803c0669f000020658dc002e080269b02b2f0804a37d77401e00808bfd0011d480420800d81008098800a0e0cf4003008002f506d44c807208029bf0224a080c80321b0002802880000aa0811d830007f4801610fc8000b41ec0d8004208009c7002724803e08003b9010df88010,
  0x800a63031c5c803608004a902b9388006080413b00c444800608094e70001e080207d90e00082081e4750002dc801a08005bf002d0882d40801025106380804e15abe400fc0800e1d007adc803826743c00340800a97002ea4800208070bb00d490800c08008bd0121588010085540f000258800e0835503000784801e0801edd06718080060800ae70132a4805408015d7002fd4802e0f1d1002fc08011630d9dd8801208001250800209021d4d0006035158007016e018000c5767b0002a05acb401f4ba37dc022c44aad4003c0801337006aa4800c09ea6c005c080da5f0002a4800a1720200042cb433c015625b3300098081531d001000801cb7bb38001e080b983000e34801404482400060803b23000838800c080003b08000bf480441010e0380cc00340805b1f002664815201e57801e00800ab5052d78802a5aec2400ac88d604009c94b3e4001430ed64007c,
  0x80215f0309648042080010d0252b0808a0b170c005203af98004803d27800200bb9280022080316d01acf4803c080012508002a10b0a25004a0808f71002498806a081da6100134480661e3318000e03a9c4000413b8c4001a08002f503e56080300f1a8000dc08018b3000948805c08038e3003cd080366265cc00281aebfc0024b5fcbc000e0800c5b2164d081561615fc056e1bac38002c0804fb7002ef080280800653194940806c08009c7087e58802a0c1f44008c091eddb000044820e0800233007260802a036abc001a080122b000c8880280e7dc80002080051b08f9e48048062ac4006a1a826000481f59f000306abff00032078944000608013df02ffc080122865ac000a403c980020080c655000bf88024080008b0be00080d0208f2001f4080326b0272a8802408006cd0021d082520800199009c8c806a08061cd004908814a,
  0x80c997001f78812c0802e01006080802802b65000c062913001140800d8d062ef880da0bae6c00480801b83026d7c802808000f10591b480300800a85703ddc8024080030100aaf4801807914c00320e0cf800840808f4b000cd0801c080122900fd08802c08085a5002c208064080006b035b0882220520d4016a01c34000d608001c1010fbc81461c9dc8001608070c3003e0480602cf3f400b008aaf4500007c80180282ac01c80837940010080232707029c8002085209d00003880300800ce5004678803614ae0c00d808092d70001cc803c080011b07970c801c0eebb4002a080a2790003488030addeb8003c08004e105a18080380801345008e7080f60800239080064900959d005e79c48800180dc8d800561317740024080163d284254807016dfc400a208000e301e06084dc4bafe801960c555c00360bed10005004f4b00022a54fd4005c,
  0x94aa5c001c080157f03bc1c80180c582c00661f41480024026ac0003008024fb0158a080560801139004e948024080060d0148ac806603b3e00028100009d04f2f08080631c3000280801f9d02508080de114eac002608018c1008138804e15826c00720729b800840daf50004e08096cb001844807601d448000886ebc80036080e507003ea4802a0800a7b56c0a8829808f178007208021410011dc805a0802d6500051080d20803c290008c484940b112400d2b0a3200004080013d02f808801808009eb02f9e880120800755198a5c803e08025970006f8803008064ab0140c8804608000c1080050b02522501040800db704540c801e097c74f00002880362caeec003a080139f0132a8804e032b2c00141ddb5c001e2c30a8003a098d2400c208059ff00d580827408090c1010ab880c80804613001748803c2c67d0001802e06001e4080058f02c59880e0,
  0x8000c701a4cc80a83314dc000808007ed004ed480f0080169f015284802a7fa32000100ca5c0000c0802c81019a28802a08356890000fc808c08d35b900001c80fa080017f034a8880f008004c17c97b8834e080098f013dac82b826d4bc001e08010a30059a08042080003b042c0c80aa080a5e3000668801e08183110021d480640655a4000e1784d80012080958900020c802a0e8430003c0806dcf009bf880300378280034080434f0024308018080139100d14080fc1d9a4800200d55d8002e080f3af00042c80860800581144e60801e2f690c004808005271bb66c80a6080020b055668805c0a3d50002401d75800420820f6b00040c81f80660dc06642d27b4002408015d7003f8480201f3c3c004208016cf1ff9c0804002ba40002608035a1003cdc808408163750002548058a6a5a4000e08072070046608040497d60000e0cbdac006c080490d00062c8078,
  0x1225bc002c01fabc00421382e00196080022d11d6cc8414380484006008005150058d48026080dbad002200800601e95c0024080128f42bd64802a080092f002308802a0800d2d04b72480d630313800200800edb066008806615482c001e2c5430001002c370000e150134002e5e06f800ea555594000247f9e0000408038350164e8805a0803ebf00084c8002080d5fb001ea0805808002830bc6708060081d081000d50800e03515c00240800137080027700de2d003a080a0f1002868800c08011810406808008080015b080025900de1100880801e2b0191a0819a9a1c0c0190bb622400480805a0100713480e603827001181fd88001c4079318029a14c204005208006416d7d60803608003fd0055a48050080201d00403c801e01ea18001c35f2e0000208074ab00890c806c21a15c004608d494b0000188026080024102c07480541efb140028,
  0xa5d88b000008811408017b3004900812a02c88c029c02ac4c003c081b4a50001548016045c3000780800e8f001b60800233a5d400123e8d68001c080007109c1808012023bec006e080457d001e8083ae08098bf0001f481b00802b55003d24801c0535d400180803cf70640d4802c0ba8cc002ec3163800080800985015058801c0d9260001e0807415000924804808000c708000e3015f6d030e0269d801c00a46b80014080069d078bb0801e082739700098c804608002410391c880123cc774001208004ff2f8ec0805610ddac002e59053800260824f8900014c80be1597b0006608021e50128f4803009446dd00000c806608040250025f880140802f41070c10801208587e90002548124080586f0010a480fc14b4f401c20800139080015d01e0d900660835f050001448006083455b0004b08020080c39500029080063465140036080881b0006e88006080d8e9000a3480180801f0d013ec48070,
  0x63fecc00421c64f8004c048fc0007e0608c4006801f994003c08033cb00e24c801208001070b6068804c0800581003540802c080076d005d8880300805aef00048880ae32f164009c0921c1f00001481360801f85016c38804408004bd00e50080520800ddb0052bc804e4542c000321701a400ae08002d7011000822e08022630008d483220802a130ae1e0810a083ceb10003dc8070b4b43c0036748e0000080802f11032bd0802e0801d7d001e5480662fcad8001450c260001e0830cd100008c80460800125417be8801408017770046f0801608013eb00473480600800d550056ac81409f443c021c0801ab1001f94800a080023901a35881e23d8d94002808000f1080010d0f3da500140800b89155464800a0800137018c18802a97eb64005c08084130008a481788e830c0084080118d142e0c800208008051f9c60800608017ff027ac48082100004908000b5086d31000238a67c001608023dd000de0811c,
  0x917401000028802a0808cc50015d4802e0801acf00c5b88038091268005410f2a0007e088286d00004c81a208001390800281079921000c08004090042d8801a0800bb72c8094800a08000e5034440803e4d32c40058401d0c00268b01d8004608005510a33d4804a080036d0c6de8807e080121d357d7c807c0800445033dd4813418eb4c01ae038c70025a0835515000074828c04c6d4001e157c380008053e78001c080a49b0041a0800e080178d007bec8006b054c8002208006d91a46248062084b6490001d0801008001a308dab08290d0657000c4058db80014059380001c043db800421f79c400300800529145ecc804e08075e500ade8800e0802c390048148012085a1ed0000f880300c6598003402ab400206080025727220c842421e094009008ad5c001408433f900004480040803cc70046a4802c02698c001e080035f00752880940806d7f0113a08002,
  0xd6ff4c005a080092f09b14080902bbd600018080044901f3f0804c0a8378001ebf391c00620804b3100c06880101cd2680050049178000480b590001201e30c0048096324007e08002bd00bbe0805c08007bb00c00882522733ac01f002d1a4035008018c10077bc807c080398b001e6c80800801025070cc48040080af090003b4804208012df08ed28808a08000e508004cd010045010e08011d11fe918800c0800355689ac08020080056520860080300280a000460803ab70040ec801208158e100123080cc8612e8000808145c70000c8802a0800b1100d3948048444a5400220db1e0001408008277a91988036080273700937c803c020b4c003c082d30b00005c819008007e105610c83de472440015e2a3004001c080000b6bb5fc80200baba57000004802a081053d0000f8800a6c24e40006080059904b70880b60ef80c00600804f49001e7480780801a5100511c802a,
  0x30180002a0b67e401700801b47004a6c80280802fb3044b8c808a0a2cd800080807a050001d880167fa10c00120800cb3002268801853e7b8007a08041f9051e248018091ff4000a08004fd017a60811c08660eb0001788052991a1c0018080007102ef1480360fdf38001e080170f1acd6c805602e34000400a734001a00800f5b001100805208002b3013c2c806e7f468001f2c05e84009c5adf7c01443936140228088c1cb0000dc802a3655e8002e5abe74000608006bb003e7080240800e5d0c73f8801201c3d4001e7e331800b68c5424001c0523ec0162080d29d0057c0804e080014b026a84802a0801a89009c30802008121b7004a30801002805000f80800a6f35a680803603362c04b015694c0030240d2400040801bef0009cc80066aeb400030bc0d6000723360cc0024080348101e3548020,
  0x80008b02c400806e02f1940076aa8ae8002001d3480564893750007e1ec51403a208013bb0589908022080eb090009cc80440800f0d018b14801633aa28000201e21400069422f8001222333400a2af20800034db5058002a12f75c0018081e41b0000848020644f74001608036ad004a28801e72ea9c0038051e5c002e022020003648f6240002080032900faf0800a080ecf5003f84800c041a54009c081066d000354803c086cd0700002480420815b410005d0801e0815607002d5480360800107c90618803c081ec43000330802a08001251cdd24805a081f31300016880c805d27800520801931000a2c809e08028c1086218808e0d055400a2080047f00e11880180800c5b1574b88038085df0b0000b8804208000df0778e4809008004fd009fdc84b608004a92a09b881c20806ef3002e7c8004084b0d10003b4803269ed88001002ef68000c,
  0x800581034b908002080164f001aec802e0c43b0004e08001af08002f50596c501be08001f7024128804205710c00c6145e58019cd08810004a08053f500a96480060810ad70001908142050a9c00f00841f4d00009c828a01d6d8010601f53c00323776d8001028fc08000243cf64000c0800281026fbc80421cee18004008002d700982880182b7628013209546c00146d4b6c001201a878009c4117d0007208000df06e41c802a14f3f800769085d4003201d1b8010e18968c030a15b7d80198080033702215881e00800c1100aae88014080002b0800167bf8c0100240801c3d1dff088018090437b000038802234a94c006205de80001c0800859021bb88024056a0000742572180072080220300ff04803c0ae37c003a05eff800bc0804d51009d30804008026d5000c9080120800df3064554802607d3200070,
  0x308e800b00800083080015b022ad9001c08002c50053a080244c0d2800080d8b780016057da4001a080a7650013d8800a81efac00500813e0d001054803c080047f00736480040b11ec003039ac5c002a100001d080003b104e810056084c8a3000104803609c2f800180279580054192fb000ac0800b570015d8801e08004490123e4825e50ba4004880807ef1000af0807224931400cc0aac0c00060823bc100105880420801069001f54801c360834019a0801f0d000ae8801e08004cd016a0c800c1079bc009408011050259bc8024080061f00339c802408014713a10c4805a0809e27000168800ec17b1c00880801ec502e0a4800e70d35000120380ec004603a8000006080d2bf002a248018a5a854006e07b268001c088d100054173328005608012af0b929480125f1c28001021b14801320808233000fb4808c08000591db12c8016,
  0x800089d4619080ba15725400f6a506900026028ff400340c588c00260281b000060873fab0000348006080013911c21880540808fe10047f0809608050fb00dd748058080476f00216c82fa3b9820026a0eb3bc02784dc6ec006c0800d8d00178c801e080019101f768800c080011508006550206f1001204b6ac007808029d700119c802a08418090000388010144b2800360849fc005a0e40d800740800aa9d56ce0803c0caaf8001c08017b305859080180800083080013d1d7c01000608939eb0000848096080298704b918800208009c7001acc802a11def000120809d9700f2bc8034080bc83002eec80600a55ebf00000c8068bf38cc0132a59d700108080fad9004360821a02808c00f8080080f00770c851498ff4c0054080266f042abc803c47664c004208001070d3b9080060809c670009b480380c964400042d1b3c002c080048b0136e48010089e69f000054801e,
  0x5824100004080d4f9000858806008012b9151a5880500800ed5023708804e08001010800199097e1d000c28657c003402205c005605e1c000462cce7400501a8d0c011a0823dcd00046081b6044a8c015a1a1b40005a0405b40014ac61cc02d0084f6e50000d4839c01e32c004608007db777480800608286c00260800e4b072e38801c3ec1f0003c062598003003ca680002197774003a0806ff700036080380801d9502d3d0804ca6d0880036080545501839c800608105730018608020cd81a000ac0834159000048807201a394000208000953774e0808a09afb400164f75e000621b077c000a0834d510004f88096080032b00561c818c39e28c0158c00d9c0216081d177000ad882f408556ed0000808016b7087c003c043314002608091f100ac7080040801675015a08800612150c0090082d98b00009c8006,
  0x8393130002088078080078b042748805817c2c800141794d0000a080aa57002f7c80180801da703a3d4801e080243d0cadd0809808008714378c0818608acf330000a481660e2ae800080800709045538801e20f15c000406dddc001a080176303ce608054054848002808004cfda95c88038081714f000118801808155f50022a8805e080039713c05c800c0802a650005dc804e037818000208000ef0485bc802208006d90086d08038084e7570000a0801208022bd00d4a4800a080467f0089b88098082a1550000c8812014673800060996bc001c026184011072c10400460807d5900e0e887d408019cf015ba080144987b8004c03216000260802f830024ec801c08000df44dc0c803205afc800040803841000510800e080355101c4a480420804f2501beb0801c08093b50005e880025458cc005e7a84e8002c0801837000c4080460800dc7249b9480065f8b7800060811baf0000e48056,
  0x800de716b0b082be0676c4000a04920000843020880014062b900016052794004e0834c2b000048801e08000611a1e34801a082156f000088800c07148000700800e950544e0802408000d312c0a8805408e65000bc08007550408f880460801aff004f7480260801ca301b1a0807008003050bec80803205b4b4008e0800e17001b00810e080007f04bb34802a0800a8b0049508030081e031001710803008000e9b32590812e053c74007608018a713de68810808002e708002ef0387d900862e88740042080081571e838801c08001af0f7050838caed28800ea0802e390009f481081469a4012405922c0014023a14005e07dfb800123f6834000802d514004e5f9c48000c080050b17bf60803a08026650028bc8048080011507d58c805a081921100025880f2085640d0002a48052080ef950002a080260ad08c00700800c6d006ef4822a619c6003340cc1380020,
  0x498e4000c6f573c000e816748005e0fcf8400320801ec70045288006658c1c00220800b2300f048809c08019790116a0811a02798401b22ba758000410000435e0080801e08002690800329012895002408346cd000414800808051f5000364803a67bc1803ea081952b00090c826a08111fd0000f0802c080015d03c8d88012080177b000d6c800c080283f00892c8018083025700005c804808009051c3004802208018ad0480d880301a872800f205d3ec0012080c1bd000170801608006bb022ecc80140b9f840094088017d000054801e08018710382f88020080ada10075b881140800443009a108052080ae49003a14803e0800511004ed080f4080e68007e0370bc003829a0040030080274d001f3480280203ac000e080107b00ad50802a08002f9117e2c8090083b63b00019c800625a8d000585ec740001a01d014009614a16001420803daf057ef481a609f1700240,
  0x8007b504d630804808000e30da3e0806c080016f019ef88018080114700125880dc08069010202e0808408bb19500004881f208057d100260480320800b3f0e9c30808464b8a8000452950000b608011d700512c819c0800fe900f87c835a07ab9800c0080be25000378803c087e32f000030801211709c00681be6fc00106e9c04003038634c003e081e8350001408018080215b0013d0802211ff64009808002cf38eba4801e080010f017a20801e081bc730001cc802a1fc87000420804c8d00caf4802a246e180036080c0d90007fc8054081187f00190c80fa080769f00039081c208014d5030564802a0805a110016f880021255e4001208fcf0001249d7bc002a0800f175dd0b8803a5d6e940308080009d077534807e9085a80180080b8eb002ae880420d9684024c0904040070026bec002002e17400160800355036ff08006614ff40012059be00072,
  0x808285012f84803c080c347007c748002080e6cb000538800607591c000c703654004008041ab04f11c805a0800ce30495908012080038f27d1dc80380af7fc0052080b71d002148827e0d2dcc0424c4cecc021832a2ec0036545b88000608475ff0002a4802208012792b6ba8807a080008308002591d4e6d001c0de4d4000612b3100042b6835c00545ee414000608af48000c080015b01d5808038080476f00f35080060c322c9000004803c38346400720813c7b0000f880400cf858009e43790c0034080008b01cf14812803fb3c000c2489d4008e08004fd8c100080bc080017b02a0f880e808009ef09cdf88396122eec00cc0800c5b092e5c80262486f8004601cf2c0014083e7e50002fc800c0800e59137384803a0808ab30025388002172e0400360801bf700a5f880540600700010041d3000c20800fef03397c803a085742d0002588044,
  0x3fa3e0005c1fd1e8000a04e18c002008025bd00179c801c24ca8c00080800f5b030c8c80d2080f0ad0001b880300c4f5800040822225000540802a071a2400120807af90172688008d96b38005208001cd00f63c801402d6c4001c12951c000e080037702ea48805839034800ec2e2530011408040db0420c8806064377800ac20fe50041001e25001c81df1e0002208019970bcc0480260802c69001e5080340801e4f019008800608001bb0fce3480480fe22c005008125db0038a480700802fd10028448012021c78003208002333adc0c80287894d4005a02670000a808003fb049dd0805a080079d001f5c8048089e2070000b4800c080109102ed7c803208e1be3000010804e27f8bc003c0845f9500017c800a08005db029298808a0df3440006080546b00b598801e25596c000608002a1268c2080a208001fd01cd948042793ab8002a,
  0x3cfa0003a2dde84003608001f700c240800c080260b00190880783d1e98004e080030108003a100b22d019a08005bf2e70788042080111524544483240549ec02a60844aa1000050801208019b501663c80648059d4001e0800827021858809008034450020e880a206f744001806da7c00066b6718000608007eb4ccaac80200800cf70024d48016080067f00477080560802fa500c1fc8022080285b00f120806008000530fb5e0801e02abac000e083cb15000058803a0802c9f018504802008e1cd1000044803a080183b0fd920805c35d0280028025ab801140800ae78153d080fe2496dc0004080017506420c8096080012501b48080020800907008d7c80fa080245f032e388198909858019207533c026a0801e95003d2080360801319010974803c0802da1041f0480782d534c00140806539002ec4806012f88c003c099754008208000d30cd18880140800115080019903bc01006008000e3022e408010,
  0x1af980030083f9bf0001b8800408982c70000c08074089e18002a080a22f0014e4803c04a5cc00700eb41c01160800d2b0e3c8082b2080b2a90007248178080078b099a74812e084738f00037080040acb1800180b91d8000cb542800066092a6c008008132cb001e8c8052080783d002b50804208000b508000fb028f5d002c45673c00064a3d8800dc08001bb01053080200800427b0fd10803408000e9080013d05f719006612d35c00180805399006c9c80380800e3518ffdc80060801051013510813e08063b300040481f801a4ec020e8eaa1801ee438044002a311f48000a4b46d4002408002f50a3854808c4185d40108b13bd401a8080972b0004a48024080044f00c1ec805a08326bf00004880146981e0007e541b2c001c1cb084001a7b89d80004080003526db708084080028d276078800e08052c90036dc8024080fc4100238c802208424f300018080b0,
  0xafd18800160802b4b00fccc8026080018d0645a0805a54a1b4000a080187d00124880e4080024b1c6050809808004450080208048080151f0593f08066125194009008004a308004bd0069c5009a08002830124b0843a1a7bfc02f2073f980060028278004a7826440016592e78000808006bb00258880360800329138d6c800c1258b40036080011501d5a8802e53f5a4000802014400be0802c170005708012668064007a0803145000fb8801266bc8c00040426cc00120800a1f1292588014317c600006679b740054086f3eb00007480a8091b925000014818a0c883800c6033eac039608001b1080026900b13100c604f5b402461fd8f800540801ad700f150801408003d705d8c880600300e800667baf7c000c0207d4001e080614b002428803027fbd8001c08018370d11f08018080e39f00090080f8643f9000640805dfd0003788050,
  0x807fb5000208800a6faf2c005008000bf080010f25f7ed004004ca64003208000d301691080643367c80054049560013a080602300064c84ce08970930000b080100800f7f0014708038039280007608167890002c4801e0800ae5af5d68805a120e34006c080243d03d64480720812ec5000cd880500823b610005088004080002908003df17e1410054919578002413a130001a174f5c0024080051b01facc804608023630477488014b17f6000780800ab50488f0803a01f62c002a08020a101e078800e0806295000e44801803c25c00c03205b400b40800eef00233c804608045bb0017e880e05fcdb801de01bda4007e2e839006d80801d95003480803e5a51ec004e04b898000408024dd00c1e0801e08000df5e79f480620c5e60000609fadc00040801915000b1c801a08000b3015118800c0800083037000805808002d7057c9080247ac5f80032080094fa476648006,
  0x80017b00b0f4811607ec100022080169303f95480200803c89030f04801e08188ef001c1080e4033e3800d8080bf930005d883ba08008e100605c80482c8c1c000a49b5400030080045d220b6080840800ad9008ec880a808053470003788084080063d193e00803808000470333b0807c0800f6b5dec5880ae5a6e04003e080006b917bc0807c08001a301def8801e085853d00027c80080e0bfc0030080332f00763480280800049078a14808408031b10012cc804e514938003c080047f35c19080e00801ab11966908010080061100a7d0800e03269c005e118b7800d4080ac1b0050f08550080008b080023b08499100026c11bc004c080a0c90033e48002081966f00203080a80801a6b0a52c08010080748d0002a0805a080202707ade48054081f5e3000a4480360800e2f7436e88002081d7470000f480180b70740024023fcc009401b114006e082ec490001588138247168000a020bbc001209d7d00044,
  0x1391640042080a88f00607880ce0805071005f24806a08064030019c88084306db0005001e850020a08011c300279481d40808c2700344c80e408002f501219c801c080042508006ad0064a5007a081a8e10000a0805e081b947000114802c07c33c0070080035b30c6cc804409b1ac00821b4da000245fa1f800420800e5d003ad4806e080aec500020880a21a618c024c09684f90000148022081b7db001278801e0daed4001a080006b3379a8801e12f9440034080006777862c804e08028df005d48825a0822f8700022480100800b890208a48078080305900090c80e0080016100d54c802e01f5d8033008025970212e88012080015d1f031480560e66a8000608098b9004b048022095c169000018808408015c51c41c080780801d350649b0801402f0f8001290d0fc00fa0e72d0006e1c789c004008007cd0e7bc480da9fb500008208003970a57bc800222a078001e080a5d9002d0481c0,
  0x80028101ea90801602fd6c003003594c005c08054e90079fc802e151e90006c080949f004668800c0934e0005008044bd00230080040805e2d01eaf88042080015105e074800e08010a503ae98802e08000c5080036d049765012603b1900254080401b0020f88048080186701f988803c0800de5150a00801cb88af800260416d40070080122b00290480443afab4002e0804a8900bad8805608001f7009efc81bc08010f3004ce48312081714d001f90801c080064d00a3088032081ba1900010c800a64cec00018b2e1b000125b296c00f203533800060278b4005295f358006c0800ec300450080140aea07b00000880180b5f78005208006fb01d60480721c8de000060801acf00717c800608016a9003a98807252e44402600803ed70287cc80b21000007dc500080500800a990145a080e4080031d04e538802a080001d204f7c801806eb6c0022080007f02bd70802408007eb002b08804e,
  0x1a8a0000a71d87c002c3fe2f400280aabfbd00000c8006092a03700001880a40803e230027d08048080119b00bd408010ba3ba000a40800293bfc338805a080264b00a0cc80b208002c5824ac0801a0801ca50056bc808e08000bf08005e703327100cc0800c77408b8881b603894c00f808000c108000c7c7964d012c15898402c40802a250539148022080a2950005b880387c0048007c080085d0808b080660800191034c2c8026862868005807ea68005a081d37d000a8c8002192d90003a10110c000c08014d500cce48014080bdb30019c48070080103f000e64815e1332200010080006708000d3029401003639f0540038083a5650000dc800a08005295156d0800c0b7e28008c08025430036a082f44342d800f45a24f004e808016d30e4440802843f4100048171f6000120862fa50001bc8002080184d0285c8800408003fd0085b080081efb60004216906c0022080286701fa588014,
  0x8964fd0000248084080fdb70027fc800e08001b708003d1010e59002e080c98f004f14809201f0b801540800259024db083cc0946ac100001882b80579d8001a0803463000a0480120829f7100007080607c65d0001e08084f1000fa4802a080062b0064a0803608516b900004c803608011ef0058a880720cac7c0046b2cf98001a08006a3007a0c801008005d51d8e84801e0222a8001460a760000a08002a5019524800e1470b000344649e8000e080d0cd0009948064afa934000e05f78800360ef8ac0010c8973c01101f6d3c004e06970000189154f0004208396a900018480400811ff90009848074080015b00cc5c80060802f27005d08805a29e63c0078267224011e0802e5b0155b8807a0262040222080023902cd4082e008001cf1ba200845208430eb0000648004080046900dd94805403da94000608043bd00282080269b816c002a0254000090,
  0x8050e3034a448004080232f07af0482360800a1300f7a883ac66837000140802cad0327588070193d5800660801639000c3c802609f2f0004c32cda8009063880800da0802aeb0d4864803087c4ac002408001eb00f8ec80f608002690072b081922d5b94003a080087100430880660df7f4006e08029f3000ef0801c080082900214880260b1434000a3a0038001ecdf38c00241386cc001a080085f01aae0801e0767b4000a08111e90000f0802603e11c00362b3ad80070080e14f0062b884b003448801700821f530009c8837673791c005408035810827dc800208b78fb00002080360c78c4001e09c7780016080b80f00021c809e083fe7d0000708034086ad0f000078803257dc1c00a069cc9c0008215e7c00520800f29001b30802a08018b300b01c80029b8978001ec4ea34002e080013d056d60805003b3800052,
  0x6097dc003a08002830e71f8806801b718000a0806037025f1481bc080024b008c04803e448090001e080005308000bf115abd001c4c4acc01fe080380500336082d6080102b00c74480060800a8b0332e880486be488006e029834004e32aaa000f0c8e2400012085204001e3b94a00060080b8190001a08018080076d2474908004081810100019880200b3338900000880d0080013711020880080801645003908803a080002508850c801a08011d7041b30804c077088003606aecc008a080064900f228823c08003015f54c084b40d32d80246080031d0231cc800895e61c000608023f902b5b080180882fd30001008004924c48000cc6ae60001808016932c84708054032538010a0876afb0000c4803408045e300855c80327efbf80030080e3c5002c18801007cae800540800119080061101bc0100020800223bd509c803c03be34001608003593bc6b880201549e8007e,
  0x8a441f00008c80309287fc001808fdb05000034800a0713d0006e0801a930016b4801008004c704b6248014080565f01077480f408006ad0044f4855208001df0aa2208018080006503d89080060843fc006e0841b5500003880180800d1f01c088813861faf8007c182910012cccec880036050ed4002008d07c003c080002508ab248016046cc8003e08024cb000874801204ba58003408000b308002f9034e01003c080d283001ae8802c09fb5230000108018080016713b100803c0817489001be8804608009ad1d55e4801e0800a21beb240800801c39000460803bc30021848030081283900014481a408000c7b3afe481640806db1009a3c83940800ae5011f94806c1c64c4003602c868000808007ed0fb88880467aea04005c06add4002e08052c7002ef881400816e800ea517c840160080028d080044f006865000e0a3ec0d000008800608019790135f4807c080013944f88c805491755c0050,
  0x2a694008202d4f800548e66500008080018502b2a08030089b00001e0401fc00460802a8b001488801e0223a402480800649005f9c846208022f70325b88198a5fdb80034080035b0caf5080383d12600012adff1400340805eaf00092480322140d000160821fb3000144800c11ea1c0072080051b03709880f608068d1000714800e028480007c159a680056722944005e29b02000120800977daef448018023cdc001205671800620804451003494801805b4a400ea2f6ea0007209355c001cb813ac02de08005cb00686881540a81e002ae4cf84c01307ae674001803a20c00020815c0d001bd0809633a16c000c08222d300029c80ac08002dd009f0c811408c7d4d00003c8078056b44000c08020b90101ac80020c3ce00030080300d0523c0800c0826a13000e18800408074150002a080b6,
  0x3185a40058080002b0800125265b2540a808b8e3b000054806802bb44021008001fd03325c80042ab7e40042047dd8001e08032750751d480320494a8001c08001e70094b0803608000f10c221480020f1ee00010080001f4a5740800c07f368000cb33af0003c034c98001402af10004c01e438020608039a701606480f608016bd00f760802e24bd3c005002b12400160801b3b007428802a0801fe70040a480180803be3000a7480184558a4004e0251e805781e174800de0808eab004ae4804619d73000020fe2ac005e080119b4a9010807402d448000a09b850d00000c801eccf1f80006148f5c000c081e45d0002dc80020442d0008837fc800030026d60005a080107b028fa4803e7f783001244781e8000c08002412e18b080300813d33000210802a1d6304006e4eee00006c08788350000388006,
  0x80398b00567c800808000430b42b4800a0804729005bb080200871891000050803a0809fe50028ec807845ee5c004a08087f7003388831e402824004e080d04f0018a08034ba8e9800a4080a5a7003af08076051b64003c0803b1b00093c802a052c08001208014990c936c801e0321a8001e080d1c30012b48012080a175000168800c080040738e0208062080136d000f148016080c2cf00027080482ad62000aa4df47402b80800c7704a18c80760800b2d048870803c080033b12631880663d6bfc000209ef6bb0000088028064f680200adc00801ae0804bf1004b24806e175ee0006008178210000a080160210b400242a9ccc000c30d644003e0877efd000088810624f63c001e08000d308000df0909f1000e025124001009660c009c0801981041c948072083a2fb000108808a0800377080067f0052d5001a09ca4ef0000108036091a6c100001c84620800fbb008540802e5079cc0020,
  0x704100008080135700cfa0804c08a646b0000188036096733900000c802a02f4d800ba080045d00a44c806c023e4400b001ce3400ae0250400090053560028c0348a80036cb1a44000e080069d119f0081f20800e8760cc14807808000fb02ad3c80464ae7a0006208a06400820d5ca800500c7d7800661ba8dc00dc080041903d374808426412c0060114a5c003221b138003c097aaeb0000108046081889f00150c801a0804dc90051d080060f887c007608914ed00004880060837cc0266080017f088e80805e2d5ed400a208017c909f480803608040bd002a3c811a080064d0a6c20808a08001330ab06c8014039d840048264bfc00c60811e9300065883f690852400289b745c001e020d9000087b2f00001e08006fb03585480280814ab300120c809608043a501501880080843580010080594b0040088042,
  0x6a0440032691af8003488da90001ec35db40012086580f00009080140d9528004c0f8c10002a080022304a2a4800e26cbc0001e2093a40088080800b00549c803c080215f000bf481da09c59a7000018800610ea14000206ac18001209f31c0016022c0800a238828400440801307000d648028080181327e0f4807a300aa801440807eb90002b082bc080010f0103c883b008004097718a8803a0801ebb04635c80140812a870001048046080127d042810804e080112d000d44803219e730013008008ad7b5e508012080001708002c50e946d00141aa374003c0281a4007208006df037d388082080035f3f2b8c80260803b9b0025b8803a4d9a5400543c273c002c1f0fdc003c01bcbc004008003d74030d4801e0801069089430803203e68c004808262a9000acc80be1c0320021c1375980006182c340026080ba790001d08010,
  0x7db2c00120803a27000e70806808004a9d7a56080820804b4900588c805a1000059406f6880440801d71005320803008009772725008024080019100d1c8809a7fde14037e080b5ed000af883aa1b6d7c018a0379e000a808000c5021e1080060a98af900000c8006080d5fb001bd8807e0801a03002db4804408020330137bc80220803af3005b5080080800ae70051e080a205cf2400241278ec00100800ad9046efc801403223c00280800be107ca1c800607c2900068aacf2000a82543f0000c0810349005ba88018180001dd3e0e880640800d3d234180817c08cb2800a60808231000204801acb8ec800dc08000ef4ce690805c029318000cd26f80006008002e70841c0847e0801c4b00774c80e60d8ce80030193f8800100801d9500b778800604be4c002a0803191001f08801413007000a82b0a20005e0888cab00002480680edf4c00720527f0000a,
  0x8017330087108064080015104b31880f832e1780148080021d157a58800e0d900c002e01bdb0001e1246ec004808016b5036a74800208005ad9778c0800a01ec0c004e3e9e5000180800833035b208008906ad0012a39dd34029c08162a90003bc827c0d301c002409de9e500001480181cb07c000a0800bcf001d40806012de00001202601c004208001756732a8802c08001af01370081900800427085c20827808004cf1698b0802808000bf08000c7012a21000e080092b4cd62c80225664c0003208003ad0467d4801661cdd0002c080f680022080588d00069c801a080043f7c4c60802412a4f8001c080d4690040208024080064d171a6880720800a8b002514800209a0100366080108503832482ca06d810004008006070025b0802a0801fff021ffc8008080eab3000434803cb3d4c4002a0800f5b4791e080040801741001308800608002f903da7c802a408f780012,
  0x80018500b3408044503408007202a50c005a08b39ab0000208006080434f002bac8046c59a180032365984001c03003c00200800709003a84801c0800b1b001ddc800c08003d704a4fc802a05164800060a7dc3f00000c802421c5ac003808d187f000014806451a0a400f80c44bc022c080425300077484a008007570040dc800c023e4c00643ed99c0066029b980014081df450003e080640800f251083d8800c08008f500f9c08092c9cee4003408086b300644480080819a47000154800a08001fd0800223016ad1004e0801e2b006f2480ce0b0548000a09d1dc0024080edf70013ec80200474ac0010716ab4007a2b077800160801bc500960c803c0801e0b1a1d5c8062080517900064081b60800f9500e67481382c5e3400ae0b2c581000008810008131a10037c882a20804f6300169c8096080135d0010a8809cb82d60001c080068313dbf88006d71bdc0026,
  0x81b155000128801668bcbc008a0800e9b03e748801e080017505b5248084080030500605480260806cc70014a88054081780d0009408046284e4400020806bff000290800a63a6bc008c08004eb01379c8012080023901d4a0860a0803335001bb480480457a4003602865000bc094058013c08000c1080011903f361009008002954242c0802a16b0240026040ae000060618bc00880801d69004974801e14c598001a0803d73046924804e0801f49068f98800a02684400a402021c00a2c2ccf800240800a9f3f27d0800a080047f25191c80084c4c54002a081d5d5000fc8802808001af10e708801e01eb04001e08065ff01ac70807808020b103d860800e080a5290004b4807c03d104006e2266d000d202528c00068903c007d45db5b80010bb4e0800140811bfd0009708046080275300587480321912a000580a0d10006c065478000c,
  0x802fd100210c808a024c90002a08000a702592c83cc080b947000144821c1e212400922af388002408436db000080815a08a0d7700003c80780803aa5000ec48044634ce400060baa48006a08038990007bc805c0be804001c08b657500003c8054033fe400360803379000d5080023258ac000a082ec4b000168802614fb9c0052080033d9d7538803219dbc400480b4ff4007e046e08002e0800061088a9480080803871002474802435f794003c03a0cc0004080a3b7004ee480202c4694006c5f71c402ce08005b317ba10841c07f048003a4cbe7c005408000d33185c4802cad03e40078080541900efe480184dac0400280856b63000114800c080241700834c8050082c9410004ac801297c7d800120c31cc00a8080a6e70007048040889b3c005a405b70010a08010210013b4804c0335dc00683d53a4001e,
  0x1da140096080034709e69880180807f15009748802e4edadc000816d27c003017edb4000c0802ba900054480420be1f0001008000df08000ef02e8f1002c25b5180070187338005c0a6c4000160801ddb0457448068055e34001608008c302f238800808001af015818801085c878002c02b630000c0638f805ac0cfd60001218ead4006c05d0f4002408077ad00185c804c06c8f4005408002a10d5b34801a04161800460802905004d9480626c1b88020e12272400540810213000144800608129e30015d88006433e2400a80fa5fc001e0800dab001ad0800608005c90050948024080006704b30c800c0274ec006e01c658001008028bb014c88800c60ecd0004a3de6c40054080095f030b5c801e41fa88005408077c5007130801cc03348003287611c001e080008908001b701a889000408004e10045f08006,
  0x807fed0016dc80ae028498006a08069e300eb4480360801ebb0023b881040801459001e4080522991cc00500820f5700071c800c62326400060836d330004b880103b632800d208006fd0021548024080fe7b0022748072097de80170041608036c080da3f006c108444080062317b768801c08001fd00c390802016c1f0000c1d81d8003a080f08f00030c801e081ffe1000438802a6de1bc00260c375800185517b8002201df04001808007b515a7048014040c940016340dd0001a04e64c005405fda4009403fc9c00060800c910018c0802a775ac4004a0800a6f01be3880040803c1f0012f0807e080240500a7dc81800816b1f00033c8110085afc03b808003df03930c832a08000c10800281031ad1000c08054f7001c38801225656c00085dae44004601fe78000208139eb0013948066080b4dd001358800a081b4b7001d3480260ac0c17000008802a,
  0x8007db21f478803408001e7b4b4f0800208014213c9b448016021600006c08026b30077e88038080050901e7e8802a443f54018a040a7002602d1e1001b40800f590ed01880ae141b7c0014084374500018480341954d4001408026ad0ad4ac80460801a170761e8803631dff400ba08000e3018bb8803c3e0730006008098b100c03080a477c308002e7e53c400368164e00014109688002ea09e0c00ae08001c1015d808026bdddbc001e3ba02800600818f49000da8808408005ad6d7770818a080e18300315c80081d3ca4006c233df4021c0800d8500206c801c08d334300002485ae08027730135e8801608013ff007254800808014d502af6480160800c61003300805427b718004808000971b019880020806a3d001d84800a08011c5002c70800663384c0006080025f0800269043cf9002c080900d000a4080a00800a9f1a8200807e0806f6500072c802406dbb4002c,
  0xf096000780267f00012080002b08004930e58b500548642c400741d9eb400e80803c1100102c852a0b69c8005a080ef9f0011cc801608157d30001c880082aa208004c0800c7700381080786196e0004a88564c001608013c33b106080ae080092353580c8048080021d080033d039e0500260801a110010d8802a3ab7f4001804d44c000408163f1001a9480020e5e98001e082c2250000648094080010f04baec800e080659300de6881000802c8101dd48805c08005c90249a0804013ab20001a0800d81008aac80360800b7b04d38080a6236a54000c080030500dbcc8074080092f036ae48010094c14100000c80800800e8f00dfb4804c080154100defc821c08104f90000e481680800ceb15ac44818c01db5c0050080009d052bc4801203e398007605c7240066080017b0292e080500727c00156080380b000904816e05057800160801aad0054e4801a0800e1751df4881560374ec008a,
  0x8058ab004468802801e2b80048080312100250880300803143001a28803c0608d0001a1cbb7400060430d0001e8af8a400760804e2b032328803ecfcde400182dfe54003c080275500429480281461b4004e066f48000609738c000e07b950009449e19800c60806fd7000624800e080568d0031a0807831c49001720a1514000208013df000d5886720800595020a5c80460800335007ed880063ce2a4001408136b10002e4805a4f50b00004d826b8017008002ab080056500a539001c083073d0004b08068081a9930001008010080094301b4e080080b48b000040800a754a6178805c08025f90136908012080259704abcc808a080e80f0002a8802208059e30046ec804208017a500cb70800e0800acf0878248018042b8400a20def800048704c3000dc289188003c074dc0003201c364001c0a2ef400f80249c400ca,
  0x369f8c022e0800e4b00793080de084bbe30000ac80e202f2b0011c0800b2900753881e6399cac001e080038b2401308004d71d0800ce08021b5000974823408021f505dd4c802e87e628000208220670000a48070a594ec004e0589c8001408001b10cce8080160803653002f04804e022e78001e081c8910006fc80420de4f8009c08041350024c08018080006108001c908f1f10050080acf7000430802e6d593c0062077ff001980f7b200028046410044ac58efc002c08284b1000464807e0800257182ac880600802c57013be8804209a18c00460800be9009b288032080083f0021d48004086f34100009c801e0807ce5006d50807e0800359567da480c8213acc001e08031610213b8806c0800dff020590807e17ceb4000608000e90187b8803408b5c9f000060804208006830271a4803e04baa0000a080a46900189c804a04a84801de08008ad09fc0c800c0800dd5005a84800e,
  0x80042508ecdc800c08010211a593c8046080202d037398811a0800119b083d4803e0a19980238081139500442881e601d55c009006f09c00080800fef016bac800a024f18001408010fd136e1080400802a550027f0804a2250ac00d60800e87046c5080de0806b890024e4802608044ab0036c8804e735e7400767fc5c000020802a650010f480185d34ac010e08cd1f3000070805a0802173033a6c8126081ca53001e10803408003a9025b4880123095dc001a080622701ba1080180805a3b00038080ac0805053000ac880440800f7f09a160805403fcf800de047944037608763e70000f080840801ef703de1880063a9f1402e408008830523e4800608008e100195880180c42f8010008013f307d358804e0803127004734806002559c002a2bf908003275aa44002208032d1074b20803002bc8000c0080003d246c00800605229c003e3d3e38003a0800101541d34802c,
  0x802479008c14809422605c0182297880001e38063c002808064750038648008952da4000a233850002a0ec574020408002ab01a25c80fc100001322283480e4c5e73400aa08100f100032080de0802b7b015b8c803a080004308003fb03edf1002008963000660800da300509c81c60dc99800e00809cbb002528808a080a56d001b448094041d3c003e0818d1f001220800a0804807002904802c6db34c018c08028670538cc8004080071f253af480680801d63022afc814a080067f25bd70811808004c7261c00800ec7480c001c0800d8d045114808c13d0e4000a0ff780003608018fd000b4c80780a3304b00000c805608000a30800301035409008215b01c020603ab68003408000a76b0d00831a5e23bc00ee080074f040d70807e157ddc004201dfd0003232b9540054080430700cc34805e08b4c13000018803c080011b080028d032f110048080c499000ea080380802a8903b4708012,
  0x80649f0184488390136d78007023e1e800240594c0003008012b50035a0803608000712f7d5c808a080003b08003e5120de1002c0d04380240087fd4d000028806c092570016c08344f300055880203466780082080809500e1fc800817e1bc006c,
]

theorem S0 : RSFrame.seg 52999922000000 52999922997704 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414514000510510514100114500541454514455454115515155551510055455055545455555445455455551441415555551555455515455551410551555555451555551455455551555455555555515555555455455455545551555515555455555551550555555555455555550551555551555555511555551455555551411555555555555515555555155555554455155555554515555555555455551415555515555555554555515555455555455554555515555551551555555455555555555555555555555555545555555555555455555555555551555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999921991808 0x0 D0 7463 = true := by decide +kernel

theorem F : RSFrame.finOK 52999922000000 52999923000000 52999922997704 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414514000510510514100114500541454514455454115515155551510055455055545455555445455455551441415555551555455515455551410551555555451555551455455551555455555555515555555455455455545551555515555455555551550555555555455555550551555551555555511555551455555551411555555555555515555555155555554455155555554515555555555455551415555515555555554555515555455555455554555515555551551555555455555555555555555555555555545555555555555455555555555551555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999922 * 1000000 ≤ n → n < 52999923 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999922000000 52999921991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999922 <= b) (hhi : b < 52999923) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999922 52999923 RSData.cov b hb hlo hhi
