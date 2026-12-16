-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065173
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:34:56.502919+00:00
-- url     : https://prove2.me/submissions/45c751d2-fbbd-405b-b181-9fa4dc4500ec

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065173. Every even n in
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
  0xd854d0024644317400ea08007b50dde10803c240b180010080553d0002b8802c052fa00018a22d70000a0800c25051bc480300800d3f007b848066080061f1cdfd0804e080092f0f074480140801b6b00bd4c80e40803c0d05bf8480480803e63005b7c803a08020c3037f20801e019b0c001e0801733009f48802408020e30053a0800808159ad000250801c0d8e28006206b12c02983bdd2c03fc080230b0047ac81229ee9d8011e08008f509951c802003f73c001608003cb097b00807408002f900f6888006082b177000934803008001a301ceec801c0814c81000474803008011690b130c801e0805873002cb88024020bb0004208006bb5fc01c80840784bc001e080085d00acc880060203f40020080006b080011503db1d00041ff6d400266657080030080027705b6a8803008012fd000bc880be0291fc001401cf24004801cf34001e080685900fde8800c08039e5004de09634,
  0x3bc54c002408001df030f748048261a4c00b8094bb4003008037f300c30c803c08016e1012edc815229489803a6084345700006c80b4033954000808043f101abcc80060a11a9b00000880160800107010374802c06c2bc004c0800053063d4480080c6dac002e08c0dc900003080143fc838006a01a2d4005c69c3d4008a08000b508001b10160a9032e08002813839948024080023b0194c4804a080a43b00227080280801a23022f2080440800b8d001d98802e0806e290002c48020080644300768480460801b4f019230800808001751654608034122c5800dad537540072029a2000765ab25c00d48df3f400a80800191080035900d175009008070ed0061cc82525eb878002e08000d3a0b204801203f708004e9931bc00126307c8000e10bab400160800e4b006e1080aa276c0401fe08039410003e080d00812ce50000c0802aa51674003cbfce8c0062,
  0x800bb7075c888048080c3ef000998806a080e1bf00147c800e081e9f50007d88076080bd9500191480666d221000a8080035b006720805a028dac00a213d088001205cbd40012080004908002410dea2100681e9b90006a080024b080048b0071dd018608000e3080010d3652b103a40803b89001ec88058080004f08001cd05efc900145cb8b000709f993000f28bab3400428e1218008e03bcf400320800a1f0935a88016a3698c0050080384b0006148060026f8c010808000c5d51ba4804e080017b04d2108046086232f00012c8020092e123000034803acbd810007208000b50dc11c8042217a28003c234c90006e0800445064654800c049864001c0800c9101be04805408001910262bc806218bd2800ca0813613000e0480da02eb70003a064104010e036d8001e00803509006cc0803c0800035092568800201d884000c39a49c00d8080018d00e4d48052180000756b7b880e6,
  0x80ff71004d3c8022081ff0d000b888032101e0c00160807c8b00fe88804e219aa4002a080c109000258808453c0d00012080914f0115bc804808240ad000144804e08000290ad700801e2dbd24006201c0000018080057789f33080120805d31008a5c802808012af00b4b481f201cc98006808008cb001a38802e1853dc013208106450005e88056069bcc003c859774011209c5a0004a02d95c000608000bf01ac00802e0800c6d007e5480540f15b4004208000a30ad598815e01ec440022080015d07411880122d30cc004eb74008000c0af4a0005c4dae78004c0771f000720801fbb0516fc80c6080154100daa0806e080015d08001a500ac0d0052b8dbe00182080025100d64c83d801b88400780800469027dac807e0800a99506a40809404efd8000c100001308000599c018100a408038c9057b788006714314001608034c9006600801a09cadc0192,
  0xac3800104134068001e0f004c01000853fe70000b48008b856f4059824b3dc00140808db5000c1c802a08a494500008080a20800cf7004ab4800a0800ed1040878804e0d08fc002408005fb016f5c8068323dc40046066ac800060241140020080178d08e2748018bd58c4006a53581800500802e79035a988018045e180006080430f00b75c804e084e2001120730ec00ec078c4c0028045dec002a08000350800209116e8100500871a790000a0805a080124101bf94807208018d700191880b80801a6b06a21881ee0b9fb8f00000480ba01e1e801b0083bdd9000208802a0cc3d6f000004802878e25c024e0787b8005233197400060800f5b00133880480558a8002408003f103c2a0800208019451e427c80220800191a956a8802437311000a8080013908001f700dc8100140cf818002a7aceac00040800503269ba485d20804eaf001448801e,
  0x800a49208c1480480800b893cb90480242c964c00780bde34003605b5f0005645941c02ec08175c00063967200060229b60018008274d500006081860bdbf4037e0800acf07a9e880180802f050029e88044080033d0056e080161d0e140002d968b0005884618000200220400030147820002a11374c0096080ec51000220800a08088d3009684801a49f9580012c3da4400185f1944002404651c0018469a8c005a080d4950001e88006080305b0222ac8024081264900023c81844d922c008042dc7c005e0800959005e8080920801475001e6480340800a970129248078080025f080047f014afd0242080a3e500118081720804283000b0480264d113000f62153bc0010080064dd52ba48068080008903f11c80420800aedc05f30801c0806e9500fa08800208039af02123c801c09bf7c00560819fd30001f080221fbf840006,
  0x80075754fe9c800608008a54e75b880240805cf90028a0805208003a103866480320196e8000a08001a3152a5480200814731001c648060080024b00f1f4803c0806a0700634c80120803e1d0010e880780803cbf027958804808d013f0000288040080d6bd0001f88030021b58001a68cda4004c080ca750023f4807803dddc00060801ab901374080b60c78ac00a208623f30000b080300803b23000e50803a08010c1000e4c804403b1a400727e7eb0017204f1c4007a13d728000a74f04c001e080008b0e1798806808006230033e88036043d84000c08018eb000d3c86766b347800f62a71f4000652a85000445ee008012c959a10001608056d5000ec4801220c1c000680b089000481808e00024049d18001227760400160802acd09efe88032339f6400160b06e8000c08000d308e020809208023f303daa4804805e4bc0064,
  0xa0a73c002a080019102a4b0809230659c00180941d40060082a6d7000ba4801e0800773661840803432365800385471380034080026507b480815e082ce010000dc80ca036cf00056080055d05f84c8294092f0c028e080844700034080a80801a7d0136f080480469a00064082c981000a98801a095cbc001eb1dc780024092c59900002080d2170bf400100800f6735e4f4803208358510001b8802a02f99c002808005f30a62e4800607e4380006036474004208016e1066648800208f5d7900001c80f008197b10000ec80105097b40002286db000340696d8004808078950002b8809c740f40000c08016bd0113b8804e021f8400cc0806bef005964804208000252e6ad0803604089c0036085a38300004880f605d33c037e35103002820801ec101a0f481a41cfa3400320806a9101cc00804e080477d00070c80241bc8a40054,
  0x2346c006c0ff2dc009855bbd40460492fe400a82ab34c014608003ad191980819208007eb0c029c8094080856d007cbc8054021f6c0074c277940016080085f0e4e5880bc080033703d0008016027dbc001e6388c8003008014d52245f88024089bdf50000308012b575bc003c03a974002608000e34cd998804e080700f004b448016080052900c6c0800211488c00300351ec00ae480b80011201e39c049e9c91e0004ed7d99c03560800bc301fa38804e08001c1569794809a29a6180056081396900017c80040802e9300471c800608009890788e88044080127918f7c080060800c5f09b96c801e0802b1302973880720815e450009348066092693100002880160377dc0014626c4400240607c40016991b0000140f9cb8001808009e3501038803a8b968c00b61aff38000a0802e9701212c80444458140064,
  0x1aa7f800060816d39000bdc80440800cb300ad248034080052900a6ec80260d81a0001c08003a9056dd880306bb24800601b1308000608000496ee4ac800c080245f0bbaac802a080b5d50003f0809e076f94006a0800e21056d00802001a2c0004e0b4a4c021c08001517d77048010080028300879c8012080363102a0488030080003b080009d042109000808048590028d8841a399de40046082f080066080004704fe0cc036080a7570009c0806008000c503408080aa080006708000ad04009d00160800035080048106e701003c060468003e4726cc001008406bb00003c806808010af0034fc8244146e2c003209faf000400801607009270800e08d478b00004c801e08029ab07e4e880828a1d0400125ced1000c8080010d080016701fd61001c08000e34812d8801e03bc940042040608002408058a9003a2080140809c110050c88034080c3bf000330802a01d0dc003c04019400ce080461303cc088022,
  0x34d8c800c80800683008ab8803a081027900057c800608035bf00157880243b22f0003622370400665d3f1800500800f95001018800408005771e3690803c08055a9000318806c082ec00030080008908000dfb180a1006609a70fb00000c80060802e37001de88042080050900417c817c3d8dfc04484433c403c21f0ee8000c080092f011320800608017f501331c800a080081551b940800c71e4e8001e03fd74001208000f108001074a62f9002c1c6af00022080068305b4ac8032080ea110001e880900800cf1001678801608016b502739c802476ee04001e080729b009a388002b3aa3c00520800071080008374cc110012025d340056080013719fa80803608070f900d22c80701b7554004206ff900096080070904d2748008774ecc00460990b550000188038081c20b000088820e081fc7b0000b4818e0694c0005e0800dfd00ee8c83204f115c01f23b92a00012020ce4000a,
  0x18a5340024080114500350c802a502810001008001253c5fd0801a08009ef01811c80460257d0003608091f90001bc80de080003b08000e910bbe90032080189b00f3d4803a03b370007808002e335f760806e0803229036fbc8036080a3e10017c884de1373340048080035501a70c802c08005dbcdb35c8022164cd00024080002f06de18803c0851df3000210809208101ff00026c800a7a5f08014a08006d3079194805408023510b9bd480622eebc8001208003ad023c6c800c0812ee7000ff4800c019e340010080006d11e02c80320800b47003b6080180930a59000010805e080398b000894809c0a1142900000c80b4021384000802104403120806631000f20855e64642c001e75db58001601df1c0056080e0710014f0801e0809e400120283300016080e1cb000b04806e025e68005e2fb20c005055ecd4003a09706a7000018801e0801b3b0020648014080036d0cf4348016,
  0x8006bb1da1c0800605d574008409d454005204ba980066323ba4004a057548002206bc1c002a265b30003c080005902b1588036080684500fd8c801808001f31c9974800206e318001e0804a0f000e2c801008000672dcc9c800c080862f000f848084871ecc001e080049d00ef40802403bcb800120802159005184802031f394002208016e50017d080ae0817f21000144815e2cdf68006407dc1000b40855aa700031880843a5480005a068664001e033db000aa0864ce700008c8136080cf190026708066059034036e0802d1f011a58801208006fd007994804c06eea4005a0963b43000018803807a37800400800abd001f38800808345bf000478802408a36cf000070802e0801e170024fc801a080268f038ae0805e0d3e240302080074b046420804e57d7a40016080085359e8a8800e080402500047c801e021d000052080a913005d848068,
  0x80564b00074880c408ee31b00003080d80813ad70035a08054103cc800740802ce1003c70801208091d90007dc8006bf40e00016080003b069d5c8072080421f0008d080240801edd045498805008003b903d6a8801e0d84b400ee08003478f439083e008099bf003890826408064030006f8802408000e90da00080060800cf10031e4804c0800eed0010a48032080a5530081888082080005308001a50b5915000cd1f874001e080ab5b002e2080780796b00008080a07500c76082920803f8b05d90c8038531fbc000a085ad5d0000a88062ac6ccc001c0802a1d00954c807a080c1bd002218806a0800bb91cf31480060800e8f03232880180660d8000e08ece2700002c804c0819f250013a48072035a6000ba08210970000e480541c6824004e081fe53000078800e080475100b81c801240bb98006a0806c19000414800e0ef758008e080142f00465c812865dca4001e19271004a467c53802e837ab78003c,
  0x719da4002e0ab84000200d5980003607951c003a080ab4d0016e080740ae6817000008836c08071ef0039208270080ad3f004400802808008ad004170800608018e5008de4805614d4a800280800f53009c18801e1936740098081780d00092c803cc8e064012c082ce3f00061c8150111244004c02406c012207cfd0000a08193310002348006081cd110002d0803c0800b890ff078802a11069400baaee79000900800035329670c0600800d1300b2b0800cc87eb800023adc74004808006bb005f4480366c321800e80800c7791e498803c08000a30773d0802c0800bb71fd28880ba2490140048084696700004c842404b3e4017c0808ecf006dac8012080002f08007ed05695100040b8fc8002608006fb02c3d4802a6d8dd8005808000fb08005e701ca8940085df688005201dc34001a080009514cb10806008005171243d080400826fe9000f30801808001c15fa6608104,
  0x8010af0362e880960805d6502c58c803c088ec3f0000fc81280802d4900d214827008014e70e2084807e080006503e9688390080151f0023d881aa046544005a30283000220810e17002a3c801e220e3000260805b2b009e0c807060cef400120800a2198b20080360a32540018235fbc006608007db0fe26880080c7558002202a234008c0ad0a40010906c5400323918e8001608080a5000474800e021e20005e18ba5400181713fc001e080008b08000b5147c19006615a47c00246bce5c002a08008f50212d0803c080c101000228806004546800de0801b73012714813a08745670000f882b608030df0004bc816e0ccea0000e08006c50325c480e2080006508000b511fdc100323bc8e401500b5c84000408000d302e49480620806251001490801e79df0c012a025260010802487000442a91280028080148d00607880261bfea40048,
  0x806ff100351080244fd53800e013ed28000a08004555e43dc8476c64168012c08190cf001ed0813c447e88003c08001cf6c624080260805efd00359c80066ac5c800123d8404001208000291333a080ac08198cb001458802a05ce14005a21474000740808fb90004d880040880e3900015080800800ab50048108028284700003808045770026f0800a0804091008d3c814aabde1800560809c5f008fb4812008011c518dbc4831c0800e2700426c82ea080e0b90007908046080050305ee54801a0243b0000a0807057000d5c804a0802597018c288010185cb800c0080bd9d0050e8803c08039fb066330805008017f5118f90801603de84000808000c108001b701e70d000c56ca64001e0802fb3002140802808006070aba50804a0c479c000c0801e9500422c80ea044c90006a0c5c4c000e080114501cb80801e857c140028080102b02de7c801408013ed027c34805808001cd0f89dc802a,
  0x839da4000c08141f5001f648022245cd0003c0800e952197688086b921240016080c577000240807208009071ca7e4801402438c002808002e7a27674801e08011150543d8800e1081fc000c020a4c001c08026f500db54806004c344000e0800acf001a6080420800f5b0016f48064b67c2400de0363a800cc4017c000500468e0006a0818f3b000dd48014052db4003a099ab0005608012d103e89c802403514c003409bd97500000c81f43c16fc01a42d9c4401f2083495d0008c082e20801c331461ac801e08aa40002808001bb0ad8b08020aa1a900070102f9000021c0dbc000408021c10c06e48020081405d000c44808e3738d8001201ae8c0062029f80008808003550062d0801a3e53dc001608002a10394508078182be000e41b68b8003614324400a83d71fc000608039290006308180,
  0x80030108004ff00ab8900f60336bc001c080ea4300036c80144afc3c0022081e0310006a8803c0823cd70002a0801236621c00360dd5b00044080023919983880c4080006d04e180802a080019100fe4c80f20800101048c0884180e341800aa080ab8900035c8018ca1104000a0dc08000060801a0316821c801e080091d61c128802601e1240082144a6800860a102401cc0800a310a095c81f4495c5c0042080d1590012588078025318003c0802047000d90800c08033b900458880220467ac00067f89d800c608002dd09a17c805408004cfb5422c802408005d1d5090c806e0814425000130807808028d9003bc0804c2bc9c800420c9b1c01bc08001f3080035b02e71d00320801849011348805a263614001c08002cf05d92480800800139034184866a08024f7014b98800c71451000261f07bc00100a1c4c001e080015d709db8801a3bb04c00220801a690dac1080c2,
  0x8d198100003c803e08035bd077e5880280802089027c4880320801655010bac80460d264800480ef8980014d518e000220818a5d000894803804051400460804e8500036083320b9084004805cdc403a608051d3006120824e080cdf7001fe48010214a4c0006069708005a080098999d89c80180811731001e0c801a21f200001226c5ac00600800b470014d48024080244100c1fc80340800185017454800c9f08c40042080006b08000973f1471002c080373f000da8805825db98001e5669c40014080729b003364801003dc8c001eacb198003e0a33f400700802aeb002cdc803cc58374038408006cd0099e4803ebe3ff000240804bbb0007a8801c0806e930018f0802a08733d30001a4806e08000c5080010d0ff50100120b96ec00ac3c57e4002a0800fa3013590812208004093472b4806c08668c0084080036d042fdc81ce0393d0005a080085103a414814a,
  0x801edd0078848014080008b24c9ac804608006ad099e10829404c8a8033e02c39c006a08000b5027ee8805c0800a3d065c00801e14d434000608001f300aa9880040805a67007110801e0800ab503c0fc8182080430f00565081623ad29401000e169c003e0833eab000190805a0802ff9009c7c806401ad9c00087ab81c0060cc256c001e080048b010178807e08000a3134d048082134e0800180800be19c1ba880620808be100605c80100800eed0015b4802c180000dabbe84802a01b6c800640800a6700bb20809008003d104b900803208394bb000404805208000b3080022301c369001e4a5704015e080059302f300814a18ec3c0082183fa8017a0800e2f042f0c82a21ba97000700865f9b00021080140bce88009c08008f900b63080be080246b01ca3480e06eb63400040805e570049bc803205d53800c0200000b3f8068805205223c00062099e800240802197009390807e,
  0x2b5f9400480f563c0018080a7d7000fec803408e4a9700003c80140804fb702e52c80040801d3f002a0c80380469240046080010108f160800e03908c001c8127b40032358a98005a08014a1121f1c80160802b4b039978810a080068300418c80580800241007914805008005938c0a3480ca1ebe5000de059a3c0524043cac034c1a8adc00060800da300763880323d717c0006a23f08001008092cb00052880320802c87002abc800c151484000c9dc0940036373fb8000a0808a230028a480180800097019674800c0553ec000802d434000c08015651d63bc8096080015137eb08804c0800a7502319080680800e8705bf0080f00c32200030080010119cf40802a01a6cc001275f938001c080e48f00375080963a3eb4004a080006d047a70804e03f224003429b61400540800b6f00591c800c4194fc0050080023b0066448004,
  0x65c340030399204002a0800df3199b0080483125d0001408016b5035dc880300771c8006608022250317fc808e08004ff995a0080420b26ec00e6060310010c01ba9800209023380058245e3806140800d8b0135808010527a600036028a4c000e0800a85aaabf8802a0801afb0169f4812a0c3c900050080080f612910800a081c71b001c44806e043420003421d518003625effc002c0d855c002208d3f0010e04be3400488c55cc00380800c9118428c80300fe87c002e082209f0000a8800e08007db1d8f54806008093dd000db480100e388c007a0802069009dd8806c0818e87000190802a0805bf3002c8c87d2080045d0a5f488024805a70003c084a561000078801e088cd400120800709004338804215486c001458e02c00584655ac00de0800d871378e0800604ed2c0104080047f003ee4800c,
  0x80d95100010880060802c35015744807208004cf0c9438808c080477d0406c0804c080006709a698803e0808843003e44808a045a48001802559800ac094b1a500003080ae1361ac00cc080144d03fe4c8192a4e33801220e402c03a008001b105438480a808017c90d12a4804a3d4750001c080ecc3002928806611cea4001208079a30042a88008d64f48003c08259370000a0803c08002dd11ae6880160da6dc0048d7ce8c001a08010f1000e3880300800b6500497880c00673b801bc10c1e0024c037b88001c080001308000bf2e21b1003c5848c800121a592c007408003290dc5ac805808000d3028614c04806d08c0036ab5a600042328d1c005a0802a9d000a0880360825e5f000c2480e00802d3b00adcc815c03361c01f208fdd2300002080540a4c48d000008804c080006b0800089093421011a268fa4000237b7d8002ec87dbc00066e55c00006,
  0x76bb080004080001f172590802a080b58d002a9c80360800fd30e4210800e29967400600689cc00600800bf504418c80dc1386e4001408011c500102480228bacd00054657618008abf2b9c0122080013d210430829408000c50177288082080efc30038f480d4081eab1000b84800a03ce28000c0807159002b508018162300002cc9c05801202f1458014a0802c2300350c81f81066cc00040d533c000e08156a70005c080100800083033420801808004c1006b108032080119b00e51c801c221b2c004e080176300b5f880721a8a6400f8083c3cb00049c8066081dee70001a880160800371023bec80420800dff003a98803c0800683023af0803c58ba3800180803841000888801a449b3403e82d099c00800564040096080083f037a08801e01a974004008003fd3b223c803c08994c004e03a1880018a9d208004a0819025000704805e,
  0x801b3b12fa108036081be2d0012dc800c03247c00100805b67022d9480300241ec003e080024baf019080c0976450003a08000bf3528fc807202ba2802fc3885400004569e0800301a17380098094e8800760802263000f3c80084e38bc05740800e5904d0c480300802737000abc80428486a00066080062f03ff8480140820b400160800a8b674340802602a9a4000c0ff5ec002e0804adb000600800c325b18004429396000180808b91002050802e08034a50071dc806808013ed0eb904801227a7e0001e0f54c400ae0860ab70000988094082265d00012081040277d801c80802197000f88824a0204e40074080d09f001004803408485f50000cc8032176e40000a08023b10028ec8012ad3ce80012080307900e9dc80d2ccbf40007408065a5000b98812c0800427038c0081fc08051a1020b688080080e45500417880160dc77c0092,
  0x24384003601b090001a08885e300001c800a09421800205c98d80084080aceb0002e080060bb9fc0066084a2730000c8816c08003fd067b9081d00ca690008e02e89c001401d43400ee0983700002121204002a029318004c08009a33ec7c084e809ce1a5000010803a08034690047948050479e34000a02ac48003808001a50c1ca88018c50668000a57831c000c0800aab025e0c803608000fb0565508020080138100a690808e08016930ee4ac80440802bf3000c1c80120801855000ae88018182938006a080445900162c8002082550b000c80802208019c700f6b4800608004fdb9f550807a0807759006134803c08002ab1b2b2480641196c4020a6a95180176080116304192c831608520cf000090818808000c70c54408016082308d00057c8006080af6d004908809808220f70002f8802809a6c80020279008001e080083f00766c80780800f4f098aac8006,
  0x527bf80020084146d0000688022080b5790006fc807e080815f0018a8801a080425b00b6e480ac0802e2d08ac6c800607f830006e020a8c00060a3588001e084aaaf00030480640800955001d34804208001f3090ba081d4080008b0733f88272045bd4002408001a50332d480160a04a0005004b4c0009402f8c8002c0800e210207408054084558900006880340800fe90348f0800804d5a0044408001df08002bd009d5900300812480060080058f842ff8807e097cac000c01a704002808ace1700006c80240800be929bbb48060027a2c00360800a9f1186208020552b200064080078b009d08800c0802507025980804e09faec00206bc2dc001c3e0814000c06702c00c63e839800780270d800720802e0305f9f4805a73ca400260080034700868081fc023e3800180ba8e8000808042970007888078024488004e02173c00d0,
  0x555b4006201dba800d201d1040072080028d0284f080760883a6100003c804e08ff2802460363e400200d2404001e084798d000100802808000833c3e10800c0831e1f000108803204255c00180c6139f0000048036080249b0ffc38804e2778c400360a64b0006c0860fe9000098805205592c00260800a5742999880100695b8040a04d524002e0800223405e58806e08005fb00265480fa4ed30800d438fcc0005406ae580036080465d0072148004ab225c006e08004ff02abd880340f876000b008010bb001400802a080022300914c803c08de98500005c822209891a900001080ae051d04001682d538003c080150b003090801e26c5bc003c08001cf2a7e248042080020b074fb880c05d66a800620801ec7026764809a0800685081e40805a080afcf00027c822a753c28004606f1d4005430576c000808008c3bfebf48106,
  0x85dee1000118801208057890011b4802a0800e570048d080640806f7d019c08803eb5879c00103c0c54003c0800cf100854480aa0800bfb36eba0800c0801475003548808e080fc9b00465c800c0e5be403aa0804357035240804208004ff005d148022057228003008008150048a8801446ad700022082cb9700036c80184d3a0c002a084cb19000078800e4d2144000a0800061063e8881460800c6101f8ec800c083c3b900013c805a0800d2100aba0801c97411800620832d950006c4805408029c300665c806a080009d08b3c880360844d4001a323ac800a008b2b7d000018800e102154010238f798027608ba2e700001480040eda8c004a08003f105a56080040836f890000488042055644002408016f7046284801402062c002e0800139030a98801e080008907c524801e01b7b0002a4b8dfc013e05dc00008008001f737090080061f387c03a6080057703e6288066,
  0x8000e9080010101769d001c080178d0b5f7480060900aa5000048808a0800e5d46407c800826a85400ee01d1d8005a623de4015e080675b00a5f881e408000b31b6e70803e05579c01e4080098f003c54802c08002a1080041b02068d010e050b58021c0805c4b00044080488821f000580800683004e008014085bdb10000588012080129702696c805e080303b0009a8805610dca400280806073015c84804a082a4cf000968801008001df0218b880441e4dc000340802383008c2880960a8804002a080008919bcd88066080030500b36480e40c79a40066080ab07000af881684ac2380018080045d1289b8813a2e7dec019261b820033a02cc7c002a080134f02d4988024080b3c5002af0809205906c001204ed58000a01df1c003208001c955abf0808a47cfd40036028b50003c0800fd1000f38800a7d3694009e190dd8006675ea7400b81cc4f40002,
  0x17869c0004080060d2d912c800c080531500192c8006080d5970001e0804e08029a10034ec800e0a56d1500000880460803ec900051c8056080007108001670306d10042080e5a3003cac80766ea480009609c3cc00ba084c3250003608042046e84002c185c74000a0656700200062a70021a0800e9b003e4c82280684fc0078080004962109c803e080051b251000802e0801981001f8c801425474400285ff0c4004808027d100a1f4800808051a100245c8006345880001c5750e80078096a6d500001880500803f0d0055b8802e055d6400320f3f28000a080062f02469c80501627ac01a43a0c8400c4751f8c033e081a1cd000db880c63d4a74006a08022210008588126080009701995c81dc7b870400822ce170002008001f3080056500b5910004080e287000408805a09eadd500000c8012025d10001a080b7910004f4801e0800655003100802808006230134d08002,
  0x430be4006204e9d0002203921c0008080177b023d0480d008019a3017cdc801e0801639005be080540800359009f78801a0a4114001c044cac001e080026527ad7080c04d2bf0004808325c10000c080ec080036d04fac882402ebad8008a0800dbd0749cc80ee0234d8019a02cac402d057916c013e0d33b8004808002b36422d8803008002a1005a08806a02be0c00300e2074004e08017d50ba2e8800c0e8c50002a14def4003cc81bc4001808027b90601748018076884005607a7c800060800bdd69ac04802408002a500cf44801c38fd6c001e08008f500e49080480804c8d0014a08102020484005a0800b7b033d6882e43fe2a00060080b5af007f60827c6b22b802ee033f2c012c080061100841c8052037c500002080a05b00022480dc08008230e64848056c5d39800280d1cb800120909240014,
  0x2924700018080039710db80800208a2a3700003480e403ae740028041e8c02ae08024f5001ac880ea069e8c01e05297bc017808108050020ac800e22f11802d61cd8ac004c080107b001f148030c08c7c002a080008b0231f080240390a8006e0c4d9c0018020f8400221bc3480068021f08000c0803565001df080060800fd100440c801854bb0c00221517d0000603e664001e03d7580024080092f76ec6080180800d2100399080c808005ab4587e08190133200030808a123d00005083160802a9d000a8c800c08040eb02f484803e7ce010007c08021af069b28801a080b46b003d3c804e01f26801ce080013900e74c802419f744000a08000e301bf30803008014a10ac470807a080121f00b0548012088965d000058807c080010f035d00807410e278000a080034700b57480d208002bd02dc60803608009a903f77480240809b1d001a4c80cc,
  0x3f3b400900800067080022309defd003e0fc3d0001c7537c8005008003fd023d68801e1672e4004c08e2cc002008000b368effc809401c59c003608080ff0002708098080483101412082582c46d0026a0826dd9000524815c35d55403ea0812f4900035080280f30000008086177500005080e818dfe0002008027d1001160800a080134f38fbd480060803703000b40800c769a28000605aa44000c1a9a3c003c08000ef053b748014a717b4000a080035906315080a27208f40006a966800060080fa250009c080089055d0006408b46910000a8821e0def1400ea19fdf8002e081491700096c81140800f0b0353f4804407d84c00a2080194501c7c88016021bf400122288280002080031d004a6c803a08008f97605c080c008ab5b90000c0800808002956f383080d208019ed0074a4800a080013322cc98800c251e20009c0802e33068238803c,
  0x80136706928080ee08001150b6694843e08001b1391578812002e2d802460802303009564816e98c880000c0822b67000b58801a624f5c00180802afb04ed94803c08001d301f60c807e0a1b9db000010800a08002650800449005c65000ed95c20005a08006b900eda4802a080024b772208800615a96400d27d61f8000a0800371368814802c8c36bc00e43ef7dc001208004690041f0801808066e30003e080183e527000280805cd700cf60803c28000030800071cdec79001e0800fa70010ec80500800acf0044ec8040681d8c010a177bd8019208c5c4b00001482201e066c02a2080170f00ed10803c080023b00dfd881680894d230000f88016080062303b5ec800e080019101a080805a3d84c400289be92c0078087a74007e0800d8d0195f0803c629e68000c080003d03c600800624a2b4000e43911800fa3cf24c00500806e33013b1c801e08028db05dbc8801604362c0018,
  0x82809d000070801808055c9001ac080c60801c73003a34803a0801cf3006e40803e2ea7d400700a131e500000c8024080570700039c8068476ec400fa0804d050015d8816408001b7080022d00abb100a208003cb04fc54803a261558001823f38800661d4dd4012608000d32f20508078080015bb5ea2081620f9abc00440800b5d042a7c80160800409080049d00916940320800935207fac80a814be8c001604d9e800789dbac801d408005d51c9350804a327cd400be269e20000808105e9000bb080420811b6f000d3c802e08002e30556b08068151720004258414c010e08001010239c0806c14f908002a080334700502480f408002bd41f31c80d402ba5c001e3504f8001e01a89c00341c350c0002537a60002e08006f70198fc800808004d5837c4480180801b910105d480067757f8004201ff3c005408000a3b51f8c8010020ff400384d6a34001e,
  0x80d16b000c8c8012082bb59000bc8800a5c004c01ac0957f4004008036b904368c804a084c82500005880340800167b8155080140809ba7001dd88022080027704ad84800e04b29800160801f970024cc803e26cda00012080285101156c80d6bded300204080020b0149888068062e48023804e1c8052e0800c418f5d1c801a0800185020ab88024a2b4d000040c1068000643272c00260a1a5dd00001080487a5d00002808007510022b0800208000e501fdcc800c6eb35400120802e01005bf080640804a570038888014082376500068080240248c800cc0371600046833cc40066020bf800b0080026b0981e8801c0803a13002cd0802a2ddf5c01046d9304014896255c024808002779a4d9481c8489d7c02b2023a40001608001df0300fc800c0f078c0032080011b080016f0fd209001003fd38003e086d12700017c808e02a2a00038,
  0x1a934003208009fd0bffc081aa0801a030011bc807808cb54012408007130068348170080015119b5a484a808068690006b4802608a2abd000028800c08035170008e0802e01e35400420817b7f0000c080502adb2000403d1520004a22147c003a0800287018858803e08001cd0bce04801e083f60005808001a56add308072081cd99001a1c80601640f400a206d818000808002811a9fc88028080033714b248808a0821ca30002ac800e08bf28003421909000328f05b400420d9558000c08073e700adb0806c0805219006ec880188c8798003c134a500784080277701de08809808004250139e88018080006d08001bb0306094006080b005000d84804608024a1001b30800c09e9b801aa3009fc00920803167008240802408005b303590880400800a9700328880120803a1f002cac8006080397d001c08802c08002d70114d0801005d450000205aa64000a080082900d638800e,
  0x8dee8004e0800355241aac800c0800f5301313480186fc21c000c26486400d20801dc50160f8802a081421900036c80500218e400280806a8d000264801e080038f1e88f88008278648003a084f40900015c801a0778c00030080005908001990d0ea10046dc20fc004e080005308000a31d0179002a08001a5008acc808005eed4020a6f92f0004e08000f104f9ac857608015f7009bd88186901174004c080008b5ee24c8024080169700f564803008a0e4001eb2fa40004808017f3057f30801804620000080800107d2ec30813e080037738ca3480121ef290001e08002ef00cf74804c08000c708001c9029e450042080042d048cd8803002e1b8000c0aed80000ed6a85400760802911008628803c08003a905400080c8093410002808082c70055e080240800eb9005058802c0806a69000880803a080032b080035f004d1d000c204354000c7dd9b400cc02546400cc080a4d10001bc8084,
  0x28956800b29e1cfc005c0800c6d02c35c80900800935003314803402108400e408083ed0002f480c2081053d00015880c402a600006805f290001633de9c01580801367160e9481260a0e68022e083466f0002e48016147480004802c6100030b62c5000260803ba500079480340800577024924801a080dcc7000998811221cd8c00da2c04700174baa68800a80802e390275d8808a2136dc00a608002e70800529009919001202373c001a4dc0e00052080548f017bec812e0803b5f0300e08030083a1b9000280804601bbac003608003d1c79ed88030080319f00cbb8800c0802e570302d080cc0802abb062568817c0818c2300038081b008001f3096be080460572c4003ccc5934000e08212a10001008058022cb0006670d0ac000608000ad08003fd048379000ebfbb2c009a0874369000048810808233dd0000a8807e080253d0b8974800c5f229c0036,
  0x800053080021d039b51007e2b7aa4006c080417700764c80282e440c00249832740006080007f151728807e0806c83000bf4806c0800151029484800e02579800340800d7905d54081047583c8027408001010bbd7081920a287c007410000e9279aac800c094cc400a60803821000420801e01b174001433baec003603fe90001c08000f1685a88c00e080008b02b9ccc0b20741d803025f5b4c001c08001df14175c800e081275b000380801808136c700013080220800f31001d1c803c04afdc00320804f81002a70801e02583400ac04a0f40026046c9000421ff54c0052080028d035fe8813a27a604018cd2d00c02aa08001999748f8801208000ef030d2c806c0cc75c00020800b573058b8800a0809c5f0008348096039918001802a1c80014a5349000760479f40038348db4007808125ad0012048004080c317002c9480f2,
  0xbd138004e0800c830a3a94801e08063ef004440807a080696b001984803a0801d41005bc8827e080344506f734803c080014b018f4c802a085b7002560808ddf00ba54801408278510002e4802a08078d30001d88012080158f003f348028080015dbc5ee4802a080220f00f420801a02041c002408019cf0384748046173898003808135310000c883d80b5f2d50000088004092c1000060808c5300c80480683d6f0c00be0818e03001878800c9a650000140800c070039588034080275f0006f080060c2124001e0801ac9000888812271c194005e0889b790000488012080010f0ee50c80800810bb300014c81b0d9f36400ae08008f50eea68809c080015b014ff080229db4ec00ae08001b70145b0802c080e6830032d880940801a6b018510800e08014e30043fc804091782c0024081c5c70000fc801408003cb084bec807e08002d700be788022064a4c005a47b410004208037a300ede48030081719d0003e4833e,
  0x508480048080023b96191880704da49800061e66e400503232dc0084080473500266c8102080395b00e240804008021a102d84080240800ffb049278802a0800167080045d02c8d5006e01fb68008406cc4000461a063400060802d650442c8800c08208b7000150805611a98c000a0800ab50078908002080673f00698c8034080277f002ebc802a0baa500068080062f040040806459845800de0801981000ce4802008007e101990c807620229000480800011181e0080c608006f1021174879808096cb003234800608041bf00ccd880200a1bb49000008802a3d4a1c0012cb73800006080443b00172c8006080014b6d5fb880460805e75000f54803265ea98009a1ac574001a08033c10074f080be0800fa7004974801401dd8c004c0801933022074801408141070000dc805808044d70009cc8098080139109fd94800c080042d032df4800a1510e00038082fb4900083080220ea93c002a,
  0x4d71ac00181eb80c003608123d3000568800a0848d15000054800608000e50302588006080159b00741c8056040880001c2fd64800480800fbb001428801839952800cc08023d507fd10800cad4828000812ea6801aa080161904219c82620803eff0025b08024100002910eca880a8080860f000cd8802045ef480004080115f20e110800609e73c002a0869673000090815e79d97403ae20c6f8000a1b2a8400181fca4c00240800167045da48024168294006c04704c008c08004a304b4548054cac1540046080006566876080260323d4003c081d6db0010f4800a080074f08f2c8802a08010e70032ac825aabff8000180800a9f0cb0b0802208067910110f4801e081304b001e30800608024f702421c800608a292900001880a8055bd80084080071309f1e08060080215b006ea08032080077933377c80c046dbe40228080b20100068c82700a40140192,
  0x197658003806d26801ba08002ef30789c8116080002b080003d07fb99014411c3f0021c08055ed023e788036080c9df0008e480a05872a4004a2a4be800a00cde18004208005c91fc8248060080f115001944805a0800257824dc0803c08034370311b88206080015d018974804c2209a4008608003b9065a88803485aa9000443390f8001c08419630000f0803209e0c010000148162373078006008007e1010e28804808003df03198880100804e190006788060080410b001548800e4cd1440028080019908001a502ca55002a080181d008688800c36b3400024080325d013848805c100007f2f56c0800404f18803d4088fd670000d0852e14db24000cbcaf94002e081136b00024080420935ed500000c803008150e900066c801e0806d0d0003608044080332f0024688030ca1d8800e80863f230000788030022818002c081991300059080460a0fbc00440801645019f648022081d0b70010988032,
  0x80013308001eb08208d008604d200008a0801ad700133480108b7e7400023b31e8003c08005fb33c25080b232181c0176080006131ac00801c27085803720abd13b00000c8038085d09500003480060cbd08001808008c33383d88054081177f0004f0805836a560015808b4b0009a0801085003a2c81585df934002a08037a3004d1880100a7418002a0be29c001a080035b0053b080400800b5d00ab3080240fbad8000c3a3d10002c083cd800d8807f28008203ec4c009857f9bc055008008e90187bc801a0803071027c20800601c9ac008276c77000d801cf2000da0409540010a3161c004e02d3f0002a02058c004a127a1800ac0ab090002a08000ef01077c80c8139c1c000c0802b4f00173c801e08032c9000478805404d4b0004c08005fb00508880142c4910000a080074f0035f4805a,
  0x99c721000018805c0b67100174ac9e5801b006d8b80010080460300313880180800337095838801820f7a8000e08018130075dc8094080006d08000c167e42d0036080285b02d228800608073e7007ddc80ae080166900ca50808c1435280010081ad05001e78802a0a5f06f00000c811a08009c7028c5080060804f25001914801402498c0004080016700be4480080b7254003a08059db013fb0800e080364d000a3480284e6f3c0102057f60011a081b7af0006b480c6279f60005c09c178001c08004e108008ad003db100120800043041d84800e08000e503a0f0806c0b94b801140800a850431b080ea08016f9008744821a25fff8014408140930031e080360800611d51af481440803c71000e1c8006080238305f9a080de0817d97000384802c1ca344008a08014e3000cb8800608324b90000ec801e08019a30bbaf08048080160f1afc20808a080015102c4f4801608001b7080048b016da1005408010391581d8810805c5c801ce,
  0x8a0c9300001c80f4080266500413480501b26cc00460ae03000780800a617eab6080bc2bde7804140236c0001e080af4f002e3c81a2198e40002070fc00000a080122b025f1480260800e87007d6080166f366c000e0800f471de1088066c32fe4005e080000d080035591c3b100300800943006ab082a8080060d187ba0805a4bd684002e0801b4704b3308054024fd800120817c650001a480141e89bc005208019ed000be880840801d530132f0805608018b300265c8094083a5b30000cc80a215367802d0051c4800e6057b84003008575b100028c801608006170072608138065f100008967b20003a08015c100fedc8002066e1800dc0801c73002c10800e080208902774c801e080534100e9088064028ef00026b4903402fa03851000ea081b2270002a480d2109aa8004c08002ef022bc08032080062f021c948028cd7c94005a0816ba10007988018,
  0x1097a000260803cbf021b74807008001fd035754801a080e5cf0032c0805e0d976400021cca80003c080139d0056088010a87a280078080193100688880680801ec50015f880a60d893c005c3ed55401ce0800a7b001508817a0803167000ecc848402fc1c001a08010512e34188004996ed0003c0810769001d28804808043250048a880480800e6b0026b8802a1be45400060c11880030080008908002690baeb900380800d011342a8802408001df15004080ac080d37500013880300800977002e688072080614b00054c802c080c3ef000944800c06e794007c2d564c000808026c9000c04809c08004c70583ac81fe7c35e80228080017f00a4d8801808008dd52020880040800161b784908018067bc00104028978024a0807f87000eac815e0a25df1000008801e08000f1714874802208045a3006258800c08004eb28029080240800af3044778801e0663b4005a08036bb037ed8807a080157d0daf3c8060,
  0x32c6e400d029b68c00b01140140006080169f00135880300800e9b047be8803a08000a70a862480de0e9d7800f80829f5d000118809a080013d025c1484ce58c0f801280800869001b58817e1f673400a219c5180068247a78005e12fc84007e080043f385da0801a8158c4003a44c6880014443870002e0810817000ef4800e0b6a699000008800a08369df0002ac801a02ec300042080023b009514801821e6bc00342eb864003c08007bb01dc7c804a094b5800b4080064d379cc080120632e400be03c72005940800d8b2f42e8821c08070510012c0800208007d302ebd4803008112130001f4803c092f821000014800c0805fa100afc4803a08038d5000e88805008b120f00002880701bc31800141c699000240801b2f0d209880241bc6200030712f40003c0801139013a1880346b9a60004e04974c00b4080214100edb4801e,
  0x80160f20dbe481fe0802b2700bf78836acee194014c0863c890000ac80460800ae510dee0802408000e308001d301f609008403711000084000002c73e7cc03408041930211c8812c08031ff02de40807808001b71494f080da077a4c00181e83740022080013d02152880500827adb000548807008006d30a2af8803208025cf0ffd348018071cd4006a080023b071340802a33267c00740b731c001e0a7798002403b4800210237e2004de0800c95035acc8006080061105af1882880801145006168803e087122700005c8064080037727774c80060805a1f0007f880140800527020030803c08b5463000028802a0802e39002dac80344f181400560800fb5000f50803c0efd08004e080a075000d9c800c0806f1700148c800a080127300cd50803c081ba07000e88801e0803e0f006b94803c1d991c008a08000711fab5080aa0de5fc007010d4fc006e08004a906e32080300800815003140806a08a274b000054808c,
  0x5e17001be04d44c006008018d9001bbc800a0802669016bc0805a08005510fb0048002081111700026880341cf1a000060801e6d004d9480c008003df00426c804803687c007e08005110f0f78800c120bd0001a02735c01060800209009ab0800808004c1003aa080900804d8301da80805a080042d012cf4806c025d14005a30ee40005808002e3015870800e0800c83003e5c8330083d3400e8080144d00506481020800b890249c080067ea3d4003c5b0ee4001208012af000df8801a0671d40052080022dd17540803c0813eef000258802638c1ac02080800c0b023cac80561784c000f6080028d0af1a480d22000005080006b8e4571403a08001eb080040f021835000c080015b40428c804a0803ff10249108010a5be50002a080008308000c126c4e500260801a87005b90801608004450ec4e480080bf374002a07bf40003a083a523000474803cafc40400020800ef9004190802808007cf084c008056,
  0x800095080011926d7c100042068f800500f1be800040800fa709b9d08036080021d472d4c800601a3b8006e080458f000764807c080739300024c80740801741002624801608036ad000ff0808408ae1e5000018800608363b900006c802a0802d4d00fac88026076d5c000608002810153508010080004f08001331853d1009e25d13400a046397400140438d40010063594007e080392305a4b081ac0a7c8ff000008806a083b3c50001d4857c1fc8fc004a04d1f802445e059000600805cd1028e90800c089246d0000788018133c98001a023cbc004808005e751d06c801e080138703c0f8800c082eda7000710801c08018851846c88044020530005e06e6ac0014024d0c00ba0801a4d06d53880c60ba4d3100000481328f1dd8005e062d6c004a0807f6d0005a8802808007b5566ad8800c080040f004110809c08009897de128807284e5740032080b111007ab082b808011a70500008238,
  0x8ac4c0016080305b000978813a198934000a15588000840809ac300877880a8080010d032da880200802b69003b38801e61a9a4003406ae8400145c071c00a002ad5c00da030a48003008012291cfda8827608247a900022c83ba21d4f800ee080006d08004690407f5400202a248001208049190074cc80540372ec0004043be4002417fba4006c0803ee100318c803c060e34004e0803ad500f78080aa01e1cc00700d224c00560ed16000d215668c003c0818707000e448024377924003a080d16b000198803c08005a7027d50805a077274004e08004254d760080182336d0008a3693e400c6b8dc1000c808009eb002da0855208003470ad8fc81d4080fa250001548036080a765004ef8802208008dd0031a4802407d52c0026080560f000350804807618000040810585000198800c2d10e0001e2a59040032,
  0xcaad000080fcb000004080bb3d0089288012022e84001408c2e401ba0374e80002083eabb0000bc802e681ca800140800ffb004ab08052080040f0072848006841e000054080062f005868854608c7cc008a0b1af8013e08f9767000024810808009a9006ce4801ad6e8d8002a0847dd1000064801e703898006c0241f0008408002f5041bb8806c66ee9000f0c09d900006071dc4003c1147e400065b66c0000a4cd394000808001158607dc80be0802b130008a080060800101032d24805acdf92000260215cc008e037a88001408010c1001930804608056f301959c80ba080069d1d0f10835604a0fc03100f5034007e02efc8003c02bb90005a27006c004e0492c000aa08000fb5e7a4c806c027b14001e8526b800a0080410900331880860754c400040e25240068,
  0x1ffdd000b40254e8004e08018fd00d704805008035c30072bc801e01f690008e08021af150d2c81340800827001bdc82aa0803055012558802c08014e300cac08040038640001ec60c24002a080050b0164108036080f04f000b64800e04ceb800582afa08000e220294001e07b5e0001048c60000300ba060009c080b9cb004548809e287ccc003c60b324002e12d21800200809e53006e7880ca08003d738175c808cb6081c000cae9bcc0042080001d0800029176331039c080028d01d5a882e808005bf01a6c8801e0807d750002d480ae08012530064d080060800ce300c53c80460800ec300fc188042089cdc001e6acd5800360c378c000608002c506792080ec7fe8d8003c0870a7d00005080be08004452e50cc802a8619c0001208026ef0586ec800c19d8d40012312720002604c754002e14497800ae08003fb02eb3c8066,
  0x80a28b000768866c08272990000c08032080064902201c80423b3108002208024850128948006080bd8b001de88002080023b73139c810208000a705d3808088080661d0016b0807e0800a9347a8c480209cf93400c40877c8300006c80660801a110050a080480b835000080800da30170c0805a064d5c004e0828eef0000b080ae0fefb4002e85c8d80054c05730000c08084e30001f88038080050b005ac8801e0319ac001e3a4b70000a08034bb0004ec8018080139d010e84807e59a6f000260849dc0034080121d09eb74807806d1dc0050083f469000064802209f74b3000018801a02ad6403de08204cb0000c8828008022db0013388012080074b0d2414800e080772d0014a8800c080006503b1808342297f04008e1c25a0000c0800611008b08801e91e0e4003c7a073c001a08000ad080010111e0a10010080149f24ccc0800e080049303226480225c81a000143858080034,
  0x1b2ec031e0804d33001b50800408002ab08004e100943900240800119010aa0800e33c6a4003a40a79000445fbb88000408000f102d4808014d2b49800240802ae30027d080040800c3101c8d88002080b1dd000274802e08003fd38a108801408001910d228080400ffc000012bdb4cc00129f87d8001e0800b6f0137f4805008002f90fc094809a0f1458003603389400900c900c004e0412800138080025f46443080740800fb5008f088016081d8e70001a4837419d60c02680800e3b0af35c81ee433288007e080028d01d0ec805808008bd0191ac805007b3ac000608069170033b0800608016150018c4800c08024a100073c803408e300f00006c807408c924001608004eb3e163080320f15c40010080123704952481800800617016df48012203898002c0376f0002208da3a1000024800230a598004007abc80012080109d00320480f2080113907eee08004,
  0xa0adc002668e3d8009a34340401d637f1d801cc08000ad080035b04fd4100960805deb001fec8066442218009c0393f00018100000b080004f2c1a210068080050b12691080060802c770039ec801ca2fa5c008c0eb2c4006a0235e00020126e200084264688003408646690000908060080ff070000f080a4080a74d007868808808000e501777880801705a8007e3158740042080033b011b488064081ad130000f081985fe6e004383460500074060ae8014875427800b4080009709e130804408009f50022d880b41a00e00004080413f006ee88006080199900605480182b926c0026080179b095710800608010853710ec805208093f7001860801e08dfcc00021320a00076036d44011620ccf8009ad6ec9c0084080009d02ffac800e022130001e16a9d40042080268300077080a808064670009a080b402af980666,
  0x75f16c001c08305150002948068080021d00ab1c80062f492801bc08001e7008170802204aa3c06bc45301400060b35b800700d1358008404b2a000e414ea88001801ef48002c08000a708003ad07eaf100521ae9ec001e08001393158d0807208003b90507248018080514900224480145238dc000c04964c001801ad5c000432b7f4002a0808a19002fd08062206294003c080114500209c80de080425300caa8803abc0cac00240826c9300078c801a065338001e08003df004e34826a080ce47007928809a0803a67006f0c823a3910b0001a02de8c001055686c002c08179e300040c803408000d3082014801208028bd069dc8800e02566400346390cc00cc6a72a4001803df44004242490800740814899000c40834c080011508004bd021bb9012e087080d000104802a037d18000c08098bf00a36080220f9aa4000c,
  0x8000a308000ad1c5b7d0072082c4370001c88030080151f019c08806825b5c800cc08003a10287008142841e6c01b60801efd05ad5080ce020a04005a0b71400024334988003a080009d01f704801e0392b8001e080086910b6548006071280000e9aa1f4007808001072bcebc817401ff0403ca08004fd277608802024bd38000c08003df070360804001fe6000021093340048083778700034480520943080018094000300001880240800ef90012f080303aaf100030cbd9f0000e08043f9007ba480402caf3c00240809ce30072fc813408020ed0a770482aa08003cb041df080420800d552b4b5c804a0800301080058100aa6900223415ec001a082434d000080801e08f6da3000044800a1f51b000542e3e7800321939dc002a513fb0001208009eb009a548072098a8800460800679370e3c80026dad8800180800a9705a778801011a1c80026,
  0x805c470097e48070088bfc002c2bd62c0010b06d0c004a02b628007e0800989009fac80400803ebd015c5481043a11040066370e38001e01bf1c000c42a8ac003c03eb3c0006d1896000520808819004ac480200800a4919249c82140800025080023b38acb500e40804f3f00183c800211e2f8002406bbc000640bc4a8000249942400640268ec00600818883000e64815893c15401aa1517980078080440b0007b880820800c6104311c803208011c5025ff0804c08006c5d61148801808004c7085c68800e080035f00ac3c8046d59ae0009809bfb4b000010832408017d50075c880f0b318f800061cb0040012158f48003403cd50003001eab000442981c800340800425080050300a9e10048080002f09d65080b401a6b8001808002f5038988800c0934e000960816ab9001f2c8048024d44004ea913e8004e,
  0x80092b02df6c805c090b54001843838c00540804ad503568c800c13262c003008073e50098ec801e080016108003590152f10024279ad8000c0801609003c50808a0805e1b00429482fe132660013e0801b411da03c80500b707c0028080082100d62c80f807ba8400040803b8901ffbc80060a09b0000c0800199056fe88050080076d0b3b88802a03340400540dd42c0048080033b426ea4805201c0080138058e1801160801c4f001abc817874dbf400f609d830001a080a8c7000eec801c080469d0029648002080039760b120803603a69400540808c1d0061f480340802fcf077d6c802c08017230093c4809a0802a9d022d28801a0366440054080e60900329c8084845b0c000c01c394000c7e127c01483ff24c0102056c70030647bf1400320458c001900b3be0008a0800c110017c48044039cc40036ae17380012,
  0x147b48016808825d3000028800c0808c9f0096e080280809043009cf080380288a000282efa7000481575c0003c545538000808eeb9b00003880ac080232904b5a08002084f5d700004c803c030074001c41157c00120a39c8006008022e5002a7880620835cc90007dc830408002bd00a9a480420800f0d13279882b20808ac7001be48020425fe4003008010af00fd8480400815a210002dc801e7eb688001407d290008a0808c5300318481840d3d4c026408002f50b7d5c80020434f8001e080044f04bd54802e7e2f7000081cd98000a264ef74002a0800c950e8bf8802407dfe000660953ab7000014803a51df20001a1d25d4000608004e16388a0803a080018d04401c8104082b0bd00010c80541618e40064042a1401e622ab68012c18e730004208000530800125049d4d00560800e3b00e7e0805208184c30017dc8008080035508ad7c80ac,
  0x2caa4003608002c500ba10801022fad0009202309c002431b3d400160803cdf000c188030082701900007880120324fc00321d0d500022080042d00789c80480802149009a2c801a081ffff0002088004080091d0058e0805a08006074f349480aa084fe0b000038809a080e453004fbc8140044cec02d003b2fc050a0801d23004a50802206aadc000c20d8640006086160900007880120816add000234800c0800a7b21384c800cc0f99c001208001fd049e30803001d2b0002a1463c4002c01dfd400220aab8000206b8640002202166c006e0800e6b075320806c0804a390117f88016080496d00222c80685dd114000408016f9011e7480f80585d400ae01c5f803824e14c4038a080006508006850421e1002c035a8800480c051800400801c550ded0880020231a4001c0803f91001b3c80146a4eac001608003ad0437888050,
  0x80018501b198805c080bc830018a081549dc3980114084a6830001b08002062534003c0a18c45000014805808001df00903c801a080ac1b000530806c0831fbd00096881366157bc00ec080261503c14c80280afe3c007808000e517afe480680814b7b00023c847206e0a0002608036f70028f480660980f8002a0bbbdc003408008dd0073bc801208159b3000798802607d8840028081e8cb0006cc802608006df00404080a0121080002a22d10c003c04644c00c03cabb40014084268b0002ec8160080160707490480b40817e8b00276c807e0804e950011588030080075508e39880020808ed300062c80f0080020901a144801201f880001801d2d000280800133014400800c01b3d8002c0800c5b015b9081aa08020ff0ee29485a006bc8c0036080822500bad0804650a7ec00661517880048080a8050005b8800c080094300c330802608001253a432480c40800f5b00d59c8140,
  0x801069002ba8802ebab244001808372eb0000cc807e08004a304b420800604b234004e3dba68004e391f5c000c15018c0002080673f01b140801c0270a80024182dc0003619974c0024ab07bc007a080222b0f5de8801c082620001a6a21f4004c08006fb08d48c80a20279f00048081a0e10018c08042080001708002d70cbd55003c08001a500e5ec80020800f6b001940806a080103d07b6cc8006d36920000808020c50704b0803c112d98000a146ba4004e85f638029c107d500060080189d006c108082080038f1497b4820c0801a2106763484660812cf1001698800e3fd8dc000408137e10002048006083563500022880200800c6d01bc3880041b7b90005402ae280092772e7400d2bda820001c03589800080abfb80028080006708001b7040039403e4ad07400167d6820001808002830057f0807e0800aa90640ec816e,
  0x807e67003b88805a3b318400de080155f002298800815cc280034083c331000570807a08031c3000f2c809c08041bf00260c81ec0b8164100000480e4080083f002864803c0cbd04002208041ef000d388024058980001245284400180801499000d7480b608016af00364080e20800b15031434801e0800095080019105ba41007ab04ecc003477f01c00420801bc500ae608008080094f008b9080101da87000c80800d4f006160822c08017b90324d8811a08011830740ac80980802cdb0405a4800a08044f9016770807e082ba030007bc81a61af40801f60805e49001524804a1ea478003608011d10630148034029ba400502cf8cc00060800f59039008804808017b3058fd880060800fb3006fec80341c25dc00260826f350004188004bc15d0000808166a300032080160801349005a8480f00800f0d030dd481648b139c011e080012500fe7084ac08000650304a880349b3df0000c08086410004688008,
  0x8141af0000f48060d3893400183a058c001c08368630002648026080020b3ee6a8800a08003f508009f70039e5004e67bb580002080061f08c53c8028080a3e500dfd480ae08004b10d4e38802c0f0c10004c2fbcf80054053e50016208046130006e481a0098524000a08038ff028bd880423da6f4001a080193124ffe0805408003d713fd3882560800b6fa4265c80b60800269016820802e9ea8f4003e080089b066938816608007c3004d1c804846a4fc003818a33400ac080c2e3000294814a031a10002008dad0006008013d50125508036145f1c00ca08012d1041a3080f6084081d0001a4811001c8ac00be080009708000a30832090048081428b002088801a08224e9000dac80220835ebb0000c0801808002f5007d7080600800329200c70801a080e0b9000adc800407a8bc0008080037101a2e4804e08005cf013fd880fc0a48aeb000010815c5690c801ec08071e101dd20806c4c1af80028,
  0x703900024148348003603646c013e0817d710019a08070053f4002d0080187f000c60800808000712f3c30800c08003a90059988096080091d074774802e5ebd500020080be5d0073f080180896cfb000080803c305608009a4d0de400181000013080018d1a5585002a08038c50005d08054092d18003e36d63401900811641004ca480f271f2880192342dcc002e0e64d8022407b920000c081173b000118809a025f5c005a0b3ca000361a35a4001a080624100844080c60e972c015053125c00be0fad58002a080db6b000654804e52e2b800900be7880008086524b000028801e08d3387000014805e09db0000d2a4088c00380d06c400460844e0003608408b3000054806c08033ad001f74819a469aa8028204b2fc02c20808a5b004920806808005d12cba90800608001f31e56cc80460801ab90028c8800e,
  0x86d29d0000d8802408014a117313080e0082ae0f000a7081440812619000188803408008ad004740806c1f7208000c052cb0002c04b958007808a1b6100003880065fd5d4000a098d780050200000508000895d3fb902341e3260013c09e3b800020390dc0024080049d01073c8040b6b0a4008a396a98005408000ef04f9e0803c08006550025c881260800035a01d3c840808000df3242f4802c0800ec30028cc8010080015b08005cf014ba50026080111518f5c880cc0800047099b908028080268302e3e0814a2a5d9c000208086210003b8805402a0e0010808256670002b080e808002650609c0812c089a519000018804a05ab6c00400802f110ab86480020804d59020bd0800616ecac0048214d0c00660b45b4b00000880461cd1cc0038080d2c7008624803a080e789000df8802008004930e20b880160803cb50037a480aaa0dd88001e080015d08001671067e5008801b1a400020b0338000c,
  0x80013900bf1c803c080069d65b6bc800695c628004a1132f4000a0306300044084739f0001b8800a0800101010af48020085a1b500019c806a932ee0001a0800b47001484802e0800ceb58a9d0803e0802c3500083c801cae5a9c004e08028bb000600801a04432400460800fe9004a40802611cf14003c0801655003e2c801e023440002a0800e8749edfc800602c420001c080016f0800335029959005c0800b8d03151080220801b4f09d9ec80065bad60002675ee04002a08002410b360080ae0806f530033ec8060100006b0c400486ac14043c000c0800ef9585e1c804e080026904a688805c0800dab0240e080300800c2f007340801e08021d703394c800c08008dd10322c805411e604009489d06c001abe5e4800340800f95001e008008080485b006d30806a0805d17001014801201cd28016808009ef004638809e142e2c002a4df1c8000c080013904d7808040080007f08002c50414010024,
  0x83790d000060801a03a4bc0028045d44001466619c00300802bcd017fb481180805003003414801e080023b0068588056080016f00b9a480c48d0dec003608019491448e8807208006cd0059dc801ea945c8000e0800d2d00203c80be066c300038941e60009a08007511f40f4812e0351d00036b1c65c02140801b2f001464814402a5ac006c026c4c0056036770000a0ca10400ec08001af0ad41480b8082cdf500005480b6138788023e080de9700044480360802f4d0405c08068080085f0117d08006081545d0009ac801689f8c800500816fc7001b58806c4a4640005408001c1023f4880dc0807f150007208050080431f007cc080648c0e68000608022310045cc805c37fe4c000a0d96200050080008908004ff02e401005402cc780006698e94000a0802065015108809e481b2c0150080175d0adaec800a0800bfb007128882e0198e40018,
  0x47820001a066ae40048080f3670015dc81660804549009c90800c080013314bff8809e089edad00008c800a0584580080219ad8078408013ff042f60804401e6680016aa90ac001207e888005008cca8001e08f6241000014802807db2c0032323408000cb910a0008a02a9f4001c08016db0ae60c8014973db4000a54d818002c2192000010085506d000060801a0800b93012a4c80245a0bcc00fa02fdf0000edbbbfc009008002770dca848022030db00026080708700ace480644bc24c005a080016708002410347890020778928005808004b101bfa8804476abd0002e0800db701ea5c801a3b9a20001c01b9d800500807fc90006588066080129700100480b4084f4400485c6384002a1b7cd0006c08000ef041b8881c006790800b698e88c02100600f40228080068300f02c808e,
  0x801d75030e908028180001f07212080ae08058df02dd8c8092240ce00064080011b0cacc882d613fbb40050081075d0000dc80705db3ac01fed198b002e2080022d0a8ad4801209694800060802a89000aa480140f24d4001817cf2c00363d4198006c2072e00046080024b1391c4800e0c8a38004e080007f08a56c80420b3ca8000622ae04007e08002e7893b90801c1118280002080025700e2048048d109140156080999b00c938803666b47c009c0800a814dfc14807c0a2f8400480fac44009e080017f0236f080f0080457f0017b085e63c19bc00200805e45000c4480460801279022b78803208001af1305ec8018080d9b5000c8c803a08009e3008910803c07f8a8000812504800820801dc50128f4800c5b97ac004e032910004e08005f3915cfc800c0805eaf007ecc805c080d6c70001e480242459bc000608008ef0079d08028,
  0x80047f018b4480040804e6700bd0c804e0c163800660804cfd0006b4801e0ec370005a929cac0012127668001ed08aa4002c08008e90035148028080ce470007a480ec07707401c2080007f080029502096900be080006d30fc3c81b808002230168dc82a003125c001e023ef0000a080062b08b55480a208002b3080035f009169003c0800bf57387e080260801835003524801208043390236908018164bc0006a07308c004802eb5400060800dab02a390807411e2680004cd7460003c080671900793880720804e37009954801e08032f900d698843408003df50cf20800c05e628009a023a84002c08001a311ea148232081cb9b000348810e0498cc000203197800882d96a80020080c10100584880280802da9000ac88008080095f0091a880900800b890db778804808004eb1f368881d40c187000060825b290004fc800408001010557ac80500bd194000a0802c41002a18805c,
  0x8000670800095a741b10020084844b000050801c0800a970c74588038081d8e500017880f00242c801f0196c980606080064942cce481a45a8db400482f3004000e0800443005f688004080095f057600803e0855c1900003480220809b9f0045c080140821ca10002788010080cbd7000b88800e08235850011548066080044f062890800c08006650231f8802a041b6c0018ba847c0010559044001a09d760001202da4c001e550c400010080036d0fdaa080aa36ed8c00460e67c000088c81f0008a123f2c001208003d1005698807e0701b4004008417b300017480560848f050000b0805a10f59400b801f3d4007a0800a1301e2f8801e080048b008df480a008001b702754c834a0a24480318128708000609ab14000c0801e130d1aac802a08532790000808022080d40500138c81b20826a8f000098800ad7e08c001e070ea80050085f40d0001788006,
  0x8146690001f880120806f8f00648c806c0241d4002011e5a4000a08001512f005880441a5690001608257f50005dc804e08012b543dce880680800de7002e4880ba347df400d60b2608007e08008f91e83ac8068082bb91000a5480a6034ec00014082e01b0000b88042976c0c002e0990480008152ba8001ec14aec0018081771100118c80240588ac002208000a708001190cfa5100620976bed000014806601cb2000060831a81000124808e080010f029a1880140219d002a61c7da4044244f100005c08001f701137880223c438c01140800233080065300bb4500ea5ec66800240a79400018557bb000125da224000808094e700170c803a0809275000408802a0801bd715a374802015fb2c00240808bdb0001c480100800d85021a14803802a184005a01aa68007c093c68700003080080800503009d4080420800d4f070e1c800c0812d9100053c803a,
  0x8007450b3cb8805453cca000264fd88400960801afb005be8802e080a5d3000534803829704400425f1ce8004e080031d014cfc80a20cb5e8002a157054010c080056530ca8c81042eaa0401360800059080006b0d38d9000208186970000c4801e1e2f1800281400b800ce02413c000aa58e6800546cab30019a509abc049811b99c000a0800bcf0018a8807e080ffa7000ffc8032124ac8006403fd5000240253c80008080a43b000178801e08022a305699c800a080071f0063a8809015c6780012080020900d5fc806807513c001e0809e5f000878802408004cf0140f0801e080019108001f3017d2d006408059bd00092480486be44c008a180a38001208009ef00e88c8018080024121e58c823a445e60013408001a3016058834c0803ea10006608042080229f07227c804a02c9a8005e0bd12c0048080003d10e30c800e0802f7d07c4e0801c,
  0x994b3300002080100ff480008c08004eb0037588034c5c1000002080756b00506c801c06a11c002c1b8c9c0006080556f01432080ee08009551233848018080029502ebb48012336d50006802afe000d2089a3b500002c806008ba240022479ad8004445b990002808003ad04992080f008001a500fc0080d202022c000c080191b00147c81080800445080078d0045550264080009513d8148008029e2400540b123c001e0800101013d1880524422cc002c0c505b7000004801602f490003e02e0b4001e0d59980048051a4801302049a802a8080013302fa2880540800d13172d30803477d34800420801b731494848008081288900100c8010690fe4000e080112d03cdd880480801f99168758801e08009a9005ec48004240024001408006b90e015c8072392a28017e0aa67c027e080011506e2a082440802573001938801e9c7e84002a,
  0x242a0c002a095760003008008e90f99c0800e0805e31003104805e080d35500031880e008003e50419188256cb3cac014008021130172b481bc08037ab00046c80120ec66002e20800bb90da624812c1bfc740040080e61d001f74804410a7ec0060085b26d00009480280c0384002c026f1400280792e4000c096b65300002480d8080001708000290b886d004815fad40060080144d0044f4801a080020903780880041bc21000b019d3f0002813680000243014e8005a2bd694002a0812785000b7080780804325001d40802a081de4b00051c812064998c002608012fd00bea0802208005fb005ff4800e02908001a432202801a8083ea8b00004880201dab98006c6686b000b40362d800701cd3b80062080010f03a4fc805a0800fb50ce23080fc0cb67800ee0842c7700015c81882f21240004019734006ed568d80054,
  0x8066010072dc802a08795430000c8801228eeec002a080025fabd6f0800408005ab018138806c0517b000020810a6f00436480ee318390003867e52000160bec44001801da6c0036080118105f0888036080044511a72c801a3d81b8005e08010030038ac8030081dcf30014dc801e080021d0ca9e0800c08ba227000048802408001df02fac0802a18b67c000c6defb401fa080907300026080fa080082919163481d611ccc001600800049b47800802a08001b708571c845e07d05000360199ac004008050930005f48056080fd0d0003c8802808008ef0bcb9880360bc51400181682ac00202205940004081072900141c8084080115900db24800e080062b04f900801e21fbcc00061908980052066d5c0050680d4c00120876d0b0000508028039300006e120b740070169c740006080261500eb68805408004252c3b5080421e14ac000c,
  0x5413840102080f7690045e086240269a800940838500006080599f00027c80247c8954002008028db0042d4800a407c580020a490d800120803f8b04b3bc803408021a103411c805a0801345001a5880180877e9f0001088018080033b0a4e6880242f5c20000c08003970084a8803e45405400580800043097a7c805a2977c8000e03521c002e08166c1000c308002080475d00401c805808002dd0723e480b409810c000208001a50096d0800a0800d791123a4805ca79d2c0022080020b113e80801e080173300d8e4811a0863d0000c519a68003c082085d0001808030080b4670010e080e487f82800140fdaf0002e0374dc00060800c6101ccc8800c0813b2f000150808422d7a8004e08077e900e55c8014105c440034080052900e43c804408056f300036481840800a75019a648104aa70940258080024b0363bc83ae776df8004e0d4d640030,
  0x5dcdf4001e0800b7b0cbda08036ad585c007c480c5400ec082946d00032c8082081b92b000c608036166d9400500800a7509060484541ddbac013e081cf9f0003308090087ed0001e66825c00e4080090501efb480364c1520000e034e94000a085ff7b00015080200db0100018080dfc70001c08036080136900228480a2c42f70005e05082c001808053e9017d84804a0800445707d7080ba02c8dc005a080049301db1880ac080016f2ea8b08086085f7cd00011c82ca3abf70001e08000df08002cf0cd1e5027c0800a9700325c82c40343fc00820a9cb0001203b0c4005c080184d04d444801c1913c40080a4260c006402e2240036080824900067880200810da7000358805847acd8000608006fd00423c802a05a528001208012bf001ca4801808cd6c00240801999074ed4800e05dc20001c080130700151880501f925800d2,
  0x800683007ad0814a01e6cc00180805d0b00293480440810133000efc801201efa000360800b1b008054840c08006f700df5c80360800035114330801a0490fc005214e60800067499640036080020903c36080142948d800a001be880030080e46d006a68802608b6a0700001c802a0816fff000118805a03369400841f495c0132081e44f0003388078967ec8002489492002c22ced040054080004f14a3e480146132d4001c0801073001314805ab03d600048085d01700003080320802c81043a74802208388bb0000488048083c0b500043882102697180444addbd000480800bcf9eefe0805645e36c000c080027700d69c803604edd000240810489004628802aa7365c001c24066c00320a016802320aadb8f00000c80e4080098f3cdf5c80a408038330026a48078080015d00adcc8004080031d005e14801803bb2c001a7ca4b80006,
  0x1ce3800a00853ae50001c8829628dce40298099294006e08003d10065f0801808004cd0070c0803a080014b031e0c80360806845003ba08012080080f007d04802a08020e70055f8805408007d306d44080501caf60001808001e700845080160801709001e8480360803701073ae88014076cd00088080001da249e080382136d0012a08ae93d00008480c2080079f1390788016080061f00c69c816203c6a800483f35b8002c08031990572808072080052901b75480280f0ef400c0081f9a90001a48014925e14004608000fb13b7f88020081f2af0000e8806a0803c4300123c835c08002a5080074b00773d002408b156300002c803006144400420bb0600040080004908005d503c8a100120346d4003e084090f00010083160803037000c5481380801951054dec80601fe6cc0002080155f23f060803008002a1010cc080229abef40006080041999aa70803c0801369228af8802c080326f00bf20804208242e90000dc8046,
  0x19f614024808183d90000a481bcb64f44001e080ba29000188800c0824bc9000490810008002570809d0808c08003470c9ec8800a08003cb0308f480020824b8d000e00801ca5dea800540ef0a000120804fbb00206480a208043ed00dab8808002c8e800a06e3d48001a36203c0040082043d0001748048335514003c08192d3001674800e0624a00034d7e218006213f1bc0088188a840008c51064001e0297b8000a081437b002b7480120a91a0013e1fb72c011c080bf39000a0c80ee023eb002ba0801ba7004c34847a085f91b0000b880360802149004ce4801804d084000a0802ecd001fc880200b612800040800985c88d10801427b3a800b40800fb33e2be08028080055100ab30801e0990ea90000248024080040f0fb76c8030080029502ed7c8002080a3fd00b708802205f54400323c158000340848a9700007880540da6d00044,
  0x81ef1300030880340805c090028e0810a0800de5007bac8048080008b244a6c803a08023a7000d9880620defd400be08010a30016988182084ac5300013c81a219b300000c0804d81003fa880384def18004867f9d8015402e140001a08154b7000224802a021e08002204305c00067549c8005c516d300094080001f149ad8830208000674cfc0c80b21209600164049418009608010af04d21c8010080058f0041dc808a080006d024a38805007e1280070080048101b2888048080012508001d30105d9001e086fac00260801a3500ffa0816208007e100283480f608322550000508040080024b8aeeb080240800f310057a8809e025b9400ba0a07ce300000881fc21204000263393ac00123a9610002e10b5c4000608002a1005e388012a05414005c08843bf00006482da6bed88005a854db4000871f974009a080c719000ae0800808089270002308022,
  0x8002b300a3c0805a0c7664003a0801e8f068388803e08008ef0318bc80cc0ce03c00122790a0003408008cb173a4880723ef3c4000c08005d117c1cc804408021e5000b5c805251dbf000a220a96c008a0802345002d78848c0800aab38fa608006088bded00003c800805f144000602e768016218f08c0060024794009c08000df01b1ac808208001a317f86881b8080020b017638801601abec001a08592af0000b8807808005d1020ea88006080166f1fea2480420565b800160800a990018fc807808afb4007e080006d0e811080ea0803dbb00060c801e5da500007808007cf00699081563e430c00c606c3d800d4080b263000650803c0808861002a68809a0533940014084175b00004c807c080060d0358d480200816405000bec80040808ed300293480142533e40022080020b04d610800207fe9400e20820f89000078801208010790d160482c61360480018,
  0x8140db00192880c60fd6fc00780b485406243a85a4003c1367bc0018080017f396b3c801e550a3000400960e3500003080180808ff9005c40804e0b9e74002a08001150131d0802008000a708001b109b151000a0800b2d5996f4800608049b5005af0802a080007102cc648066a2405000140c0ea8009608019ab0047fc8010080006507ea2c804803dfbc000c080a80b000a2c814408004a9005b14813202437800260808329001a8480060803ed7001010802a08122470006a480900801c4f00377c81d2080035b155478834a080f99d0006c481de100000dbcc98880300307680146d3472c00cc0f8744002a182d100016050c34003c032c4c0044080011500d28c805a08f38cf000050802a635b9c0088373074000c08000713e2bb48014080045507cc7c808a0808d5f00030880408ab41800840796b0001a02ec840058080020900cec48098075cc4001e,
  0x8008ef008170806a028c1400321180b8002e080508300ef4c8126080023b084bd082d008003b904d43080120805df10002dc8012081c495000528802a080095910491c803e8bca0800180823a8300030880cc0803bc30466708028080137b0d266080b0080d4690005c080280ad97000b008006f7005150804c080083f00cdc8806608000e30378e482600ca36401560800223a64cc0806008007cd0b3800803c08073e500a1a8801029f20800444130e0001008007ed07e6c0804808006c51077f082fc0804e9500eca8823e01d514000608006bb09ff90801a09d96f300001480160d0a1000420a3a0400320858b6100003880060804f750329e4802436cf2c000a080011b193200801e08000bf14f244805a0801a7d026bb08018110d60016e0806e17001734818808004d505420c804608046cf025f68801a053ecc000408069a3000fcc80500201bc00a008006fb0c996c80240839b2900024c808c0800a3d008cfc802a,
  0x55eb0400240800bfb01566c800208038d70035608076080025f12627c8012148170003c0801b2f0011b8806003a128016208001bb08003f100906d028208000d3046f50845008016070049b08032039ee40030051d6c001c0800043080028d05ad5d006e0d4be8004e082acdf00050c807274cca8000a8790840008080176300ae4c8004080025906144c806c16158c0014071884000a46e258003e03aa9c0010080380500d9448044080048b0bfe1c80ae0800ab501a1e8800602819c0034080038b00bd9c80440db2bc004201acd800be084c7d100005481980803d1b014cac81c20832c0500022880f0080065b00e3e884a6080030112ad8480060800d85025bb0803604145c002e0875c050000a8800208002cf2a47d4800a3f6330005c157df8003008000f11a5d38801e080425502213c801c031b0c0084080f77300030c807a042cb80060082d3ef000188803408006412ba5208008,
  0x80dcbd0031088008053db80064687900003c084a497000168800e080739f005954800a102ac8003039e1180008a1f3d801d408000830800095285bc1004c568b18002408001fd080042500ee2100663b502c003208ab71f0000b0804208137c004c08006fd002424808a080002508000291e480100060822f9d0004a480565bb608000a1c5924008a08005110800581003ba1003c08001eb089b3882a0080052f005088803c08000e32259908024080006d297d688062163cdc009a08137470003f082b41fec98004e04ed6c0066081ac470005e0805e13f0a4002015906401260810fa3001aa880b8083345b0000488230117e18001608001b10411cc8020b09d74000a3b5f6800440800ceb006f4081540645780008053e18000648bf3c003a0801ac90373c8800208011f517701c804e08008f5071378803c09a194300001080d257ae1c0060031edc000a08022a30010f88006,
  0xc053400120801273339708803638952c001a2eee38000436351000066837240014380dec003a080a1870001f880985fca08014a08016330010cc81a208002939b718080966c6534002c04c1b4009c84794c0060080050b0062bc80d20801d53000d60809c0802063040448801674a954000c02a00c0042044ca0017a0802ccf000f2481042fbc94003403f264003c080103f01019480aa08032a70052d081b61fcbd4000404191c003c0800b650eefa480260772b8000a1a6d3c002a080092f09ad10808408005d50028388006071214015c08c3c4004208011d70b7e40801a080066511eb448054080042d20357c804e0818c5b0000b8801008013670875b8807e15aadc0018080003d1e0f6c805408020b10112d482180830d5700004c81aa080244d002b108082c626340080087e16900004c824002bb44023408000830800287056f750046,
  0x56b95401026c9ec00028080727f001f50802a0800cb32210dc800e025400005850b0500006080015b01fa1c805a03aad000500249d001c6080eea3001794803c08001370800191015e4d00200807a23007604800a08072f5004ea880721cf95c000e1063a8001c0800049080005310cf2100300803c530684008086295b34005808002ef02ba34801e054858004e6afc8c002095aac400fa68fcb801700801ef70060c8806a12303c00740800f4701311480c00801e3d0047bc82920815133000258819a083955f00017c80161e2868003e0e2a440040135ec400140c10e40046bf5ed801580805b1f00e698815008035c30009f88010086f5800300832257000678800208031ff00199c8024080175d0c9c34805208238690001c880de0801c73000c3c80743f7fdc00308736a401080815a69000b5c813608027a700a3f882121a438c022805f86c001c,
  0x8004eb0e3020800a0800a63005d6c80082bddc400940391140084072984002608034d3026f0080dc02b2d8002a0801b91036e34809008555250000fc8074669a04000c08007cd006584800c01f0e400180800bcb295f64803408006d906c53480080801c8b000de48006080321d00314880a8080059f0800685004c890100080cbe900013881580800347a275f8808e05b764004e07803000b4080125f00ce88803e059cb403fc08005c900386c806008312dd00008c80d68b9c680056081c6df00152c80526afb180038bfecd8008e080017b08003cb00d14d00c026994c0062080006708000f10e8eb9000a01f98c019808096fb00024c8020684fac005e0801b05007ab8802606b1a400247c47bc00f0827bf400220800125181590800c08019fd005838806c080187d004500804e080137b0149c480c21b79a00456626c84018a053460005c08005db3f3ba88048051328008a,
  0x37b1d400500800d8d00be9c805251b5f80026064954001615b0d0001e08073c005a296580039007e2a0010204374c00141d9ad4001e08004a31c8fb8805e0805e8500354c802c08017f300448c803c085817100004480e20857e801800803e410006a8834208002c501c2248008d6b53c0040533d0c000e080067900de98802a73715c000c0b76d400100800b990027e4801a01f5e8002207fa4c0006080156b01afe8806e0801ad70012ec801808012d1000d1c8100080010d080014b09fc6d02c608004cf084310804e09560c003a2ad8c0001416aff800460802149104ba480140808e8d0009ec801808001cd25618c801208014751ee7d0804e0801645001504803a0800061080009508fb81013a0ab6dc005208030370836e8808c0800bb725b0b08018080d62d008420802808005a70250b08084089bee1000078801e0803b9b000ce4802607d9c0037c08001c9024d3880d4,
  0x8006f1b01e1c8200021b140018097332700001c8060587bfc0010080023302af6c80360ea0f0000884d90000169b64e4012632821803e008004496a8628801c080429d0062d0806859b0c0000c080510d008d98800a024dd4007e080041b010518802a09a0e3900000c8074027f94005e08008e90197a0800808004192657f0808204061400200800ed51379a4802a08013d9082fd8800658258c005208004c7003ac88002020b9c007656a8e8008c0d40c00046661a940132080033d08003fb0070b1015001f0b0006c471fd8003e21dd8400780f64fc003634000000ca65b47c00c80c47fc0012080beb10025288130b62b18005015f418026808000fb02467881e214ea9c005408002f930e024808263118800740807ba1000550800a0800dd5007a94804e065e200014a8e9a800062a3e5c0040,
  0x801349064a8880060806251003e4c80180a16b5d00000c804a0a84fa700000882281f06780300080188f006a88804c0c0e7000a40807d0300932880100868e5d00004880369db30c0048062d0c001a080139f01650880cc08a6af300008080040800e27113bf8804839d93800180548e80080080016100f7d8801c080008b044e80804420c42800400800fef008bf88030053958004e0802443009714803608022f703f7b080bc0bf518004008ea523000018800608d6b2900003c80ae081047b000f90808a080065b07827c8152020198000c01b820007651a2fc00ea1126e001d623578c025c080031d0098f481ce080006505b4a080c2d08a3c00060812e47000d70802a096f94002a541808001c080040f16bdb0801e080cc4d005f4c808402c10c0080408644004e08002695796d0800401ed680030080b21300187880500804ce1003a1880f67d4e6c01a8,
  0x8003590243c080141c5f58001008004cd008a78806e02bdfc0078080032908005e70080550046023d60001a1adee400360801dc500080080180808b210017f080480254c000421a7304003a08026d50008b88180080010d08002f901ab69005c0802a55004370801210525400520800067059f28804208001fd17541c802c0db694002e0806a93007710808c0800d870fe85880ac080103901f6e0838c08022850006b8800c08020ed019330804e02083c00764023a8002c6302500028080042d0794408020505180004e080017500a18c807e080008b1e2bd8809008134d700032880100801fd300bd78800e34e08c0034080d0810001bc8078080009712246c8008080f63500074c83000804bf700193c804e080a5df000628802e080009503d95c801204b4080006080c7a5001c14803c8749ec001a35fa10004c01c458000c0812a00026032a8c0058049f1400180800ceb00d4648006,
  0x6efa8c000a02c71800ae0491ac0044022e04008e1d185801da080025f80961c80320800305080040f005351007807e0a000060800b931006ac80240804bad00105480300800d1317d2bc807e31d4d00012080093503ed44803452b99c00060807e9b0133f8804e0804c0f01a814802c087134004e080be7f000b1880cc4e4f90014e080163d1d3bec820c0803f7d05df0480461bd0b0005a08000670a37c4816408028c104cbec823e08e669300001880600800d8b002568805a3d50b4000c06b09400e006e6d4006417aa140024081eeff0001a480c80804115005f8c80480801b910286c480120802f7d0006b88030058ec80046080871f0007d4800208601010000c8801e08010930ae07480944eca2c000e9b3198002e29ab7c0006080010da1f2808012080015d2157848026054790002a080024b08003a90132bd01840800679997f8c81401c483c021a11fa000360,
  0x813d81000b1880820e6c1c000e083a28f000248802402689002b60831b8b00036c80060800ed1042d38804e086af01000024800e08024b5003bc0803a4e384c00540c1a04003208012bf0016c0807e533cfc00480aae6401f20801aad003d908288083d4ab0001c080fc08010f3008ae880460805e070004ec802c08029bf00a36c801837093c00220800e8f32265080600800827a24bf080782cdcc0001808692f900009081e6081784b00077482a80916dc00341ee4fc001807b48c009c77be9c000208008695cd160801c067ae8005c080116f002fb080060818ad900022c80225811600020241de00010080002508ac0080980252d0000c080f5b7003d78801808069c10158c8808408042d3001b8080cc08500950000f8812a0727ec035a08001cf080064d00942100320804adb0193ac804e01d3e0003c081c0c3000e6880160800bf501352480c207a258003a02e0440044,
  0x8003fd006df880b67c08a4004c09ebec004e0808b130088088398b0dfb8035201e39c0156337458007a199d3c0028080009d08001e7194fdd00620811173000140804605fa3c0002050770001008007cd01eed0801a08098fb008d948006080006b08008dd023ff100280800a85002580803c088059f00007880500801843000cf8804e0806db1003efc800408003f50073d480560a2145900000880248f659000060824b6f000064800408030d7001ecc80e425398c01a00804d0500c1cc809aa30680001408005a70029988048080100f00a3d88114069fa0001c8ff028000206820400128675c0010804de700412bb368c00ba40f128000e8b186c000a05c2f8001a240f7c0030085ca7900005c8088024b7c00320802f4d0097608046081b1cd0000fc8006080263b00223880681b0568001008000950fcdc880c008ef0e3000018801ea727640062,
  0x803ebf00d9ec80240801e3d04164c80180802c2f00c114801e18c78000020832d0b000244808a0804fdb001e08807008321730007f880cc08003ad08005030069310044080f5c9000f68805a1766e40078022ba4030a2ad23001e21559fc00120288980022333c6c000e5cb808004252237c000a0806377003510801e080670300f51c80a8b96454006c08176f500030c801408004e1dc21ac800c039944001c080028100c68480300fab24002a083266f0003c080860b17b4002e613758001e0e2dc40018172aac027208034450076e882ac0d553002ee090c9f700003480ae080d42f000778809a034fec00120802e2d0041a0803008064f7004140803608016c30032c4805a08003138411a080320800fa118abbc803a07c5d800180809caf001b1880080801543023f388048084db6f0001588004080071303bdf080e04ba3d00012080309100bd7480300e3ec40022,
  0x8e158007e1caf94000208003052488a88022080060d01abec804a3014e0002408009770ebad880d2080170f002a3483c0080e3fb00089c806a0801105221fa0803616a46c000830899c0010900e4c00020800481003340800408000df92602880a80807ead00847880ec0801ca518de5081142c6e580370085c1a9000108800850e3e8001233796c00125f1a70002a084dad100008c801c05c244002a08187b70013b080fe080594d001304803a08003a10e1de0809636bd3c0006764ef8000c0280500062098cb400160800d1f12606080c8097f9000a85926c000be0802f57000f84800e0800035080007f0c26a90084093494d0000208496096c0c006e56b26800040800ec300183080560839c1d0000ac80ae5cd748000a0a1e74003e0800be90014f8803c081ed2100008081360801d09000da480300800295010fbc81f4032d64002e197130001e,
  0x4a1b40026080136903bb108006517d3c0060284c5401080801f490016f481da08239390009a0812c080147522f3288330080044908fa38821c0806a2b00a7508076550bfc003c2c244c01020807e9d0048a8801808004276b0cb8802608003f519b344802e01b3300054080017f025e488012080051107650c80303e32d4002c039f64001c0804f6d01faf4801808027ef002214803c080794b00063c806808155d7000f94802408001610153d48022143970005c08015c500e498801c042f00000e0802c9f004034802a0800f43424f70800a29f22c003808079b100024480121ef51801300a49b8015e08022910e4514830a2224c80002b5422400160e956800a808009250b0d18800608009a3003294801408032a7007cdc80fa080b6d7002310833e593414002e0800c9d005ec88018023b98000613b8c4001408149cf001e4480600800f0d0028dc8082080002908000ef166e31000c,
  0x898d0700003080600801c8b0fc51080ce08185270002a48012b54d5000e20801d99002b2c8020553f340058da24f400ce080bd1d000520802e080106900198c80500800be9003b74813e08001670810f8836c0806631002d7080f60800269026ee48162028a60007203f8e400160805d0b00555080300c0c300024080141b009798800e01a87c00a60800e3512ec40803206d33c0004080102b0014f4802c0801af3072a64804e081a3cb0000a0804ec9ee04007c019ac40002080040f1baca8800a39ddf4001256f550003c08007cf01aaa8806c849540008a0a3b84005a071208059a08105050046ec8006080050303283880205ac8780028080074b003a98803e0cdb74004208230990000f8800c028ff00022080121f0017dc8014082729900048480044cf65c002a080549d000438803c082bc030004b08012776b14004a080a64b00087880c631d51c0028,
  0x8005f300820080340c3af8000c080001f4630808054083a0b5000588801a0ccd7c00c408007132a662485ea080246b001aa8802408000290800449088901001c01a688003c080e1ef0001b080320800805091edc8034cf9c0c002c02a76c012005339c015608017e90038c08018080058f009b30804008000dfb088f0803c08003d1015288801208000b31d7c8480120800f470016b080b608011811ba3b4809a09f93000383c85c0002808a0c750000f0803607274400bc080c3e9005f7480a2080808d005908806c055850005817e44000300819f850007208006248b7400120825b9b000570800c0808e8d002028801823fc8800f608008dd2cfa6c81580854659000044801e01ac50000a080b1f10044f480540a5738700000c844c01fb1400769b505001fe08006d32c59d48050053da4004e222958006a080048b0245c48038080045d007c24801208006230101508022080026908002ef009bad001e,
  0x1ee37c0084716a9c0392080538301a3f080100f591001ce080033b0049bc8012080694f008bb08012029394001808001bb10803c803c01d1fc0038d823e4010610a928009e0d996c001874338400420804f75002b28800c1273c000702ab220011008039dd073cc0807219935400343cbc34002008007eb26f72c801c08015c10066e4801ec57240004a2371e4001208051d3001f48806616fb7c001c22d8a40032041a2000c408020e30029e880de0ddd9c0200086a87700007c80b409a8ac01b40803e3300570c81fa1a261800c4295770000803cd000042829bf4009c086535f00017c80fac203d0005008001fd0077b0801c0801ab10014b880b008003970800779005519001c08002930e1ea08026080141b28d41c80160800ab500ce5880141384c0006a7315740014026e24000604bb08009c,
  0x8003d700c08481fa3a90c00190080742d013860801a88a72c000408111ad000c3c800c07af1c001e19ec9000180808d290008a0801e08042050017f4800e0811f8d000ce880ea09169c003c137074006040e4f400a60800f17076cb081800e93d0018c1a15e800380800805005488806609b6fc0012080179f004718803a0a1d8400963b7768002c08001a350ffc0801e080614b00b764801e08c558001008015830c9678807e0812713000b4c80b40cc69c02d8258bbc01cc08026c900183c801a0969f800840800373d32d408028153ab0005c04488800103ba6480002082ef870000dc808e08c9097000018803e081942f0004f4802420478400b408284b7000064809426efa401ee026758005a091c7d900004c80120803e11006ef080180e33c0006a023c94000e08002f52b0df08004086d5a3000198802a1133ac006c,
  0x814137001028803c080803f000620828208007b51755d480d00800101080023910251d00140290e4004002a7d40020313b6400586722f400420800265039960801e08002d716895480c88d84ec002803e8440042080011584900080aa0800c25003e2480b208f606b000048804808014cb0040f880ba08008bf581f4c800e24b608003a08001750c2a848350068d4400844a88a4017497d5cc024c21effc005808000f1080045d01e47500320800853008e58801c0801d3f007ec0808c0803c6b014eb8802e44f97c00563a5f2000220300e400ba08318c50003488002b2be2c002e080005908001157e9f490042338004005601fd3801306c6ac801b61b227400b40b835c003219c2400094459a98004e0359c40002080094354c0b8801e080050b04f22c804808005d500f1dc800c1a560c013608003470d5df8803630f84c00560800b034e247080ee,
  0x2a17b8001808c63170000488014099f595000020809a0dc6ec000c776c7c001e0805cc30003188026198eec000a01c4e8004208029ed0076bc821e08017bf003098800c1592200010080095f715a40800e080cbd5004e4c805208006d31b1c80806c2855b8031e02628c000223040800240b8a20000c088609b0000c880721cac2c004633d2a802ac08021af0015c08252432e7c004826b41c002c07affc001804f2940066025798002204fc7400060802531038ad8803c080b8210008d0802c08004bd0038c8800c080015b00f28080280800ac101ec308036a1fa3c000e05f158001e0822e7300047c80a0083da8f000084800e08018b300257080be26760c004408005ab2b32d4805408021971387cc8006080124100def8809a080064d117c8480249b2f4401080fc4bc015e0802db3001970815a0818235000a1480e0080089b49112c8162,
  0x8079b700029480304ca6ac00064ab920000e163ffc001604be8800323bde54002808002b300558c812c081a34b000a8c81eca5d53c005c02ebac00ea08000bf133348808e08086d700056480b460677400080465f4001007113c0036081265900019880380a76bdd000008807eac691c0022b8d8f800260d11a4007e080db11000490802a1620c4000c0812725000614801c03ebd401e097a2d404560804a89006180802a588fb400060800907021ba0800608008ef00294c80b0081b1c9000c1c80900802911000e8c828608004a903cac88036080029304c4f4809e08029a7004220807804175000640198d80026cdce0400040802467007fa4800e080335b02cf7880543126100030080040945b410806608002bd062a7c80100801c2d000b348024080487901c11c8014080280306927480900811953000acc802a0837c390000a0804e023d140466,
  0x18a6d400182aa1640008080060702c6148028080006703e01c80087859e40016080aa830003c0801e08b6aaf00003c800808002e303469480060800f7f00201880d604173c021e033e0001260851ee700002c8258080c6cb004304811408110c3004574808401e37402fa36a3a000289fe01000241cae080054080032b009de08006080004308007eb049f5d00184735bc002608072fd00d498802a080230900583c803a1f7670001e12c2dc002a64c8c0001808a8f83000030800e080274d052b1480100815c7d0005c480060807d0900d758800e0203cc00a008027b3002c94800c08005930507e480a8080006702bbe481a6045718022e06415c000408009c700507c80c608016130b4078800e122a74000401e5340032171340001008043c7004e60800e0902e4020401cab402942fc4ec001208025cf0ffad0803408056390116888036086224300009c8048,
  0x8f59400beb3a120003608081c700458480140801c450065bc8010080062f03254480320801b3b00a0a8803c08007e10086308006b4481c00820800727c7fec0805a08016f7004f74802c08000a7023e54802e0807a050017e88036047ba40062047d5803b8080026b28846881760f75dc03e20a9e780002057d940006080010712c3e880040800f250014d0802c081cf80078080038b00adf88024234c20000a0804faf008424804a080016f01f528805e19f0740024085b5400020801a4d094610803c08000c59d1278800ac424440050080286701ccb4801808004451221d4807c08010c935754c808c224adc007008005770800815003c3d003c08039eb0584948062083f0eb000188800c32e33000281d1b40005a080276b0878ac80020801aad00fab8808a6a5acc002a08183b30001608048080074b0036d080d801afe0004008000d394bde080681f8b30005e08000e9889a348024,
  0x8000b50799748122c072d0001607a81400140800b5d0091648040080004908001515ff7fd00060800dc70971d0812e080813100023c80a2080a9870003d080240839a250001b8801208102df00043c810e0803a5b01271886c619a41c0016081cdf30001b0801a0a5f640028026f3400120804e3d002088802008002a5080058f012779003a6f021c0038d46224004c080127302646c800c09f74400a2080065500f510800601b8dc001e097d880018080003b63e028802c70a3e000a60800dc91c27ec80ba080097724a0e0807a0800a7f002c84802e080051702e8f0805c0800425005398801e291a6c003a928758003c03ae900014798a78002a025814004608018b300c9188032d4105c0090085ac7d00014c80ba080009d36d99080463c94d401e8088c1f500012482b61717f8023a0815a550000e4801208004a31f707080260800fef0012a4801e1fc0a80036040d3c00c0,
  0x803ffd004d38805a045b74004281ede001dab6a49c0196080001f14d0c0803e08009e3002efc80348fe9ec002c0801f0107e514805a29dc50001002205000080804c7301c76080286a90b000241f8288000203514c008e8dd36800f0080a2d100097880060279e4002c080ff9d0003ec807059e4ac021c080e1cb005c4c844a0800fd9057438802008018d900c808801c0810223000300806e080085310f6f480ba0582b0000c08005fb0083688066019774000c15afb4000608013d9001568802a0900ac001057c00c0020080bfdd00017c80460800185813af8801204a21402545fc3a400540800ce355a764802a08001750150e080042e6bd8000608006fb00756c809e08690c7000070810009e73000ea0bd6e400c0092474d00003c802634d83000160833cad0004ec803c08018850078b4802a18e41800141d20f0002e,
  0x7a6ba4009808009715c510c8094080fdf30053f480020800a7f040ba0801811f7d000720199e40016080001d08001255168a1003208006410029cc800a08a9a2f0000788066aa48c4004e08002a101be4080148cac080012028d2400180824ecb0001fc8006148be8001e085a4b100016c80880257ac002608005bf0041e0827c0805455003248863a05b59c0026080730d00381880040800b658f74e080120405540092312cc8002208005e701014c80bacbdde0007e862e54000e0802665004688801e08054e900074c800601f78000040813f870005e88006072ad400145399ec000606a83800540803229008ad08010080ef9b001b30805a02bf5c001e08000bf031380811008009c71e98e0800c0801855007748802801f72800180810499000a388074080448f001d20809a04ac1c019295869803c8080059f0041d880c408000531256d080420308f4004a,
  0x80191b0056bc8022080041b00c9f08038c15a000006b048d4004008099c700177c800607a32800200803f9100ccb88070cd93680024080001d0d9800801203fb7c002c4cadbc001e081bfe5000d7880100800277006828804202472c00a808a51c00120800a750249f080a808017771463a083988533d0009c080020902f3388240560108028088afb80002541bec000c080814300442c802e0807d0300528080200208c00024080025f1f72188088080013706c528c018300a38003202805400360830c3d000388803a29a414007274c55000080803533003b80801e080044500c8bc80d21a28a0003a25d514002a080085f00547880240800821009210803611663400c606ca9800d40800bb70019d08010081bc770005d0800e0341ec000c0ddd1c003a080037124697883005b6d28030c080dfb7004bf08228088c8a30000c08042,
  0x806f8300f5c481d0080335f0050bc81247805f400442d3e2c0046080292106fe7080021ac89c001e080e9ef0001708042083b94000c0f56b400e408038a7045484800a161d1801340c4c300244080015d082ff8800208001eb02914480184e8a14003c254654000a080a10b005c88801a198b740052080009701af7080743172d800de0819b9700114480521d0508024008005c9032e08811032ecb8000a03537c008a8980e0002a3ad5a4003c28a76c00e408016af001ecc80c808000b30d86748006092da2f00001080100757b0005c073858008e169bcc02e40271fc01ea043560001e0c85740026533368003c08001cf1b476080060b4f1c00fc08084230001f4803408f68f5000024806236f010029e0855eaf0001a4804402efc4004008009fd01e9cc80120800617254838801459cfe00036,
  0x84d2630002b8801a08000a70800107071eb5000a0809c490036c08006080718700353480480c92dc0024030f3c00063d64d00038080d2fb00136080ae11706400940800ed5002f64818208003770149a88048081023b001b088028080035b05d4f8803e08314e90000ac81d40801cc915e35c80940806b95001a6480f208002cf08003cb005ed902100873d1500008880041a74e0000604028400540803a63005a84800c9db03c005a089e2000742f4e78005808752750000a8802a08022310132cc808032db8c000a081092b0004e0805a0253bc001e080004304da90801a08014330221bc80b20801da7003288811008007510025e880366c5e9c00a608001c9bfa240815e05786c0088a3a6c402a608028130156188002081e1bb000bcc80e44ac924002a0801aab003e08801c08000b5080023b0a5331002a06eab4001202c41800c204b4840016020688001a08a0ac00b80b22e400cc,
  0x11521c0024080038b00f9ec80220803d7302713880681b2828000c080632f0146e0804e0813cb5000124802a0800bb93b083080780305c0004e0c262d10000048034080041b13d97c8008080f9770003dc800a080f9fd001908805408006170165f08024060828001e1b5394006e08002b33e969080a6080b11100a0ec8224080928300200c8258d44494051002857c000c1d20540018080871f00091480040808ca700027c800ca977fc001205dd2000fc080227f001f68800c05abd0003e08008275e2494800408366e9000054801a04f4d800281286880068080073700bb28802ac289540028062f34001e1daee8001208346910003e48042080018500aef0806c08023a7119b988002099a3b900001c8010080085104f3bc802c08005cb00c04c803a2ba6b8002a02087400240800191343cbc836e0d837002520a06dc0070080109302cc34800e573a300064,
  0x80095f048444804208013df0081008044037ee8006c1b33200048081f8c70000b08058080006b08001670ccf61001e06d25400447e93040004212db4004e08000a304f5d8809e080362303c55c80ea080033b0062a8808218ae240300220d9400c2081020001e081cbf70003448046080050900715880360306b400ce02213002cab992640034b6c2a4008a0805e7300fa80801a08019490034b4801808034370006bc80249b046400ba0804e05006c2080a8080edf10004f08010080a7d10027f0803220e3f4000608000a3bd17808066028b9400660800cbb1cb6e8804608000fb07863c803820380c002808000b50203dc8036080014b052fb0801808001bb020a0080200837045000640803a091a2710000248048607d7c042608184df00117083780ebc800002a67974000c08003b302237c8006ac5148007008052bb000fd8806c13db2000543e23680032,
  0x804fcf01e194800605eed0001808004492ddc408060080006702d10080ba08da25100001482aa080005903f1f880e608046c90014fc801c41abf4001208016130086d080324a2f94000c08019b50cd0dc80900800bcf00a72c8012274970001e076984001e080395b00693881240805e070016b0810a818044040e082150f0000e0802adb2414000408778630000cc8026043a98003425b330001208a3d69000054801444a57400469afbd8001208712c001808000c179434c8012080007f45f300810408007cd01eec880ca094a4c005405cb2c0014084f7ff000164823e08000c109100880080801e95006838803a08336c700015c80141216f400180bb25c00960386f0001c100000d7a5c38803c036f60002c46187800580802fab040f6880420800c410022a480022b25f0001c86d2b800ce032be402f4098f44009a31302000ae,
  0x8007db8b079c80b20b209800480809851000228815e0f76dc004608020ff00ff608002046ccc004c080406d005dfc800e01c82800281d8158001408005f30059f0805a0807f3d0020a4801e092e7ef00004082e008055e7021c00803c0822cc1000258800c095610003c3072180030026ef8002c08007d30286c080e4080a5d9000b08821007d3980294080048bc418f08048a85ea0001032ad80000c0811e930007f880660b1c0c0026174a300018027aa000e21627a4003e13dce000c0552320002e080135d0080ac806c080094d4146e4817496d1c4010208001250d4c4080c80807b170001d0800626ea0c003a08001f38db6d0803e0800da30022dc80a69dcf380522082cc57000354803c02792400063067e00036080296500096c80260805f7b0019a8804c08002f5080031d0333310024b765b800065475540068a126fc0018,
  0x1c7c4001801bf24002a09d30800680801387002758803604de1c00fc08030c7004a44817208008212fe8c08038080393d000b908094080008302f0b880140293000022080023b08002810433d5006e02b4e00094022c680062b05dcc003408037c901674c8090171384006e0800851065cb0810810178003de3ecbfc003c130cb400040800f53159f84801a08046d30003b080546f42280010080804b005f8880a225e57c002a0802fdd00135080780800bb904b54080fc080341b02779882067e75bc00ac035bbc00060802c77014a78804a034c6400060a5758005808000670783a8812e0800cbb23df5c8048738eec006a25b288047608003cb0278bc80306f896c007c080eb010052d480062eb49800540800e7d002c70803208024cd07884480600559f400540800469029df48042201e00000608114dd00088c8046049f080026,
  0x800b230043f880aa080bea9000604802808daa6700003c800c08ba54100002480f809bdac00fa0208c8019e02334c023408017d5203a548266d24a98001c02b7a0006686b29c000c0800d8d00447c811c0edab400180803d73000b6c806c03b43400462adb90003613f824004a2edcb0000c0810505000a7880e4116950004808000bf16670080361eacfc000a0800209090480801ac2dddc001c19a5a4000e24d6a8006cd122200004080035900472880560800cfb025f1c802808000650800089220b3d0014080392f00bc0c800a08000d3014fa080da08006fd0120ec803c40ca8c00840800bb7023f14818a0800ceb3e80f881ac08015cd00f7c080a80800a81249cd0847e20ebe4005408000ad02fcdc802c03d4cc009a08000b503504080a2080018d028314800e040460001e57dd3c000c9b0f3c000a6466f8000c0e65200042,
  0x61e70000623d35c005e08003f11cc0088012080b3a500102c80660917b8000c0cdfe0001e01b8040042081e36d0001e080840800e3b00e89880384158f800400788280030080013d019758802a080102503888c808a0805077012de0800cbfabb801fe080021d02780480de088c50001a0831dc900008c8058326ea4001408002e337840c8024080abf100037c800659411000a808080bd0027a08018080035b131a708024080201d00bb78800c30f6b000400229b0004e08013df01b0cc82cc08020ff0e6a44841a08052450008a88024661be000462182a4003c7c16c40030080325d02cae480de05d3c0000608034ff0006cc802c2dc46c000608002cf00a19080540800623007298814a087a759000074804c34ffbc001e080051500384080440a20c80034080afa3000690800c6d89480002082314700021480460801bd917a0a880540800df32ee180800c,
  0x80411105a1cc80ae08077a700241080101709d00032092b99f000014801e08009f50fe29080460b5644001408b59ab00001480340813a41001c14800808019a918d60c805a08f7f8b00005080ee080011b040b6c8168080124700840c8006b77ae800260800089080055104d835000c1c2f7400240863d930001f48018080060d0025b4801202bf88005a0817e1500271c8024774c4400044fcfec00960802be700190885640800649014040800608b3a9d0000248086080a1c5005908821a035b74003608000530e0d18800808009e30032a8805a083c0cb00004c804c0800b4700f87c805003908c00c4bd561c001202aea000620819c810001f4804e0801d350043008018cf7490000a2c7894006202edd8003008000d312dd6880c02ec7c8002808000b302122880200803dcf003f3880e408000a70800709019641007008000df0ae1e08002dada84000605a7d0001c08000bf024198818808007378091e883cc,
  0x8018b905de90802e08000df080028701bb3500128684700084080015d00b568800e0c22b4001008000e905ed94808a080af75000e2880b40800dbd01da90811cb69f08002808016c31674a8800208021fb0224bc801814da9c008205fbb00056355bac005e09727805420818ba1000e8c80ee06115801e2080065b00a52c8036a48448003408001eb2e03b08036112c44006803781400c00800493029dec80720b7e5000280800cf1018f00801a0cb85400042a110400087681f4000a101ca0001409cfc45000008800c0936e0005a2729740046082c93b00012080184527f000860805d55022a0c800a081bd5d00135080240800301007cf8820ca7f150016608023ef00bc348078080398300f29480784909bc05708c23d40006080019904a418802004d968000c020380001e6922e4002e0f13080032428734000c,
  0x803b2106008080a8d5d01001fe1d7ebc001cbf83440068080052f01786480401f2d7400ea08001fd55678881fa0924c4000a0529b00098080025100e1a0801c08014990893e880060801349311cdc802c8125ac05020d2000002008008290022408034080003b0a2df88050081293100071880240d2190007606f4ec002408000c505a9cc804e0809215006060800608018550a03bc801a084ccd5000260801e0871f5900005c801e08007db01a4688004084bbe300012080060801d35019194806e08002e720d42880040804b1f03549081880808d79000aa0800a080011508001392e296d001e0800151080028d01c2f100441a7ad801f80dc918025e0600dc056a48a078000a08001330800259017ba5002c59f8c4004008045a3026f4c803010020c00084873fc002e08013ff0d72b0800608135c50016bc803007c65c001ac58f9000dc2f7f480008069d58000a1f8d5c0002,
  0x80147105e8c081343fb0d8016208002f900ac7c81f02111dc00bc083018100093480220804e53000ee8808401dcd00134080179f000f9881fe1c0e1401b006f9c400220801e17000cd8802401c62000063e18f40062117770003c0802b8d007da8801606a0a4002a95a1980024678b1000786805e0003e0800cc706430c804e08053ab02346880240a6240001c080006d06bbf880140792e000ac080043f003b5880620dc9f401180800c61002934826a02a6c0002a112f140044a97aa401060811ae5002448801a0801c19028ef480101dd5f4006c0802027000954807a0800503080074b0039290012219424001601f548003c0800119573ed08096049b6c006c9a5ce401f20800d69105e28802005b44800de08008f9012af48088103ca400480808e25000d7480260851a5b0000a0803008005cf02f140802a08012b3016e048036,
  0x80062305831880280800595416ec880a804f098000c080007108000ad38b801002c08010030010d880100800419080042700bce90062660af400160800b15012f48809012efb8009ed1373401180801ebb003d8c80c03c0bac02427a62b800060800c41002aac802e080009d080031d0b9e21005406a308000c080002f080015b0922210036080db1700017480140800a9710079c801094c014001e10002dd00645080b4080e4a900052883c82ed918000a0831f7b000624805c080017b0137cc80460800ceb52a760801e5539bc000e080fc29000388803008048a10018688028085394b00004880da082332d000c1c818008066d100050c807c01d82c002a439c98003008001750f2fe880420209dc006e1507a801aa6434bc0030080066502a124802810644c0024038eec003608c35d5000060807a080016702a74c80f402c604003608164f5001a288038080017b03710880040514200054080009708003010547f9003c,
  0xa4790002a083a33d0000fc8066c2b0b000144a0d28004e03bf44000aac6ab800ba0807d7700057c80c201ec4000c0c68fc0000605eb1400b808003fd007c2c80080800ad9008bac8046080025915bb0880420d5b04002c08779b90001ac8172080a03f00a2d8821008001b10223f8844a181464001a0802eb7000800801e082def30000d4807e08006df004858802a453794000a08027d103042080440800c7302564880585d58f800140800515003d0080220800f95189abc8050080568d000e0c80520a4208004205fc940096080115f000f7880265d79ac00480800557312eb4805e0802b7b0006f0801459be58007e1c3acc00900810c6700020c82560800ab5afb6c080505f1f20011ad5f94c027ad73658035c08e7c00006694e44001008009fd01f6bc8002083a027000110802e5e515c0020100001f080003b0f0eed4018d0d1d40006,
  0x5cf2c001c01c13400e408368d10007bc837e0804067000f6080180405f00014080041b00aa388010080d8ad002ef880507383c800280806e0300a4b88006080089f156d1480440851d6d00019c801624fc48005a58dd9c00aa08005c908b0108120463a300178d08d800044080944f0015e880a2083216500031480ee08084f70007c8813e080002508d324802c079ebc004011784c00061e1638000e02908c000a080283101012880b608003710241e4814469d67c006c08009fd001e5c808208002a533db488134019910001809778210000208040becc20001e08012c101a3dc80200800119063ca480a2081c3cf00076080be08004430ab8dc81040808f1d0040ac854408bea2900003c801436ec14000a080031d0514c8802a0800511002d0c805a01a610001e031794004e08001af02d52880c801c9580018080151f000ff8803cb8dec0001e080103f04325c806a,
  0x847b130000c880485ccbb8002a088a0b50000a4804c080094918d47c8014080122b00512c80fc080cd3d000584803c59f0bc000a080b28b001a10800208139b5002284800608000e902030080c6080a86d0003ec802e080032b7d4288802c615340008e40b0b4026c080023323f294810e081726700023080d2080071f004aec807c080003b0a527c804a080450503c680807201b53c000c080232f00622c809408008c30edeac80d80235a400185b80b40030589c74008042427c02fe0f11a0004281a524000c081037f000aec8006032a1800320802335000a7c8004180dec0074080164f2838ec80cc0c830d300000482740801d2315b2ec80e6080019104d5a8802a08076f1008e3480645fea64005c08005bf0076b4804009415e300000c8014084f8910002248040085a5ef0002348008080a4ff0003d480460800013a599c0804808023bf00c15080020806713000f4c803a0801d87002688803e0805179000d5480f0,
  0x2a080005e080018d09de0c80da08006c5007930802a080252708fcec804608007d3009ed0808cd1edd8007e08020e3000fdc81c008016d9001e8480d408b7d2500001480520803ea10163b0805008006df2515308012080004308314480120821f8004603828c001a081075d0049288010080156b0012488014080d171000320808203744c006c26de4c004a01e530000a0be4f400321213e8001e13bafc00a611f910020c545578012a2c991c00f004bdd400cc08989a7000024848c0c17ac00600a12ec0018292cbc006e2d70b8001e1c9acc003c0801085326264800a081c26d000120800c080150b0014288062080015d03020c802a0870061000050806c08016db01e95880061b292c000608001fd017d40803a479b5c02340827cad000084803022b7bc0062080ee7b000a408034080045d090b2880261c996c000c081ea1f0019b4801e,
  0x9abaa000541472f8003a080050311ddbc804208023a70da58080f60346440014206254013e094d3b5000010807013287000780aa220001e0800db700689480f60800347020c8881200802f05000af881b204c5c4002a0800c0700f2008036a6838c006a0800abd14cc40801208006d900900c81160800eb923375080840a4283d0000088076771a8c003e7a540000d204486c001608049e100a290806c1e02e8010e080415901493480385f8e2c01d20800425023ce8801403c7000022080008b0507fc801e79c680003808010a50012d08022080057701d1cc800eae5ed000ca022dc40008080123700a8a4803c02048c00a0c5add4003c0815ddb00216c803e080048b45c3e08196080139f26f124827e02c82800041690b000500a4050002a080178d001a8c805e08e38000907d79600030080033d286e0080d40800137014158806c,
  0x26ae1000480826e730002a080bc658838004eaff58c0034080046901461c800208672000d805a9b000700809cfd00399080389be5e00034080009d023e38804a1852dc012008001f301078c80a00802da10a248c80bc0800a8148f0bc80ae0e2f30002803a680001e143a6c005008004fd866954800646b6f80048080a2790004b8801c59907000122567c400660801795057c608072080955d00b1b4804e080092b981960810409ba9800b40c8dd004fc080130d07c7288038284a98015003c84800223650dc001e0801d890088388024080352d0014a0803c080006745328880840807f8700e760801a0b456c007208333170000888082085d931000084806c08db1c00440810d1b001474805208006790ca080804401e7e800d8406a680064a12c80003237429c00101abb0c003608ee06f0000308024080062b0180d88014,
  0x8000a7080025102d07900180800029080002b16cde900440801931003eb0804807cee001f003f84000fc080a2d7000378808c10e77000c0080e61b000310801013eed000960803d1f0007bc8030093714700000c801401c9fc006608112cf000230801e2b226c000433fb6400260800e4b70e100802e080388f002154803c080067915e46c80fe080e8e50025f084d8470e800210080012501446080a20800bb973ee64801e027a2000bc01b2d8003a3c7ee4000e08030d100cd8880520801c130d5b1c801a093800015c08001f3090868802a085b59d00008c801217be50001608000bf0800409049c1500020802597002ae08006080c911000184802a080049d0157c0803c0801b230015b88034087ce9100006080380800095a8ddf0806008002a50134b0805a080271704e26c802e076f20000e0e2514001845944c00640c30840092037c78011808003f10b94a882a27b20d40016114a68000c,
  0x805567024a68801808003cb00529880420817c950000b4800202a07000480927ed9000020800408e068002a89bee40044080022d4964e480068d3730001208011590a534480660800be13c7780806a0800851015e64802a0802e9d026268803c0640e000b0080008327d180802a08c21c008e080f5fb0001b08078db3ba0000c06a128023601d1140216111b30010c2ca5e800d458e29003ca0803f7d001dac8012080358f0042a8801299c03c00660800647203f58801e08006b9ad1e7c80140800e572a36ec803008011c321ea94805a0800dc9458e90802a0803445001b4c80060800755090490801060c5d0007e080008b08002930a3ee5000208041ef003970805a080265301670c801c036114001208006fd04cb00808c0807a6500045880ea0801471380d34803008df7b3000014821a0b5980021e0809ab70001f48028080057702aabc8054083a123000084802408003f10a332cc04e0800a318ab1d880c0,
  0x8712b10000848056080543b00f42880fa0800c5b001adc808608015f700a0e8806a42729c002406a194002a080b7c1000a08807e286dac005c08c1411000064805201aa30000608015911b0cfc804a080b3c50021b080ac087f48015027eb380050080ff8f00264880d605291404f40807a1100082c803a9be290000c08030370201a8800208008db02554c804211fb70005a028d5c001c657e4c000e0807f190001d8800a080359900233480564e9398027c081967b0002f0801c03b778005c8d1b80001808004e1009c50802e25f4c400a409e3740090bc144c0064080244d018bc4800ca30fbc00181c7ed40032080221b021c38800c0801537005f008046080357d04a0c4811a08009ef022440809c081e761000a38823a082746f000d1484c4027a1c0042080051100b168801826258800641c0410012e9d033c0018a72534002e,
  0x438a8007e08012370170f480240e4bf40014085fa0d000274802408005f36acb4c801814e0940058080010f08003df00f63d0044961aa4004e08034190010c0804005c7c00020563800000602f0bc001e0954a17000028803001ed78015004250803a208011d1102ff480d2080001d080013d107b3100c60971a7300002c8096080954b00eab882e2080727701672480b2679650000631df4c00140801a35129e0c800608013ff111bb08004080011b01462880124fd034004e0234d8008c08022f7010270801c080037708003f5015d09001e0800e57013f44800c08057e5005f64802a095aaab0000308138080371b00288080380c053000520806f85000a2c80a802538c00b608008270cc11080dc080010102aa688164080f9310004908192080014b08001eb0ed5e5010e114130000409b62800140800c61004dc0835a08003fd0d23048016167d6000240800989035fe8805058be48002a0999c40010,
  0x8039cd0596c480300807e410004748066110c28002a261a8c0026080063d2341e8803c0340a001381a4890006c03e4f800100807967007308800c13d3a0001208a5f490000848036c94d100024080a5f70001c8801e080064dccaaac807a08002dd080032b02ef190040091068d000018801a02254c01cc080013d0b115c804a187498005e0801b4706c384804a08000bf0366b880700800dcd0012188024a1e14002b208012d122bb7c80d208002d70138a88020080092f089428806a8c5aac001a124cf0003008022e103c0b0808e08025430c927c8078028df4006825cf64000c08242ef00026c80760802ce3005430803206b81c01f0080496300450c82de241750000a081156f002484803808025b1031a3c8024081e1ed00067c80a00982740324c8460c016e0800bf53bcb8080440a7a98000a080108702841c801a08002cf00e11080040808441012e28800e08065a100061c800a,
  0x8298ff0000a08052088f86f0000cc800223fa980004080092f00a350803cc44478006009e838002408779b70000f080120932f7300000c8024080113906801c801808035a106d29c805a0812eed00042080500801b31003a0080720ca37c00b41218340774439f7c00be080006574d150800e0861bb900013480180802627015f5c800608008c3011638800a0801d7d08b47c802c080030108003550140cd002e080010d014250800609cdec0018081bfa70001ec800e13a338000408250b100045080120614f4003608001d31431c0801205c7b4002a080e6b70004c8801801b7c801080801981000d38802608ba9c0058080063d00a344809606cba0006008472000ec080010d080028d040b2900b40800abd003020802a0801ac90107b480460800191054a80802a5e4f1c00a80e37e4030810d47c03de0800d2d88073080641ca808000c080004308007db03fcf1000201c244001e0805999002d708046,
  0x800aed00c92c800a080041b00726080500b3740002a300dfc001e045e9001609774f000080800bc3004520805a08001eb00a54c800a0801c13004008801208d215b00003c800c08000bf3cc9e48002150a78000608003e508004a300b5f500049f0c240036080016f057bb88096021f24005a71926800240806ceb0051f0804a080f2230001dc8018082efaf00007480643ccaec00600805e0700336c80560803457000a188022080006d36e9ac81760800fd302cdb8815c170b10009003527005a6023c6c000a684cf000fc0201180012032e74006e080013908002f90184e90022107634001408013f900961c800a1a55d8005a062c34005022f094001c068c6400060800ed508ff4080360800abd0038dc809208014590037708034c52998003e457e3400de0804a6b009c1080c44e4b4800124cb54c00de080357b024c4880fe090f9f700001c8006,
  0x80033d080038f0091ed001e080a35500027080240380280006080263b00aa64806e0800047080009d0d69c100d2080c27b002a4480360393b0001eaec3d4003a0802195006f0080020b80fc00060840ccf000050809008094630002b080426e89e4001237698800280800ac1053b68802a08000433e772c806808037610006648210080c55f00073c81c0080c85300021c8350094e6400549c1d0c0064081e0c500159c800c08020510ac0748012080003504e618833c080049d1abad080201eed10000602710c001e20d2d8004608054d10068ac800208003dfa6af188064080045d0075308018080178d09dd4080180d875000180801b550460208032082296f000efc805a27a41800a808033ad000b18801c08000ef4bf6c0801abd9dc4001e7473500018080148d1899a0802a26adcc00180802f5100083c80300808f530001e48010084a9510002c480860c6b50064847d10000f40805189003ac88092,
  0x8052eb02ec80803208003b3003f8c801c10308c000c080133711d3cc8072084259b0000a8800ec92d14000a2fc748005c05450000460803d9d007f8c80f6906258003008011450017b880500805e39000658800467218001e2083f0530000ec82080809fe500702c801e081c0ab000150804a6bf354001037a3dc001a08007eb00a348805e0809d9f0006e4814608037c9011bc080164b66cc005c95aa7c00228648880020080aa150003e8842408001eb08004e1013dd10012080d17d00222c80200800a75045ac48004080048101a9f4804a0878461000070802e022e9c001408367210000ac804c08005093e1084800208007ed163090804c09a356900001880ce01c1fc019e0800095025a00832e4ec72c017c556d5c0016080095f06378080060800607c6249c802c0800a395cbc94803cad6dac00820803dc900ba60801a08015f70157ac80280802923001af480540c270c023408159b300024c80f0,
  0x11ad8c003c080011902475c804a0817ba3002518801208003df02848c803a21a3e00026080635f000c4c807208006cd08195080a6367fec010e080006b0684788186027b940014080019108002e701080500160805a2f012408812208063b300274c801e0b82b8004608003cb01d2a48020080013d0106848016856e9000140816541002b58807808001a303d64880f00837c7f0000b88330080011906416880e80801ad500fd08810a1c2bd400340865da700003c800c080426100768c8050a6670c001c080023900dd7c80721cc6f802420b90509000004808ac517a0000a080160702bc8c804a09f8380088080006d6637f8808a08053fb004b848078082eefb0000e480060800ad9303b2880080773c8000a08f5bcf0000248002035db00054088e24100006880ea087ec4f00016c804cacb5c40090601be400c801c6ac00462eaa600038126af00240a87cf002b8080bc23006e008040,
  0xaba98003e02addc0034080006d08001f70907ed001a0687d0001e0807e730006bc80222fc6100056080900d0014ec803c1626ec00240e27a400786bb834002208176d7000210802c08001cd007c188042080047f1e4d3c803431214400623759c800d204d944044408137e30009748282156178011e05e05c006e05bee00006090284003cc90b24005a197128003a0800239052f8c8002039b500040b3de70004208de1c001207f1b8001e080747b004df4802408072e3000c548066071688000e080748900e5cc80e4080139f2326b4803a08001153c2ee080b60801c8b001bf480280802581031b54811092bcdc005e20b9680024082f635000540807e302c94003c0804aed000a8c8122080008b01bd28801c0801ddb00111080360c53ac003c0801b2f00509480260802a9d0031608250362d0003122e62fc000c,
  0x8070f90006548066030108004408004a3011300805e02523c003804e19c003a0520e00090b9b8c000980801a87000a90803605ae0c0162245260015408036bb0012d881fa84dcf404d288d160003c08092ab0003a8801e080013d00da7c8012080e68f0035e8801e034bfc001ebe7df0000e0800b2d044374803c0278540030080ce510043dc803c080babf0024dc802803b8d4006208004c714f050810c087a3800c29f06ac000c082068f0000bc80040800ddb043f14800208005930705d080124bdd6c00a2085c00f00011880300800b5d0921e880520809b7700111c808c08009490020e48064080259d0007bc80120800ed146ad60804208001b7080068300867d0062412988002e080008308006d902cdfd00500ff07c0016080016f04cb3085a008040bd001d10840e0c91ec000e080135d0091e880100804a23005178801e08069df006894802c08086c300ca7c802808003c763a9748006,
  0x80f4af001d4080b604c3c4002a0800b9300788084d408005950b3ab880341ac0700078080023353e08080720803b9b044754805416493400020b7250008e083ebc0006080844700136880b00801949002048806c11f1b0033601d7c4001c3f486c000208000f108002dd07ae59002e08132050005dc8084080008b08001fd06357d00140801ae3000ebc80100807b19000b6480249b13fc001a0e7f40003c080119b39e10880360805197003d1c802e0802bcd00078080d2080178d0146f480fe08011a70c66e080f008000b56fb200803c080074500201881000800c25236a18806c40deb0003233d474000a900a080042068e1401ee1464e80316223a640098081890500026c80f00801105356ac48052377e98026002db68000a2c1a14001886916c00180c33cc005603acd8004208006f10024f480300801df915d88c8018080075700569c8052080109100fba08006,
  0x804327034c7883280817b4f000348815e0858c9d00008c80040801f6701a03480260801ef701c658801206cd04000c0b275c0012055168000408000f1019a7080ae765744003c046d1c00060888f21000030805a06d9a40036022770003203b30c0084080bedb000b548118080d2e900030c8036080013905044881f40801d1b006520801c3f39d8000219c5c4007e6717b80036080061f5d9e3c804007a0c4001e,
]

theorem S0 : RSFrame.seg 52065173000000 52065173997872 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000051140004415050111500115410414155441401451410510410400511000515410414414050504510400455015455140405455414554514555555455555554555554515515511555555515555555555555514555505555554555555555555554555551511555555555555514555554415555555555454555555555555555555555515555555555555554555555555555550555555555555555555555551551555555555555555555555555555551555555551555555455555555555555555555555555555555555555555555555555555555551555554555555555555555555515555550555555555555555555555555555555555555555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065172991808 0x0 D0 7522 = true := by decide +kernel

theorem F : RSFrame.finOK 52065173000000 52065174000000 52065173997872 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000051140004415050111500115410414155441401451410510410400511000515410414414050504510400455015455140405455414554514555555455555554555554515515511555555515555555555555514555505555554555555555555554555551511555555555555514555554415555555555454555555555555555555555515555555555555554555555555555550555555555555555555555551551555555555555555555555555555551555555551555555455555555555555555555555555555555555555555555555555555555551555554555555555555555555515555550555555555555555555555555555555555555555555555555555555555555515555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065173 * 1000000 ≤ n → n < 52065174 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065173000000 52065172991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065173 <= b) (hhi : b < 52065174) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065173 52065174 RSData.cov b hb hlo hhi
