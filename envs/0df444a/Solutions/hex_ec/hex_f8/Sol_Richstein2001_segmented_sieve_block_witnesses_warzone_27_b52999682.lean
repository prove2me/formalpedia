-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999682
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:37:36.278487+00:00
-- url     : https://prove2.me/submissions/65d32430-cdd5-48bc-91b5-398b97c7a9b4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999682. Every even n in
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
  0x9a608002a06794402765d4788000c08006490095d0800801d06000ea0805701000314800608016e5003200827008028210036a081e00de8e0026802bc5000080811b0d000b80801e5c3bac000408010af2daa34804808077ef005c7c8012225e88000c0800c6d036e10801401c028009a080020b011c94814a080002908002b30ab48101f40804e0b004e38803c088e62d0000e080660800125080068301aaa5001c0ac056100000c800c08b9d4000208001856b0e00803a081880b00030c800c080222100fabc806e2f47d8010c080021d236b80821c0800f9505d6d8830e45a0ac0096760900001c0224e8000c04779000560801a6b00156480420800a97b8c4808010080052f08008f5002ee1000e084da370000d4800636e188002208022a3003dd4804218000352816d0800c080413501cc38803c08002093862e0807e09e0dc00024cb9e0003c0917f800180807993000388806a08b4ac1636,
  0xc4ff280102183bfc001208000530f68008004080015b08001670b8fc9003c037f80003e08016f9012b8c80be0801fbb00100880ba08003fb05607c819a100002b067520826408009e30036e881f61cd10c005610001fd163780802208006bbc65604801408009fd35369c80060e20180028080e7890002588036b1e1840036080a12f008d6080060801afb00986480360811b81000198803208060ad0022dc802e080010f59ad98805408004eb0054008014351a5801ea03830403262c1dd8003034b5f8000c0875ae50000408028730110001e034e240014169db400f40801b9d009a2c81ee08018f5005d08813c0803d1f0009308002035444000a08826ed000078800808002231422b880240201a0000a0800397017964805a0800a810796c8802caedcc000a05bf08000720bf73c003c78ddc4001a032110008e083596f000744802a080009d080016f04b18100800800599010b80801c,
  0x835b75000378803e096dea500001480be121ec0002008092d700070080dc82d44801e008000e306aae880d808002c5117dc8826c0805a770083008016661d04009640cab800140801c4519348080a208003e506f72482040804643015e9c8084080025f05756c8102c19ca8005e14f96400300800115013c2c802c0806f3d0015c4800408000890543548048bb074c002608061c7001550800a08030910009e4800e0800cb3231a60801008008410e3b80806e1cf0940064080156b0390848020080152910b9f4814226596800da03073c00b8080106919f77c801a35ad4000700775e000a8423150043a0c3f34011a0f708800104fb438000c080004308000711f96b1001408312bb000068801c0800d1f036ab080680800a3100368080820801549006294807808003590099e4800e0bf290001e0cda85d000004809a08001eb080033d014101000201e874004008080a50003e48084daee5401a6,
  0x851fc500002c82141004ac0006080003d1a22f08066284d0c0026387f98002220364c00245d779400020385e8002a0805c0f01a3e4806c0800d2b022edc801c04a13c01ee08010930d5758812604a84c004208000e502a218801809cdb1f000008800c0800de50104f0802808004fd077100800c08016f9088b4880260800f5300247c808e214680018e0424dc02fa033670004e02524c005207b330009c6d25e80060225d68009c021c0000360800e954ab0a4805608006c500aca880166d3a4c000c0802ff906c86480cc08006fd04adb480c208045e300c268804e0833c8300015480ac08022310058ec813408077210024a4801201c388006a080bb5b001c2c800808014e300160c800601e6580022c4551c0048086fa750001748006080047f05cf58801e08587e90001a480d4080398b00064c805808317170000b480840804f1902343c80740815e590007ac80be,
  0x8000ef072f60808008002ef00682081ae09447c001449ec7c018c0800b4709eb64802ed42218002a084ba5d00033c80120800e1703ec1080260800aab00b4d4802e2139a80132081222f003ad4808c08038ff004c7c803a3cc858007208249f100006c801a08003b903fc40804c0736980158080189d01d1b8807e05379401da08008598f5f788156329704003641b43000640809f73000198801402f0c000a008000350800517072901007208003970075b4800c080028db37fcc8054081307f002cac802c106784006a0619b0003c08002830aa86880181734a8001a0844a650000bc804e9c0e4800a008194bd0000d88120082909900016881b230a9dc004e43629800fc7a54c00040081da3b0018c0818c0800af14fb97880743163c000220809215002244800612f750000e01df3c00060804d1b007328801c0807621009d50805c0805aa9006ab8801c0649e003ce,
  0x8daf4500005480061951f80006080a59d003264805c01d3d400885658b4001a3b8fc000f0080769f005c60818c080049d0206488162027ecc001008010853e619c805a8a01b0005406fbe8001a464bdc002a08dcfc9000080800a0801aad0c05f480060800b3f59ee6080601e0720003808b9969000050804e080084100c91c83debc5e88023402d130000641730400340802c770982ec8048080001f080004307b1bd002a0801b59038268801268a39c004808062dd003d44806e0b090d7000008804cb62bf000680c70a000ee10956c00600800e5904ecfc809608260170003d8801e08022850016ec80d83cd4f4001e080242900ac508012080336b000a5c804e080018d019230801408000ad08004e101ea7900d20809acf0002448084634474003a038a18000c0803cd1000990806008000e5011250800e09ad31f00001c82283538cc021c0800b9b00644c807e0800029200d508028,
  0x8018b30876b8801e080716300053c801607c6b0001e0824fdd0001bc8014066fc40034080809500318c80360804c0d0003d8803839be8800120807925001754809c4a641c0016080035f49c140809805a530004207bb14000c100003b3b421480b40845f950004c480ac1af21404e8b3da7c006008086210017148010080008b6d45d48026cba42800222e47cc003ebad928003c0dcb80000a36318c003c0a974c0036080327b01d41880020803db500373c80128093e0010814d35000c047e93000280a9680001e113a6c003c0a57ec0096080756b0008a08006173bbc01ac3f68d400065bda70004c08348dd000078804e08000e560ff0c801e080004703f3c080ae260cac00840da45400260809ca3001d5080b40802eb701563883706cb3e8000208011a123590c801e26508800900800805014d88800a,
  0x80ed2f000188800a178e540012af32c00006110d6c005408003b95a8cf4805a0823b15000df8800827eb8800160800ab5017ba48014555c14026e501378037a0d9eec0024039ddc000c08015c1006034804e0800449007418801602649c005610add0016e08138ef000374822008009f514b40480b6c2d8c8005818dc680024080004f7bad70808a0800ae700d4ac801255b978000e720a9400102fa774006208064010003888052051d740012019e30004a0802135004a84802a87ac880004080110b00a560804a080006d080010f58bea5003a044958003c04362000620804973000b5c802a08042910257d880300804e170013a8805208118c90001a4813e3550f8050a0816cc100018c802a06fae0000208017f5001474803009dae40028080035b05df0c829c080644f000bb481560800a930213b88036081ee0900009480280a88f9b00000c801a,
  0x21ce40014040264000608001af1edfe880ee0bb55400420800ae5005fe880b0080a29b001d3880fa38b74c0062212ad0002208001af08002ab053a55012024df74008c0fc4f4000c6111bc0640080788b00cf3c8008128c8400302256a4005e080747b0009f081320ba30c000608218390006c080261b6a3c002436cf1c00ae08076db008e1080340806f2f0006a8803601d12400200800b6f305ffc800a08002330147a8805c98e67000303223f000586e1de0003e08000bf08000c506683d00f408174d1001d04804e835da00012080040f040fec809e4a6e00000c092978008208001bb01692c80f00806fa300065482300801565102034804e1fc4d800281c0c38004a08568930001dc81d8080015d0f345c81980809e95009234801a0fa8500054d39738004839a25800580824dc300013880260808ce90002e48054080f7eb0005d4801e,
  0x802eb70088ec80320804a5d0009a08012080556300185c800608001eb27e150801e08039dd0008ec80060a6ba77000008801c0385500002125ddc005a080295d0021c883e4109a50000c08005ab461a2880068e8b74002a0801645031ee880a019d8680020469bf8001c01f2c000304b82e00006080977f005e8c800608030670689e88018080017b08003b30248b900129b76b4002a0464a000240812f4f001ba880144d28d0002a080181300b12c80a808014a1001f0482100855d6300032c833a01c5780038080089f07a4b8803404d5e00012427d7c00140800511005bf480ac080122303e76c801208000a709f588801208003fb080044f006cb50042080166f0028b08180080059300855081b80806bdb00cec0800408020a1058d88802a08006b90744e48026081f4bd001778804c6a020000ae0695ac00120800529009d80801408029a10011a880a2082263f000b0c808e08349e1000048801a08000ef018fc48004,
  0x807eb90041d0802008055f3001ab080d2142754002e080312700c7b08086cce27c009028ef640052180000708000c74ac0410332bb3d2c0016080090704f2908068080081502ae6080360cd10e5000004801e0806d73001088802a14b324002a080352d00b290808404bad8005a04517c0006048f58005a7eb7ec000c0837a6b000284802a080340100fd188012080221b10b57480280802c1700726c82060800d3d0de9b882d40bf580007e079a7c00623277c00048b78db00022080111500fabc8012080083f5c3088803e08dbcc000ad648f8001410000431272b0801e33a244000a70e6c000800813523000440800a25458c003c0feb440002080052700df108028050b2000500800115a62940808a080188f00bccc837001d28c013e02d0f0005005249000049e1a68006e08006fb03b3b4800608011d7002e408004348dc8005a,
  0x30519800780837fdf00015880660802e5b003764800a08086ef001ba8800c081a4dd000ae080aa04c5dc00280553a400020806593025e38800404a9d000c0080017b02e950808a0bd99c01dc085f8b70001b480c46aa70c0030095f34900000c8162080099b0055f8801e09a26c0230d2ce6c00d012f354009077a2ac000608053ef024bd0805c7b0de800c6080056500add48018906274000416626c000c1fe4ec0044080015101663c81ea0801a11004860800224000400280813a5700111c800871eb4400240800abd79ca3c8060023a8c0012254c9004482de1c002de083d90d000094806608af7450000288018080060708ce48807c080002f0fbc10803691020c005608005bf0c4498802808010b1022278802a04cfa4004e080070902d588805a51a83c0002046000001e080083f03d4148118080018d00b784808a080e893000a808018,
  0x803d9104a80880260209140072080018d00ad08800c0801271008a108028a793a000a808002cf00531080aa5a7324006a78a87800140800fd1003d008048080026b006b3084cc0623580324b0d930000870eb80000a0800e750a11e48030ab7164000e259f10001205b48c003c08004077c6604801608000fb1fe9a880924bb714000c0212b400340838681000054809615568800560802ac503a6b4801e08004cf0044b08034d45c38012612201c0030080025f54eacc80200802195001a9c81081047d400ca080006503e418802c089d3090000208046080011b0870fc802c05122c00060829567000250801223b544003035258c01bc8762cc013c081969900030c8122080016f08001b1094fe9026a081e38b0004f480d273ae00000a0801a170f37d4800e01c690008a0802c8701589c808e292620000c08000650800239082429008a46ce240056,
  0x33429c0008d472a4001610110000240bd5e8000208000710b0dec801e0cfe68000a0803f67015a2c80620801279027fa0807c080c91f0001388002080010d03a93c800a0800cb900c27080321c66840196080243d00c300812e08355ff0004cc80700f05040230107b6c034e082017900020880780802eb1063f38803608ad0c005e047610005a3e0604002a7ec9a8004e0574ec000608024d9006f00804e0800b8900450c8006335c8800f00815adf000498800e02ec3c001008005d50e4b64800e080206500d6a0805209d46400120802303000a38802408007b500297080980801ca3167ce081a801a2b0018c08013ed0aa7a881ec085257f000120800808001af19b1d080363bb7d4001c0800ad9005364801ac956c8005a6f3464010608001011670888110080089b0283d8801c703e600014080075700af78803c080004708000a72c2901002808003a9152430803c,
  0x4c3b3c007a0804bcb006e90804c08002f908007bb0076f900600800c4106ac38806814a5480004081eaf70000c0807808003a15e4f108008080184d0026c08040124ec0000e3092a4002408313e500032c802801e4bc00627930480132024d7c03a21daee0038e080263b0c354c801ab1e830002e08032ad020e2c8002250e10000612802400101085dc0018d2f684000608051cb0003788024080022d0099c080a808000b30800373014b51003e08003fb0168dc8004080148d0d704c8038c3e68c0030bad3cc002e08002d703474080ba080050b019e9c8084082282f0000cc803007d6f4003608004ff0b82d88026080e6f30006bc853a08008ad04472880f4022ef000680a8b0000de04a77c00fc040f6c001608003cb014160804e082bb9b0003cc801a07753000102b4c7000aa02822c002828e48c006241454800420819eeb0000c48004,
  0x107920006aa70784007a07d75800360501d400300802db303463c8010068ab4001e0800685010530803e080017ba4900c8052080139d030c90800609242590000248002080970f000dc0803a08000ad4cb3fc8092080c18b00227881ae023e4403022d749802948e14200024081653d00156880280802b130514c88012080044932c8a480d2080005907bb408006080010d057e648044080e071003a9c802806168c000248fc2800ae08009f50aaccc804c04d9dc0012080004f064440802605873c000a03d0e000620800af1001e3480b40800925001aec80222d93f0001e080051701de2c801a0802077003c80805e0801b4704584c821208002bd1313e083dc01d62800842741a0007e85e84c02541d0ec4008a1f8c2800420801ead00a7248048081ff0100008c801213b530001e0808c1d0001ac801608047c301c818801208009e300267c804208003ad131a60807e,
  0x8cc361000024801408127bb0001e480c0080151700166c818618b5780082080f0a300012c801e0804e9500d9088008083adad0003f88004c3d710008c08006d308007c3003429051408006f10279f080140805cc9002d98803c08001c90096d0801c080005306a158808c413480001e03faac017208001a300f1e08030080062300ed008024083c3a100010880302bd958004202bd94002497ff5c000e0890500082080468b04ebdc806807726c002a05fe2800cc142610000a08007db075f0c80f008058b500051c8032080015d00ce0880060b7d0c004e080142f02401080d2c20474007e0803059058790808e13f4ac0152080024b0137f0809a0c75b400668302b000a80801387007b008008a11670006608187070000ec82107c926400d608011e7025ab881caa6864c007608001e7061a588084080078d093db0801e080020b8040fc803c21387c001e080120d04ff208140,
  0x3197c0090c6d994008e0801f7b0b8b00800e24ac54001e0801541001328802408004490392608034089a171000018804e0231cc0026080044f0132b0800c024c98003c0824ac9000c808046080005308001b705dbc5036808006b90047e48148031344003601eee800920800f2500134c8004080074f00926480144a11dc00240e234c003408009598903f4800212dc60015022fd8000d008003373196e080a40804fd9000568802e4a0b44004208004450670c8801a0801d710ce6e4804e08003df00afd8804c089b07b0000308078080314500a4a08008080085f004b70803002f530000a08002a54bbb44801e142da002340812b570000d883bc08068c50017c0807816fb7000160919bc00200803653019894805806a6ec001407bb8c016608003c7027240801208266590008f4803e55db60001202096c000c080bd1900035c80783ec59c000408000650c5c648018,
  0xb7e30000a08a5c2f00003c81800248f4002c0800cbb00b40480b8080654b007d7c80440806ceb00eca4802a460568002408002ef007910802a080340f00079480281e5d0c002008434c9000364804208c3c8003408004810a4a6081040802dc707e65883c422497001b8031660015a08001c1018eac8012080060704318880360803aa9023c348026080007f080010108237100be08010e7006234815e093c88005e08033eb00162c80180800493007584802a3a306800025d654400600816df3001a1480902e67d40012087ac99000050801208241cf0000ac8016043bc0001e08003f5080099b0040750018059c4c0026348f38002e874b9c012e0823bc100073081d81003e000600809b9300072081b00802239050a00800c0807c8b000f18807e08039fb00063c850a0800b9348b7188018080a0b500226880020800dbd01b05c80120800133010280803a08100010005648050080560b00229c800c080016702c2e4800c,
  0x80025f006d7880f61e7084004e083363b000070804c080166f010548806e080ec0b003e5c802218b35800300618780138919f6800f6081fa3900039c802a0800cb902938881e20804d0f01402c820408013f300808c8126080029301e7f0812c0cd7180010180558002a04679400440802173050e6480040800df303daac800c730914003208055b7000aa88004080c307000270813808008f932a780801e0223440018082170300023480c6080043f080045500f8b900200801a2f0018988022080011502040c804803339c003254f3d000168936c40002080c8290002e0801e035ca4001e58f2080004080013900efa080ae0806f5301119c8060080082900381c8074080cd5b006b5c82eca2c5dc017a0310b001b808001df0a316080540800d210032388036090bdf300001c8022072f180012913854002a0801087011bb0804213ac34005408287b90001ec803858669c00a2,
  0x80089f029214801e97cd88001e08000df038424803008006235960dc804a08002510103788010087badf000078805a08a325300003c804e0f7d58017c9769f0007c01ff9800e6d44e0c023216ed6800060800b930020948026080035f009a7080280801afb010b60800c0801a210a5f78805c0801979253c90805208006d31a60ac833803fde4002a08003cb011b48800a080017b04bf3c800e0b34463000008802408054fd0055f0800a0820bbd0004ec8014080152b2298f4801255e6d0000a080115f00a29c8054095a8cd00000c805c0800335015de4802e176c40005a686eec01560800ae7057ae080de1000013237b7c84aa0934f17000030802409268bd00001880241287c0000e0802753002f84803009c344004e0806e170002f8805a0800a8111e43c8066730408007e08026ad002ec4800c0800107012034803a0806c2b006f60805608001d325865c805a0800e210070c0800622d4a400be08009ad034e188080,
  0x10e54c0038051c4c00780d3424003a0ae228035403dfb001ca08020ef038474803c0804ded003a94804261f5e000400800133028da0801a081e7af0000bc802a0802ba500084880e8080257300be388042080ba4100036c806608001d304acb8c14a08005d55d8f7c813a0801e3d02f590804e080882100112c800a080224f095700814c4ec8c80018080249b000cc8800c08122e7000460801e0800427217294800c220d14003a08002870083b8809064e9d80044bb63d00034a7e128019403e06004980813d83000d30809c7f89880022052554000601b82800900801619009a6880fe08062dd00374c800c9423ac000a022920000804df90007c08992b7000018801e08014bd00ca8c803218000072a95d88046080cae50010bc800c5ea43c003c02b0a40036080d957001b908042083374900054c805a0800a6f006c18803808bef6f00002881260546bc001c,
  0x81b5150002b4808202ede8007806b1a8002608087b3001a2c802a080b2150017f8804e0800a576caafc805aa0b478000c0807741003ef080640800e1d030a38854808076210029c881f8b7cab8009c0ad5f00004c7fc38000c08b290001e02010c00364f4cb800680804f870049888048982cb800a808000c708008290163590162080469d041e3c805221423000140802ac500ed6880420a0f640064080149f07830c808018cc14000a09208e700001880320c752c0046080d67b0085c8801e08002dd0151ec802a10f33800e60808d71000c44824608070ff001cf08102080049d0037dc8130083c01d000054805a08000833dff088018381c48001808f2080006ac9bfc0228081c21700012c81a60821adb00017080b4080121f3db2c8801e22eb44000c5d68d40042080023b0800409008c51001c0805197017a78802a08003cb0047f480120b03a00056080f233003ed48004,
  0x84eb630000b08048076660000c7e816800280800209046698800607596c00603fbb5c0042088029f000168803e54e10400660396e000766b811c0254080045500b9448402b7fc58004208174ef000ab480b408000ad037b2c805208115e7001368802003e6f80078080319903ae2880c608001253699048024081731b0008e4806a080017f080029504e361000e3ab90400480800d814f8e54805e08004d500583880546ca050003c080227f008e38800c080032b53e4408048054f90000630ab5400140855a2f000164807803dfdc008208054d10014b8800247255c00221974c0001808002cf0067508074083ebab0000e88154080008304ad00812c080090700613880e608010930010c481c60a4e5002767a42f400d814cd8400d20802e0d0009f08032080352d028fcc80060800a7b0946608030399d4000169877a4005008030d100b7ac80160801ddb108eb8806e,
  0xa95bf500000880d208433c700056c80600800aab178d24801608003a9075bb880b00410680082cb298c002401e024002415afa4004e0806073005bf8809208045c7009d34863a089b813000030801e09bd3c00020ba590001c024ca8007e08004a304df3480140f5e7c000a1cfbc000189b3c100048080001108000592c4c01001e08ebfc004e0801093006618803202ea5c000a0800649004050800e9ebe2c001008000df018e1c80020608b0000a35a26400260802beb005cf0804208421e500022c81ae01a9700090080127100351080e6080b107001bdc80d80882fbd00003481c60809203008898803e48aa6c00960800ed103ade080d60805dfd000c3c802602586800760812cd900056481f207eac80222080085d81615c8038214b5c0004080179b0023948044080f35f000214803c113d74000a080319f000f18801e036ffc007a0f2a380054,
  0x8014bd000cd8801e0804eaf000954801808013f302ca5480380bf584000c0800b2d0056a4804e1513180018080acf900c578812a01d31c0096080005338a10880c814ebc8016602577c006e0811cf90004408060035f8000060801da50ca1fc800c080018d0242ecc0120595d8003a10770c000c08000c10b64cc801e082aa910002d080dedb2f4c00020805a4d00049081f008001eb00ef10808a0a8d0ef00000c807e192fc00018080058f0037b08050081056b00043080ac06010801f81079e800c20808d9100a93c847808052e5001d34801a029500000c1c0a9800482ff8b800100801795042bb880022f545400040eaf3c003c0958c87000024803208039eb006070804008004b10800955003ab10014080963100bd68801008089510012188114080020b0736e0800c1593a8000231d344004208017b300424080543e33c800062b591c004013953c0032,
  0x86c87b0000a0800c08005811161c88034080023b04fb60801a0a2acd7000014803414bf5c0006044e3800ce0342f400420261880016132114001409907c00100863845000054804a070a5001180539a0014a02474400488f22b4000e10ea60009008003770800493004ac1000608032350014d4813608006b91dd88880660874c3f00003c8282080202708d228813ea3e684001208001eb010c688038a019380018064a0800883afb1800860f428c002808311cb0007a481c410cad4001804a41400120a54f000783826000244a086a8001208d6d9f00003c8012dd7f90001408000c7093358804201f33400900800b471615e480420800283045e6080120800443003cac801e293c80019c08001a5014148800e327f2c036a08000970850c8800c12b940004262712c00a88079b400321596280028,
  0xa3f080014084326700008080de0800fad01858cc00a1309500440080901700fd10801c08001070e66b8802c08003d101aba08004080c07f00343880201642480030785e28001e08000c5080058f02c9e5004c080d60f000e04822a080017508001850463f1002e01cecc003208025ab0022f080060f9e5c001c080fbc50008f4800c01cfd400725c8cb0001a090c7cf000014808e01f380008a08031990013ec808c0800d1335de14814e0806ceb0050b88162080079f04a16c80de0800397003f48802c33fb2000100805cf90003c0800e0803a6700458c80120801ac9004480802a06a154002e080475d01c4d0806808000c7088d008028519cf001ac0b5a7800a604ba5c0050080269f005264800c080beb70018ec80480803df300becc800a02d9f00026083b8c70005b4828cb14d1c0380080571f00262480ac0801ad519d99480029a87d00052a56da400260827343001000800a080250100e5bc8026,
  0xb107800180802359000e2880606a94280072089a7ab000024802a0807b5f000270805a30723c000628c710000e345824005a6761e0002803c9f0003634f50c0074084094f00007480460802a6d02613080420802e39000f3c800c1d8f5c001e08003f5046308800697a01c00180224f4003e0834200042080a94300076c80ee08006bb089ac083f80803b89001430800a0801f6700d62c831a19d3d8008e028a64003208000f108001cf06cef9001ed2f014006408024bb0012fc803608003f10087d8807208008a51849ec802a080b6d70001e0801e54f36c0026080332f008df880360802b990089848064080006b10e06c808408002f900df44801a0c8ca800640b81a0004a5a253400121993d8004213bebc00060802ccb00d7a88042080763f0046b4802834326c005c0801d350c07cc81660a5780000c08000d308000e3012c19019a0807e2f004ff48046,
  0x8011272f794c8052080071f017c888024081487900384080480800b1b96f210809808001df143f00805e0800bcb0169ec802a080001d297390803c20aeb800620290ec00180805fbd01c8dc8066095848009608018d7018e748220080f7e700075c801a0839b2d00008882e8133dd8004008066cd0002e8811608000c7080017f2b387500282889e400120828cc3000228805008016c30015c8801008005ab024078800608248b900021c8030023dcc0056080291100bdd0804e080568f00c8a4801c1377fc006e08203db0000a0800a069c6c0162022f980050267d1800223bf634008608006fd04e65880dc1039e0005008c858100008081aa081e575000e4484147089f4011a139a90002e37eaec00140d76cc003a56590800200801fff054178801e0800985008494808a0baad800040800655004d40804e08043c70004ec802008002870dfb44804e0800b89003ef88036080f20f0064048022,
  0x6fe354003a0803db50019c8806602973c00b60a44a33000010820e0802e0709621c80fc15b4b400801d3ddc009a15fe880008086e97d0000388034080013d0165f0801210068c006e080033b08004c7014c9101420800f4f27d9448008d37fb40006448ff0002a08030ef0854e480160821e2d00009080242471e8000e080039708003a1015365002a080022d0092c880b403e77002880818c2b0003a080c608002cf00797c8156c41948007e3e8e3400340800bdd01101c8068080855d00e6d4801e1a1478003a080472f0078248012c7056000b402320802600801f9d005af880460803bc30177cc800e080135d26bcf0800a0807d09000eac8006080e585000750802a954f84004e08000710e54408036024c6c00c6ad167800d22feeb40120080035f0c5b7480d40800ac102786c80e40801d4113820c82a414169c004a0800fbb005e48800c4800002da2e10c0280833100002,
  0x1b7a7400a0300f84007a08000c5080010d0333a1016809db543000010807608001cf03bd6c802a0806a7b0140108032073ed40412080202d04b468804e023f94001a14ab78004c08017f501dca0803608000891343648074099574003a0822cd30004f880b426d15000620802abb021a8480840801db7161864806a07f830000605487c005003d3b4005e022ae8004a080017f0f2bc481f0113454006608006fda284d881161d5594009a0804ea1001848800202e3840012080031d26086080606534e001182c15d00072080020916e45c8044a39774029208007cd0058e0807e0800ce31bef3480260800dcd006238811e08005d1080064d004675002404cd7c00381dd0bc0018080625300bd9480100799140062d46a5000840a8ef802d408002ef0f1020811c01b4e8005408034f10073c0801c0800a6f004998801408016db005960803408001af080051b010d59006e,
  0x8000b3025a60805208097cd00a4c480da03e098007e0db0f400760801a210235e080b408017772a544882ba080004f06eb54817e08005a7016188803008019a911974881d60802f050006f480be081e26f0012c080840820efd000408803e19343c00a0080139f026f6480240800b9925704c8008080055d084b2c804208071ad0009a0805e080bf710007d480145361c4002a289538001c0800083080008b2f45d1007a082be79000104801e080006b067e808054081633300065880a608001f718fd4480b608003fd0687208028086c77f00009084200802d490034b081320818b1d0017f4800eb078b0007e0839575000134800a01a70000ea080041b08b8fc81260800c410205e0801a031354005a080562f0049d8801e08003e503a94c809c33e92c000603a318003008256f90000e8804c080062f14e980805aa84524005003e4ec004e08043b500085080dccc18d800021ebcec008a08a11e50000408006079a2401b0,
  0x4c3d640014114c740048674ecc0028081081100021c80620803f5f00f3d08036080358d04e97c842c08085d5008d048018080e5370008a480d04858a400da080236300345880840802881005740806a08026c906099c803e080092b005c3080c6080ec21004a448090080438b00880c80100800c31003a44802403f98400680800fa104ae9c8042bc4908002e27531c005408000e9048f9c804e080020902eb7880142098400052080469d00ae848072080ce21002478808468b410009008004c705d4b080c808006a103e000811e206a0c03c8207f2c028e08004eb0083a88058080009708001c9053779005002d8480034080001d0a01a08044087938001c031aa000d4080020b02da78801c0800f170129c0801408027e3002b78800c080c01300398080040800acf068a18803608074390153fc800e1cc270002e063bf4008605f3a8008208009eb2aa464802a2c7f30001e23169c004a,
  0xcb6b9b00000480120800b7b005c90805853b380003008001a3040e60801a08030a9067814806ac0c498001808008e1036eb880ae1c433401220807019004208808208007db14177480de0800503067cc881ca080180708563c800c080027778f2e4804808004a3036764805a8c3348002e06204c00b6080519701009083047a6718019a0819ee500217480a60800a63030078800e2bec140034080079f011cdc801e080003d080006d531bb90012080524b002034807a092a1810000108006707e34001608030e5001e48800608019fd00e8d48036081a0ad0000c0810a085ce57000034816e08086870013d080ee08008ef0a497c805c19fc3400e208034ff005208803c683d00006e080003d080042d050add0012080045d017e00802e08002ef016a7c8018086c19d00002480f210d0b0005e0383f4033008025f90015cc801208000b3398a30804a080a22900c4b4801e050180001608108c1004bcc80180800db708742c8050435a4c0154,
  0x8079f3000e58803c080016f080040f01512100540800a750944e880140817d0008e87a3d400aa6ec6200372080669b00f004800a03ec5800240a66e000243584880030080002f08007510636a9002608461bf00017c80180801e8f00262480540801843034714820405d484031e08a5b00042044dac00dc0800e6b00336c80540800acf964e54801a8a0758000a0547bc004a0823867000070802e08001250800137109aad00020f703000282c8620002a0800841164c94802a0802501003768804208578c90001a4800c0459b4008a0801999002058804808000fb0800607013e190038080015b06cf0880160802011005e74802a080570b0023e881340801241005e6080f4080010708002330ec80904520840d470000dc804803a8940076080007f145ed880e0080c457000368807c0815bff000f608042076c2c003809d88c0070080373f00078c803804437400d601fdd000420803b39000444804817b59c00a4,
  0x196fc8002a0802a2f0018cc800e0f7b3802ca045634000c124ba4006a01d088002a0806a2b00561c802a81e4c0001208523030002f4807a08005111297a88022080065370be7c813208048b9000a808042427d0403a42272f40156080e8070005a880245071c000280800dd5048210808a0802a1302205c800c08215c9000a148036417678001208051e3011fc48026080048101236880300809dc30046b8802808001bb080059f015b29003c080023304e9c08002107354003c40683400343ec01c00920833dbb00006880b808001071851d8818e09b384001c08002930098348014080123102c3cc802a080425b0098f8801e0801feb00071c801e083428500028080189fbed0002408001f700b79882460803bff03824c800a080392f00085880060d3b9c002408351170000cc801e0d5f78000621f69c00180805d1300cdbc816808002c5013c448018098802d00000c803e124ee00004,
  0x2b0e80126080076103df8483d2086bcd50000388028096bca90000188030080016101a3888008025498007c0914a00012b48034002a080005308000e5034c99006008003710263e88078080015b08002810146890036083ecd700006c807a11103803100466c8000c3abba0001425d9d8005a080326f002d8c801c080770500809480540805147031cbc8014083501700023c801608003f10332d08008087400003408001e70e0ce880500800a7f014128803a068c4c000662de88000c08003fd00b5e08098080103d24f25080103afd700072080281308a36c800c0801669079164848e021958019e09ad3c00b8027e4c000e0830d5d0007908058080002b0800611057a810014080d3eb002eb880c6080183b017dd4800c01a89c00360811fc90001288004080049d0063c0802c04f65800521aaf3c0062080016f0800359031a8100ca0846e400060801279004ce08030062880001e0802dd30252b48036,
  0x81bfb0005a14276c018a080086909f25880ec081911700205080d60819b2300090c804a1e313001980402e000d210c3cc016608002b301e9f0803608005ab947cc480302f5a1c00480816ebf00027c803808016e5004e64805208004eb00618081ec0800043080014b0b2ba9001a0ffb14002e28b348001408097f700067080040805117007398800e01eed400be7dc6d00044573ed8001e08149a700033482da080019108590880da08d164000618c8080028055608012607230c0032b26ec800360f35e400700800a814549ec803811f684036a08002871c1118801a08001c90637f48030080161501975c802208000b3d1a270800801cca00036059bcc001c080377f00045c805c080275f0010dc8010080009702c9ac804a6922f00028082188f0009c08018029910005cb3f1c8002a08079730020d48088080205f0069cc800252be3000b4,
  0x8002dd27f81c80c607dda8005c3efd50016615cc5404e80895b400f021c68c001e0609b8004e080059f0063a4800a0cc7c800a208002f5006dd4801e03d69800442917000096081c98d00016c800a0801a89006fc0804202d4a4005c084e4e500008c80541990040036080021d080036d00f891009014af700010080055700a89080060800377005634801e021a38003008000a3080010f01e229000c0809fc1000990802c08039010004a880b808010f10099788006073374000608e0b4900003080380813a17000820800a080040908d32484440f04a4018c080094900fbc4825a080501d0039588022023724001e0806c29000918802c087920003c695188005a1a35ac005e08143470009788014080351700a510802408019150060f8803408001f31fffe0809602e02c0012080009508000e506657100200803037083db0802209aeb4000e0567b0000c0805e270273088054,
  0x681b80024d9f8b000600909db900001080dc24a03800ba02f6ac00fe080280303da988036082fd4f00007c80780a78cc001603462000020801367020654805808006fb044dcc8174084b2930000cc805c08000650341ec8022080023b011208803808007511e15e88004080169f017730802c0a9c45f000008805a0ca144000a08009e301c71080780800a8b014580801a0801ba70a806480247cd8840028051cb4003008001eb4ed9bc805a08025bd00252080a808147050000f08564081ae27000168802c08011590035908040080368b0161d080b032fbf000040803085098fb88098057e68002a088dc4f000044800c0899ef900001c80040292740084080003d04aed4820a08002f9039f48801408008590035e08006080120d103424801e08f6b9300003880364dd4b4004e0293b000a24aa884003c081be9900034c801c02e6bc0030080049301fd3480385c0d040022080015d120708802a,
  0x80202d0055b880541b8cb0000a1fb4bc005075275c00482d3a1c0010080010d157494802a0807ba9008f88804e10df4c000e06b540000690bbcc000a08014b12518e0803008076df0042c0801408000e3433bc880222daaac0020cf7f04002e357348000e0af10c004008003cb0065ac800208002b3007d78801608028bb0044948066080153d003ba080cc02188800de0d3914020c08002a10800617007965006a08002f902d96081ce0805bf30054b480d4dd2b1400120dd1c802640854b000d6082a33b00006c8114089004002c17db2c00280802f7500a584802a080ac630023a080325cf51c005e0d01400012080cce500360c800808df2c00123420c8002a080062b027704804e0803a67001d48818a0801e2f0009848030080056507f22480080801c2b002b6c802a08001cf08008150087a1000a08af09900003c80aa1bdca8018a080040f0175bc83e6,
  0x80da7700144480246f0f7c0046be7df0003008003b32aa8308020cbf6b00022080303700255c8036080003d1ae80080020801e07004394800c03a31c000c086b5f70001b4803a080007f0a18f880d208278a5000e1c808404512c00080807b1d0005cc8028074f64000c8b8c6c00864d1038006a08253f7000a7486025f47d0030a298704004e080098f010020800655be4c0054080062f0ea93c8042081dc8d00073880361a3dfc003e080044501c48080180802ba5001ab080062f1944000a21b1f0001208cac990000248018080154901014c803c080991700966c801a08eb0db000010800c0800337044f48800c0800047086c00802e1f70f4000208c11570000a0808a01d104004617e200000e080babf000854804c4dac6c00205af44c00703090fc0014080177711782c806a080004908003130353d103020814ee500013486be1c8990001401b8d80018,
  0x800c770038ac8026914018007e0800bb7051974804c2abeec001e08000df3535c8800608007cf00209480621230580060081437b000278814a2a5474023808001013ad6c48014080661d0031f480280a79b9300000c80480cb78400ae09f1e00002080a6c10002e4800a2b2f78017c0918fed0000508294118f78005408006530025c080120809ff50002fc804c0ab54d900000c8036080046300f378807e086f6af000054803e22a060000a080018502ad148002a636e80046080153719b3cc808a080051193f288802a080411500f15c81161d8058005a0807e7300035c80183eabbc0028080549100270c801e083ea050000d8801e08019ab0915fc8024044a0c004a994ea0006a027204002a3c2ce801c2021c2403c83df1bc002808000490b63dc8012036990003608003c7197f64806608007eb0122e8804e08021130019bc804e0800d8d16134080080801b250805308006,
  0x8017d50aa820800c1ce318003e10379c00041257cc002a09aa10000c0a4f58001a081929b0000a48046186cd8001814ebd8004e080f2bf001f2c808a08001eb00ec88800c0800737c76e60805423b878009e0805e070007c48046080042d007a10803c11fb6800780b077801d602f62400ca0b1fd8005408085d5011ca08048080003d0800067139c51003c10000c12e24f884140e613000060800bcf17e38c80020800abd7b032080122abc8c005e0800115094380803679c11c00022479d000a8120c40006a0815a690023c481620800709002838805006a3e8000a30194400f222dad000ac080013d017da8801a05a41c01cc08000975d18b4800e088e1b300007080460fe1cc001a2b58f0005a08128890003bc80a06cb4b400200800a2104211c80545269ac0012080016f0ff3b081fe08028510005d4804209b770002e,
  0x8e6491000020805a09ed140136042f00008008011a700820081621649ec037e0835d3500034083de0800a7b017cbc80a0304f74000c08000652eea14800c0795fc001a0800049030d60800cdb1618000c0806a69001550803a64c134001e080014b09060080660806f610003cc805005b2bc002ab9cb40000a0808e1f002d84801e080083f0a3950806e0800a75002914803a11cee00024081583500181880380812c4700033880d0567a080024080003507500080028a6e0c00280807e9d007224801e0800223417210821e04ede40228080123101c4fc813208000c708001250c3c810216100cb4026a08010c90cb080801c0f4e48002c049970002402fa58001c086389b000150806608000e508019c802a08007f700219080780688e0000208185e100032c80540801b9d01b67c800a080f72d0004e08014080500301d73880181848c8004c1025d00042080058107d4848006,
  0x31608006608005bf0b5dc4807297720801040800f2900d8508018080008908000fb6fb9610040083bb9d00006080264449a400040e8fec009c0436d40044080e65300023c80660832c3b0008c0803408004810e5008805a07d2d4000c08003a10b174480440edc8c007e08005118114a8806a0d3d7c00ea080ac930029a0809ccc4de800268aaa6c000a09e4c19000018807808008db1354088084080161302b770804e0802af10013a4801a082e94900008080e8204f9000a4250ad803be0803707000a5c815208000f1010e2880b23467c40002080dd8900032080be0beb54028a030d9000a0085e3000020a0edc002e08064f7006b108018080024b0800515010f8100200310c0000a3f6f840024080059f057abc800c09558fd00000c8060080158f056c64804810b0e4003e080107b33b0008024080349700d73880900802da900cbf880287373880006080952700018c800e,
  0x55a52800e808a623d00001881520800aed0ff3ac80540817f5100189480180808333005c84800c701944003a080388f002910802a08579f500012c80120801d7100493880600806ee3000fa88050080009708000c76267090004604ad0000ead539c0042082d6f7000310804840fa60006c0800083080031d02966900cc09971b3000010804c095de59000018805c08044c9000aa082442051e8001e080040702c6648026080130d01169080340801f0d0335b8805c0204b004b00800c11006ad0803c08687050000388012080143300157c8052080e07b00225080660809635002e148092080026bcdcb2080ae1b4d3c0054023434001008008f927954c807e081746b000b4080660800623002a24805648f9880004046ec000960967a4003208013870df0d080940807d390009d8801e08000d31a32a4800c0800a130029ac8012028d700008a2ce8000b808000e3025290803e080150b01d03c80d808001a36a4dac831e36a8380190,
  0x81f2ef0001448018080038f0f935480060800cfb006ab0802c0801253032b58802a080099b46c79c80641bad64000c0808dad00dadc80200803aa503521c807625d568002608b5529000014800ccfbe3c000a0ef0a000921a2c8400221c3c08001e08002d7241854812801ccfc0004080157d007b3c801a08a91000523263c4002c080fceb00174482d6080040f1c2de8809a16dd3c000808009f5001d8c802e0802e93035088819a0800bcb8b4384814a08529750001608010080021d2a9300800e080352d00119c805208101ed0012c0815c080477d0018a8805c05857000cc08084130002788100080002908001753b5129009808024df00f53880068ff4a4002e7a316000307b4ec0000c08001bb080026500c2e900541cc08000061390a40012080031317175080620806bef00058c8096083fe000d20800edb1eff1480ca044bc8005c080308500121083ee7dabf40096d324080050,
  0x5cc0400140800755008e24800a0e07c000d408000a70e22588010084d3b7000078802001c4d800a208213f10007fc817808001af00e1b480486899f400141166b400820441a8003e0800241013bac80fa0bdf18004a044b6401720f5d600128040cf002405c99f0012c080010f08002f5013ee900a808010af54831880880814e870006a8806034aaa80018486df8007e0800709007c74807819f08c00180341c400d808001a529f43c80320800329009e98801202ad84001028083c000608002090152e880320803f5f0016e4801c15ddac001a08075fb0072b8809a08005178b1cf4800608038c9016938802caa8b80019e94759404ea08087cb000870800810256000240801c4b0030b880280802a4f02635880300802a6d0024a880140ec8c0000c0d2a48001c08092870011108074a685a8005e2d72fc0096080dd9b000420802a,
  0x8010c101b540801e080178d0010bc80260800c77001c48814823f808033608001852f987480540804f0900036c801408001b700d2a48040080312109f4bc805c180fc4001608001c11068a8807404daa000360808215002b9c80480dce8c004e0801afb115108800c0805f9500187080307b1070003a081a4fd0000b48008077bac00840801d2119eac480786a1d6400a0080e1fd0047f480d208014b70040b081162c03d4003c09f4f4004602bb00008c0802c3900b3f8802e093fb400060802eb1043080804a0801073001f3481203c318400ba080048b014d688072026794001608033b900ac9880180804bbf00c318800622974c010e08000ef36ab9080060d005c003ccbb434005c78ebc400480805fa1002464818a080005908002f905c731005001e070041e0230c4000c091dc4014a50ba2800ec04f510004608000c50122dc80262e6498005e,
  0x2ed0e8001aa4b85c0028cc0f2400480d72d4002012440c00040847a6b000114803c21b9f40048371d9c004408068d70011d480ca2304d800e0516a1800540804f3f00094080ca08070ed0003fc803e080260b0062b080e808006f76c28e0804e08036530700d4823a2b6770000208008db1e326c809a0807a11008d48802c08003f101afc0802a080e339006514815436daac00680806b95006f14804208006fb11ffb080c6080002f0b890480128456c0000a08000e508001f707e6e50048080509f00d04480800801877041c6c8118080094d9f6c6c80cc080518f0160d4825e0800c73064398830608010bb0156cc800e080010d06d6d080280822111000ae0800c021c7800200800c6102d788803c08000d32791908006d87a24002e0814ea500022880140800e8f01a1408006380644002a080b495000d608024080188f0084988052080044500ddf4800e0b7309100000880cc027d400018094ff00028,
  0x9613f4000408232c00260801583004150805202bb3c00420a4e680024084bae5000120802410600800ae8324040018026934000208acf690000288004849d8000081b2f50002e0800d8d3c3b34801a7410a000542b79a80052080e3570004ec80fc0855ca50000fc83e40804c070055bc82760355f802c6031864001043349400360801a6b0009f08020080a1ad000190803602458c005a0800cbb0016f080280fa2600014be1e88005a081d7c00280dcaf40026080134f03f938805a082be6d0000bc801e020ed80010c29e68000c080ed5500078080080a4cb00016080a22f000384804e42f0a8002c08ecbf9000010800c080074b0aca98800a080277701832480260801a2d013f588016057c0c00ce08155d50023508252082901100019480d0034a4c006c030cb4000208004c1080080f004391033008005bf04ff9081b4,
  0x4a17c00480805597001c24807e1e95b0003629186c0006081a20d000208802a08df0a500002c800a080060d014df08032090ab4000a0491e80012746364003608001c901f2d880380803805002af8802a1edc4c006a0800065080022d1d3f7101c808e680024208207cd00022480100928d40014b2badc002208007510b80508060080022306a71081c408a26a30000c88028080004304369881100803cd10207688034083f77f0000908102162abc004e08004a95626b080120803b5f0024e480e67305400036080061721439c80fa0ad3a0006e44531c002a0800191011bd080060803901000bcc803c08138cd001f7c80040801a87000aa480500393d4004208000df08007db015b81000c0801543002db8827c494c90049e0800425005bcc8052080096b0723908012153eac00621d49380060902cc8001008007730599e8809808005d1003148806a0ca944003e38ef780012,
  0x8045ef0038c88012080047f02a5bc800a080cf79001860800c2797680042080063d10478480180800fa7004d7c8042080135d000f90805a080202d04c404800611b1d0001e08203d1000bdc805a60fa20006818bf3001600800641002a30801829f76000320a7014008808009f700495c8036bf1b4000a808002f503c390806e0802b970c257c81e001fd2c037c01f224001a081663f000c08801eaaa67c004e080280d010730805e0809acf00b66480120800049080033d034351002a080048b005acc80bc08003f116dc44805207f5000014083b5af000098802808040eb0070988006341ea4002405fb8c001a08000710800527022601001604940400801cf9940076080a8370019f880543ba6c0009608012bf192ffc810e08000970c81a8801a080085300d09c807804c474002408064f70005e4822020ef14022208000c713b8288168080650b00082881643e50d0000c6cb4f8001e,
  0x394fe80090080313900062880b2c3e31c003c3f0e94002a08062d500067880200a47f33000008804e08000974e1e64800a08108a70033d880420231fc002a080009d0d9da08018080b327005bb080380800dfd068b00826408015b50bcb788364080071313f2908018080364f005ac0801e08025970021248152619fa000702779800008080b56700017080123a40bc0018084c8d100007c80be080048b7f22a08006080c905005514809608003b30d135880620501640040080011b08001b703f1a500440da8f400700815a9100051c800604293001040806b57001cd8800408019c70016e08038080045d0033b08052080004f27962480b40800e0904a93480aa1669d000220803c0100c7a48050080035f021f4c864e4b8db000be45bf94002c35916400160800fa100273080180b382000420804283008664806e1bcd40006411ffe80026080429100310c80123671f800542cabe000e4,
  0x8008bf0aba448014aba22c00340828a1100092480181925c4001a080112d10b26080360814615000374808a193b200058b3c6d000180802e3f03fe408038080048bb60e90803068e510042406e628000e080204d0012dc8060080a64002a10d6c8000439e0d0008cc78ab800a60ceacc006e080028108004d500e8d1005e082112d00009c80540800329080033b007645003608072190029a080a808016f7006bd0834a0c483df00000480120804ea100093880160808233001e0c80140201c4002408006fb025b1c804809e2411000014800a080004fa19a78801e03852c005a084b92300007880300803c5300bf28802c022ed000280800cbb009a2080500801af300d780831c0812a01000b5880e00805ddd009788806608012df0a21648018496334001048fa2c009008000bf080019103054d00baa0e5b8009e0b8a54700000480f60800fa701db108202080305b05d4a480c60277e0000e080465d0008148126,
  0x64b34002e0469080008081fda50015f8804c639c60003608019511ed644801a0801529023fc0803407eb58000e0800ad900cc14804208e2aab000028801c084d65d00018080a20607d40054080035914e02c806284b290000c080165503cf588058153a9801040800e95175f0080be08003350ae594811608008330089f8803a08000f108002a107bc8500320802b8d000980817e0f0ce4003c0db6b4000c0a07aa500000c80080801d5301e7e4807c08000fb080017f0147850038080009d0345948046080062300b6d080d21aca0c00b659b1600238041af000e620137c004e3856e8002808016d902a2e8808c1f1fe0000c08029bf048f088018253058002e0802e330349a4811c139d8c003ab6e5f000b00802329002d1080b808000e5055380836202359400100800a210890c4803c8f1bf4003c630aa4002601f2a0004204fce400601d9c740004,
  0x80813b000414804a0b1dd0011408082d5000ba8807e082e0c1000574801e08012fd0483708010080001d35d8108002080d513000eb4800a080120d4b41888062077ccc010ebe8688000a0801ecb001554801408045f503d34c801202dda8010e2ff504002e63ce4000ae0800d2d0189e4811c0800821001b748214080029300f1d481ca08048f70472f0808e31edec00900805f1100048c803608001990633788026240284001e08001cf0b5cc0801e0800e3522699c80821b198002d008000890800101040921006808040f703295080f6083f9af00049c80340c4e9c0050080892d000434800ac68ad8005a080364d002e74801a0803ad5001a208004081f16f00037880bc53426000760800829001cec801408045c702ab8c807e0800751017870818a04476c01ec080032905256c80720afec0001a0816b1f000a6480660803fcd0178c080606209000018080047f04379080780807c1900026080840801fe70fd8e883ba,
  0x801393000fc0806208005ad019dfc805208007731e90a8800c046d40003002e92000440835c9300011880720801db700284c83587d6f04001e15d6c8004a0edd240006080016f013498804e083f1c300005c80340823065000dd480140800a9f005654801c049734002408069df00582c80a87c6d4c00260800ab51cfca0804e0c79b570000048042081e887001480808a081f7c007809c19c005202eb18009c4b1fe0017008000610520c080c4056f8801a4080062b0532b081400802b9902c990801c08007ed0601988002113e6c00249fb2940070083e78f00009c80622d61a8002208008510a8b34801a080018db7c230802801c980005a080067900369c806810bdc400be02f28001b80e3050004e08051f70026ec804e083c7310002a8801e081d527000dac80b41dcc0c0124048d4401b608000430bb0808186071bec008a080510b006de0801e,
  0x1f513c00587e5b8c0050073364001008010730210cc8014082b049000394801e8478b800240286a0001808007370fb210800a090020d00002480ce9d75c0002e07b87c0032080002b0c0800807284b9ec00282d5b5c00420800c110e52188030ab77b800569b7bec001008047990004748134080260b00400c80ba27b9c000f60809247001c0c81f8070dbc0028061ee404e2081c62d001970810e0801391007d84803008027370014fc80160803d97019c98800610da9c001e08173330005a08008495d10006408014a1011988801e01dc3400182a542400060a1df0005c08013430061a880580801bd9043c98802c03df100028081718b000900806008020470024c0800c080007129bb48801edbe034001804f014000608003b9031290801e249a8c00080802ccb07d14480e8a3b6b402600801a210c1b4481427bf5700048,
  0x800359018c04805217f2b0003e08ed301000044805811d9b400804e9544001c080cb9f0001d480600800ce304d58c80320488d8001e088bacb0000ac80a0081273300042c80900c2acc017c09c3f400ca080048104218083c811753002280800bfb3e9c20806408159110023288030080163d0fc5b8802a0805ae500aadc8002080083306e4e08046db8cdc006e0802d43000c88800c08edc1d000020802e08002a501d6dc80020239c000dc06b0b8003c02f6d0002608005fb01895c808e0801b6b05251880204fa0c800065a3b240058080051761692c801408d9f4004c0800d1f87c0fc802c09c829b00001c804c0803871011acc808a14ecc804bc14c9d0036c080022d009fd8804a08009ef0690348018089c9bf000074802a4edb8000169f7b9c001403a0dc001208005d500647880d603d614002c42f7f400160334c80002092b64000c,
  0x8438c1000058803a0800101023754809266f3200174615058003a080074f01959c802c080023908002f500dc55008e08036350010508018082d8d500006080240843547000108800608017f3043bfc808608001f3008540801008128a1001c20803c81ae48004e2e182c021e4c8d3002200800107378c9080060800053080049d054ead003e08006fd032eb8800c7e173000108b4d9000080801c330011c0806a080022d5df0e4801a0800823a73cf880360801127017bdc8010031434007208250630001c8803206a8a40030081d8e70002248028191754006605fc280014080033548164080760800ac1005c4c800201cdf000a601b864010808000c502b614801e0c56b801a4080b4770005d0801a080c64f00510480160800779026b5080380809557008fe08318a2c65000b8ab21000074043a0801180800107080028d05cf59013408001fd0a778080ba0c122c00760801b7300b160800609f018d00000c8020,
  0x8039cd009e48803a0800d21688c2c80200801aff0017fc80220d5960001202061c0020024b0c016c02aaa4000e08005950f26f880340b93a000380800443071e30803608004ff2d4c6c801008000a30b115c815c0819fbb0002dc801e0800bb900b67080de05312403328037b0011208085e10010d4808c2b7f2c004e0800bb7001bf8801803e128001801a938006022ba880012080d39700182c802a080061797f76080221afae40054080480b01a0dc808425a1b40288080116300294c8020084122d0004cc8006089c2bf00005080584cfda0000c080035908db588072124a3400440804f0900f0bc825e0801357008560803608003d700731c800c080064d007bec802e885540008c08026810087288096278d64000a080074500d728806c08018ad0562b0800e08009c7bd553c8028080491f03003c80427c0aa00014b174f8006a25e6540044080220f001f0c8372,
  0x3a3374006c0806283002eec8014088577500009480220800337017f288006112e9c008608184150012e0802a0803feb000d24801008173e30001a48062080052f007658803c04c3d0001008001a31005f080ec7b4648015c215e40033408c4e71000018803e080201b030b7480543c37c400043da8d4003608003050894c0800c034a88000e01b49c00182664a4008a0800a999f7298808e58dc7c004e080cd67000a5081381a21a0027c085f3bd000048806e08005f30185b4800cca4cd400460801ebb0027d880541a6e80004e0801e25075444807e680b08003e080042d06d40c80400a26f6300000c80441584a40048096d4c006c5d6a5400e4126164000a08001cf09312080c808002410121108036080737f0016fc819e080907300038882f80800f6b009a6882540800647007810800a08021f10008f4801208007f79fa36880620527ec000a08001bb0f30c08014,
  0x33ee1c00460ff558000c0800883098d008012967efc00780800df3039a5c81a00800d2103c4b4801216ba1800060803745007d24803435217c002a08021b302ebc080c801e4f000340804a89004668800e2aaba40004080812f001e6c80121800005080004f751381006c08002e3488bf881560830ebd00012c85220b1f4801a008005c90d3ce88016080e749006f3c803c08004a902d48c80620479f000167bf6fc00020800e1d01b820800602b2640090080076d00fa6c802ea98918000e085c80d000284800a0ab46800060806bbd0006cc80b608f76e500001080c008001c1029530807201f2a400544976ec011808004ff03243c804208770e9000030816408010f300146880c40808df50104a0815210803400ca0800fb3006b5880146e4ec000644878a8005a0b1d8c002004c28c002a0a9730006c080450500b6988012080010108001370ad0d50478081d34100075c8024,
  0x98af4b00000c801a056cd80018038708006a0800f0d1755e480b408000a308001333244750032086a5c10000b8802e080048102ccf480e6080010f080029504939103d2080909b00028c803408038cf00396c80120291c000680a6df0007e16ecdc00100802ce30bbf8c8054080100f1089e480920800ddb0137f88144717b8001748a2cf801da51bb6c002e080013d0ee638801e08013af006054800c0815fd300015c801a080094f134e00802208198eb00018c801208000b502eab880020864837000044801008156c7000ccc80060802d4d005a18804e0800a2101c71c80fc080005305f964809e1bb4b803e4026ab00162083c68f000194801e02a730003a080017b080027701746d007a080016702a2c880341af700005441074800365ffebc006208008db4f8c388022080481d000774802c0859cfb000124805408003b316cd5482da0800503022890803c660018007a081bc770003648010080036d080037701278d004a0800a63001d908036,
  0xb936a0000808007ed3881f080520800985692a2480740803d1900131c801e0800b3f2183a88084d65c40001807bbf0001806c820003c0806c5f000598804c0802be700099080380802359004f60802a0824ecf0002b48082c945a803e008001a5018b48800408002ab98d9c08164080014b08001e7046329001c01efc000740863f350000388118081f6f90000a882cc08008ad381bf080360476a4001008015b534521c802c083c85d0000748052080b2bd00016880320af8d4003c341d04000408575cf0002c4804e081b1550003d8801a081719d00019480b84d9304001407214c0016083534d000390801e08041e7000e1c80ae0658c8004a01d9140250086b64b0000fc809c092acc0036080127d02b2608054080ae9b004f688020080202701713881740800d010015b082fa0295e40094049a6400e4080306700c59480440ade9c0022136c20000803cd70001c08050ef009258801e,
  0x8011d70010488070083266f000048803208016f700167c805402de1400f608010f1001d8084980800e6b01a450804e0801511006ca482d6023c6800300800f6b01203880640805bc90016e08080080295d01b9e0801c01c6c800060a371c00869c7130009a0801d71001ddc80122f6d18009608007db06d68c800e08002ab13d6f0801e38875c00460d33c80024080fceb0005a08030080316106e580802408165050027488012081cac3000c24801e0801ec102a3a8800207008400401665b4002408016250239ac80cc3e8644000208dfb2300005080ee05da2c000e02ceb80016080ce4d0063e48402080013719363880120801d9f0a7e44802a0a5c30000808d740001e07732c0082080adc300018080de88f4dc0356080158f06d4c880dc0800d8500e0a080440e8fd8003408005650734708026026c9c0024080a49b0054bc80100821bd50002ac801e08001c103bb808030,
  0x60b800022e0801181022edc809c3e74f400d60435c0036c08036d1006528801e0a7c45b00000c8026aeb420003c080033700c628800cb5e35000780801073268960801008002c508002f90189c100120f79d4006823e5f40114080015d012a948172080105100dbc0804801f95000020801381014bb4800c025514000a0802c0f01710080aa08006d961efbc806a0802065094818804e94d4e400ea090ddaf00001882cc02d0b0002a36667c0030088e4cb0000a480640800a970089ac80ce081dc410004a8807c0800047261fc084700800199011320800a08008bf00699c8006080077903da40805a08242b7000b04800e080071f04f430807608000830800137076cbd000c0801b3100194480120800be90aa658802a0832c5f000174800e080096b072ce8800c0816c87000140803c0ec5b80016080055d0121bc802608030c70018b08064092ce8001e08051790004ec801e08013570011d08012080c27700027c801a04fca80030,
  0x80022d46f0c88194080008908a32080dc0800427db064884be6f344c000a08003370ab55880180378180020080048108005bf005369001801adb8004c03f1e0003201e994002208028d50040c8809c0800b890026408060194880001460231800160bbd7c0006206b20003ca14948007a0801d89001c3481d4323be4000a08003fb3f682880140801e4d000c50802208009c700348c8050081a08d0008bc807e711550005e17ca24004eb1bfe8000e0800337011a8c80941cc404003e0800397034ee881180d27c8010240edbc00ba080065b080067f0047d1049e7989fc0036080041b007b78801208219230002f480145bc61c0016080003527a590800e4e0cbc007045f9fc00a808007c90f893480145979ec0018082e60f0001ac800c080056508fcec806c2f863400480800a750760f4803008051350126bc804c080034703d704806608006bb0b37188014,
  0x8012b5002394800608026cb00d560801815fc3000120e5ac40036099ba000300803e2f012f008012080a7bf000e4c801e08000a345d9e0802c097be8000606b6fc008201f338001208000ad08000bf0574d5002008093ef001c848028089e8910000b4809608024bb02e06883541d775000c60804fbb02583c80e40f13a400387fabe4001e07ae100088080139d02b7a08108329a30000e0246c400640fbdb400d4080016f04971481243b6ae4010a0800167080025103cb0900060800c6113055c8022080011928fea8813808068ed001248804a0802eeb005734800608ce039000028801e08051df0002bc803002b5ec005e080025f03ff3080800803df3048e908084080398b011c7880d2052de40066a80b98009c0a424000de08000c5080023b12453500340800b9968fc4c801e080e423000f60804e08000bf429054808c140b6c000c080127301493c800a0800f6b005400806c0273d80030,
  0x4e15400280c0c6c002a0808609006f60800609a0ec002a15da40007a6b0bc4000408742510000e480560800517007b8882981c5f18039001dcb800360ab33c0096029eb000140804273040918800401bc0000420800b57001fbc800605a4b0003c081f97b000168804a08002693685fc8042080bd0d00122081120800e9b0077f480300800eb70328a4805001e2240030c0092c00461c4df000e6d378040046080107306b328800e0723640024535bec000a080042d0e5b00800e04e4ac0060080076d00788c801208002e708004a901760100240800083b44e0883b4099a2e70000108330080413500a930801e0802681000a0c809c08001bb011ee48028275a0c00240222cc000c08001372570048038082c23f00069480960313f0004202cd74000a08002dd237b5880a8080307905f928803c15ad70003c0807b4f000c788012602fac0084,
  0x3e40000840808f4b006b288038080ece90005c8809402016000c205bc5402ec0803ba5033144817608001a304d948818605dd84022008100c100015c812e03061000220867e2f00002480560800e3b00c580800a0fecf400020a91ab5000008801c08251e700087080480811563000120800c0242b8005608015050014b48048267cf40006081807d000940808e08073f300e40c803e024f98005810dbc800867922d4001c065034004808006c500219c801a08b3e67000050801c0454f8001e080028d01d72480060800449368550801a076d5400160fa4d0013e0804d650056f480c8080589700d08483d60800a67011bc880a2032a24004a0800d6906998080b808014210055b0802091dab00004b48718002c080059f021ad0801c0816e05000618800808014e70299988024d9eb20023aaa89cc01440801e4f00a2d4803c080155f00248c804c08087a10002648008,
  0x954ac005e08001c9080040f00ccc100184ed230005611a7f400940800b9b22872c80200800c9d07864c801c3c015c007a0801ec5015b9080223709d4003808003050764d4802e08001c108001cd0918c100780803a5b025ad08066082c66f00005480123be7a0000c08053fb0179b880080800d1f1cf958807608009d901d4b480740719a4004c269ae4012009f733500000c800e09e5471000010804c4d0ef8000c0807a150003c080480802b3d0005d080d418fb980018200c78000a08014d514b134801a080030132243081320800de70013c4808a280000725c108818ca33d8001a4080138109e038819608021850b502c80fe08055c90008b081480ee68000c87fa81000520805a5b0002f4806e611810000408000e908002ab0600d900180802e5b0539b88002080cef500016c8022080002b08000710a3d71003606e43c002a08000c509573080860800d8d00c7cc805405dc7400242debe40016080030101fc988084,
  0x16256000768997b4022a02b220048008239110006a0801e15ce8c001c1c96a4002005da6400280800107010c148036080e01d004cb080200804b25000d7080180804c7f00a4c08006080041b011fe48018b64b5c018c834ba400f008002830f7724800a0aac58004ec25f5c00560f5e30004c08001c909a30880080b8ca8002e0800a670331d480427c34b8000c08003f5006b1080560800869005024805210007cd007bc0811addc70c01500815c0d0001bc8092081a3050007b8805aa34d4c0276080ab5b000ba8806a08000c50fadac80de145338004435773000129c8fe40106080010f1a9be0805a0801c2705481c800808261b90006ac80040e4a8c0042080e7170028b0804250772c005607a620001e080038f311014800408029d70d955480d20800e2f00d1288044065b7001e0080594d0016908204080178d001438804608009770098f484d0,
  0x2e5e9c006408002d70080f481501b2d3c001226a3c0001a080038f018064803608005ab2230a0800a071c4c002a08003cbd5bf28802c08003f520cfe0805408001a300bc78801c05dc000224080446f044ba880d608d44400ce0205900034080008b08000c1314c29003e079024000c16c83401141725dc0472715d58002c083ca990001f0800c08001f30bb58880060268f4002a0358e800b40818a9d001d90803408044a5000c78808a05027400089d114c004608004a3014c58805a08003d100f74480900800a490018cc80720801d3f0ed72080b0080045507900080583260d000f6077004004208000474ae56080a80801b3711ceb080320896cf50000c48030088d74005408005d11f2cec804e080259700fae88028081e39b0003a8802408000fb08001d30549f1000608001610b33dc80240800c5b002184801208db211000018803e0e3ecc0066322cd00096080067f0242248012,
  0xc5cf18001e0ab4840016080059302bb008008081695b000350801e0cbf1c9000004800a02e9e0009608034c9022e5480120835c770000f0804a06ae7c00d8080121f008804802a0803e0501ed1880100800ffb146868802a1cf944014c14638c0076031ec0000c08000170800035bb6f090026080170f09955c8348080009d023dd48102081a981000c888036080227500182c822c5e7eec01760a86b8001c080ad5f0005a0804404dcf800220800161080059900ed550012080065307deb0815e080032b00664480ae08020c3002ea880cc080078b0541c080040800ad900a548801ea3f9d400387e16e4003456976c001208000e51f5c008006080059541ee9c81fa3d4000000c0800a9f003308803a080011b036a74813eb208d800420808207008f7c80080cdc4c0034080a10f00026480b02422b402bc080153d35352c80c203b8a0000a0800a3d00498c802408012732a867c806608009d90038e88056,
  0x1161ec001e5f5a00000408016b5002ad8805a080847701308c800e0803c9700f728806006428802163289fc0010470f9400e4085eb850001d48026242638008a430e640022033e1000840800c5f0212b88008485f9800342956b00030245df0007e301cec002a08012cd01f68080a2080075500510c814008125c02d0080b0fb00be5481420802875021f18805408121e1000c90803608002ab27a5cc80080ec3240030080521900237480281728e40006021f78002411a99000180803067006840806c08024f5042df881f2080028709f72c802a0810601000930803e081620700199c800a1eed600026080109304ac8480580800dff282a4480960803235000f7880f003dba8004403149000de08001cd00c1ac803c072e0c00180801b7f001ae4801e0802e570a69d080b808066cd01b9008522080006508000670364a500560804fbb0019d0800c08a989b0000288048,
  0x25224005421ee140014080aee900085480582c9f0400f8081735700026c80d6080008b071bc880d808003c700e08880e6031a2400840801c271b4e34807008000bf08004a302294500f809642a900001c800a080d991001b00801e0377f40002080a1410032c0803053e220006c08b129f00002880540269e0001208008690c45448030063fec0004065dfc0036080019900ea48804a074cb4067208007eb07efd0801608001df011064801809d59a300000c8006042b28001a080830b0006a4803a04ec60003608005cf07df7c8026080614b000ed8809a1345440050068144003a06e5e0001e061dc4000823954c007c75bea4004a08061cd011b588046080b2ff002f04809608026dd00f390807808aaeb1000060807e0802fdd00db5480180fdbfc0020393f140016080b5bb0001f880200226b8002436a4c00052080118d000ef4800807213c0168,
  0x4b6f40004080a83b00195c80721085e8002003a4a80046080043f007a94800e0801ae302a790800608002f50f1f7c802808000e3011bd4802a08000d30c65a0800c0808c2700817880ba0800101080038f0168b5006e0821f3b00011880b897ed6802480800209019138825e0806b5700088c8096082735b000d1081860804219000584810e0800907454d4881680b0fa8000a0cda7c00060234d8003e080111509d7a4806a080020b0a9338800c08164c30011d08020080008b3364f0802e0807a05001ac4806008001b104737c805408002ef03e19c80321c79c8002a01cc6402be08005110ed808801c085c2730001e08036115e840024080ecf50005dc800c0f5784001e080230b0c65b8804e11b23c00440808f69006c1c80540cca34002e08000492e08f0800c05f6b8003c080277709bbe08020617ea00222056b3c013003974401885b0774001e0ecc30016c4ed278002a,
  0x1f5ad400020800fbb001810801e0821617000c44803a0800883005ee0802a0801b41098f94806c0802b9700246c803879042400c42e0be4003e0801df5000880801cb64798008408517db0000c080d40800bf518b60880760756b4005009574c03c61f2580013c08011393bb7b88342082e0a30000cc80060ef6e80008080467f01afd8801608044fb000cfc8086080024b0251f0800c0a0118000c080009714f800800a0802b8d00072c80a806e334000c080cac30083c4805002d27400120801607001040809a08000bf08000d30b5f5d003208692e3000158801c0800f9508e0b0800602e4c400200800511bb45cc80360801a6b0bf69880760823cf50001d480563e4ce00022080e7050013a4803c08b165f00002480ec0ffd94016e04753002ce0327b400ce04ca080118080052f084678802c0800ce300239082400800287021eb081f0080401b00045080240800851011418800e89896c0024,
  0x8008bf002b4c81980bf444004ed9f2b0046e08004d5025874804e08027c10023388034080067f0115b0800608005993373a4803c08003970f030c802aba75d8000603ea3c0074081e45500154480360800c5f0060088022032c4c003005aec400440800833198814801e0bcd1000ac8eac88003608022b7001e848042080035b01f6f8802a081924700018c802408001d3013464801a48df88000a058ddc00ec03d2d400160800eef4e3f0081ca08001cd0f620c81c6080243d01ede080968c69340008080f08f00012480420800a7f2192e08006080a1fb0011848036080904f00a22880160209040008023cfc0004d4e32c00b608025bd002c98802408018850b2cf0803a08055a9005a2480ae080060d00966080609f62a0053608002b308b51480160822f8b0004988044082b1d7000200804e0358cc007c08000df080026901251d002c0fbb24005e0826fb700028880380e62e8000a,
  0x7c65c001e0800685014f40801208037df01523480540817fdd0024e4802c081557d0006c4801e5b33a0001e08401710002d48028024a5c003e37c0a8002a4ae4d40012719da000580329d0008cc3b09800480838681000208800408136210001808008424db0006c096489100002880120fb44c00700806a670004ec803e8dae6800d019354800c22cdf640060027c0400760be4b800de21a4940446626800009a03afa4007404623401141c3964001608001a303bf70802a08667cf0000548036028290001e080059f002eec80180800be910632c808408265850010748026080170f000bf08028080c4b70009c0808c0800679034b38802408a26000fa080004903324c80721e208800442b8400002aa30b8c004823350400060800493004510800a0819841001374803008f00a900006c806e14d2c00222,
  0x80038f048cd880fe0d123c014e7e9840001a08007ed2c6fd4804e02f930000a0c2ebc002a5e38d80056080c401003f5c80b20815529002fe880200801795163c588022670e2400242327c40048084c1830002c4812001ea8c00360800f0d00a6508014080950500027880060bdac40016080127d1620f0801a5d2be4008808001f70cc29480fea9c0700034085eb4700016885ee08006bb1b5d9c80c80809ce300064c805a0a39a3700000880520231cc004a13a350005836ae60007834b3f0004e870bf400a408009ef0a573c803c21dd5400429569b0002809f240004a084f8fb00003480640806221000e7c807e080157d006108800c080042d2c4bd080080801273145b40801e076e9400de08025270e0848801608004eb45839480300e76840008114c5c004008001cf11997c81be08047050014f083a0cdc5f0039c085effd000138801e,
  0x50b2403a208f628100002080cc0802807001628829a08001fd013d3c80a8c9337400160800cf13184c88012518cc400481b5c640006080887b0018d8803208ebf010000148040306b9400361b53b800140fb320005202db7c01a6080077902ab5080c0080017526bb10802808024f7000ae080380800e7100bd1080160800df344a2f4802408211a90006e48018081564f000954802404748400560b4178000a2c2b0c0090c57edc008c7e3adc00660ad0c002020801a03017e2c82b8ba6d8c014c0800ec312999480280801c450a04dc8066023268001408002bd08003df01e431005e03fb64005c1f160c0016a220d0006e03aec4006a0801f0f061320802c0848aff000058802e08004a9d5f18c801a01a908010002aa0800720804d41000c9c800e02c698002e0f31a401a00800773be8d7c816808004d55aae74806613dc000094,
  0x20540003c0813b2b000608804616b03c037408000b308000e30eac150282080065509d0d08016080263b000dec80300a2f6c000208047fb018bc080160803f3b0144b4803808001af080025f00a0dd00120800773001f0080243481280064080546100fe7080060804fd9006e64802a0800d0f001ad0805a0812247001254817c0808a23004d9c80ac0813b1d001d1c801a49b8a80022080135d0086ac803008304c005c021c940046157170018023bfb002a80816ec5002560806a3fa074023425ba74004208004c1be52a080aa08009550017e4807208015bb270568808408015b503ce608058d46cd0006e080917b003064807cd6f4f4007408cd89700001c805e08001f3228bb8805008612ef000058803c0804f6d0003a0804c08d0a9b000018802c15b950001c14b518003272d51c000c08bb0d300004c805a0807991000538800c0804be5001030805408004d5018058802204aba4007808005290145d48098,
  0x3f49ac0474147d9c045635a880002806993000360808eab001d1c80140528d400346b8df4003c1815e40030080002b6ed9fc802008048ef02872c80040801ecb06195c8092080050004e9f73640010068e74002a0802479011b2080a811c1900006048174005408003f50050948002080903700d77880460800683023604803e0229300052080023b00ad648026685720003a0931d40018082140f0000e4803854cd9c00120a8e20b000008804608003590358ec804a0800a7b24f0e88168028a48003c1829c0061e080e56700050c80a2080006510ff4081a4080014b080026b05a489003a0b154c000608000a3a7236880180800dab2ee5588024080015d080028d01c081003208007cd007d5c801c0800445027924800c066054001e08055b70054f0800672432c003c0800b23003cb4800c08121a5002e148024080037703534c81a008095390008bc805e8676900038,
  0x58074004808014e3028cd480540875c77000144805608001190151c08004080074b4117c8800e080023367e98c80061c6310000405989800660800be90aa40c80143bb1140064080043f025d4c8014080087100ac3c804c08024dd00891c800805ab74005e08000f1080017f1b56410080399f40007c08402550000a8802608034bb053b64800608010af002ab0800a1e0e64003c080025108002f90097bd00c0891c3c00bcc5282c000c080429d000cbc838e159618024c0800593090a2080ea08659f300006c809c0864423000054800c08013df1d4ffc800e0943b99000020806084ca6000ea08006550062a480180800db706de1c802e1af1c0004a08263b900074c8024080016708001910b9e65001c202974002a08002d700d2d8803609de80d00000c8002080b38700048880220800b5d414054803c0cc08400ce1c511000040800985001c3880620828793000674800c2df1b4003c15fcec00600cec0c0030,
  0x80015113783880181e1c3800740800059dc5d70801808019ed0009808088080154306ced08012083fdbb00042c801e08004d50080d080540800c6107f2a8801a22268c000a0801a89012420803e107444005208017d5004e00813e08062fb000744808608000f1436e38808203e9ac001a08005bf0602c08036085d55f0000c484ea08005030c4b00803c0801e4f0009788062080dbb9000154803a03a8f0000e0214dc004c0803bd701bfb481800802e3f015c6c801a926a2800ac080321d01f3b080180a6da000260293cc003c211b9400340219fc008c080068500a6dc801e06bba00036081fe530001848004080060d08cd3c800c05f97c007408125e7000d0c802a0802a6b007228801c08075b50005a08072080112700513c81280bd13c005e298c50004ad9aefc00223410b804a413155003ce01e28400a008026c90a53e480380301240066080142112df88800a,
  0x60e00c00340801159009894800e08e6def000038807c08015290083d0802c04b3580046080010f0b082c80020804549000e18807e081669f002bfc801e080bbb10032f0802a08060e90030a48046080d369003d5080781f79a0009e0854bc01120800fe9020ac081fe67115402840803dc1013214815411b53c008608069b50135f8800c1955b000120806ccb000bd480c61345c000302749a0000601f214007c08045bb0015fc800608003f5191070803208001fd017cbc803a08005e71568b8801e0906cc002a166c9800720284dc0036baee08000608084f10001bc800635d780003203002c001e081188100016080100396c0000e080076100c3ac8108080f2ff0065b4802471eb940028080061100857480b40a0c7400503b16ec010e3d011806a0080e8a500052881100800665772438800a0803995000aa4801a0800d8d002e108018080080f0adb00801c,
  0x54cf8c003608059ed019da8804608007cd2dd6bc8278202bbc00240a6ff4005e9357a800324ec16c00a875a9fc001c08000ad1334f480180806a750002c480060801c4509d620803c08017bf060f1880f8082e45900017883aedba81c0210c579dc006a080051500bfe88012085632d00024c8042080017b00f9c0805608008c3ddabec801c0800fa70054b4801a0802acd0006e880be080076106c6b4806808063c50007cc80940645b4005a080187f02ee00801408040a3014de881cc080025f37adc0800e0842ce90004b48028080044300fa74801a08006ad04cae0800a34ec840008047da4000408084410002348006084671b000048809204dcb400126a0d2000465b67dc001208001010800647010591003003b550016808083e9002c408212080421f00169c814208000ef022b7880fc45f72000a202e974023606a6d0001c08001b100fc48819a019edc000608347630000688036,
  0x803afd0255fc8014081449d000bfc8004c3ddc401940800133080016f00eb2502b243a2a00060128920013208001512de80c80b48dbee4000407b3b40060080020902a1448024ae5e5c000c08004b153301c800c080023b0f4b0c80441d0f5c00820205980080080030104e9f882260800959007ecc80b60801c090015b08048080006b2a2800807608030a302fe44801a3e9ba000880800a2100a830807e080003d06e58c809001a76c0024080058faf1bbc806606a7a000120801d350229d4808408006fd00b5d4813ec36c48006808004b11c961880040800427d084e0800e0800af3004174820e01fae800d21dadec001875f18c0020080d72700019c801e081d5e50006e8801c9b9be0001e44d00c003806d99c000c080169f005ce485b608005290032d080e642170c006a027c3000020a43e4000a081d8bd000258801879ea080014c979600036,
  0x80b3cb00874c80120819517001c88808a4160a4002820db7c006e080052f1c4d28800405d6c000120800b7b001d94801208b6a97000078807a0f043c0034bf0dcc00d208008831977788012080c8d5008cac806c086c39100003c80501443bc0022080040900ca3880241ad15000c60800fd10043ec80b4365f7c02180251bc038e0800083068f7082720800709003a0c802a1061c8002a0cac9400a6080ffa90055c880022eba0c001c080091d24edfc803608b28fd000030806208c084001e080143b003530801e0d33cc00100347dc005040f3b40048080061728391c800c025ad4002808004433c13a4804274e3f80024464bb0002c0802903017b48807c08011fb0a0200804408035710012e8841808074e70007688006113b44001e119100001e080077302a624803208244f30000e080540909f7500003880040c2df000140a5ad80016,
  0xba4140026179908009c083aa8f000070809008137530003d080be0802405001c1480d4077efc00c608025b1000b0085140801d99004e18800c05c94001080800ce504e150806801fba00052080032b006aa4803e080083f1af9c0800a0a015f900000c8012cd9b78005c01c150006c080d6610004d8804e0812943000b74800c08057470005b48036027cc8005e08025d9009d8c80380c70917000004807608014bd049bc08026080b03f000cbc805a0818d8b001540802808218690000f080a20271740078080493d0015e48128081d8a5000e2c805458426c002e019ff8006601da240062abfea800ac080002b08001f33cf001013e08028130058ec864a0800d2b50c9f08018026bc0000a080ade7000684801a0b6df800060e7164000a9e893800063977f4003c0ca40400980dda44001008050fb019be4802408020a1008f04803205a068005408007bb0a31908042,
  0x9bc10c026608001750108f8805e080298f02490c800208043570003988016080bf93005ea4802a0803a03000978809e04e2ec000a03970800f8544778001c2b470000180800e210047d080200236b0004e77c2cc00061e73b8000c04f8d0000c08219fb00008880240800a390376708118c585c0006608004e106c2dc803608004bd08004fd003439003211a6f4003c08003b300aad48136068940018608002b34d7fb485d0080df13003c0c806231c630000c247858005803991800180802da100448880060dc97400860803ab7002cc080120805fa1003874801208086a5014758801806c208002e2514e4000c080004304569c806c858324001e0802e0109dbc0803c485058003e0826d670000ec80940803b2105445c80140800481246544801e080017544aac0801808015c1000b5080100800301007710807208032990064bc804a2f2958001e2976d40034,
  0x80a44d000ba8800c28bdd0025208330c0034d38a7400080800edb0452bc8006024de800ee08001cd020c7c803e0668b001c008018a700909080480800175072c00800e0e2c7c015a08004ff02f130819a2be91400cc087c1cf000134810008128d500167480621a6fe0011e03185400380b78faf0000048022080035b007950808615091c000a025e3000140800aed0061188094080022d0fdd4082100800ae51bc8a0809808001070243b08028c51de0002a080811900c2648056080307d02e8a081ae0803ee10003cc800ead6ed802f8080004f0800067089ef900480dfff8002c02467000221a01b40020082cee70001dc80d80803cd1003034803614a89000cc09872800400801d4b000a68805a54c7ec005c14221c007c0801247007d948282147f30004a0803b2d004a5c80060ea2900028024cc0005a0801a8901287c80962f0ee002ee,
  0x29454003c08003130c3954803608000a731009880ae1466340092027cf8003c083b8390000e0800a0d5654006608012b9137b80800208005650059fc801c08002b30323ac804408000df0800359017435005a04f9d80096198c7c0096080155f05b390811208004e10e646c809208241a9000c688240886c1800dc08026530030f0826a08011f503c534805a0800d2101207880f808007bb23f6188018154e5800040801105442080803c0801e0100fcd8801a2ecec4005e08007c95fd948802067a408004e0c5a679000004800a033168004254e3340008080406d00e9ec806a182640000e08002e72b4a04811a2617f004720870fc009c080570b00c00c800e080050b003c3880a808471910002f8804e0801f0f002d7c800a0807897000978803c1a91c000e0230600002e080038b03ef4c8006080c853000be8802c6943c0002208117a9002004804e080041903ab60801801e1b00044,
  0x13318c004008012531f194c800c811d34003c0dd25c0026b27fc0003c1afb4800540800e710099a0813c0800c9101b0d881ee080194500406c812c01c5c401fc067b9c0008080a89700273480366e67800028080dbaf000bd0801e0802a6d00321c807a080e983000b00801002b7a0003c3ef058008c02cc90000cd3f468033c08011270044c080308615e000660802fdb00c79c80040804c550006b48018085b2c70000fc807e080003b117120801204599c002460867c008408006df13db5c80e6b68d2000b2da132403361000029080003b141bd10054083fa99000108800e0802329079dcc8048080018500fdac802208007d3002b08800e2cca1400a00804d8d00444c812804df84003020ab44000608024cb001a60800a0800463111bf4804808002a115ec948020890a64006c080006b0226b480fa444990017c0800b93030e088048080019100ba388016,
  0x82e967000a5c802c03f404000a080062b0448208012083b4b300003c800c08518cf00006c80140644e4004608002b300615080240800b11085158807808c057d0000188036080160f0486b48032019fa8008408003d10800755005261003c0800f25021128801208036d100045480700801ec7000c9c801803485400743c55f40030080d50b000574808e090a50006e5c6e3c00dc5d97d400140800ce5002da48738080363700428c804e81008800040802ccf01b1808006080296909798c8012152e50002a080090500891c8008ac9b640028ae01d4000c08007c94dd4ec80086e131400240802e5b00a24c80360c5b400016080d8ad0015cc806e04ba78000c083be330000e0800608100f1002c5c800c61a56c00b408037f3004cf4812a18edc00014080130700a64880401ecdf8000806a298000a08001b124057c8012133dd000aa025f84028608a74f500003080aa,
  0x16e978004e080d5fb0029ac8048038cac00020810805005228802481fad000601fce10007e0802f750006a482f8080004f080028d15aaf501f408016390d564c84aa08085a900c0b8800a0801ddb02b074803c08004072baf7c80140803dbb0053cc803c04e3dc0010a818e4000233d138000608008710db67c8022080823f0009788060b1baa80024067260007e08005290a47cc800809eec40054032674010c0800053080009577388d002c0813d0b00257c8088570abc0036080003d03a8008096081740100048c800e14c128000a01d76c002a08019a300843080029866cc000c3ef2cc005e02fcb80024080232f00aa7080060811389000e4c80540800a490021e480b40b42ac0072080bcb70006f0812c454998060e08005cf01a0d48010050844003208039b300a5f8802402ac10007208030e500826c8058d8fbdc005a0925fc900004880b0081239d00231880be,
  0xc05d0005a04cd4c005a08008bd0092b884f40f05e000cac62a3c009004d3940032083a2650003c8801e0619e4001e0804291040730801e89d1ac003c5708bc005e083ffbf00006080fe080b827001424800a0802ba3000930801e08045a3002a0c801e080016100e868806c08005ab8b25408026d0d5640010356034002c7bd0fc00063bf2f0003c2c6f98003c0810d1b0018808054093a8a900003882a4080609d001f5080560239ec00540828f8100007480464e0510004203ab9c052208016eb0d4e9880180804c150004088014031a9000280805cbd000fc0805a080008b08000c16e388d00328568c8009c0804fdb02a970801c1c6de800200812fc1000418806a041eec003e30e818000c08023590125f0801008028db000a508066083419f0000e4800203e1a00004744be8002008002410131c8805a01bf440090479bac002e,
  0x800b6f902a6880820466a4000805c2640022a30b00005a13f97400b60f58a0003a5b511402947b962401ca08004c79c31f081120813feb0004bc8032080b39b0006f8801c0800ad919f0b0803008001990e0b5080a40803e57000818801808029690028a880ac26dcc0001808012b5007410813a0533440052080006d08000e38522590020080202d004388806c08055ed000460802a11c1bc004c0807fb5008e2c800c08004eb03d2848002080062308ad28800c020840000a03df440026080020900a8a081ec0806b11003358848c0800293011db082200ad790000c0b3a1800263ac51c002a0821d3f0004a88024080201b00857080340800db701e0d88024251100002a092e08900003c800c15060c00200806863001624805828d79c0062273ee000e80807f790008108078080eb0900156080121e3f84000e086d2000240800f17001ec8803c01c2a00118,
  0x80001f1025648036084fc190000908012081b9790000b480c00800aab001f4481e210a2a8004008005fb0a37e8811a01ea8c002c08103f90052b48118717504011608000b502eb40801008000651bcde0800208c01ab000014800c080749b007264808e03c1c8002c062e90013c02c95800a43fb4d0010e3b3c1400a008013d5012c0c804223b230005409093e1000048807a081cf0f0000dc801e4814a800661335dc035408caec00642d29c400240788ac003001f6a4005007b1f4000409a51ff00000c80060800a3d007b00804884c150015804da40004e08174c500067482dc1a5a1400060eaa60000a08003d1005dfc80360e1de000060807a57000a8c80c01106c4000601fc3800780950751000018800c080165512ffc080e60801675000d0c800408001f707091480440b7a41d00000480280802c870018b480967b9f480008,
  0x8000972fa24c806c109cec005a080041b3db2b8801808006ad7d6718800c08007f70bc5508008162640005a58d254004c094177900000c80a20800bcb1111b080b408000a706f4c8802608002a10106b4820a048d780030058e3800d20c67e4003407e2ac003674901000240800e1704fb7880680686a8000446e3f00054471bb800f808099cd000c58804e069e1400880852e910000548012021258004438e78000828ae6340050080e1c1000424827a032fe800500809e510002488004b2a040003c0805ffb0008b8806608006d300468c8002080645d00cea880e2080100f13062c81ce08000c7256f988032080c3850009c480ac08007bb4d2ee4810a06fb4800343278a0003210a7d4000408098810001d4803c08098c300024c80260429d000f0080c509006250822208016af00ffbc80f602822000600cb7a0001612dadc009c,
  0x88e72300003c80c808004ff18022c8066080060d00fe6880340377a00114080032b00e448806c166fe000a408027b9004838806008019b1011038802a08043f9005dac803a08087a90010b0800e08b2ab30000448016add7c800080802b97000ea880700828a570001f8803c081297d0004e081d402a9480138dbb688009c0800a7b00861080084ca0c0001e89071c000c078a3c00a208006a10427a8810c05e65000f808008ef04e1a081440800a1f00821881e608001d301d0848036080637700026080120803d75017e94800a0800713019578803e33de44017a0803c710011088030318e08000602ae240010204fcc008a082f8090003d8805c08001992a7a60804081f36000b408006f114b0c8803c076800009608006c512666c803608011a5005358800e0800e350074b4804c0874440158080259f001b0481fe0806fa30014d8805208003773841ec801e0800dcd00181880120338040030,
  0x161010004208016f9000cb4800c080ef630019148012080543b00165080180801fbb069cc0802a0803923054aa4804a080017f01a828801e9417dc000a08035ef003738800c080a4ef005190803008134ff000210805619de7c0010080004f08000fb030e1d00260b622800160801e250322bc81580c51bc003a9844f8000c080184300fbd0804208006fb05af3c8018034bcc00e60806b23001bb085d008024430010d0802803ff6000140570b8002e080155f126834800c0e95d400a277f7c00006080040705a144804808047a500675c800e080007108b7788076080178d002fdc800608016690073b0804815f180001408011e71edb8881240800f07001710816a290dac0036305bf000840800259080037300dd1900162a38c400120ce3880008bc25b800400bd7f8000c0804c0701323080540c69d8000c08003552c2950802c080ca73000128803a766b9c029c081a73b0003ac8154,
  0xa6728c005a080060d283098802a08102bf00177c801e124e4800385c247800480800409033658800c047110003a08078a100191480507362d40022080179b029898804408001eb01ebf080820801327003dbc808c06796401b6082dc4f0000c881bc080295d003350843208010c1000f2c8034080436901fa04806e0807f3d0004888004080010108004fd02736100368b54a4002063ca54003608045c7001bc8804c0800a6701c6b08020024f500006080060d48e974808815e7cc003002445c005008165b90022e48012a97db0000a0806a7b0004ec803008388b70002dc805409894c002608003d778d0e8800a02970c009808004630365d480340801f99001044808a035f2801220651c401860d2fb800283a2018049a0801387010874803a04050000aa0800209010e1c800a10f788000608000e5021c24805a08012b90c05b880aa083aa4b0001c4801c0808cf300e514810e,
  0x80fe57000244802810000b502fae4800e0a25000004080ed1f001878806e08023e300077c80041b4d1c003e059098002808002a108002bd00ffa9002c080c64f001b50802a75812c009a0805705006d08803284ec7400220800097075b408056080a3ff002434809c08003053eef5480b408035b702d26c8244cef70c00260a1aa0028602c78402c6138da80006068ac40004086d3c00123612f0000208037c9008e9c8036080004308002bd1fae61003c0808d5b003118807805f288002808005270098b8802410ec600024080d34b000168801e0363e4008a0800977003e88800c0e4b10004808069b300036080e6086cd2d00004c80788a456400c608005b300638881546bdc30006808002390111a081f213846c02c20800755003eb8804a0805fd50007548160080bb91007e3c80125b2a80000c3a069800a4108da00034080010108005cf0108d9000e0648040088,
  0x80335b020aac8028080da1d000174801a08004eb0aca6080100812ea5001800802cac661800e20821505000084808cb4fa34001c0800b57002c9480207b4d6c002e080bafd0065b8800e080835100499c806c521bac03be1787e8013408010690470208040080044926826082420801ec10079f4800a147738004a0801163000e8c802208034ff066e10827c080004905b1b880560802e2d002b34803408000df0de024801208054df00690080960242ac0072082dd00032080112d0018a48022081cd290000d8803808005570082d8808a05626400245d99ec001ec8ad40007c080143b01b7f881b80806f9d0094b8801e08008f900eef480ee2045400002080089f0270dc802e08660d700006081b0080585b009600840a2550ec007c5c0c3400480802ce300ea9c8044080988700fd648016080007108000e302049100180801979000d8080801b598000280813b0b0023d08008080446f00e920804e0806781000644800c,
  0x8003e5b8b5348038089f6c001c0dc86c002008025cf001dec801608009e3003d08804808025f7002cb8800edd10f40040097bb400140808f530002a4809408019970f6054800208008a500ce988046080c51d00027c803203f5c8002a3c96d400780800185068b4c80042233d4003e0800b89021e30802a080d867001ccc807e05b52000100815edb00060080120800ae700879c80420800dc9001bd88066085ffc500003c80320801843193b38800a159474008a109b0000a408004cd0031a8801c0800443080051b00348100200290c000420508c400461a5650008c0802e190385e880541447d000701d1b1000120803dbb00267c84a406e67c03961503a8000e18fea4000609ba39d000010804202b274001008003293ab27c800c08018b300228c8002080b377000770806c0800d55018418805808006c500b478804a03ccec0024080006508000b504bc95002ab4df88005a,
  0x1730c401fe0800f25479850803208000e903cd1c8010080116900605481e8083344300013480064eb4b0003c0864e310000588040080038f2d45a880060851e330000e480260800c7300130080341248a800c60a9df400020802cb3009248823abfa5b40082259a7000500800fbb007190801201c0e400d28a618800520819d27000d4480260db728001003df3800aa08026ad018c4c8040081abe1000bdc82181c04cc002a08131cb00014080d0c75de0003c08021f5000fd881dc09cf1001301343100002832a5c005e1323f000563cd8a4003a0804531000ab0801e02ff4c003e080013d022448804003859800140806bdb017350802e08001610ca83c807ab2970000a21f1644000a80cfe800d213e8c40012080783d0011a080382b3490028c05e3f800201066a805e2605abc0010080129700a0bc803c,
  0x803dab001464800e080406d007ed08040080030508003b30085b1004a2c90b4009c0806d7b0015ec81740fe68c005a08004a304d1e8802a080037713257481920801fb500085081140c3668001c02efb0004a1dfd5c000a0ab708005a0807b350027cc8012080014b080060701d0110008082a3c10000e080100801367001140801208798400420800209012828804a08029690013f4805806d8e401ce1954f8029c0b7980007607ff8c001e0d7748000606cfb400440d63640010083c1510005c4800c080003b080059f0447b50018080010d08001fd0182dd001a080322903d79880b808015c1001ae8803008016f90019f8825a15e4f401180801c2b024c9c8164cc9c6400120de47800420358fc0022080463300c9c08056177f4400361531d8004808031c70045888030023d28011831d178001a08005fb067cc4801c080713300306c8038080039708004450058dd0016080690b00f78080ea,
  0x80006b080017508d3c5001e89de380138080c829000e08864208032b7083aec81000803a1300189c803c02871c00140803f6702c27c8046083958d00025880085ab828004208aeb6500001c803a0853767000300808c0a3af3b0000088028080042d46e0a880420800e9501af1c8168027144003808e57c00060840faf0000c8803c080214103c9b0800a08045af001374800c0802881006f24803208007c90145c080600801aab0eae008088076b9002f60800059080025132fe050256080001f08001b10b3cb9005008002cf1114a880220d506c0012656730000881ed4000720db2bc01d2080017b08003370405d9021c08000e301c98080260800a67004724800608662bd00017880780815eb3000f98801c69390000840286f8001204c3d40066a0ed380014186ee0004049a9a0005c080028769359880040800ad90353a0801a090e84003a0800d13001c08846e662fac000208036cd004a18804e08034d300112c8058,
  0x81570300099080385000002d174f0c00a088406100003c8026080110b020920801608006df0244148014052f1c000c02e30c001c0800dcd001554800c080854b0077f480fc08002c5486564803c080010d08003ad02382d000816baf40058080254b0f5604800c854d6c0006080082306ff30803e6b5e2c000a6b2b00009e0805e7500285480461cdd7800780802ff5000af880d405e42000ae080144d163c24805a08001cf02a7d0803608012293502ac8024080b80f00031c804c028dac001808277f300018c80600da3f4007814337c00360d8678062a08c173f000084825408056e70024bc8004069cb4007e20aa68005c08002333037c0802208009a30c2364801808001fd03edcc801826319c0008035cb4007061eeac003e099c9e1000010806a0800313080065500acbd005c1d0bc4007e081b8bf000088801608547b700021c802c081b52f001634803c0800e2f227c4480100804ed10162248014,
  0x80265302ea8880620800305036d1c80220801e13016a708018083ce9f000240804203b6ac000844d49c003a117d08002a080018508002e705f8ed00060818c9b0000d8802c022d000082080040f3838a480060cbf100036032e14000c1900a40056080002f05c6c0803c79911800b80849ded000048805408012b90017d08050060ad000400ab210002603f4e4001608027b3007c0880740f2a1001ba0800b7b00594c8140080006508002f506f4dd02880604c402ca033db8000a31feb400620806fe30017c08004de18d800e65e3c6c016808017f300569c802e080018d08005db0102c1004e0804f19000c248006082d7bd000108804a08027b90811f4801008012b300b94c801e08187490000a8800608722e100003c803c080006d0438b480660808153006318802ac960b40132080360701bc608014369188003644caac007c08002f5119b7481ee080016f22bef882b820d508022c,
  0x51758800481ffec801380800d85005498813608044d703a4c48008024b6c000c0800a99948f948010069954003e1f8cb80040291a68001e08099cd005ed4800607bc000032463dcc000a082b17b000618801e0801d0909153c800e080d32b0006d08046080050b7e75e480060809c6700043880968da02c00ea9bdc4800aac333d401a2080009508000df11d301021e7a5d6c01d206e0a00078080440b001d108054b61438008a08038dd002dfc80620380900066bd4fe4001c080052f02dfb4803208028030007a8803a20a7d400860808a5f001cd8809c0812d6f001e1080b402da5800be08040db0013148042080001d08000fb0a11190026298ff400a21db9280010080144d009ee880360800fd103d8cc801e026d300026584dac003c08e9f9f00005c84b00eab24022226678800280800bfb7652888042080008301ec9c803c04aab40012,
  0x803217000758800c080058100b6b080341ccb78009e0801b9100478c80e208010a51de1b88126080060d002acc805c08223bd000964802408762c000407377c012c09b664100000c810a08024df004cb883ca0800565007b0c803e6cc17800060802a83075514801ec401500010082808b000210804208007cf0dafac805c9644a400420806f8f0003d080163647dc00140802d6100ca1c81360802fdb001b3080e67e296c005e08031ed012b288018080138b001de88042033fb400c208026810017f08004080017b010b18800608002c50094bc800e0922b2d000040811e0802ce101c35c802c08151330009148006120da0003c21d738005a01d50c000a0800e7120766080568f0cd4003c08011691b3ae480420800259439ec880640802b130069f080809b7e3001860255dc0442113ca000060807a2d00abb4803008023c90007a4803e082847b0006888006082672500053c80a80805b3d0064cc80d2,
  0x91f180012080521f00037c80ac08047e1000594800e08000b308000bf01d181009c08001c10ef0788208080156b01a3b881fe08075b900069c80683f0eec00342c8b8400803ec5b40018080abd7001bec8046080071301aaa8801408004bd05d1a080e8083aed30001b08056080314b00760c8120084b2cf000034813008052ab0003e481e608007db60efe880f008000430605888020789f880048081361300029880060800355a02974803c08066cd002f0c8090080c905008974803cb695b40016a89540000802c8f000d808003773d5c808034080215f019a288048032b38001e080289f00084c8014057e6c00be03a15800c0080044500535881aa34928402760804d8100f348800ea4896c000608001010105408016080039713470c80983c1cdc00b40800655005d7c801e0800407c5c140806c080374901f05881f01359a80054080010d107460802401bc48003e0516bc003608019b1013df08024,
  0x2651400aa0533080060036d180040080f06b000948838c08343e500032080940802c390269b8804826ea580072080017b00f51c80500827d4001808436270002cc800a906060009c01f7b8009c1f86f000083ba3e0018a1106f400320801af3004e6880060801ebb0034cc80600800a9f114f1c802e19f8c0005c02331800fc58429000cc022d3800fc48000028f6a88c04e620a6400102ce794002448f77400540805d1701e024803c725afc01640853c890001cc80ca08065f3012a808102080008908001510a6c5d012e080d16b0001a0801c867c48006e0800dc7010b448004096b640012082a0f70004208006080010f17c93480840800fad01fb6c802c081d453000d4c8328080035f033a8c801a21f370002808030ef005ee0803e229f0c0078081f9b50001f4804607a8c801020800e21007c14810e080f4db0002b880060800071257f7c8032,
  0x26d100004080015b016ab8801808002410659e8800c08000953fbe80803678da64001e089db050000188018083d82b0000a880ba05dce40032080cdf10002b0801608032cb0012fc8086080486d0018b8802e080332f00945c805a0903a80054080204700dce080f690efac01760662480148090378002408ae1000540800233213af88014134ea0002eaecc3c00140341740042630fb800220800d2d00ef9481640816565001fdc80420801ab90401788016083c7010002f482280800d0f00606c847a0800071026778800c080015b1ddb40801206d07400080808ba3007de4800c0802da10053d48036080188f0704d8804c08002b31738b08020194210000c088d7ab0000e880605d49b800b205297400920800e170b525082040a0ca800dc01f1d00032080861700134c8012aa0038005a8cab14000408023e302c454806653aa800074080f04f0005788106,
  0x801fe10233488048080235300ab98801e08000ad0ae244806c1b8794001c66624c000298a78800900801835001d6880400bf95801320800d3d0027cc80d21ba38004520810399001b44803a08097510076c8804808016b5082cf8806c08000490fe7008144080628d000738800279a0e4001c0819a930018e480327f4498001208016150462bc801e0800133042158801208024cd001f6c80180f3074000c080017500d0cc80120aa99800dc080036d04b390801a036044001608000bf080016f01a1310014358b5800040800bfb00e5e08026080013900d0548120432e0c0036088f78024a084802900003c8008ab280c003408004cd0e400c80e409815400140817e7f001eec8016041280003c08000a308095880200800af106c5d8800c2586700096046db400245ac1ac001c1000067cd311c80ce034e88026a03061c005a02386002d00622400138,
  0x38832c001e08052e5026be080e634d7ec00b408153b900018483340802b970185048092027460004c080068305257880380800f95034f58801c65682000a208007451c500c816808004270636b48008082965f0000c48028027fb40066c4e1e0001802e290007e0b10e400c20e93f001ea08005bf00570c80bc08013df122e1c804211ae20008e08000a717d23480300829651000b34802078f104001e0800d55473b28801c08030bf0a563080540802a55007248801a1df06c006a080017f023f4080560f7a6c006c080049d008ac480040800283562be48006085970b000048803e0805e130088cc804004ab7400b0083a1ff00006480a0089a81300003c82761be9a00086080332b07967c81a815fdbc00140d5bcc0028ba8afc0192538d8800e04e2588019608006f700263480a805f5d40002080638001e0802bcd01070c808e08021c1140c108044,
  0x800b8902c86c80300817645000f94802a08000b535cca880400826f8d000318808a08003b31f9f44808c0820e0d0001b480060824b6f0006a0802e0f45fc00f807c2c400600806c590012448046096a6802728d12ac00c6080179f00f818818c0886f6900010082340c61280174126d900004464838001e080051b136b3c802a65e0c8002a0818cb90001bc803c146f64004e0801445016350801408019930674f8800a02a6840014087ff2700017c80360835ecf000560801c080102b001788804e08000c7030d2c804804bc0c008c051044017e01a7d80252080032905ea648138a506540068082100d00034c8058249b1c0002051410019608014a10202ec800808030b9000544804008015f730c72c8038080154103fca48028028c14002a0800013187e008008887650004808006d3aa186080340800b5702db288008629dc800960824abb00008c81d408257bd001094807c,
  0x2f004036e08006fd051590802a0803feb00d67c8010080871d002f7c80020801de1045808807808069830004d880480803367017b18806c0800071ad4260801c080085d0ea378801408080e10008808018080974300199080462e4ff4002a0ea7b0008cdbbab8006408001332bbf90806008001a5014910802a141594003c01a31c00021a41000010080094950d2a0803c080013d093918803005e66801380800dc71b1368809e035cec00240801d35086e64803a0810dff0001208060a36f20008408002590234d883783b5f98000e0a22d40094080179b001194803e0806bef0007b8806a0801c8b00e46c84801d2dc4000e0d43380036080193101509480460c0840002008000e36fe00080040802849004968800e0b510c00409780b4008a080112d0228a8802a08001010112d480144de1d4005208086cf01147880260c5eb4002a0805bfd00054880720814491000d04800c,
  0x803ff1000540818e08112b70002ec801c08011390038f4803c080762d0030fc800802fc2c02d40800655005f7c801259d46800260801af31f03dc808e0805e07005190802c085753300023880be084475b00033c8054040c5c00484352c4000e08017f5000b9880426071240046081d00300070880a4080100f019c1081780729c0000c9e72e80080083c4801bc089efab000070820468c248007c15ae30003c3eb9c800301553e801a4180870002408001a5101b3880d26b003401b801adac00460813d0b0015d88020254e28003008310c7000688801608001675811b4804808000e3080022316d0050014a74e7400105710a4007a04cc7000d0088800d0001508038080038b67a90080100800199354c60802c08000ad08002a1094479000a23354400b48ae16c006e2e8b300078049f4000100800853022ce0808a69921c01a60803079001f40839a,
  0x80220f04de0480125732d800d808023d500777880280beb4800060800301017cdc804a083c4870000b88088291288004e08009495750ac802450fc4c000e0805a29000c988022194334002a08007cd7ef7b08030076cb0008c01d93801500801afb000cb8818a08009eb001f8c821208011ef001600803c08030d700855880060ebd2c00ac031e0c0008127c0400700801e8909987c800851b0ec001002345400c2080470f02848083c608009590ae50c801816a09c000a08016cf1497f0803803e140001208612c000a0801b730aa7d8801e080d04f00015c8038081732d0001ac8016080485b018c90805a0802795002f1c804e1f6fe00066080001d080006514e3450012858570006808001c100f4a08058a7fa300096080244300b1e4803e0a3ea990000088016080083301182c80120804bbb0182e880424e12fc000c080199900281480687a4c74004cd9f8b401da,
  0x3b81801184a60b8007e0829c29000c9c8182075fe800420858f6900008c81d4083cedb00004c805e0ef31000de08008db00207c803c08089ff009324800e6de82000100800e2720a90080180541b0002c20b2b8008a0807f8d00184c80520800047080010d0ba0c1006e083283d0002248012080cc1d00974080280d8270001e08056e701890c815c0804be500a9a481881a6044008a0803833000868800c0843a0f000140810ecb8cfc000a47d6f0006608000c7030f3c809864e1e4004c0800acf29d9fc82a8080058f0031248030aee4a400220cef58003008005cb1da768800c1f15b00002114484005408899c000417fcf4004e080166901f2c0811a4b6ccc000c07307402d808018df04f2ac800a0804e05005310807a702e54002e372c60003ea6ae0c026a196e50001e08003fb01186482bc507ef4004a0800a7b0105388006,
  0x806b8700788c8036aa3d08001808057a90028e88028080ab5b0013688090080025900982880a208012731243ec81b66dab08011a15af7400500aa3e400040809bbd0010ec80aa08016d900e3388016080026503d11c80361329c0001e081dab3000b1c804a08000ad08000b3019071003c2e716800040800f5903f2708006080568d0043a480a47584f4002808019b5001d948242087d39500011880a00806c05000e88805008fbaa100002880120801d71002254805a080785900737080066b612c00c630596800300ec7e805d007e058000a0801da50021e480200817ae9000514803c3c90c400160800cf108c700800c12175800060801591032e74800c01e864004208001993b2740802408009250019388024080013702f2b0801e08039410016bc801e1054c8000809368800240800313021fe0806a080051700747c828e08011d1092bb0800e08084f70002ec80880800fd923ae94805a236d300044,
  0x8000c108005cb039ff100bc08043c700320882dcde190002a40551b80012cd218c00067d2158005653ef94004602751000da08003a100b04480181a9c9c00821294c800140800f070089c0804c62da38000208003df81662c80521b36000026029414000a080018d01f8608134085f2430000f88100d51ff80074020170000a0826b2b0004ec80180806ebd0003e4801808007d304461c80060829b31000090802c08da933000038800408047b101df70806c0aeee80026028c4c0084080002b4340cc81fc080422f00e15481580812b11000754804c030924035c080079f0358348178080229f0b8b2480080d331c009c081207900011c80160a0fc8000c0800dbd1ece108002082a575000b44801008089110008ac806608004cd007f2080080f8b10002836df80002c0447b8000408018372911e080240a64b800322f53fc01a208029bf0bbd1082f6,
  0x8000e90dbba0801803f030004a1212c4002e080016f013f808060164f4000080396d0001e957344006608008e9002eb880220d87740008346ccc00d2033bb0006c080164f00336884c6080002f4eff6c80248619cc005c081556f0033a4801c0b8224000e283da8006a0802627002d9c814408053b9030b0483480891e4000c196d040062107d70000c07e7b80012080127100383c802808003a12a414c80120a1b80005a080ffa700021c80620801741278de8801e549e8c0010bd695400920800ec30205a880184521b800280801f9702bc38801aa1cffc003a080028d796020802a0fae9c00e00827bbd0002148010080010102f6ac8002c93aa8003008026050264f8805a035714002a080827b000340802a7b1bc4001208046d5041ba880300805777020dc8804808001b10892b88198022ad800340800a8598c9408048,
  0x80002f0bf44880a40800e5d243980804e086604700017c808ed4515800a2080d745000b94801a0800a93004510801e9f6b5400040e6f1c002c08000c708c72c802e085a97d000228805608013ff09cb44807808017b9036cf4819e080006703658081c808522f7000230800408035dd03424880620804d1b022f7c800a08256ab000150803002ad50000c0800481135eb8801acadf74006653d7e8003608002b3d55074807250c518000c1f9c30001c0b4be800965963c400180818757001efc80800800ac1108074803c0800b2d6db5b4803a123330005c01c2280016267144002608000ef080012501838102e60801675018bac81c88db49c003c0801b47013e9c80ce080149f002150801c27e5c800240812733000330802a4c6a94003e080079f004cc08042064c9c0004081401100138c83184ee394005a0800101174f90806208134ff002344805a5e1cd8000c0220400010,
  0x8002b3005f0c80580800f6b01854c8050080130d116bc4800a0860ba70000f0802a05676c005005aa0400421da8480028080a5c50001f8806008074ab004c08809008015c100f948810a0802e5700299c823a1b4fa00286080079d0232bc803608003970555d880065f957400a208005ad0048488048080002b091908801808000290ab49880020802abb00481c808208001c104cef0800203c3c4015c02cd1c0016c962b800120f69b400123005a0007a080103f417b5c80d20800209087028800a080a021004d94801408001bb0216ec800a39a0f8002c080c9bf000620801008011c30012c0800c08000e910b6188042080035b12c8dc81fe0815dbd0000d88050789008007e861cac001031e0fc00900857a6900009c801410c76c012a173d90002015bbd000be05412c021228b97000940b5b48000cc4a9d001e808015f701412080460801a3f02a2f48006,
  0x11ce7000ea080413b00169c84560806a3700193080ba0802ac5003c8c8030085f4e500023c803408640c001e080002b08000b30902b9000ea92ab400a803e2fc006c48f9040016080243d086118804208047c30019ec8038182d34000a08015d7037800800608e410700003c803201ced00040080aa59004770802408006bb1cd298806e082243f0000dc800a38263800b408201b3001590805c0885da70000b8804c080175d1c50608042283104001e08001af05ca608042080050b024dec804808207170002f4801e080a8370006f0800808005adb3a100805e08546400180803e81003204801808005090052d480300805e2d00585c80722123a0005408017b3038bc880680dd5a800760803b2d0500648174027ef40246bfd43804400805a85001c28802406d400006606f874000a080664d0036608002080080502215c804c08001eb080031301289500486797c40020057ba4004208184130002f0819e,
  0x80014b080041b01a63900280394c8006805a44800340b7a20008c0800095048008801e08377e3000064808e08099490070b0800cb4cd380168c56148002c092b539000010809008030ef0657b080461dbcec005a0800fb51a6f10870802c34000f6080314b0093fc8014080335b000d54800c0805d6d0003ac808408006f12302fc800608003130b380080b4020018005a0800e2f01c5ec801614b9c8001218e61c00020800ed5012610801894f22000400801e17068b2080020803d91000e9c80463d77f0004808000c70246c0801a24502400060800f7f00698080727ebbc4002a088888000a217a64004e0800b65032568805018d7f8000a0806037000504800e28ddf8004221448c00060892280030080276b000fe88042229d8c01c82dd9cc011e080014b2dd098800c04fe30000c26e6c800240800133027330802cb3d4d80024,
  0x8011ab314dbc804c08c04c002c1232b400a2080156b00143080d6b5fe8400320811fd10003a08312032d4c01140501a4000a02508004680811a4f0010b0800e0810b7d0052f4812cb0f3fc000678e270001e8b7b0c0028080009d08001a502082d000643e4380042060054000c54a83c005608004498eb770801601d6dc000208012311467a0803412f4c80014080018d080020900c371006012c050001601f494008c1229bc003ad481b8001e0805fbd0036248048080c1490005c480fc0e31e4004a21de40006a0812b6b0000fc83144a78fc00d0080096b0205448374632174004c08007c30845948084080065b1ccc8c8012080006d91606880320608ec00460818d5b000348800c04869000240801655094398800e080cc9b007bdc800608000970a760080466e28fc000244b15000760805ea500126c80920dfae0003c,
  0x8000430ccc1080700817f83000c30804a045044006c133f34008208004a9429cc08050102b200028080085d010cb080c00800061080006b5a71d1059608796750000348162082ca0000409bd29700001880aa0809cd70091e4802e0808f69000978801a182714005e080160f0146588006088c14300008480500800905004474801c3e95ec000601dc2800180e8848008008011d70020088034349e90006671bf5c00080800cc702b6fc800a080023300f0c0803e0801e8900528480820800053080011bb103c100120802cb30203c48074080046308b0fc809abd378000020819ec00cc28886c009018feec01d237e4e0002a0f24cc01ec26ba040312065610001a0a81ac0060081c987001cfc808a09131800101cc27800360806b950007d480d80825f3d00027c80080806b7500eaf480105a28a4007a8157680046080002f08002330b48ad000801eaf40054,
  0x3a16c004c080026900d6bc8038378bd400241edf84009ac2c118000802b588002a7b7d540006099f98000408012df002e20806c080443b0172f880de08006df02fe148024080042509a25480142d0f8c000a08000e9080061101231900360810e7f000c3c8014030e0c00468cb3f800aa7527dc00100804eaf001554800256eb7000ba08007c9015c7480de05848000b808001cf4de35084d62aff4c040e08008ad0369e8802a0800fe916e664801008004bd462564807459b484000a2960b80024080065300de30801808511af000060800e03c56c0018cde8b40010357aa4002a080010708001df19866100a208065710015b4801e09d5600056082b1ad00005c802a0800a3100172080160801a7b0078fc807a57ce00006c56da5800480807385006cf880ccd4bf0000100800a6703456080060800f2500c59480300800355244134801e085675f0000a88014,
  0x80071393b1d8802008009d92c12d880a62ec4ac001a08c22a3000038800a082693300006c8050239d4c0046102918002666e20400480598fc009608085eb004670805a01d17c001c01e1440098080009522b61c80d01855a4009801a95c01da02bc100052080049d00899480e60800ddb1cb6a0849c080183b028848805a14904c005c18bbb400300800161023c448022080076d40b768804e07f97400da0800b7b78fa78800a01c764005c04625c00ee0808785008160800808006fd335f30800a6a452c00420804ee90012a88074080008902c290800407c008001e02b2e401020807a65009378808c080259d00101080160802335014bec806e6b96c8006c0801d69000d90802a3b894c01b47c815c0200699ddc0154080275305a0cc829608d9e8900004081a201dba4001296d8180026089324000a804678000e,
  0xa7478008c08003550053b0804e20afbc000423f6c40018080013d0b3964801a080712100d768802408033b9001540869008002bd0442a0807808002230800949006b31001801e980007e080099b022ed48078150f2c000a08004ff0f6180805a19fc44000c08016f91664f48002bb0570005a09bf840006108f1000180800095146b40801c08002690800397008fb9001a0854f19000164802e080145900112880ea0800aab010884803608036350495a880a20e960400242d9e34000c992cc40020020e6c00640810bf500018c824e020a500136086defd0001448464086410b00023c8016356010002a0800923010e6c8014030194001c075954002c55a92c0004048564005013ec04006408033a104f584800e08001cd02f0488046075534003c04b0e40024080016f1da21c80840600cc00020d1b60001c01cae800540800eef0b19c08024,
  0xe960c00160214b000740803daf0020f880f4080268f02d12081be083a7cf0002bc8082bc53e000de14c2bc000802f65c001e02f2d8001c08002e38cd4e080680800241044950804e058e44011a080002b0ba280808406873801a4080037301add0801243d0cc001c080051712c30c802c0a7654003a5d2a180060575cb8002001d6c801e009b75800300d96d8001e0800551221b84801e1608d000280224a0002a0801c55002274807205c02800080bee28000a09149400426558c00036937fa402fa60f420045008419450000c08036080be27002cac800c080055d00897c801a08272c5000de8808e0800cf727b844803e231890000a080157d00c3fc80f608002f909fab0800808016e10c20e0805a01b5cc00060801d21001760802e0801c9905715c802608085fd000358806008000df19d968813208000d308001150646cd0016,
  0x30d9a400660800b11004b78801e0800a6f57abfc802008000c7023c14805a09df7800ba3b422400ac08024c50716c485d208006fd019ca88046080dac9005ba4802a9c58f8003e0803055005d8c807e08037d500073080300805a1f00d5d080420800d8b0a89ec80060820155000a0080040800aed002358801216a5ec001a5bbce000fc08007f700dc28817208000ad080017f05ae4d001468a5ec001612ced0007a298a5c004e0800fa303dbe0803a08006ad01e8ac802a08006230a0908801a15a0ac005ec3a1e8005c08006650b9c9080280301e0002c571628000c41f5f000340d5be801c815ef5803180800043080011b06169900120800e5919ef6c80140eb084003c080010f080044301c98500187eaa3c0214051924030802cf9c000c081b72d001e4c801006567c000e2416d8001208004cf016c248016080562f00e7a8801a0dd4340010080091d09435c8044,
  0x8007b5001dc4801e077178003045736800200803b1103e1e88018031d48001e027ab4000666f62000180249b0001c0802d610024a880082f68b800540800043057b008058043d70001208024fb00f1a4808a08382ab0005b8800e08019990a3d148012080074f0e2a1880b408263ad000910802a08342e90005ec80a8080006102c8e4824608001b103e240822e0801fff00472c81986b348c002263ff3001aac8dd4400320817d110010a8804685bcb401863b74e000860804025009b2c8010081316300126c80202d92cc001e080033b037f78801e28fe740022029ad8007808011d7169ae88024080002b05a3c080485873d00012033414003c4d709c00121745700018080224b03cfc0801e9ffa14009208003b3199b20800a08026ad0009848018a36a6400240802ed3044ea4801a08137e7001a60801008000b3080016f08250100988747b0020e,
  0x803c43000d0880060800f17019014800e1969d0002e080161b0ced24806e61604800a208004eb182954800a153780003c16a658004e08001df1d379c8020080233500083c80760800dfd017340805a08044bf00102c815cc23c6400c8597c04014212d2c000322efe14000408004d50e82cc804a080ae4d00c64080341097580062558a9c003408013f90066e483484c827c018e08026ef014d80800c08005a71f0478801e0643ac0046c61ce000a40800d2147cb28800608627350000648034080ae7100114c804408002cf08004fd00c455011a089903d000058806a2b667401140800595a40f9480240801565020b5c80303b1504001a08475cd0002f080600806d39007fd0802a080110b3425a480a2217a08009c08001a500c1c0803c08cfb41000028801808033a10051588012169c4c0016080139301ce1880900804d510011b8801808011810b767883ea0888e402ee1afe6801aa,
  0x97a854000641b79000723649ac0064058554005c46b0a400460800029080018d1cb60100805cf900004663e964012e01ab580708080026b00db8880160800d211263548006a6e3f0000c08004c70ca878801804e9480012080018d1fe72c800c07071c001208029d70269b8808c08005f30407b0802a3619cc00d00802c69004f2c802008bbc6300005c80d8acffe40066107ae0003c082c00900015880060817fdd0001fc806a0ac128003021b0e800080800b2300eee880400802285001ae88014081165d002a10819e5ee104000a58c0e00018080015155d370806e0a73540028929bd400120802ae30abea080180fd5900038c6278002a00800bf50e1ac0802ed45104000e080d9510015288070099528005aad6b5c006008005d1040e0c809002192400420800b931923f08066080044f02bddc8042435d800024,
  0x81c93d000158810208015d700b8c4803c05dc14000c18463c003c08433db0004fc8088080321700c12c803c214e3c001a08373b70001c08004082403d000198805c08004a332c80080400802573005b808008087237300007087bc0b0dd2d000008808802bde800420803b9f002d6c801a03c3700034080fa6d001a8880240800bdd00c780801a76ebcc00720802c41000b988034080002b0bf400808c0807a59003458802208019fd128dcc802c0b85dc0006a53f400006135484001208002e301f0708006084996f00007480280800c4111271c81220800f4f015530801c4b8298008a0804339012ffc809608001f3b0d768811c080070903f940809a0b600401c80805b790007148090491f640240218ba40104048fdc002e080489b015978808c0217a000d0080011b080064701a941002c0814329000bc8800a092a0c002a0800233014b808014058f28007e0ec20c000a327cd80026,
  0x8008f9025350802a08108b300141c80322577e8015619e1fc00a6080a5d3005460802008010251457e081847287d8026c08007eb01090082a00801b3b000bc080f608000a308001bb17a71d005208012c14427d08048080984100ba608002361a24000a080055d0cacc8808008001a3046658800a080bdb30001bc80480a1634001408030a306e89c81cc0801b4f043cbc80260839ca30000588052100001199f3b4802c08038050611b48016080136902c3d0800c0a8378005c0a1a200010080026b0882c0800e080769f00c2cc802208142e100306080321678cc0052080062f003a9880fc08016db12b46085dc03dcf800c60816d7b000ce4806203d538001e08008e900342480220b0d48002031dbd800721f3d840052080b68700069080ae0a96d4003608002335561e880320819927000694800603be78000a0800fb50040a4800e56d838000c08000590dd77080540a06225000008801208002b3006ca4801e,
  0x93d5cd00003c80501505a400280800a8b06642c8084267a4400920800eb105948080600802c6900284080d61c734c006e0800a5703a9888088647598001e0801fd30010bc803008024cb004a34803c07098c004239ecd000249c78d8006286a17c028208b8039000080845602497400be0eeba80042cf2e5c0014080022d186c94802208001072f74f8808a0561840008080035b039314804e080009d0e8c18817408159950001408016080251901b3848026022b2800400867a800060815b890003848012253bd80006062ed4003672546000ae08059030017c4800c08002652bc9bc8044180afc0082080059513d82081ca0251d400b408000fb0d2c448292505800002c02def8008280448c00aa327d30003a080154100dee48026080120d3641f080fa43f4dc000c080041b08163c800e10b4d8002808076850189a88024,
  0x30678001808109330005e88038776a880054080006b0327a0801e2c83cc004009e94c009e19f6b8000c080cfcd0001d0824a080021d50fe2c810e080006508001153e3b21001ec1419c002002d79400309f2cec0160080008907cfec82be0801e17005298816a09d0d7300001c800a1000043243ea0802c08027770fcc9880785c3948000408156bf00045081140801871001368804a281ac40006080d7bd002998806008052db017a38800a08000ef00fffc800e0837909000298803435a5700008d4b5e000f40802ec10049f88014195a10008ac46f94002a35e658004201a0fc00549dd70400521e69d80038dccf58066c09df717000010807847aee00028080a9bb0005d0804e0bbfa40006080e1bf0003a8801e08c9640032470a280004080010d0649808042093fcc00e008069c500089c80820f8e38004408003f508c690800a,
  0x8006f14d493c8020080020b0f48ac801e080006b46db00800a08752270000248084082016700066c80a81cadb40014080051b1eca04801621ef40002608fcfeb00001c802a08000e903d4e081360800aab01f7f4802c08005e70048d480180802bfd012574802a03762801026d10e4003408011d101f674801e0e0a9000245eb61800724184c4001a03e21000ae5857fc001082c47c005424e52c000603c1e0004809f3900030080101f1837b0805409b3209000018807401d560001e080b2a900afdc80460809a1b004308802023be0801ec080010d0800329052fc10022789fe4002a08038c50613c8807208001b704c2cc80060a0de8004e2069c4019e0c7da002a0084f9ff0001208242636c7c003c080025700a934800a08008054294508014a5d2b800281000049196c08801e587814001a08007bb0087688006080103d00199480d0081042100309c802a,
  0x80151f00470c80160801a3f1f8330808a1c167c006e09c4c0005e740994003808396a900068c801ed23e68002897c518002c0745d0000c29ae9802fe092dc6900003c80bcd116140016080005908001676374290008096368002e2213f400142018b40046080a793000a68805002399802ec30df2002d80800cb901f8b08082048abc002c09b89400720e3b300004089c8b30000188066080832100039c800e0800067055880806608011a7016fe4800a0800371028320803008000e34f494080320800355209eac804601a010004808000a30549c0808008568f9000040804c09226e3000048803c117f90004470fef8003a0800fa30f8a84802a0800f4f07ed2080020bfeac01e617197001549823f80002080c7cf00023c80dc080001f073b9c8048046c2c001e01bde00018080b6830003f081dc081045d000f8882e208001cd08570c801c,
  0x7dfc1802fe08001b7082bcc810e33b3a000260804f7500f784804618e8c80068080298f04646880460806421000eac800608007eb02ee6080680803f3b02e850800a0fb3dc00260800fb3043fd08070034f50001e33a7dc005c167c9c000a089b4e50000d88024678900000207b1e40030081818100067c803608046d3003cb0800a086263b0000e480541320fc002c080d5c10042d480120801bef0105b8805405b49001500802e7f01c250860608006558f378c81b00815f43000e5c8136082cff50001c880060800c4100ce04801e08002cf127b90800e05b21400220800b7b0bf5508020082550003c044278000a080043f0038f4804a0801675000d90800a8fe97400180800649024ad48018bb6d4c00ce6af1c0000608407110004cc804c0800029080067907f04500142ada8c0052738e7003f008000ef080020b08b0b10044080337f0017c880280801b3b0b806880560800821001eec8108,
  0x8f0b94006a1e79f8029a6884f40152140fb0005e5c6a6c00aa0800269006820807e07819c0022080001308002518356e101381462b00018031080015808217df00007080ee0800a81a22c04808a08019c700b1608006b8ab74008c0f4b3400b808033790237b480780817c6b00270c8014898ebc000c08003f505e57480180801c13097ab4802807e924008c08006110084a480460a0458000e18b68c01080800c830163f483846822bc02d67f2968002e080008b08003470c48cd001a0869c6d00011880223f18b40006087ac8005a081a86900012c800e058468003a0871be50000e480201486dc012c08156bb0005bc805e0dd0a000743148a800b2080089b002dcc80300801e4918c48c806ed779b8001e578794000a080f95f000348803002eed8003608255a100081c8042080108700217880aa03fc4400a60801fbb0007388410,
  0x87b57d000168831e0804f2503813c80ae08004ff4cbb10800808004cd0300208022086500f0001bc80320af1380060080009d034c888066080155f0121f48042077bb8001e2bf2bc001e082f95f000070804202ea8c0042091958d00002880a84d4758001603bfc4000208008ad011348802808187d90000a88050080154300459880062c29ac0036080029305f440800c08217bb000298804c0808563000870805a080062f03e01c800e0b4ec002620806b2d01b90c80449a627401180622ec00da2b79b00058080008b08000e51864e100140a4ba8008244ba3400380436f40054ccf3c403a2b5d4b800ba080075102c89c806c0811da1003ddc800a08000bf01ec4880140800053689810800a08486730000548026084e54b000050800a0801a35003d2c80300827397000d2c80240801a1100170480241ffc5c001440faec00f408002b300dcbc80e0,
]

theorem S0 : RSFrame.seg 52999682000000 52999682997064 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510010410100004414004500104504010414514400510414514504010515515115554515145514515555115554515555554504555515555155555551515545154554555155555555555555515555555555555545155555555145155555555555555555555555555555155555555155155545545555555545555555555555155555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555545555555555555555555555555555555555555555555555545555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999681991808 0x0 D0 7544 = true := by decide +kernel

theorem F : RSFrame.finOK 52999682000000 52999683000000 52999682997064 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510010410100004414004500104504010414514400510414514504010515515115554515145514515555115554515555554504555515555155555551515545154554555155555555555555515555555555555545155555555145155555555555555555555555555555155555555155155545545555555545555555555555155555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555545555555555555555555555555555555555555555555555545555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999682 * 1000000 ≤ n → n < 52999683 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999682000000 52999681991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999682 <= b) (hhi : b < 52999683) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999682 52999683 RSData.cov b hb hlo hhi
