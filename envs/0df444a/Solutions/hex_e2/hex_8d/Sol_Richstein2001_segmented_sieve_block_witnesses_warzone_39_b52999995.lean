-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999995
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:24:15.329283+00:00
-- url     : https://prove2.me/submissions/4d3828d0-c675-4e5e-b221-99c76c4dd66c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999995. Every even n in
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
  0x80f80004008008c300a200801e7b945c002c04c094003a080175d021e5880500801633002198801c31c7a00098100000d08000717a91d1003a0800397005364803e035200018a082064700008480f6089d00002c2212b8004e081eb4003c080c88f0013cc801e083724f0000988058080d5c1001c98800e0837db900011c80360800ad90045a0801630ab9c000208000df08000fb01729100de080a0f300a8dc803c08017e103452c84d82e754400c60be9800056080ac1b0012ec8064304d7c0024353de4001808161d700165c808c3a89ac00fc0a72240030087ae570000bc802808054eb001f44800208c07cd000050800413b318004a08328bd0006ec804c080033700ce34802449283400445c7d54000601bf40000402b848000e0801867000f34805a080094dcb33f8800c378d10001c9cac680044080326b001270801e082c1c00c60f272815e8,
  0x10ecfc003608060d9000c7880020cb0f2500000480467388e8002c145e4000340a85e8000c08047dd00084080a2080219500dbfc806c117ce4001205af0002d8afec5000be3220a4004208000b50789f08008c01e40000c0806d7b000448802e08002e3006b1c802a0802ee70008b8800667f80c0048080c4a50001a48020080758b013a5480104a9364006e1185e000c00801fb50c86e0829e0807ca300038480446ba964010608014590fa5f080fc4cb0480122233ce400a8080b14d0003348052080099b92b920803e080d169002d5c801c08005d5014f7c81be01ca900028084ef31000060800c05098800b60810b790001dc8030080084118fc2c806c0824f29000644800a08056890006f08006080006508001390b076d0068711d7c00d60800fd100d9388188080083316af9880d67db0d4032402958c0002084cfd50003408010080629f000d2081ce080042d03a38c8002,
  0x8005d101a04c803c0801fe100096c80240806c31008fdc8014998ac400400cd5e400bc0800f31016f1c8012080082101d260800408136c700370883c80802da10023c88034049c2002940802cff00e86880020713b4006a0801159005be0801801b1b0000e080dd890003a4802e080580d00b1d880360803bcb01742480388e3934001008053db001554804408039cd00637c801e084f9e70003b8801e080107900d184802e0800e573befe0802403a7280020178a08006c10001c90d31808022bdf78c00360800833003c90800c0808821000ac880720680640042082529b000690804808087c50009c0801e080040f00531c8048080242903123c804e292c08000c0801511008040809c080021d1e4998806e0998a400360808a790011c0804c080624b005e38800e084cbf700007c8028080319107a9dc802608230bf0000b0803402d8280104cc7a000180085d00025203d8a4024c08154510021348058,
  0x80016157e8f8802008030a90683388012c8bc2400a8080006132d99480040800083080072702730d00060801c2d003750800c08000950d4268809c1b1620016a3926b401420800527033438823a0800b1107587c8006023ad8001a24b3cc006c0800e57001f6480ba0d7df801260801c13050a94803a080010f015b5880082b10c800220800da304d8ec801a021280002808010f30524d08200082209100037080040800125060828803c080038f02cc10800808261d70005208016025644005a1187400038028cd0004618ebec00ae080071fb012e880c20225a401ea2acb10001803f1e0003e08084050001e48060080060700337c80280801d751327d482240809b17000544800c08012cd0083cc816c08000a7035b5c800608002ab006bd080620801073002dc4803608002650ca5a0812c0800eb7005a6881c20847f6500007c80a2026cc000460b62d40006985b48003c2000005cd5f308066,
  0x1f8ee4001008005270378e4800671b1d000740e819800160807e61007c2c80080801d8903a084800c08011c3087cc4801608161450018188054753a8000f605e9bc017a08038d702b92080d4080474b00042880040809a57001470813203ba3c046e11dab0002acee88400260800757020bd0804c0801cf30b80c880a408242cb0005b080180800347559000801c08003d1080067f004f3900b608009d90019cc80ba1a5bc8004c202ef000326d337c00042a09e400020800fad02e22080120815e990000ac8022080033d007b7880da08bbfab00001480040420e4013a1d2c2800160efa2400620b99f8004611201400020800647005398810813b658000a02adbc03c608003730054d8807a39838c007806224c00520801e13053cd080328a3ed4008a0806b9f002998801e0323ec0024080a7930033bc8046089fb8d0000a881f40806f0d00076080f4,
  0x45dd4004e080026b56cd1881740801229022b30805a0800e7d0014f4803c0f6dd400ce08006790060f881e427c3c001fe113fc403180804dcf00246c800608005098d196880323275bc0012080008308be80807808043b500605080721af29c003a0801a89087e888008117d780042023174000a08016f707a3d0803cd897c800301c50a8003e08013ff00127480063289300058080014b081480801408001b70e87088042080204d15cf048042080065300a190802872ab00000e083909500007c800a08000650c507080080801d4b006ac08042094f94001e08000716d0000814a2cdbec00ca0ab4c801c4080023b00b17082640828fb50006e882f2a598640006080098f0030d8801a257e340048387eb4001009a9ed500000c805a782400003c64e7f8007ea04d9c003808001df02eff4802a7c8ef800e408037f30028008052080015b00a47c8050,
  0x87ea5b000070802208013570026f4803c0a00e4300000c806208000e90b5e50810205ce0c00f608000e308001a3246a0103d00800eef0010e0811608002f900640482320805c0f00d4d0819a080103d0024f4808e0800529171180800608003df1e6aec800e08015c5003848805a0804ab10384ac804ea5e498006c0800a85003bf0800a0832bd90000e480060960f2500003080360800fb503efac8002080055101996080040786d800080804577011528801c08002f900d8908036080535d00cc0c80080463b4002890d02c00b60800859003f08806c0277c0031e0812bd1000a648424243aec008608047e1023030805408012af004b88802808001e700cd3880660805b6700038480080806845005ca4800a08003a9015ac8802405268000500462a0002209c51c00207186e401360226500030081375300129080020800e750dde3c802808001a501449c801e08000171db5008078080010f0800305078ff1006201af4400360d00600046,
  0x958b3f00000c808008001252d481c808408014bd0038e4808408005510053b48030380bac00885b5a74007e06ba00006808583c30001d08004080022300c0d880421b138c000608eea800360810bb300216c8006083b1ad000420800e084b043000194803c0f91e4000c0801433050bf48054b7256c0040080087144e9bc804a06c84800160800de7006dd480d828df3400a4080152b000cec807c1bc93c073208003293a5e5880080adc98001e12b56c001001e75c0080080118d001c7c8006080357b007040801808129af0000d0800a080351d003cfc807a0834c55000568807c0589b000ce080033d0a134480240802f7d00c4548034080007f08000b3143ae5002608012b9040588802aa11e9c000a027990005008015bb000bb0808e08002d70055a4800608101ff004c68800c0801ad700c6908038705dc00024081e1070001488006033af4008e6d1a9000321241b4007e,
  0x78b170004604b45c000e046a18007008003ad1770d8802c04145000b4080ea890001a8800446e840001e08061f100411c80300800905005334806c40a424002403a4dc006c05f4e4000602c82000aa20113c005419699c027c08004250109fc802e2e4fd000444e13780052080517900d914805a08021850b23b080080805c7701e020800a42701400140800ad967499c804c026754002a081498000c0331200026039364004013b8c4007802bbe40044080118300211c804e83d74001660800a6700e16c815608004bd0088688050124a0801ba0800e2f00141c8152080076d004510801c0802a970145988032085844d00003480160800175028668803e0800d7909929c807608001a34d4ae080086a471000220d70c400740800be9003bcc809608014d500b828814222fac400861c151800461fc1dc0030,
  0x80026b0ba838805a15babc01600235a401d6057758000a080033b2bd5bc801202ffd0001e08018d901e21c80f2080b5a300079080c47d70d8003c429c90002c08013af00bdb8803c2c7f20000a088af7d0000cc801e0800d3f02943080260801459002684804e242038001e080733d00037c80281c7ed4007e083073f00006080140800fd301322880820800b3f00381c80445c2d9c019602e14000140803707000a18801e080312700ae1c826208018b300b718828e0800b230042b480147656bc00520800065051f3081d409b8c8001408005810746608060bbe82000420612dc00d00800a6101ae44800c09528ed00000c800e080163d049f58803608002cf3d4d0480420800d4f004a68809a08070510003e48050127e0400b208008e1256f20809808026650e94508052021a4400d20802f750174d8800e14e46c002a0609c80102080025705aa0c82ac14af4c01e6,
  0x43b60001223c994002608000bf080021d0640f1006cc0fdb800240512f000600801ae3001310800c498178022203260c02a420fcf4003601adc000020df91c005a0d30b80034084ae00020d66c60002e080189b03a49480320300200160058e6001ac0297e8000c0b22d000160800529002e7480120800fb50011a08024080112d0678a88054080f0010001b081e608023ef0b4b1c801443307c006a08042230019988026081de2100019481723b6aa8001204653c00260800e1d0028a88096081230d001ab4813c80aaa4014a080010d225870801a0812341002ecc804e18f140000a095fb1500000c80020800301095d0880760523d400320801871006cc880f6083114d00005c802408324d700017c802a31d7d000300800dd3036bf080a8a9e9a0003c4d5d08000c080d5b90050f0805a08000f101e71c802a082bffd0000688030,
  0x800ffb00c8108012080025f024864802a080016f019cc8801409f17ad0000108022080649f002994803c07ca7c00360816c370001f880065423dc004a0800a8500f3b8807643bd2c002c0800a6700d2d4806008005d50dd6bc800408317210002648006081ce9d0000f0804808000fb01e3008080080045503ca00804e080083f025c6c802a080d3a5004010807008d79230000308050160db001ce04f0fc00c4080010102385c80c2058798026208c95470000248420dd2c140080085999900028c80060808d910024c8800452d850000eba6f64000a694da000027a2084001208a4467000068801c08017b9029f40803e037714006603ce18005a0800e8701169c800a35a8d000a8080242900876080240638880050033ff80034086bd970000f08036080035b1d9ff48276080279d0706c880ba0800a7b01e30c816808092bf00189c800c08006fd09be5c809e0800347014d2080180493f00028,
  0x69b5c00d0100006d080009502c2a5001e08004a300726080da095eb4045041da3c015c08002ef1a35c4803420b68c002a1b97680018957d68003608020470c4b0c800609d7d0000e081fdf300029c821c081ceb500016c802a585e78001039fcd8000e0816121002a4c803601dea0003c53db98004c08006a119827080301a0d30003c507a98002a1ef1d4005a5b69b000b4596ce8001ed40d240014605c24004c08586db00021c806c080015bdc15d4806608002e30056b8803c4e3630006e125e6c003a0800139080015100ca21003624a2e40006082c77d0002b8806008009eb03a60880540348c0005409c558027e080033db81d5c800426a7ec0018119f340006296e080024080065b00e010801408000df03cf2884aa08001eb00c284801209d930001c08001bb00a93880480300d8000602c52c0006,
  0x12c5f4000c029ba400249de6e4001804a82c00120800a3d1bb1a8800651102c00480802737007f44801e080020b02f5808044081399f000e68805e080043f37dea480804109ec000a0827e4b00007880300800611007c98805a08002771004c48020080158303a69c805e024af8003213bf040222327850017401b1d8003c080353b0012b080100800a630d017080485b572000a80f14d0010a676cb4013208062db003d1882be603dc40070080b93900527480600804ed100387c8072022c0800120800aed90884480960509e800120800167080017b1b7435001403d9b400160800233076fb08008080013908002570139c1000c031d380010082644d00022880320804451000f7c804c9e870400180927cc00360801f39044cd0800660a47c0078a4e02c000608084e300a6988008c97b98006a2059bc010a080098f008bf080f408c6f190000488086,
  0x86f75b00002480320800a39008240805208095b1003e1c8012159a68006e4c4edc000c08044f900062c805808001b1280e84800c1a0f0400440800b0300157480240800f4f135afc80100812365000a1480c80808105010e8c837e080100f01f9c08004d4cf5800786931f8000c4be3d0002c081ef170007d88006080008b08005b3030afd00b808006f7003e3480e007289c039a081627d000ac8807a22e374003408011a502526c80300802eb101e09c803c2e1fdc003c0800a31005d9c8038cae85c003c0806ebf01c16c80700812fcd0004ec80503a2dfc000408003c7045e94801208002770131e88044080013d016c6080540800e571b867882949d6ff00366125bac002e080010f01c278804e12222c02c6080023308005d1011f0100de080ed1f003fd4800ca7caac0010c15a140032100025900b288802a088506d00006480460e28d80012301224006608008c312f4f880480808bf70020e8801e,
  0x17c1780006040a640024bfe68c00305bdd24006602b5180012080e63900098480120803491002b20803e08030a9001a9c81060800d8762ae8881b808005fb1470e882a4080028d0079e0821202ab0c00ea01a708002232478c0002707ce000160dab14007e0800f291bea7880388810680024080002f08003ad059601002a08011e73327bc805a0802c2f0716a880a00bf26800a209306f300000c80604f7d24000808163db001774802206f5a0009c080045d02869880d408007db0057808030ba8c20000c0800d8b047ab881120a9d25100000c8090080064900306c8036084b5f30000a8816e11730c033e01bb0000160800c3100dd7c801268d3300024034278002408004433e3460805a08012b902100c81b02c8d1c018c080004f080030103d95d004a36c1a0004e0f8d2c003611e0a8001e4a7b9c00246a1404004e022d98000a,
  0x5bce9c007a0804f8700050080300800e27035ce080400301e0033e081396700016c856e5c638800440800c730148c0802a08015f70b6b64806a414cd800067ac34c00564312a0001e3e955400b40801591016e7c801c08123cb000fe4801a08012b900a3f0800a0d82f4005431098c001a08001b700d6a08022080120d277df480020594e8001807ba2800880a74180026032c3c004c08019fd16d34c807e08000b308000d3015d390002080189d01460c801208004a925b2f081d408039af002138806ad1cdfc020c8a05a402b841ef1c0126369380001671b254002a91ef00002008002e7073c40802208049e50061ec80680845037000094806a01d2c8002a0b3664001e0822a2f000078801e08000df05abf4800e080094f461ff08064080078b05cbf88042034b0c00200ddfec020408009550135a4806401f8b4002a17b740000c,
  0x1b078003e0802351001624803028f9cc0028080468101cc448372580d58011408001af083b80820a0800241080064d00cfcd03b4080093503ba248008225af4001ea4a208000a0801d35009ce4802c08002a100e4ec801e08083ed00b5d08048155380001e08058a30095448024b0e0b4006c13ab340054032c1400100806863001b24804808000e52a510c8068081d7f7000d4c8040a25c9400b4080023b03c864803e0383d80102080006d080013d1f5a6500060825e230000e8806a05e8e4004803360c003e0800305016a98809c080149901e190841e43872c035a146280003e03182c0018041534000c080006b05026c8004081a8d90011f480143836e4003a04e498000c38e8000026ba613c000a17ac60001208281e10000b4807808001615599d4800e4623700010080038b43c830803608026c30021cc800e0803ffd0280b881ce0808d7900071c801c,
  0x5cfe4000c462c1400ac092154003208075b500c36881541ee0a00162081bfa70000cc82fa05b06803cc4e0e70002608222d30002bc8022080169f004680805a0bb344000604f74000089ea0b000100801247004d708038080020902c06080581482900014029d0800062ce3c4006c099dc400060972c8002a08006b9096244808ac020f0004238062400360800bb9016700802e08004fd020424805608009770b4c588018c8f498007e01e08c006608002c5108e00801c08008f90064c880500cd3e8008401ffa0009c08019fd002c988226b9cafc03028fcab801ba28620c00e6080a8c100110880040632d00038080010f1a4460801808043cf005ab080240c31b8005286fb5c007a098720b000010801e4aeb04001258b35000161ec0840032080c2cf0030a0802208008ef0052a48072,
  0x1c4c40056081ebcb00031080180e7940004208006831db6e4802a1844a8000c08001670d07b080769167340008082db03000a24806a142980005408002ef0058f8800c080051718aec0806c293388003e27829c007208d7d800b40811087000c20803008578ab000040801c0802b8d00dae8801e083b4400088923f4000a0801d23023238808608001c100b9cc816005403c00ec64c10c075a0b3490002406151800540803a79009660801e08012790355bc801408900a900002c804608004a91fb690802408012b526ec6880860802063077594801e080137b001160801e3bcbc4000a0805e9f0139b0803e0803c97000e3c80220800617004e9080063ddd54001408182b1000224800606bb70001e08011152da834804e4112680016a1895c006c080391d01a7e4815e081d297000178801e08002c5006c1c80461bcbd00002a2c66400900800cb91be35480d8,
  0x23ec78003a0802bf307a18480482be504004208007d365bd40818808003f100d430806608433f700019480300800ffb004eac803c085bbeb00008c837e0809311002470809c262618003a080059300c3fc800c08024dd00c9cc806c08008f904ef3c800602be1800240835e0000e080187d0115648004098cdc0036191430002408000ef08002dd021f79000611526c005401db5c005c0801475002c2480b402510c000a08001150e4de0800286d41c00660809e870053f080180fcca0001eb9a9440010080473903f5f48018028cec00d20df290004208001a50e2ddc8014070bbc01ae08040b7005358800608000b508000c10474b5001853b32c005402c994011c051ddc00461c7880001a1b7504000a08010af0190f88050732f98006a75b9640108085505d00011480e00805e2d00169c84ae08009e3a98dc8806c05d240022a77461c0028,
  0x81ecbf000e0880d2080158f00299c804e1378d8003408072d9013050804e08007130c9b1c801402173c001866424c009019bbd400280801ef701b4ec8006037a40007822f3b0003208032cf00064480d2461eb8007c7c5f9000a404fa1800940801aff000d20810835181001b85b8860001c080162509dcf8805a0801c99026c34803808374e3000664807808059e30005e4800a1a6a0000200800b3f009ec08072083fed70002a4820e080032b921e4080de180d5c00d208003011f07a080140800083030608804e11fa1c00460800925113af0801e027114003e10d318003c05bb2000780801723000d30807608107a100021c806608f448007408025cd0010f0802a050b04000a080009d07f5a8800c080dbad000810805c44e1f800d80ad0980004080015b0a66e08060080338302832080021bf58c02e608011fb0023108024102f480020,
  0x6f446000941b2388000208003d70070e4803c54c0f4019808a2ddf000074854608014710513808270080143300106080100801aab000a80802c0816565000248800c44add0002808022bd0147c080780803ff104ac10802408002ab170ef8802a0800a5701b0cc80025d69b0000466b02800240800049062ee0806c0620880012080dbeb0004ec802a8db190005a0860dc006e106700001e71b304001208005dbac10208040080327b007e60801808000113a083080925e3c9400a6080ca9f000780803202fb3400040820a4d00071480361235580054080048b0fc00080201b0a4000b205e7ac006007fadc004803e724004401a13401600800047080015d087dd502343e39ac035c0800b23006eec80060800a85005ed8803c076160007008006bb009cc08062080254300b284803c9c15bc00ac0813e9b00194480120802e6f03f228808c14bc70000c,
  0x2f60c4001a080250700902882a004dff80084113fc000283cb5b00060099ff0004a0802203058a54819208021c106938880104e6fd8002c0802db500f080806c172cd8002a360a6c00880800199080037700cc2500140805435002e0480169f2730002a080c211002ed4802408009f56216b480202acb0c003c080777100200c801c0800fbb61b3548018080015d08001df0391a5003c08002a102a78c80ba0805d41025d288120dba488027c0807fb50030f080680819189000d40817e080029501188c83d291e5a0003216bfc4000c057b5c0016043188008a0801247005e74801208001f709d2c0805407a98800804675a8000c081b685000700802818ba90000622755c0018190b3c0066027b88001a0804bcb00265c8036080086939c65880061796d4002a0825d6f00035880428ccb94004821ad2c00462fd7f8000268e04c0012,
  0x5800002bf4598c016098184001418f16400640a3494008a62f850021808003c70198a080300e944000ee58f854002a0804f63010b9080120803853001c5c802c05731c001e0800d3f0135f880369dde3c00280800e6b0cfcfc80381895a40040061f5c0054080177b020dcc80441c6fc40078080026b01b2ec82760dc46001fc080022324b38880fc080010d08001bb01df11001eccb58c002a03b16000121921d4037e080002b080006770200100c2080762d001f3480c4103b54005008002f902ad4c800608000490786b8802a04364c002809e6a1900000c804208016f924bbe080563675440012080109d004030802a080abdd0092b480a86753bc00a0084e0b90001ec801208000e9080010f3cd8190014080dc39002260805a08ff985000014803c07b05c00160804f85028968801208023ad003ffc80625eda20003466e388002c0803d43000ca080f00802b4b0274408382,
  0x6b2ef80012080044501fd3c807e16e3c801362f70fc00680d67bc0016040da0004e2ddc44008c56097402040801b5914011480a2044b60004848bab0008208044f9003bdc804e080023317ccd080c2080c2930022dc82c2025788019201d9c4002408004cf08004eb00687d001408004430290448028038634005c028dd400640801c8103ad7c80bc080303b0015ac8064080017508003df013225003c0800ed511ab948144085554002002af8c00881d3904003e080295d0019e8800c080018d27ef60826202964c001a0637b8005808043250003a880680260f8000c08083e9001010809c0964880028080044301b0a8804e080026942d2fc800213a58800780802077087488817a08041e70040dc82f80806e030062f4806008099c70004a4800808ad13b0000a4800a3132f0005a70d2d40074087532f00004c80040800ddb0037ec80f20703d80054,
  0x80226700140c8028260ae4006008091850123248008da551400d20abc8000105eeea0001408796ed00005880420568cc009a0800097040f8080180800599011370800615330c001e0800287c663788050867028006408111fd000ae08056080774b00046c802408c17c002a08006c50af2e88010091e480074d345900028080ac570048008036087a9170000fc80a40800527004364805a021b08002808104390007388048b59b4800260814363000a7c81540800d0f3ecf6481e00804ad5014ed481b60810d9b001f6880c00800fd90b5758838a81cbf40098080353b000604801e0803aa90096c880128fcb34000c2d2c24003a52ecd8000e39a034002808006b9074ed480020800dbd3425c8804ec2948c007e08017cb065560802a31633400640810ec500047480f20952d91000020801605910c0006aa1108000808000e50b6888804c080037700ae00808c,
  0x809031000430804c09fee8002c0813c43000ee0807e026cb4000a0800b57010ef080143757a800b40807fcf007a80803a08000e5048f9c8002350e5800528ffbbc004208016f710dbe0804810bd50006e0800cc75ad8a480780803d2100544c80408de90400e4094f1403180800b5d6d6ddc804e08033a3000f9081d40829b69000258815e348104000c08020e30066748058196914000208000a701684080780f2cf000ee3b471400c008133d3000ffc806208a610001208215630000bc80220f6b88006e0800b23007a9c8076080008b080022d037501005408016090078a88044081495f000470806c08043f1048f08802a26efac0028080448f02247c801a091bdff000020803408025cd000bb880200800b51037678801083c028000e0822945000dcc809c098839300001c80100b3c6402d60dba38009002386802c661acfc02f8049d34002608002230095308006,
  0xcd61c00f0ab12ac003408000e31a9ed4801e0800ef90237f080240bab58002008005bf002f7880460802a2500ab9c80267db9f000dc0804be9004c6880141a5bd000120807879009b24802edcaf70003008398e70001b080a8080496301d6a0800c05f6e802180225b800c008d975d00002880dc1456e000c0080665b00066080a20ce94c02b8087a5810000b4815608008cb05a2408060080019102f7008020080a0e5002bc0803608011a500606480121c6370005208000a302316c806e08001cd0173b0804e01b14c004208bf30001e022a54001608014211555688032057ae40018080187f1d4ca4802e080051517824881100800d8b002138826e08c5ec00140801a690012dc801c0813c7f0004bc8020080826f00d52c800408024df04f2b4800e0803209000c88805a080d98b0004fc80482ba23402620801ddb074250801aa2aef4009a25bc48015e09ef2c001e,
  0x11f25c0024080113910e06c80208628740054087134000a0bd3f0015008005f3c3fa5080f808c60c7000020801e080011b088264805a08175490001f081120818c49001cec81fa08791ff00003881440804c4b01b5b0816616137c0012080062f054d20802a080061105b2848014085ae2f000154817e080169f00a7e8809622d3ac001a7277d8000608023bf004bf4804c01d5ec001208101bd0009c080ec023828003a0804e3501247480980809127000c8c80940968a2700000c800c0803a5100938480083af90c002401c66400b808006c50025148060080006b099d1480200801d69001f7c80dc08005bf11d6cc80120805453004fe080ce0800955066eec80b8080906d00039c80200802e1901d8e483900801bd7003d1c824c080098f47feb4801c0c8dcc00600804339000bc48024a293240068080cc410001fc800a0800623003528803c080028342e34080240801387001ba880123e8a1c0024082952b00054c80bc,
  0x54cfc00128a490800301a0bf8000e080f38f000554806a0801ad50228a8838642ea7c006c0800ed1148ebc814a08023e3004d30819c0800ce509e118813408001a52f8af0800408000a31c249880180491b8007808067ab013f68803c0803f7905fa908018080026b45a020803e1048540024080bd9d000cbc809a09800d7000018804a0a842400180b0d7c002a33a39000040800dbd2471b88020080079f006158808a9cfb8400a6080017b6c7a58814a08059f500e4e4817a08003131193a0846808000d3b3fd3080c863d1c0000408002ab13360880264a2a0c002a084a0d10001a880045637f000140bd87800727bc64400a6080074500dc9880144d8390002455faa8001008003ad09fc188026080d1710005a4801e093f52f0000208040080cbe9000120807e209fdc0050386e34000c44447c001cd9c17c00b42681c40024080075701388480a8,
  0x9ab9c00014080e767000c6880280800c0b1a0058807e080139d0388a4802c0d7194006a080de410008a0801236f8f4006c7b393c03f2080220302e04081ea0888fa300003c807208016930111a88014080135d0ed5608030023600002470b8c800de080018d00cddc80dc04f43400182789dc00540800bf50050f48002080043f771118804e08551110000448054080010f087f7c80060801bc50043888124995bb0000e437c24003a080be6f00534080f6be03ec00144edcdc0078255c3404060801639073bf080740803daf0095a8802208030c7002c9482ea08028510008508036b997ac000c0aea9c002208003fd343ff8801e0c1ecc001e080085f0a23908074377f0800344c9fe0005c041728007e080008908003c70715fd00460801bef000d208054051e880170197b1800160ae6fc0006080011b1a23e080186c663000505dca90000a,
  0x3c64480006040fac0042b22a780076035f940150118e6c00322b485800101b4f680078080033502a19883e60800c95012814805208011690271c88014080110b0163a08018086846d00007080c40800593005f2881101454f8008a0800b23114bbc804005c31c0030077e140008081d56300010480360ac7fd3000008801e42e3bc0010375d5c003008008c301005c80364e2d30008c086f3850000b8801008080a5000a3881380801cf303a1888176411634034e080051507af808046080011b113c94804a08006d96c00a080a821b050006c7d77d8007c070a4000721d09c4001e05e02000560c1ed4000ab64420001e0800107a81be480c60800577153e8881b60520440026078ee00060080080f031d208022171354003208de6fd000038802e083ec1d00018c8044081230b0001fc801e03972800345376300018,
  0x81cd150004ec80140809631002134801c080059350cb1480681ff4a401200800a6f029edc82580801147000e9c808e0809b6f00423080080d9ee000720228ec0004080332f0035c4801a70cfc000dc081a17d0000a8802c0654b000ba080efc3000164819e3a7980019c080011b080025709b4d90026030ab40028080077900708c804a08007610f26f8815a434454005403d80c0014ccf2fc000608007cd1b11a880400800773004ea88084080032b017d0080543d615801560806ac10016bc801808000c10b6bec800e1611e0001e08095cf00020c8040084786d0001bc833c080160700b16c8002080030108005d100a1390012043364014e0802bcd001188809e0804d6b00037c80120808e910001b880300549f801e4082f4a700006081224be2640078080035901333c800a08001c100d8d8801408060cd002d70800c0801ec7048728805a0805aa90021a480123d7c80007047d1e000180874e150000308014,
  0x52cfc0202080047f010ff88032086053500010c804255eaf0006a080323509117c80ae08004b1122ac08054080468102608880ec075ac0004603410400bcb86874004e0ecfe000525c048400480440040056080c3e3000140802808000b308007cd01db5101080801517002a6080c208d3f3700001c803c0c3949300000480421db660010c08496af0002b881dc081c1750002f080180800a310855a0803a0803b7100120c80140aaf14016808013ff06d40c807206dcf0001e02927c02f40800167066454807c02cf6400180803e1d00231c8048032d0c004e6cd458008608005cb45d40c820813c2e40030080a5a300038480120802e39017928802a08089db00236480d2080002f06ae00801208001375d0aa480781f4d24002c0ceb240052100003b6c21f080f0080293f0dd610801a072ac40018028ccc000446028400980e0eac004e08012fd0112488016,
  0x8042dd000d50801808005ad0a6080809255732c000c080ff7f0038a48124af8a1400240798e4001404ed0c002e08002e3030c90808620bb1c006603da1801361068b4024808026b3030b6c800408038e3018da4803208018ad002d1080f4040e78003e03187400ee087e605000030803c080aee3005d78803c08007b54dd84080081d443000348cd678001402782000b4080007103b608822e022cf4023408027b303ec8480104160f4000c080281b025a64802a08076df002b68804a3e9d1c0028080b76d00543c800c0800773b9b6bc802a08a4819000048802a08028bd0178d4804a08007eb08a7d080045941c800060800eed39ea3c80320800133066668800a08239a500027c802003ea44002264e4e001be37eb8c00360815ae7000ad8811e080045d29a93c80b40801b9113e5ac80120810049000330802a0830f7900021c80303637140072a51f08003e,
  0x808411007e18801e06345c00860800cf74f75a0802809a1d0008a0bad14002a08000a761aef880fe1eb2e400dc08023950b1dd481a008079d5001b8c802408001eb0349548018080029311ddf4805a01acc8000a080050b05358c804208011a10ce6d080660801c33044964806e2dd43800101439e800180800fa31521a8800c08011ef0307e0803c0802a6b01fb48800e080006b07453c80040fbfc400803c23b4001c08007cd00291c802008e953f00001480f005459c027a08367f300013880cc08111e9000a2082a20c2ec0f0000048382080388f021048800c080018d019080801a0847a5b0000a480040d20fc00140800445049fb4802a080251300d56880180803d2d001c8880b4080199905581080100808369005130801a08000b3080026b0641cd003415c6b4002002209400460cfe880056080052901174c8012080e34d0014988034080026933bc1080c60c5d5403da1c7830000a08057d30003248036,
  0x80025f006fcc80de01bf480008080023300d2c88036321d64000644a98000c60808da7005b6c803408000950800853018ead001e0802ea50276f0804805d6c0002a0800b9300327c80545dacbc00b0354f140006be5fc800940ae4500002bf0b940004107754008a08006a1004f50803209505c020808004c101065c820608004eb26ca50819c080215f0c058881f20800c4102cf4c800203f5b0004808917e7000020804291d62400280803c890009248018080586f023e44801a0800da300fe38801c080003510000530880b100e6085854f000044804c0816cf3000114803652bd2000b60801aab00bedc813608c6b8003608012c1000c2480062acab0005c14f468000c080a529006080817a08008513faa3c80d2278038015c5e6cd000045c95c800aa0bd08b9000004804e0821ae5000b48805a085c3fb00002c83f4080028700582c80305217840078422fdc0012,
  0x5545001b6080035b030cf481ec1badbc000408001b13c3b648024080227f02d60c8006d18e9000507d3930001e080004304aaec8028541f14002a0800ad90d17f08048080067f14db4081161e074c010c08001bb2230bc819a01b5a8026e080010d08002d702058d002a08080c90073988030abe058001a1806ec00040f1d1c0042081370b0001f88050027f0800060803f3d00d7e4803a0813a4100364880080800107080023b021ea900ac08000bf047790802608104ad00017c8028052b8400080805053006a0c8034080081500819c80440f8fa401e015316c01080800aa9004ce481f00800d8768ef1480360804d6500103880da0e26e4021608000e908003ad01a7b900dc0804789002fa0817a0307bc012e402f100064b7b3b8001408054b30007a08004037e180024080042d008c10801808006837ff3e0805a09348c00320a915b9000008802e086cf1300015c80260fbd2000ee,
  0x7e1e8000a0e2e6c00123b8c20004e746f9400c80800cf7004aec81c008015972100e480487b40bc001e0800de500688881940816da100010082d408001c1129b58802c0800493901300802e08039bf001e0c801e1dcaa8000e08008e1004e64803c04cad4000a146c40003c080b2130022088008021e08001c204f00006edb3f4c004808e97c008e0800a75003fd8803208001a50196fc8118080044500d83c805608006c502e9588066080144d011044831e080cdc1000470821c580618002a04d8dc0004080268100ce1c80a88e5024000608000bf0c21c0802075da00007c1f1cb80062316da40136080221b0e70a88044052c10000c081e77f001238801625008c0006080427d000f00805c0802e3f0005f8801622955400682857c40022080067908c8c88008357f2800400801d5300cd38809c0816dc5001a4080540800bb92281c88014,
  0x801d750007dc817208003f17f557080840801709012228804e080090702f40c802a0ba3d800fe08e1d4500001c8054063cc4000614a9b8031608031ed02a90c801a52a5a8003a0800b1b001b9c806e08047a500ef08802a0800859cd0eec8058080002507e8dc801808c454015e08000b5041608801649e7d400720219180084085cc050000f0803c084dcd70001688032080142f001f7c804808016f70458fc800c1c0484009a27fd38006608000c50487ec82643a3f1400560801d7d004a08802e080003b08ce5c802c080017f0efe6c80064e9358001e0804d33001204801008012d1006dec80620d15b8048a0801433087744800c04134c0030080069d0f495c800208001b7008978814a16007c0058080972b000bf4801e01ebb8001408027ef049ac0805201ac9400b0080c2bd00593c804208067450003b8801e081e1f300010c804e0812dbb001160801e08004cf01897480240799fc0042,
  0x280680024080002f06b6708026080037300d24c8016082c08001208001d308002e3013765002008d67b100001480300818ce3000c74818c2ce1bc02520aaba800060807a05001154807c08001c1149cac80060801c13076c98801a0808a5b000fdc80284905fc0084080295d009a2c80601a6b2c000c081090d002904802a0801b8300093082f6b761b40004080165505322c82840f6d9400060831013000058800697dbdc00b408016eb01e35c803407f5b4004e08353bf0000f08050080250700113080820800b232ad884800808d721500001c80dc080286100a92c802a0800293106350802a04d8d400a854702c01440239ac002c080009d32054c8054137074000c0f763c005808056ff000a5c822e080003508003370da341002004be00000a083b9770002f4808030e38c00e40367e400400800b7b00804c80620ee2a0000c0843115000328803c08005d5025630801608088510005348248,
  0x80add50018948018081eb0b0000c4803c08139bd0000ec80342733b40096080002b09f330844620e8940006025eb8001e0800a930045ec8016080470f001650804208fbd7d00002480203073ac00c6937c0000240879b800100801f67124ff88014080029500b81080c008229cd0011f080300800b151d94d0800a29cbec006c16e42c00324f66c0036c0403e800300fd3d8005a084725b0000a4800c086ee99000044802e080065b464a608018080092f10e810803c08009a9078228803c0803b2301344080180800059091470804201f08c0006080211307260080c00800bc348e58080120800061235f8c80e40802d43001cec82460801fe70058988062083b7fd00040c8010149454002c7c06040046080051b03a4408048882b10008c08005291583a880900800d01001b8883960800665aef7e48016080214100432080600800313d88a6080c808004c7144b50806411d7f800120828acb0003248006,
  0x6492c00440805f99020d648172080036d004c6882c401a10001da099f399000024800c08aab97000054801a19eb000016452dfc001a0804a890039a080780800d8700d790804c080085d001c08803633fc3c00aaa6c41800603b84d800040805b79003150803802902000360bd8ee100000480f0080ca390044e480886e3a9c0056323408001e08028db00058c801608004fd0e3f70800c08001df080023b009af90062055264002a3cdb80000408002330db88880ce07298c009408012df41a27c807e098b6d7000018807408003f1344ff080f008071ef005770826203fe0400180800dfd0f91ec8066082434d0000f0801408009f500435880a20800c730ef50480de7da8f80130affc3802f4080a9370078c0807e080005911a7ec801808002f90ab0b4802602d33800123386b40022080063d5ac2a0802c01aed8001608008cb025e5480300231fc000c0fae24002c,
  0x80296501449c800c5aac8c00920b0c9eb000008820e0802a1300116482c04c0da40150080215b108c1c800601c8e000721c300c004608005d5025a10803008003e5225210800239c034002417256400f4080a5c500069c80f8080fdf30000f4806c080741b0001f480769911e801080780a8000808010f1021688800a0802e9d0050dc800c01eb6400480801b230028d4801a080a6b500020881020255a4002208295910006f080329746b4003a2c37d8000c080006b08000b524d6e1005a08001370800823010d950056080d70b004a008316084a0c300009c828a080011b252f40819e3839b4004cb80e3c000243ec9800180804d27014ee880100801159006b5881ec08064430048c08026080531d0002bc800a0df7a0009008006a1111540800608030fd0039e4805a0801127035e8080200850a6b000040802e0800cf71bb0c4806e461a3800b41422e0002a0950de1000014800a080032b080042d01399900a2,
  0x53c28c00062a774001400800ac1003d4080360315ac00f6080169327a8f881ce0a834400fc530524014a08002090127c0807c63a098001a0801f0d0720948076080436901ccf880120805f27009b6480180803bad0004d48036025db8001e080127911cd3c803608008ef1206c0800c755cb8001e29d06c001eb1a470000820a0e000ba0800b6f231d348028041ed400c8080af9f00041c825805c164034e083d07300020080420811381002e048246418810010eb67d3c004608017b90036788044088f4000460802f7d006e64800c6ddb140030080d9430008ac80480c4a4c007a1b0208002e50ce2c001e73abe0006621bd5400660811c17000b28803604220400361068900008022e20005a9412f4003c02734400221b0ff0004416f298003408004d5012b40803c080492b016f688132,
  0x8023630081888036039424004e9fc8c00016080029300ab3c804a080197900160080280820831000150809603842400180804c9300c9e4801a5db36000180800757cff8b0803a0800f2500ce7c804808023290007ec800c080121d063654806c92f934002408000a309f9e480a208002e300627080685a25a002a4080008b0a0de8804a082731d000de4801002135400fc080029507347c80020808ac7001a48804008000e908001a301a989000e080b6a50001e480060801c2b0f8b00802a08037f100f10480460807a9b001860813e08137e10000fc83ae0805c0b0053e881580800595048b68801208003df08003e5017f6d00100808e01003d8c8014081a7d1000824801809163c002a0252f80036080a649003064800a029e080020172d48003ad193dc035c091fcc00900800cf7206bdc802805b86c00260f0500001e92903c001e080067f0040888034100006d044d60801e05b94400020800b2d30a5e0800a,
  0x4f770002c9bae78004608011a500b2ec802037b464004e08000a70a16f0800a0300b4001a09939800461e609c000608000e90fa7d080120800359be80e4801e0806dc100cdb0801e03d4ac000c080425500210c800c0847e4f00024c801e021ca800f0080769f003078810407694000d82d1750004c0800955004d88805a08025310a27a481ee08006490137388090080124100bee8807019a0b80018094f6800660800139012da481580989e40088a6cc8c023008001c900ce2c80c6080c149000a408034047838001e08000b508000e5427a35000e1be080001e08003b301962480540809b63000544800a02ce08006608022db04b38480020658e80166080085927117c806e08045bb0086b0819e7252dc001c0209ac0060080048b070a04802a1f2c780048296e38001e080033d017d2480600800a6f196df480962d46b002c60800a973f055482be,
  0x80722f002e6880260800cb5008be480d208001513de368801e08084f7013354800c080181d0027ec80120babe000102c3100003008987c10000608002080078b010c4c8012417848006403fb7000a20810f73001014804208001b74ee8c8858e08099f10025d4804403e684000c08004a3018bd4800608000fb10ace080f6080b9f9005df4804602dd080126180000b6021b4800e04b5c0007e0387c4000c0801549019a14800c080b69b0076dc80060800c5f038a588010080097100445880a40812cd90000e0800a0828d050001748078080011904c884801e0800cb908fa608038080ec1b003b908118080413b0009c080080800e8f00b4b08028080bd0d0019208006284f6400860818d3d0014f8800605a994027c082b82f00068c804e080fa9d001d988094c47e800062080cce500046c82e80f6404014808004bd00c954801208006550808f880740800edb351a70807208019ed00339480907f9b4c015664c7200028,
  0x80017f08005cb00e99500aa08002770070f080180800107080031308696100700800a21152a008018381510002002dcd00072cec26c001cd7f64c00320802d890257f0803c08082b1001a08804808031b100497880042949000038061a9000b208060df0006b4825408002f90198dc802e0ad9e80074080013d16e2c0805208009251aac54816a1ff9d8000a08000c1080022d018a5d0056080d50d0001b8800408a9000012081152d000ffc806e41ea0000600518c0005e0956ac0048080015d676d64803c0800ab50043748026080098f1eca70802ab900240060023d5c02287a860c001c0852781000294806c08c4dad000054800c08d2ac0080145e0400362df62800060442e4004c099a8c00780814ccf001cec818e032e5801c20802065098a5c821438b55400604671fc002002339c0028080438d001f44803c08004c10afdc480ba0800517003420800c,
  0x39bd000300821e2d0004b0800c08006cd110208805639418c005e0800035080003d076dd1001401de280030879358002808014b102b81884740800d81003ed0800208dc4cb000044806009408c700003480361a1ec0001e3b2c94001e0a7f9ad000008800a08016e51f0d7c803c08a00df000024801a9f905800664b332c0036085ff000180800fb5150460804808db30004eb341ac00340800761b2cadc823c080327b0722d481020805387000d70801c06af0800180800edb0041e8809608670bd00006c806c08000e30d814480360800c11005bf8800e08f0bc00462cb59000020800b5703e65c803a080082341e63880740800083080033b0ebcf1002852f3e003f8081960f000b9080ee083738d00036c80a2080219705073080960800557567264800e0800f5903690880066e1c340004674e14008c083f1910000a4801e0801e2f005660807e09ad31300001480641379dc03200802a1d00260c801c,
  0x1bd2c008409dd64023a0c03f00014137d38000c259870004c08004695c71f8800e033fdc000c0817185000a9c8022080003b08001f306f001003808a98d10000b080ee0800293330e1c81e80836e4008e08000c708002a50810190024080006b14cb80802a0ebbcc000e080011934fbd080460825d350000fc808c08665e10001dc820808004cd029a3c8242081452b0003f88016080020968c73c80aa1a10b80096080033500cb6c802e7327b000320b7f5c00dc04e78c00260802e6f070108802a01bcec001608028d90024d880241fdfa0008c3f2be800cc08002f505c63080c458fd88013a08005c900a7d4804206cbf0005a032c2c00660803c4f0070d08084058b280042080101f3840c480220801a69004860806c0800e7d004b78806c3278d000020920d5100001480ac41c2bc04f8082c32f0008dc803c9c0f3c0026080341b000ee08006065ec40022,
  0xcce24002406ee3c007e100cb80046b0b86c00320800907007c288024107de00054080240500a6e8812c6204a0012c08001c912deb881482f6d78000c05df6000240800089061c3880144a06f0000408016af0019388078080151102f748806007f4b80008178918001808007ed0902a881060800cf11180bc809c25e84c002c09be1c054c08166a5000dac80a008002bd080059300de6d00540807f39003dbc80181a9c64004a08888fd00006880343ebcb00032116474002e08009d919b630801e02ad14017002aa4c000a08059b1006600805c08016e523fc08801604d85c010a08111350015888052812cac003608001af03da5880260836da50003c480d21b7c28000a0808e1f0009e48092157f30016010617000c60820dbb00138c814c080028737b16c83900a514c003c9dc9e4003a080132d0212a0808601ff1c0004,
  0x80025113635c803608006df0052b0801401f02800041593600084059448006c23bf8000ba0800e576689348018d744a4002416eda400bc02171c001603423000240c92e800440800fa3382c60800c026db8002a330fc4001e2da0e8001208017f506f7348004062904010804eccc023c06c19c0550080023b00f4ec802c080e84f00023c8018026a0400040806a2b0057b4807e10000a7021528800ea1ffbc002803ecdc003808002810161e480546d9d8c005ac543e0001c080f475000168803208005cb0026fc8022080d12f001080801203522c003008002a10655a480660801247054450800634d904001a0a9c70015a080872b00783c80f0080020978a44c80140801e2b02fe04813e080152b01f288836a392f04004e08001bb1e7e18801e209b44002c080038f00d1cc801c085f1cb000084822808003e505b29c8008,
  0x847d610000f0803204feac005e18aa70001408148a9000638800a08fa6c0008280ea4004201ffc000400285c0031208859310000e481404038ec01b40801163112a7c80507086ac00240802b4b033b44806c1cc2ac00400800ceb09cb048020737adc00180801567001e1c801e08082f900da78808e080186700e0c482e8848d24007e686820000e59c05c000a080050bace0f080307be61000240814a2b0012a8803801caa80012535a9c000a08ad8b500006080020801d4b00086c80180808c6f00257c803c08052610007fc807c04764c00083df0cc00040800b5d1e276c80a8c1e9e4012285b73001326b582c016808001cd0301ac8106080010d559a10800e2398c4001891c8bc029a5f10d002d008090c5000470808208001070a19ac8012052cf8000c0bb0b0001a0807d4d002fe48070062b8c0030,
  0x3a7f802c4090425500005081240803cdd0008288104088bead0000408006302c9c004041f874000c34e8dc00ae1587c0003607a2a40014081c26500013c80f60827b210001c0807c8cdbb801be0802f2700dd9c802e080009d08003f1028c5100d8080024102364080180805ebb000750803c40f908001a59d4f4000abf5d10004403c358007208013190118c4805208015bb07be408086080834d0010dc802e08000c101efd88072080108500131481ee9256d8008a8e4be4005e081647500010880320800b7b007dbc80b808005e7026d3c80f2081f10012a050004006e0828aa1000ca080104bb1c0004218ff9c008608002091431508150080357101559081bc08634c9000038803c1ea8e0009c43a00800461dec8c00661000049355050801e0800aa900507c80ba0809fe50043e080cc280098017c1651f00010080017f180270801808008f50bc88080a8,
  0x801bd11778c080945fefc8002c08044a5017b4080f00807ce5004de08352080b44900027c80800800593c8ee348040081d36b00183c80060379b00020945c7000480800905012fe0804c080337f0014288012080042d07a49c806e0801795017df8800c080041b1bc010801e1d778400540800ceb42b29480e414f2cc006608017c9145da8803c08020650229408004237c7800380bfc68004c0ee2f0003008019ab0fa530813a073504006c080015b17221c80460800305019398803c200000508000894b4201002c080ed2f003358800408006a102b62080d24351a4003e9fad80010808007ed2ebef0800408009ad029fe880d82f5908001408019c7002110805e0964d3100000c80b6173ba8019e08000470a5c8c81c615396000060800a7f2c0154800815b564006a08153fd003270805c080080501358880226a63ec00063e2e48005c081e70100053080283af1a0006c080003b0b6b988098,
  0x803cf701a124803c080010102811c801e4627f8001a084547b00009480040818a5d001d34803e080fc790002b0803c1d3c7800120800b93771be4800c036cec00543057a400ca068e20002608002d702482c802e1d3c28005008083d500b4e8805a0579ec006c080377f0016cc818cbc8064015613efe80234080158f0040a08088080012504281080300be47000600ca4700038080006d08002571ce801006c080bb4f0010a8832e08008c3d7b47c8092a5a0a800040802d1f00f360801e0800cb90177548032060500001608000290ad8ec80d208016450018f08018080002b080005345ed01003c08005fbbd4b78802c08002690ab7d0803a08000ad04860c8030081fb6d0004d480200803ae10103c480220abb2800140220d000c4125b38000e991f540040080094d1cdc7c815608206fb0001e0837e049f2c0008080222b0ad8e4800c0800d8b5277d4800408009eb005f04801a2f4e800060,
  0x80bd6b000270815e0806c350003ec8004080009708008f901bbf50042080076d025308802a080014b0123cc80020803b1b007c708010369e10000c0820c5300007880c8080264b0008488058080fd85002d18812e40e23c01380801b7f01d3a4802a766f78002808103a3000108805608010a30ad4448034080106900e55c803c0849933000084803002efa40026024c500018080730d00f620807002a18001f41448c803a00801253019548802a08001a303750c8042080001f236b80801e73c5e4000c080044300d65c8014080249b0a4f5c804c195abc003e044890008a0842a3f00016c8022082354f0002e88050085cb800163fc5f40072080116f000eb880a2c01494006c08000b3a7922c80b6080010f0281e08012081e7b50012648024129074010c165894002407b9240392c11ed000581665c0001819011001e6153e340234055554000e0800d850052408022,
  0x8112130027f480be08003f5059cd080323bd6f40076080002f058f2081080803dc1011a90812808000c132b18082a008003df5983c080c0032bc0009c08043f9007f588048b1b42800ac08d7911000060801e080a80b000bac804e08000470b87e8804e08002390d913480fe0806ee90028708054044a280060080808f00aec8804208010250020e48160080a943003dbc800c084b52f0000e48012080061101c578801a064a0c00a008004cf171654809c13599c01022d30a8017a08001f31a2d7c810e100007143d89880ea080012502c8d480f60800e2709ee08803664bdbc017608006070041308072080863f00fd94801208024430020088004080ed3d000ea080180ad8b000240b42e8011c0806641002ef08084081088006c08e9501000010805408f4d77000058802e0804ac500042c800608012370060c0800e0800a4969acf4801801cf4c005208af9c1000030808c0815f53001d78803c08008230349c0818643771c02f2,
  0x6cf500017e01b8dc01380800617bda1f481501d541c003e080ae230003e880160420fc00c60800c8312bc40800eba21a400360811ea30001a8803c2936c0037c83cfe80264026a0000060800edb002b14801402147c005218efe800128dee14001401daf4000c0800eb9116c3c8048080047f01d32c80060800ce30011988070918f48000808008a50041f8800c08004690068608054060ea8000a256b84000809f02c0048252d640088a7b41c00360801b2f008988802408000e94a880080b6080546100209c801005694c002008004d534f1848030080020901c384801808007795e9054835adca41005c808105d90001e08048080002908001df43e571000608250a500006c802a08001750158108012083c90d00009c805a0800ae50d0578806e0800eb103fc5c80488c2ea4000a01bdc8000853c6a8006608008dd008494802a40ead8001e,
  0x8f1a6b000048807805e1b8000c0801d41001590805c112e0800e847815800e408004e1004da0836c0800f310088088020079bf80012075934004210bce0000608022e100bc8480900801aa7022abc80ea316de000d608033c100186c810408009efb4d864824629b1e000222b521c0038128c9c002489434c003a429030002a2e4a3c003c08017cb005c1c80500247840004322b9c004208016cf1cac28805401dc70060e4eeb1c0004080047f73b96c80847c04ac00089e23f4000a0804fff00030080206e5dc0004808001910ddb10801602361c0006080172300421880120834255000144801a048be0000602b35400044acd0c001a097a5ad00002880160bbe8401f444dfec00e4080285d0006f48054080138100212c803c3ace140022080009d1d3c588024080305905f0708018068ee00050,
  0x8005ab004d3480060805827006a808002089d80b00006480ac0602040074080365905b21480601a565403dc08000a786e98c81020801faf000b4080e43098b8014008010210013e881aa8e909c0018083dbf7000274803654b4e801b4080575f000420802008001cf00b8608016c8b80c00120800ac12a729080260800db7063554802a080092b2a19d08022080316d00069c800812704c00ee0396c0002c9995d8005e080013701b354803e086d027000190801603405c0140081d06b0018ac808208003b302568081464b2b4c002a123d600040020220010a031d6c01120395b8007407490000e43483b8011e071fc4029a08000530d306880020becb4003c02de8c000c278f540060080c8110067fc803a125400000e8922d4003a04ad300018080006706dd408044d4dc9800301ba7380084081878d000290804c,
  0x2177040014082e4770000a4806607b30800e203573c00363b1df8059657042400600803feb005dac800a083d3a30002588036098815b00000c8036080038b0413d0803608001750123b4804208002c50b634080b00806ae1001660804c01e438001202b4ac000c08009d9007f4480300800611012474801e09261000180867a2d0000c0801a01bf04004608000fb0b7180807e0804409001c8c80380804e1d00eccc809a4f99e0006008003f50e0a608008524d70002401f678006c0815ce50016f080a00800d2105d5d0805c75e3c804f60ea7bc01ca1e35f8004e0cae7c00180816d7500064c804e0800043080006b18e7b100a808021e90060408028080014b080015b062431003028daf000180800239080044300d4a100304ee580000c08000c10179e8801a087593500002c81300800ed144cfc4808008018370033f480b891c3440024081170d00210c801e08001392713208008080bc33002cf08022,
  0x8000f1080011535044900140800025080021d1dd981001008002a1080031d0223e1001a0801e3d00a6b4809c080335f000cbc8388176c3400240846c9f00030c8032080010d441088801c080037307770080b615db14002a2c15c00096768844001003f564004a0804faf00da60800c08005513379b8801808008f5041ba880060800fa303ced4802808010fd008cc4806c08005a7c7ece4802a08026ef002f10800e0808b5700074c8066080006126d0b880760801e0700324c80420804c9300aea88168971268042c0801565023970815e08210a10000bc801e06c9680024080063d002870801008000c108002830353d100140839b330000f880400d14d800500800bf506b0c8803408023a7000f008032080483d001cfc80180221cc003c080340f001b7480a608000ad12e6e8802a1aab04001408010c902ea6c803008020fb15e2e48082080010714b338802608032b306d6ac8006080065b008f3080100307500032080279d01ce4480be180000b5192d080080b75e0009a,
  0x8001eb00c670802808002d700a320801812933000122c925c00300865b3d00021c80200e32340046043c2000620800989153fc480280802ecd00369c808608001fd080049d00e80100a608001df08003f100ea25006c0802195021684808c080e25b0009f480340302dc000208003ad005be880647be1f00020257b9001e4082cd110000d880860800481012a9c830c01fdbc0048ab9c3400222a8d3000060811de50001448032080e2cd000160801c080166f0b995880300804c070017e88048054eb8000c08004a391c0208012045474002408005c902ca5482120f2ab001c208000a7080022d0e7a6500640824c17000c0c8002080016105d700800a0809f910001a4803e08001250800557011dd100ac081ff0d000108801208009490d5384802a1889a0003808079d500dcf080220800d2b0c555c827c08002bd04752c8230080018502146c80360803c5b0141f8801c0803775058170802a03684c000e0270800160080f1af0030c0800c,
  0xd935ac003c0d148c0018031964001008030fd001a9480ce080002f08000473a06d1000a80c4e401460900d170000508066080187d001c54802e067f68002a0800ad908a0fc802612c158002208068630034a48024031d04002012b45c000a4ea27800a40226c001020210bc003c52ab9402041015ac045a603a980164182fc00010080d96d0001208038086fb2d000050804008000c70178b0801430e70800401d34a800542c4420003c08bfee70000188008d914f8003a2441ac002a08000df020670803ec8c9140058088b90900003c801208003adae60c0805a2c3cdc004201dbf800f80801b470976e8808e0800133020ab48050080033500da44801208079cd0008f881360848a3d00009c82e40800b570083248354081d581000274804c13167c00440809a57001d3c800c0803a510019b48018080e6150053cc802e0810da50024188014,
  0x8036b90146f48002d15fd000b20800653622a648096080569b0099c0806808006c500bbf0807680e86c00120800829727c2080207773a000a20814e75000afc804c0800151040d9482e80800493008d0c808ab7d32002fa7c970400260a586000060800c8302e44480284ae62c00245d4fec000e0802b8d002de0807c0563b800c0b6197800320c5aec012a080179f056f7080bc0804bb5000488802808044a500ceb8800e09412c00120806d2700036880f608052b1001094808403d6e400de044ca8004808020ab0055b8803a078d4401b608037ab04de68805003fc2801240b56e000320daf3c005808752cf0000b480d20804b85001608800222542400248d699400a0024aec007e07abe00036a7828402e8080844100600c81fa055990000a08624550001748050642cf4002e19dfa000aa080d631003de480cc,
  0x800c415d637880180803c010213d8801408018fd0032e080d00803761000f0086bca22c38009c080cf4d0009b0803c08000c7080017f058959001c080049d00cde0802a08018d9001af4806208009ef891b0880040800f6b35088080203ace40004c08011f5300f4880080305a8004208047ed02f80c800a08000290800655067501009e080029500dd44801c080017500d3a480a409d84c000408003b35d1f44803608003c72bf650801a96b7bc0084080478700114480700471fc003c081fdb30001ec801a0803f8b0021c880420801d7506095c801e3a9c78003665fccc01b022a36c02c80807e7d000bac804808001070b9b8c800e373b400010084b7910002a0801ea92b340026023138001203e7c4022e5a8a88009602d28c0034027eac006c05421c001a08183f50002d880aed0e2cc000a02d64800728a963c007808256190000cc8006080127d0dace8801853ecf80012,
  0x6066400d20820fdb00040080160c416400900389ac000c080043f08005bf003625004a2344880024080008303d040803a08d6a5f0000548018080004f2b7694802405b2cc018008009a303822c8188080044300f1fc804c04374c002607676000600f7d200022047dfc00380801e251a38dc801008001c9d89ce48002033e080052ba0cb40060031a4c00fe08718910001288324080038b0076a0827a080010702c9048080081e8b30006f4801c14360400020a5af000222a67d4004202bbd80032080230b00215c80661590e8000c5483e0005409d6b3900000880160802353013f74802a080cd3d000318800208036bb0035bc8058976464004208008231a6400801e0817f35000e1c8060085f74d00011480900ecab40020263a7c00eac0a4b00028db1080003c080073700538880560846bdf0002e4800a48f378002a63f7bc007e,
  0x8013d50041ac80b47c904400440800b8d01bdb480341f89e4002a0800265009dc8809c2fdd2001200340e00434080ca9d008528806408409ab0001b0805a0242f400240801777032d848008023284000a067530002c03e518005a0805b2500da8c81740805e45001174821a939d08004808005ad385368804a125f8c001e08003fb0340d880ac1279b0000e19010c00905695c4009a0803437000cc0802008016af00598080100852f630001e0806e080281f000d84812a153db000e697315c02ee0800e591ee7888010080b8190006d880120957f1300000c800c0800aab0089ac801a0800cb9006f688004210c30000852a4a00058080787700e3d080620825595000fc48040081106900180c80081b3fdc005e084060007e082f78b000474804808220670010d481402a8114012a080026900a8c080eadcd67c00da08023a7028cd881180804a0f02a1388032,
  0x813f3f00023080540800059080036d0317a90004080085169daa0810a080274d002ec480242d3d5400520f0ea0012808dbb001a408004c1020e2880700800599010e78801e08001af02da14800c7766ac00bc1aa194000a0309a8002c0d33f0001010002f504cef0801e08008f923a30c80120837db9000090804a99d8bc003404e95400f0082bef10003b480ec08001f700f2bc833c099d4c001629623800080801c27180158800a0d811400141c51ac0016080421900492080480800dd306b310800c05e9c8009208000d3013394800a124bc0002a65da2c0084080f6ad0018e4808005b87c00420807973000220811a08005e700521c8046080085d2ab8e0800c080e0450003188020054778005828b3180078064a88000805f758003a42b5ec001e5d08e8001861e5e8000c0800617003d208012083941f000054802608021a1012e308016,
  0x80155f062f08802e082e56700005480300805a850003b480060800aab0c681080480802267000d20800e08006fb00c064805e08050e30005b8816e04caac01b60801aff02e080855207bc6c00320801933039d18801008004b10107e880361e34ec0038080006b08001390231a5005408005f3604f348012b350d000421edf1c008808551ff000354803837418c0066081a9a10000e0800a08002f9004d7c800808b8ff90000148054080045500a4cc80240803457000dfc803a080038b004a28801408001bb00fc10802462d8c800040849a17000060806e08010c9001a74803c17fc240018081415500109c818471a69c014a0800257d61dc0817640d4d4010c02742c0372085606f000048800e1f1c3c008e08128a5002b208036bb2aa40032080522700fc5080400e62b0000c227bf8005c080a00d006980804e080e90f00026c8054080009d0516a4c088b83d640002537cb8005203ba6c001a,
  0x803bcb003360802408008db004ea8804e0881283000024808a46dd1800a4080059f0252a0803603d28c0054080e9a1000f7c80a008012710ce19c8002084260700017880102d949800180800a210041e880e04be8280010080cfb3000318802c08095750002c0805e0ac4de100000c809815a2a4003a4c3aa0042202fd6402cacb6668001c0d96b0001e08008530086948012080ae4f000e108018080064103294080f60802e9702bd04802a08000350bdc00801a0800509013d5c807e0802e6f00ca7080b40230d8005408002ef0073c080ac55c698000e029a4c002408023e303a46c800a09303000321ce8b4000a0801583011058805a08125ad000fb4803c22b6cc00320800557011a5880229eee3c00ae0649f8001e471aec00480809203001cd4819a08000bf080028103072900700800e3b0103988002080019900dfb48012267d40000a0800971003bdc800808027e30023148012,
  0x6c77b4000cc8c47c0004172ca4000e0f50d8007808016150535b88064080431f001020803608059e901a79c8026083598300048880640805029003de080124b64ec019a0a58cf7000008828c2fe95000540801115015dc8852808021f1001ea880180800c613e67188002024644001208017331f4ea08082080093500b67c803e12142000708c7840005c08006cd04794880060808153004664804006d17c0032082652b0000f8801803b758005208314f50000b4800e0800fe90011688030357a8800941676a0000c0816bf10001988020080694f002108801e261e3c00e21704a80026064a540006025f70010e0824d31000f048042082df0b00005084320815e0300217c842408221470005348038c1eae40022084d4dd00009080082b1c200016080310307ecb4801a1ccf0000460a0884002a08002bda4ade0803e0801c191580e48006113168001c,
  0x80008b08001510e1c55048e05fe58000c0800fa701b49080040800607108cd8806c08012bf0703b080600464d0005471470800620804ed1000fdc804608008270116e8803c08001cd15bb20800e56560c0010080e035000294805c8c7fdc00a60804d83039060802a11187c004e76d790005421fca800da0800e9b28184c801808a5ec002e08089110003488014080022d08005b300fe61002815135000802d72d0000c080443b005a28800c08a2131000020800c080c27b001bc880420802e930049fc8072080013d1751e08028080615b004f508050093da9b0000108012081048d00020c825e0ca2700252020f8c01f208002513545f8805202d2c4003c080a9fd00048c800c2be54c00f8048dc4000a08007f7012810804e08000a70635c480180805f7700426c80300800abd007e6c80483d7ae4001429941c005a417bd8001c0a8180000286519c00240c19940030,
  0x9eead0002a080055d1302b4802608003376c98f0800c0795c8000c0800b110039e0805a0850f1d0001b480a608000b507d82080541611a80026080184300103c806a080fd0d002598821c0236a005fc0803659005488803406ba00001a080919900c50c80220800161658698801a080321500379c804805b5f4000a0800f170013b080840802ba9006ac8804e080cab5001f2c80a808000c5030aa4800e08016d30387e0806008003050c45a0809cb4e3d8000a0800d8524c9fc803208018b311c7b0803608005810b00ec80283359ac003e0800fa3020fa88016080015b01a64c8050046eac001212be4800460804ee9001be4805a083b5af00007880081c2808002abad63c0072080149900b080801808006110cc710806408003a90cf6a880365e848c004496a49c0022080011b2fe7108072156e1c000608d4e0005a06f7bc00500bf1ec009021c70c019e0800c250038f08226,
  0x1707f800360800107a5533c803c0ccede1000004803c082550b0000a4803c080130d001d1480ee080317f025c38800202276c003008008cb11c6148184080028700b37c80c008015371b399c8072080147100ae4880320801421027dac8042109be001e40927a3b00004883061b7f4401da17d5e80014c1c7500030042a90002a080042d09e0748012080000d334a7880221880640024080006b08004490428c500184a277c00e00823d59000a04804208004eb080069d0057c900420fc1fc000c05359c0030271e4c003c08007ed004024803c080f241003dcc803608003550059c0801093e9a0001208174b5001764805016f69400a608011a50323d081581cdb60015a083530300008482125080a802a4b4564001ac08023c501c7988010080042708004a30040f900180dea68001402a7f0004008000c547ac30809e09ee6c00041e23ac00540a112eb00000c801a5402f00010,
  0x80150b002b6c8004082bc7f0000e480020801c8b0057d08076082134007802b3bc00421be430001a409264003c0801b91001c84808e023c8800440855a15000140801e08016bd200d64808a4acf50002402cc08001e080020b044b54806c080564b0008e4816009a82402b20800a7bacaf70804a081802b0001e4844e080037302364080020800d69043a9c801c117b640032080045d0073a0803c87d688001608001bb339774802604e7f00036b44d2c001e08008270abae880400276a80014080d867000b20800a1cbaa400380883aad00005c80720829687000e1880fc0808ba9000500808e080a4d500d4dc802014fef4008208579290002a0801e080d45900015c80180261b400140803e410021ec80600803419037d3c8202d22c5800de2074d40122080594d0005c880160dd03400260800277005a50805802a7e00006081a91500027c801208001b1d6d6d08074,
  0x802d71000798800c481c5000480801d3f0a9d40802a07854c0038d7d034001606beb00618080070900306080a203d6d40012080006d0ffd08802605a5140022087c7ab00004880b00dd6080018551048003c7752a00076080026b04884c80203e2e1400120800a61da44108016ba48e40024080009504fefc800e63d3c000100800a6f04aa6080260659e400040800e09009a8c801e025410002a0800d8d008ba48062081958004203a01c002e21f73800080813381000238804c059c70002a080020b080028d00774d005c7f2f44000a01d55000c8082e87300044080160823d950002c4810a0800035080006b06fb81011808165650002d0855e0800935001e5482e2146790001a048f5c000a0804e4f001938803202a4c40034080001d08000fb0c0e050026087010003c08000a30800257027ef9003408419030000f080022311cc001e845db0002a,
  0x2d1908000608008a5058cd4802408000952f432480c6086227b00010880f208070a5000e9c810e85f688000ac7518c00c6080555100046880480c8c58004a080059f0224ec81c8339f64004e087cfbd0000b88034080142f1752f0800e08001c9080061101717d00d20d2dd000101945b000a2080177b05e92c80840eaa5c01dc0807eb900076c810608029ed002ca0802058fb20001066cd8000c05685000020080008b08000c144bf4100040803bf50020e8808408006d3339c3080f0067110015226833402c20849bb9000378800e0302740144080138102c74480100804dcf006dbc802a0800209049890802c02123800100804f87001248803e99adfc00e408031270126ec801e085868007008010c11a8b48806008a34800ce07a69c007c08003ad014fc4803c9f9a74003c0800d130b8464801e08010bb001638807808005bf708df8800c08002d7dc09b08030080013d2ae37080b4,
  0x63e0b800060807925000864801806bc04004e08000a3080020b024bd1002a080163d0699fc80080800e351249cc800a0800bdd02a918801403d6d0005852fe600090080094d0081c08030027ba003380801aff056fb080606f39700030709250009a08214750000e4811401f8540126027be801980808bff00f708806e080095f095ac4801c080006703d4c4811c08c6f0b00002c810c08000290951b4801406cc6400220803e65001a28800e07d914001e080047f42db108004080605f0012a88080080be8d0003e8801e0b4d840012080a85f000178806008383a7000388809a5c1c840038084464009008008c303be2480180e68dc00ee080b579005e388066b37cb400780810e4d00024c804408005cb00319c80660802ed300cde880a808006cd00c7d8815c08164003360808d9b00bf5480120801b9d005c508010b1eb5000a4378968006408052ab000a808018080017f028ad08024,
  0x8021fb0c2e9480b87acf6400ea08001fd013c20804e080051537d28c800ea9a2880006080ac1b000f14803c08edb4012408043a500077480da082ae21000d4882da080037339e07c811c0e600c001008000bf2742b4804a08005771c44f8803a0a9861b00000c80080830ddf0000dc800a080022300a230800e07e9ac006c085ca4300002c80a008031ff065a6c8014080135d001c24801cb50eb4005416d0ac016423df3402c408028d500078480ea3636500046063d7400060814905000558800e028544002e080109d001bc08020644600001608008290792e4802a0803c170130808060081f907000b40802a0883a4008c3f0db400a6080aa6b000d68802413f8c0000808069470007908084082949700005882d0c69d8800301dc0d8001e0abddc001004b60c00360a8720004e080003d08000c7090dbd002a080079d0230d0801e06891c006e100004341c9388028,
  0x80194501db8c8044d76f24001008022b70153cc800e08002cf00ebb8800ad06df40002029b30000c08033d300ac48806612bdd4001808044590023a4804808a0d400de2ec910008208004cd01314c8032080064900609880700cdff803da0806b5f004d44800c080da7100075480e202e5a8000e081306d000d24802e0805aa901a7608024080e9b900088880380800b2d0a3b88801208199e500052c8054080bb6100022c80e808023d500d5e4813a06009800100e95380014080018504e7d0809408048ef0057d880140800377006d40804c08002bd81b0b8801a7582c4024c337ef4003c08024290248fc801606bfe8006c08d2e6b000060801e080a28b0002c48002080189b00d82080045a38e800320680fc021c0804859005efc81540d1eec01220804cfd0006b08046080187d00345c80420801537038d00800808056ad000d10800aa2531c002acb9c28005a44cbec01b8,
  0x4be74001812b794006408050d5034ac4805407fe6c006e67c2680004160320003e080033d0ae99480060eb07800964302ec002a0bfa380058080b90300061880180804ed700f3788054443190023c0c8ed803540800e1d033e90816e0809f050008bc819e0801f1b0fe468804c0beb00002402b8a800120802f6f00840c80020576500022084396f00033c803806f0d4002208000f1011b38807403a99000f008039010031d080a8080130704658080167cc38c005008026c9002104802e043a5800480ae6180014080065308007c3002c21001c080122900b5688002090a8df00002c801c0290f4007808003a111943c803642a4700024023a780098080357b012178822c080026527b400810e1a7504007e0524e8015e080676f024184804c0802441047ff4800e0440a8003a245334004e080060d05359881fe0800f0b057ef481e0,
  0x802a4f001e188128080031d025cd881260857e710000c4801c230214003c08829c002a357e5800060805b25008a0c804a0d84d8001e081707b0009a480b42ae834000401b7d4001e0801a510014d080c235e84c0006080004f080042705c92100b8080afbb007b9080a208627400ae08000bf1f28d0801abe0934007219f4a8000c08001010316a0808208296a70001a4808c1892b401ec042b540012029e28008a01fc1c004c2b66d40006080c8ed000e10808a083226f0000548042084c2eb0001c880bc76720001009c6000001a0affe40042084abed00011884c608001df01ddb4803209ce48002a04db94005408052c90011148052c1c488001e08000f102ecd4801e232bc0004a249b8c01120823c05000288809c5bc1d000c8b38c4000880807ef100069080300801ea10020108036082271100006c8060080022d006e4c8020,
  0xcb2ef000a801bae0027266d774007208086c5008518800c25168002ac067898004208000b50c5984802e0808bbb0003488012d3ab5c00720808eaf001bc0800ca5cc1800680483680042080d181006cc480580804b2500d6d48042080c9af0049e08018097f50001a7269a4001807157c001608008710184e0805407b2e8019448b87000be080065b62bb0c823a0802a5500156080b4080b49d000e5880a208053fb00984c806e08006650048c880249cc2f0001804e26000600800e171cfde0816003e2e00002021a6c001e288da00054080356f01298880101d7c180006be5ce40044083bfd70000448216080040955f3588058085e387000078808a08048f70059948002080044900ae1080bebd4df400140800fe90046dc801e0800059c91fd080162093ac00d4023c5c00c44273a4027817828c00100800373bc6e8c80f6,
  0x8b81c00d01bbcc4000c080017f0507e4800e080cd81000770800a080cac00e6020cf000640800b7b1dd3a8806c115d70004803d740009632fd6c009e094718001208059f50028dc804e085cd2b000038858c100001f731d00802a0233ac0068088da690000348064080051b1c63a480965e54c800141092400058080157f0140d080087b2f0000040801a2f0299b880380800d13014bb8803408001e703c8a0804210ed2c00ea08019ed01b018805a08041ef005cc48002080376103b9508054080013999b09880060f6bb4007e080118d01a360800a08320030005dc809e09a749100001080369cfbb400160ce3b8000e07df0c002e34e30000540802eb7003b288002091a2f5000014808a0819787001e40801e0236fc001e0965f800060805b3d0105c480fa02e1e800ae0805e9f00054c807a086e7c5000028800c0804ce1013b20810e044e9c00ca,
  0x83c58f00061480540801c450607cc801004500c00300a1071f00000c809c08024cd0091bc8006080002b0e28a880300817fcb0006d8809c77c9d000ae44865c016e080100f04c7b8803822ead8008a1df944022c08023f9057624834e0803577000720800608004094d0184802c0800b890013cc803c0bce05900000480364b99f800462614a4004215feb8002c78577000060ba54e5000004804c1c758c0068ddd80c004c0812e870003fc80080bc96a3000004801608020e70968e8804a0801aab00506c80120cba5000060800b573ee0ac802208087b30076e08386128ec403ca087840001a0813e910000dc80820669180036080001f0b2d94802611bbd0005a0801b05000b14804218a228002808000a701e5b8802408111fb000d808038080010d024d1080480892279000080803c0801867196e58805803c16800127bf72c00ce0801319287d088060080568d000848805a,
  0x55dfd8001c0800dd5136e00802008001df080021d009bc100ba0d447c000a08045410009d8801201fe9c001a025ea000cc1ca2e8002213ab4400500c80c73000004811e0805dd3000d388018080b5ed000888802008101ff00104880dc08017330015008080080a6cf00040081980802d6503c5f0840603690c005c0ddd6401aa060d2800d816dee8003008023bf014be8804c02cc100042027da40030080058f708c9c80301838dc004e080a1ad0005d0800208ccbc000c0803b89000fec800c08715ff00004c804004db14001e080011908001f304c5c1002a080103902e20c8084080452b00036c808a0800a9300d6b08066035d9c01880800805004174802801f35c00080800503032594802a406ac000b845d050000e0800a49005dbc805a080035f4e7600801608009252aad948026080037300f8f8807608614ff00003c814c1be9e4006430c96c00c802a11c000c,
  0x56b8c01080805dad00039c800608002c51644608068080023b039f708016080002f1b0d5c80504c871c02200801ba70a0ecc85c0080a3e100625c800a08001bb010b30803609018b7000024803c0800bdd00e6ac8006080b25b005640803e0211e4001e080012502f7b8800a0801709016b248032033730002801b0c00044080006b2bc118803008009c70216b880060bfbb4007e3827f000cc3c0908008816d2f8001e15570c0032089a3c9000028805208071050004a4800801ce94000c1e19c4003c043c6c006008003b9212b2480068642180072080094303916c80220800e4b01f1108006081a22d00009c8066080018d01795880200805945000b38846c080094f007aa0851e0d4f84006a08387a30000f0801876a5e0007e17e5e4000ed7ec280004080078dadb500801e080df4b00015c80684c567c001208004d503c410803c6a3088000c065ec00084,
  0x806f4d00f63880ca4bdb8401e0081564d0012b480fe08003df00aee8800407b720002a0832ea90001ec8030380a3c003c045c3c001a0838fcf0001c08006080842500ab74803c294f34006c08007130028ac806c080010108bc5480b4377684003c080003b0b460480ca0800bf50060a8801208209750001a4803e0803ad5002078803c093b8000460819939000804820a1afa60000609e304004e080152901bd98822802c268030c0805b1f0011d080264678cc0282080015d0b4c80804e0803f0d003e5c801e0800f7f000e688036080017500d054800c080b21f0004e480040800640036080019908003df01ef310062517264007c23bfd40008bcd59c000a08001f30800265041f1101040800b0300d1c8804c08008bf243bd080aebbe0fc001a2dcb6000540800ceb01b178801008002092918b8801467627000180800fa7098780802e08008e9091074801833abb4006c080037313239c8030,
  0x8020e300162082221dd2f400a20390a80012111c9c0050c94b94006003424400464df3b8001e01cb8400ce517b10001c08118c9003ee88042279edc00740816eaf00017c806408474d90000b4828a0874aa7000050816208006b907258480060802b7b000e60805201f6140014080c61300259c802e082426f0000a8804808001eb3c7ff8801e0381e4008c09f2a79000014811a2b4b60006605ab8c0012081177d001570801c080116301d538809e080ed6500424c81fe08004c700394080d608024850985a4803e0c36c8002e48284400120800851002e98801a08007db0aeea48004049c74001811a32400660838053000060803810c25000720f04e4007608003a905d12080427a3ed4005a080096b2f40d881d608008a529d7e4819c01e1a4002c2dda74002e0800a9f004bf0802c08ae78002809c880f00001880064723a402d2,
  0x801951002208805c083fbc30003d080d61c5984007205088001fa3a1bcc02aa9478980018c5437800121e74c40032080016708001990c8f8100100502e000020741bc0064218b440012b5a790000e08007c31cc43c803c0803c0101c97c819808519ef00026c806608010c1000f20802808002c5030a508062bf9104002224a9980054053ee000600802921000c6080181ffcb0003e581efc0028a25904005004ae34003a08085e100021080200806553000550800a08004bd00729c80c6080275309b5b080860bc57c01b001bc8c00060839e690002f8801c0e7d80014057410000b43c73b80010081cfdb0001f882c0080ce65000238828e0913d0100001c802808007271e2e44804808024cb00063c8026080259f0077f080128a55fc000408000e9080028d0bab4d003008086750008f480120800115406500803c0a49e8008608003f52f7e4480ee,
  0x3d194002a0847c80096080029302df84804e9a4bb00054080cbc3000498801408003cb07bce082c274f2d403b6b1b1b0008e08018370064ec806e0806e93009368801c09ee8000200837f250001c080100801a8903ebe0804826ceb000080800cb57be680804808012970d93f08052080560f000ef4803018ab3c002a08004bd022ea8801e0801e0101f56c808a08101870001688002b7e7ac001601e108006e080295d09c31480be1716c00180080003d3f4d408014080260f00cf8880a2080033b01223c80220376b0003216091c00c608075890009a081d2073404016a08022090101a8835ac823ac00069fd3e800106a79580026a490ec00700800bcb0029f4804e19650000600800d01156240800e0851ce500023c8004080006b08000ef247efd00660800a850165908012343194000608003fd0515a0804a07cbac001e027f7001fe03d21c0046,
  0x8006f7c0e2b0803e080551b01de6480220857961000330806e080afab00025c80c4080460101fecc805008002c502f84c81c62605e000421258740060a61a6c0020082e61f00073480240662e4006a0a614000180803eff02abd0814c0d7f78000a08060f500fd5c800e0800443056dc88088025d2800da03535c01e6080220f13a7388258126d1800362c62cc00c00803a67003494803aa5d038007e390f2401020a1c88008a0801a69011e2c8036080a1fb0094388026081851700112480240807759000af480829e973000480800281d93500803e4de894001c08031c3031ac4801808000e50a01ac809c04626c01ce08005f32ecd8880f6179f34012283f1c801ce08086210006a4815c1040a4004602e818000e094d3c0016080465d0008d0801a09a0a9b0000148066080cd31000a10802a08000bf03fb0c80307f342c00161469100042,
  0x17730001860de54c00180352a400b62051a8036c080026b019280801c080bf39009108801a7d7e74001c03a6140030080094f048774801e080017f032640803e0807e2901657c80460265f8000c080673f0145e0802408353e7000618806e0513c4000a0800047140118802a08086d70005ac817c080015d00c80c82a608001c9080049301dfb1000c1e9878000c29186000900800fa1121000802202eaac000c02f87400cc0821c2b000e04803803be1c001805a59c0034081710d000a8c808402e4c40066ba7bf000506beab000640345480120080036d40eeb8811a03801c006208000f1080031d034b11000c0805ed9004838801c080055d0054c0803008125990005a0800247fec4002e080e7fb000180807a13612c000ad0e0a804b2080329900bfbc80c6052f58000408004fd320b80801a02e66c00460801bf71e6540802cd0cbe8001c,
  0x5181400280800eb100744c801e08000710bbb0080800800a1fbed8008060033140060408002d7007ea880b6106e0400ac08109930003e4805c08168ef0007848004021d5c000c0805395000834803c046c44000c0a163400080800cb5022c7c8022166b180024cad370000208021e50010b480240801c4f0071b48024080456102603c80e2080077300ecb880a2080031d14f82c800803d2ac00220847d67000180808608007cf001dbc807008024af05efec805c01e87401cc080112700e6c48236080127900569880284fc098000e0810b5f0052cc800a11b33800120800239609c6c803c0f66e400020249b800ba521d9403422896400084080b0690031b8800408000fb02a690801808005811b0d80806c080774100e80880620f23bc004c081826f00009c803804c34c0004080004906909c801808002f902322c802076f304000a080032b08fd9080860805bf30014848022,
  0x80181d03572480e6080133701294082ac08001a302fac880060f982c002208510eb000048808409d3500048080001d080033b09c00100120800683010c5c804e08092d5001140801e17544c000c080005908000a71c0a35008a0801b55000a08807408000c5020090803603ee3c001608004cd0467588068080014b08001cf054ba900240800043122b4081ba20031c016a08000a32b959880a80e8bf8002801cc98007e080029517aef4802c0681bc00beaf4c2800de13c4c404b8081c4a7000c5c804608000c708002a10664b100266af7fc003009e2f4002a766ab0002a080011903e66c8010217fbc00060801e2f0016b0801436831800b4080336704ce40801e08016af0859dc80100800b5d001fa4808a09351000240800be12cecf8801408025d9026960801ca77918005c053c9000d608006cd2e4e2c80488cfc9400540fc2ac00a808009e33d800c80200df9240018080060d07ed848060,
  0x80005908002b303c78101629ff7ec001808011ab00ec1c805c08002c5040204807208002a1023ed0801e08bc56300001c80189a1fe4017e0802d4902ef688030113dd80138080044553f86880020b585c002a0636e00040033c60007e08003e50158048086c62468001e080037328b79c802e4c9bc00036094fe6d00000c854c0800679c5f4b4802403d82400260510280090080065300ea6880240802905009940802408039cd034ac8803005e2e80024032a1000600800dcd0058f08006080227f00107c80c0081276d00070481b408006174c19c4805608023e3000830802408000ad07a5a88030080091dbbd4b88046042ccc002c108dcc002a3a249000640802a6d003dc880a4080009d44f50080040800167025998801208176a70000b480e008019fd00b56c8040080563f000e3480320801a210167508162081b60b000194803a0800b9b0018d88032022de402f20801aab001bf080bc4bc6c80016,
  0x7d930400720806ebd00033080c20d9aa4001e8843f000580800481295e00800e08007c30050248058080095f08358c836c082c7e30000fc80f00817a7d0000cc803808008512f1bb48064089fff700002480240800c7300e48480301abcbc00b40801565003bf482e853cc34003208004b101f70081a2080002b080002f052ecd00023cafb8007e87091c007206bf780006083c3d30001ac80422962e8003c080385f001ed08024080010d121808814e58728c0006456d20000c085433d00010880320801697006b9c80460818c6b001128805608185cb001174823e042ff000b40800be9001f08812208013d900424c807008070390002ac8054025374009808012af0547f480360813b29000220801891cb1000064524a400280801fbb083ea4802c08018431d875c81ba0800305011aa8810e08013d5001b6c80fed818700054080008301cc4880480808885000398800408024d90038d080aa3c9f7c002e,
  0x81a49700120c816801d844000840a12c01f008004270673d481ee080125f03baa0802a0811e7300071c800c080cd1500037c802a797e600012085c2850000a4808203c378008a08001330df674806c0800067076e24805458016400ba3088500024080076101603880303af9380038081c6ed0005488022080d6310005c48026080387d0117388084632f8000520329dc016e0800101080010717700100e021dac000580234f001284279c004e408000fb080028103838900fe0829cc002e11ec20002c08003e5013e5880420b4b54000c08013df02522c801e09163000520a3101900000c80320806c05000358801c080024108003f100d7110006575e8c00020800c8309f6a08004089db8b00001880b03c0d48000c039320001c0dff9800960801f0f013d94802006cc1c003c3558ac000a080380b013e308042081182100072c80b607210000ca080b8b7000174800c,
  0x8035d50009108076081ba0900186c801405ac0401ea041538001e08033ad001524800e081963700035080340800011148e7880142f608000220d038c000e080fabb002420803c08002b30091a8800a2390f4006e03e758000a0811f8d000114803c0802683015c6c803c08001330fb91c80b67264b801980801a7d009428818c0800313013f0084480803e630005d081ac37be080096080299b0728cc802a08041b7020a2880540836959000070800c0800125020198805812cb880050116ee80040080052700595880060a31b8300000c8066083abdf0004b0802a0859a7d00009c800c08002d70382148062080003b08ff00804c08039a7014c288018b1ee38003c0df440001a048f6400541ae26400c028321c004c0803e8101e294805a5cb098002a080051100e82c80120810127003de080de0801003001b3c811a080139d000f30808c06d95800a62e9f8c032008398e70000648028,
  0x80060d1d67f0803608004493a05cc805a08003a14d9550804a0804dc9001b04803004b51400280e462400269b27c000ca080a41d000fb4808c080a1a5000b2c80120809caf0009508078201b80000c08022750555c8809a08072d90027cc808604bdb8001e07a9fc01000808baf00042c8212080030508003cb00aad9042048389800dc080107910b7b080500802c870905b08016082c00f00081c803808146f50007b480660800283025058800a0d7244001208012cd08973080c81ca80000521a960400d2c0d398003208028c100067c805204f2f00056238f4c0054d20ed4001608006413fa170808a0800d2b207dec805608006479286d0802ea16a3c006e08000c708000d365a309003a5d33e400962c293800120800dfd01babc803208007732a11b0808e9196bc00a801b95400c801fff4021a0800c2500f4e0812807f390006a045bdc01c40c11e6300000481f2,
  0x22401001fe0803f0b000c84823403b60400066e53e0003e08004c116727c8040818e14009208002f583a7c0800c0800199a7d4b880ba080420700294480241da41c00040abd14005aa55f7000865a200c005208005579a48808038086ff2f000050804e08015110132bc80400802bf302f7cc800220cad000040801d7b18a758802c08098bf00a8b081200800fbb370af080d6080023b28982481fa93035000480e5be000340802ea50090a88012080fcfb000d74807a01a06000040809c5f0018488020096a78006c921c80027c08023a70083f8818c060310004e024afc00220738f0002401d7a800244aa300005608003a100b5048070145854003e0802bbd0008a880f418b31002b208043ed0011c480b00808119005e6c801208020110008f8801c0647d00054080013d15bc5880303ae07800980560a800420802527074b948022,
  0x867de3000168801478cc10005437c438001008001a3011058805a08008cb25d0dc800813600c00280800cf727c744807e13663800aa08018b3002744822008b838d00006c800e08005511ad688804c562b90003808009d985dbc0804206ee9c0054331844003608000530368d8804c080254b003e1081220802ce1000f3480e4081c0d50007cc843e01c4d80078080006505e7a8804008016390040f8802a0855669000054809610d2080038100002951afb8803a0801093007e6c803608048b90079388008080010d08004cf014489001c0800209188e80802a555a8c000c08018d1002bbc80120d647003920800287019f248040080157d05a09c800e6929500028080076d815d608020322160000a01d7fc0012021648005a080269f0dc02c800808038dd002ecc80580897be500002480240800bcb0b136c80180d30bc001e08021c70b0c40800e15f59c004616d5f8000c03a6800018,
  0xc491f400c602f0100054080045d043398801429e520007808005030b47f0803a0804bf1006edc80029c7d48008a0800c9d0b633c8036081293b000d58803a05dabc001a03559000d808014b1012260804c4003f8003c0810cb70000f0830e08010873b0ecc807008460cf00005480ea0821b9b000180829a25f104000608004b1303cc0805408002ab01f5d880084daf9800240802fb30022408016080007f0ca3148050080028700e894802a080052707556080121a539c004e457a2000fc0463480048d80268000a08005e7017424802a081e29f000090800e5270fc00ba01f7e00012c448e4003c11f5fc0010080031d1c4004806808252a70008b480d00d3fa4011608005290038a880522fd294013808000710d94ac824208011630016308076025ee400320802f81001e20807c0800f6b06e7d8804408000250800043d337e140f018fec0004e087ed6100004c8016,
  0x57e64001408017c90303448024082225f0006bc80640cf1bc00600800da301a3c4808c224aac0016080b3930045308038020d8000220805a0101b384801e01e3000066083e30b00054c8054080b46b000414801ab0e778008202fb14004e099ee801a00803f37010528820804e8e80060080062b009e888026080c1bd001774804e0215c0001c13f3980018080fc950005888066140304006e080076d052e7080e2083e0110004ec83aa7a83b8003402b6b0002c18af1800580aa838001a01eac4009c024aac00243df8c4003a08155fb000600805a08009e321ba6c801808000c504e32480d2080038f0094f88042080655f004104802ccb4b8c004e08001a3641e00801608146510019448092054ad002ee08009490f6b3c8022080013301e9f0806006f750018808129b500424081e4063438003c08019b501578080120885ee30000848030,
  0x89e8a300008c816c080bb5b0008dc830808003770130c4800a0dced800661e3b34006c082a18b000dd480200802b97064fe480960800923073cb880120806caf0073dc8040080050b01206c80380800223592b1c8036148028002e080babf000744801262d918003c080490000e0439e40006bf6e78001e57e6cc0006049f6005280f2c90002e08002c50fe4fc804e08012b50142c88006023274001a02cd08004e080058f04714c82620802abb001a888060080074b057438809c0ce7c0008a19ae140024412eb4006808010851d9bf48072084d2cd0000b080b2080003b0821f4808c0dada4000445c654000e080f6eb0003d0801e0ae8d40016080582b029a18803c08000ad02cd308008080085f021ee0800604fbd4000a94ce00001a080e9e7005014802208aa08024e080f137000a24851c7a36240060031534000a08793a5000120805a,
  0x800223010c688002bba20c000a8ff7300030080438b00a83080080800ffd06a7c0804e0825e3700014c802a0807e9b013ab0803c080214f004ee880769a9c2c008608a8e2f000020847e3bde340006cd879800c00801edd0010688026083962b0000f4801e0801a2d0120d0804c08006d30042d8800e37d39c00700801af300b25c804e1300e000e008018eb132e60801c0803c89000bb8801e0801541016a9480e008035770094dc801e07ac5000640800c7300a7e880d2111d5c018e080191514b86880061dbf6c00780800f7f1a9d8c8004080037700f32480621c2e60000a0800511004b3c80fc088919700002480140827ebd0005a480820802f5700298880e408076c30178e084c219184400907de02c00021067a8001c0dd1c000020807e7d0014848030080771d00c62c801031463400069371d0000826cda0001e08008f904d834806c78dd2c001e07b890001e,
  0x801c13047f2c803608010a50ed290801208003df00e51c800a08005ab0579d880240802231053cd08074080023b0086c880c4086a600014bd1708003c0801d89006f4080340804a23000fa8800c08032590246c08012163f74005a046a58006208010910d681c8004028764006008004d58c6e1480c606e7f0007a034b5c005a0b0888000c080539f018a30832a0238c403d6161a300014082ba050007288076080307d02652c8032080421f004ec880281c0b18000808009fd189c288082080006b08002d70f47050062080048b009310804804e160009ad5873c0018080092f00318c802a3b6898003008037d504d0e880140813843003460800c0803277014de8802288d1cc01460374380076080823101272c803c080006703e31c825a085a5d50000a080125c16340016080001d08004fd0e6191002a080074b010f5c800c4eedfc0032080202d006100824a200ea40176082998f000380801c,
  0x3d25d8002a08001cd08005d5016875002408028610048bc800a08007eb3c2e68803208013f3000b2c8034a6cf2c0012d0b0d80068065f980040024be800840800907032be080a2081b713000174800c0800b8d007d7c803c0465e4001408110c90003dc807809e21c00d005b26c01c80800815004ddc80ae08147c7003258801a080b9b7000694801008090c5008fc480781988ac003843d8fc038208012370107d08218c81580000a4161fc005621ebc00012312a24004280e048001245227c001608044170015a8800608019150c06848062080142104a91880c40804ce100255080440804b0d008cf88006080847700091c80060800e27001b1080240930915000028800a080006d023dfc800e080010d0b5fe88058080082904e708803209c574007601dad800021ed07c010c0800fe9001554818808079ff000de481240800557016d9485d2072ac000223d9fa40020,
  0xb5309c01c270ece8000a07e8c4001208114610002a080aa083010f00097c804208025270fab5880121e0c5c0042080597500a5e080ac080467b000f7880c21c60cc000421ea9c003608000c708000e501a0d100320800e3b040fdc80820a0d2800ce047bf40070084b93700003c82d208144410002c8804602883c005608007db159f10805a07435c00100800737817c2c8018a32dbc00020800347006fb8801c0d63b0005608002e30dad34803c0800335080038f0133650040080796900033c800c50b2fc000875f25c01c6080d94f00523881c40803ee701f5d0803608000b30eb88c8010113274001e055728007208036350789e4806808000ef014f5c80120806ff5000af080220801a0514df9c8036037560002408011ab061ed88078af9278006e06a40c0196080f1a50001e08120091f20002c0800a8585ad0881a408008f53f9f40842008014bd003280802e06738c0026,
  0x114f5c00e20802fd102a168801e03d47c004e0800e8704440080e637a5e4004c18ff3c006009033c016201c57801ec3d20c0020a08003fd0083c480dad748f8001e08059ed00f2e4805208271d9000c7880500a0568004808008410b53488010080003506e89882b47c80a00024080a26b0003b880601658a8002808009fd00b4188014268de0000a080be2100048c8030080443b003aa480380801763005ad48024080006706615480040ead2c00420802f81084f1880380fd95802a00367a800e40808803008ed08090080098502177080400805a950124b0800626c40c001208004c70039608030080125f2c8800802a057f840042080022d0295f880b00800dc91be698801808a53801ec08000a308002410196410034080114508e5d880301109b80054080686b00bdf0806001d3d000a80800a9902304080180800709002610804202924400481f40dc0230,
  0xf975000fc080492b00106880120e21f4000208078790005f0802808000a737a8208030568c80002c104608002e0802b690bd7ec809c08b1c400080868ecd00004c80704007ac037408172b700262c80a00811cf500077480202d3e6c002208015410021188024080bf7b000a5080201ce770006603062c025824e0a4026a080094300b02080240a5c985000008803c14842000701000053554880802603160c0066092798001209d4b40070080345700927c80180802db5000abc80120802159015a508026250e04004608009e34dd8e8803c080364d0102c0800e01abb400820800905016fe0803c08005d52329c8803608006fb083c4c80e6080222b008c90805a080033b06a56480ca1118b80050d36238001c07aeb00104080a1e3004318800a0937acd00000c800c08005b334506c800c08002dd01a4cc8006080015d277fc8800c08152bf0001e0804408003290a8ab8801e,
  0x81f3eb00102c801e20bb60001e0804ac3021ad480980885aab00004c80c40806c5b0003e480560529c000b40800a490109e8806a0801241013704811c1a132c00280802b3100078c80300800b230074dc805a080a5e9006df8806e0801ddb06d4e480660223c00090089c11500002081b415310801d602233400d6080812f015ba08032073f94002a0808cad0001b8807c0800fb50015f080ce031aec01080802c230593148010076854000c08004d51c818c801a5e9aa8001e0c439400164da3f000360806a7b00eeec80126ed5a000300806fd30003c0805a11fae403860a7d8000de0800e59001b34827006f8fc000606f458007c080993b0007e080480fd4d000020806a91005e7c8010080279d0f566480cc1c2204000606e38800180806f1700efe8805c0802e0d02f7a0804c564078000808162ef0001488040080653f004668805a4b852c00ba,
  0x803bad000660801e080064d1484ac800853af8c0034082351300020480080800f4f298eec802a0810e4700047880240800071120e80809a08058ab000c3c80385e964c00400805ddd00051c801245bf8800441042d000c008e7a0d000010800a080676f003294802608005930113f0801201afd400180642d4001e0800713061840800a0c8d540042031ba800ba0800fd300135c8108080078d1d2b0c8420080759d00027c825412ae94002a04f928002424b560000c082d731000938800a01e0b40020080b8c700028c811e081c9ab000c188032084c18100003480b808005f35a9f5480061562b8001408000bf08001c104eef1005e08320b700024c808008002570c100c804008000650800161116365002408bbefd00003c80080800e6b01d3548016161d9000500800ddb0032f0805208046b1007efc818e0802b6f00703080a8080025108002ab054681003c5726380246080a6c9000a3c824c080124702aadc80a009a0a40084,
  0x8005adb037b880ea0b1424003a3099f00048080c8dd0056a0801a06cd7c002a298b08001008019510c1788807208000b5027bc480622787b0002a08005bf03202c800a14b458000c0843dc90001b0802c082ede90000f8807c08000e321f780804201a01c0042080061f337a58801a08000b31c771c80520800dff04bea080a212a0ec004e0800f67002f40807a08c11c00640c48e401640802d490503fc805e080570702fe8082cc080214900318880f014e85800b2080b269004e6c8018086b27300008480020800107602090801e6aef5c00a6080038f06bf58808408001af0800295019861003e10b1b4004c0802033001914801e08085510004b08228080179b10d040805a021b940044076fac00e408495df0000348060080ce47006fd4802e0776a0000ebc864c0012415ea0005a09118c01b40828fd3000aec843403907c00941106dc000207f8b00028,
  0x1714400010169aa0005427a668001203d11c00200d28e400300649c400ee0800d8700eec8806e0803c43000944808428db4c0058201474006e26d0e8000a08046810006e4803c1c9c44001a084070500008882b20ebaa401e614fca802e20807a110023d4806a080144d006d20801a08001bb01d72c806402aef400500803e870051a480660800ed50fc45880522673b40054080a07900734480509ee43c003612f6a00010080001d08004ff08928100740804555032038802809007350000188042049b240044080247d0010c48082253ab8000c53886000120800fd100309c802a032e38000c0800ab5011cd08006487b9c003e318e180046ca074c010801bd5c00ea08051c100100882540800bb700149083de080094d0023cc801802c13400ac50f8d40084022f14001204038000d20800a390d55ac8032,
  0x8025ab0730c080d816b25000647f4a1801e008000c708001190254b900480458880032092a47700001c800a08014b1001380801e0802fed00117c801a080031d065ed0806a0ade5c0006221730002a0800d0f090564801e30c6600002080634300aeac801003e184002c8f9fb4006004199c00d20801bef07fe4082c4080308500308881bc08082b5000d408012081fa33000154801c07a67c003206da0000220800713a22d9c8024310ee4005c274804001e080991f00578081549f5628008a11e6d40018080019901b6cc81c208006d30163b0809608001af016fec8026086030d0001b88030077ac8002e8ff25c00120800d4f38ff88801408a78ed0000b0801e0800ce350ff6c804c0801633001854825408003c70b314c80fa5d486002b20ff5c401bc0cfc84000215c5c00030080384b012e20806608020c50abc5c8004080021d018624800608000658f9d008020,
  0x8004190875f4807e0886f57000150806803c8e0014e080082901d64c82cc080102101477481260951a57000020804e85ed3c02acc8264c003608016a90ade00802e085eda7000054803606fa08003684315c00060807d8d0053408002034814001608009a9003ab080080800e090048808034396888009e04fd4400e4090517300002c80161c2d9800180800821c4eb28809c08003290061808018080046315b550818c0fb658000c0855baf0002a08062032e4c003008021f1007d84800a08b6f47000048803608000ef1fed448026080305b0005f080cc080276b00387880be025074010e08004eb11af0080e008007d34db64080be38553c000e08006d908f018806608000a3dccedc801c080de970002f480266066e800161f3464003215285801de080a05b00083481eecbc3b002c208068590071ac80f89861bc002a080f8810011a88016082e343000054801e08023630018008020,
  0x80469d00045080060821899000f0c8014a0b2ec000a083628001e08ed527000054804808000ad04a754802c0830727000094800a25e4b0000e080001d428d74807c024bf4006603ef100036080246b059304800202a4400040027e40012663dcbc010e0ae70801682c07d8028409f800000a08055b7000804801a04a938000c6040a0001608039fb0072b480020802597096c50804608016eb0c30fc8092042f40037c08003d70a540881640836e9900040081f00f0a20000808007451d525080240801583003d78802e08017e90012cc801a06f4780034085ad0001e08018c10461dc802608094130002a8801e0800d1f031ed4801e08001eb272090800a0a6fa4005a0281b80008211318005a1cbb54003402dfb40084180001116a0c48024080b7550002ac800e08007c3014ad08030c7f8d000780204e0001e0804d5100ce2c801c,
  0x4df88000c1448a000540801763024ee8805c07c880007c08019cf00268881b804902800123f0134000a0829200012080025f047acc80b40231cc00848c85cc0048080b76d003ef4810808046d500a7c480483c03fc00680802da106a91c805a0544180054188110005202349c004807395c001408086f500aad4803a04092000020800ed1007b44802808086e90008648038080f87b000784805208006230624a8811a0801af3002a0c802aa4589000da080b4e50003dc803c08000df013a0c805808005db07fddc806c07b1a400f208338b900011884e4b582d0009608000c1500544809608000c7017cb8801a0f782c0004080006508d90c8062080013302d98880ac0858600042080994900024c806e08062ad00074080060802c9300932c800a01d5e0013a08009ad00264480660d76e0006c09bbd8002e080017500a6748032187498001c,
  0x81fd8000c04b30000601b9b40001a08003b9209a4c801208007db26be88806c02acb00012b75d4c005a18ca8800f008006fd012b68804638a5340002062c78001e09dc3ef00001480122a2f48001607326c003e021140023a331f3c019016266c00fc068eec008608185e9000548804601cf7400240804e0b0007148006080021d3ff318802a089e5b500006c80140541cc00662a3800001008198d30001e08246081684d0011dc81f20801997019f50806e082077d00010480720442300030080671300107080100ce490000208008050b1904802208014cb142758801a080033505102c800a0283200126080035b06cf5481b808001c90149d480184d12e4001e08023bf006818800c08000a742176080c60800c41026aec8070116e44003205b13000a2080f86500427480d00800fad063aec80bc08008c300930483ea080016700a8208034,
  0x8042cb001bc4801ca4b794005008009eb03a69c803066e1ac002802a2dc007a080001f08000650763190124587130008c0a0b38000c0802ff9009460802e080070926a00c80aa0800a8b05d430801208071ef00ac248036334d6000343bbc980014022d50001c08000c11b610880320307940052080577d005c7084f4027898025601a3c4000c368ab40002080430f0016a0801001e78002600800115026bc0802205bb84000c080003b08000673ae5ad007e0801f01137ec88066080305b00b1fc801406bdbc003c08002d707a8c4800a08002dd01888880423a5fe40020083af4003008057e500eb04800c080004fae9214803008dc0bd00007480360800709045fe0805a15c7f40006080f8a1006460801e0800d8700838480dc042cb4003c9a5fcc017406a2fc034a54c20800ca080021d1caed483260800305005ac880340800257014250801408127790008a88058,
  0x802b9700cd80803208035ef007034811e0802ff50805e08032401ddc0010058ac400420800fa309d2d880c808002f5939158800c0802e1f0163d0802a0801ead0014ec80be044820040a080307d00bb3482fa1104b801da080074f02f72c803008862c100007c805218816000140811da1004508804008001df3ef3b880360b37e4009e07eb30000a0455c4000e08029f304e860801c080032b0b3d78804e081d4af00030c8020080025100d0cc800a080da77000198809604ff4400060803d85049ec0800e0801159002b4c800c622594000a7db78800387e1648001c2aefd00020402d100004079b18006002c538002a7f6cd402dc96267c001802daa4000608003b901878080aa0800c25001684804608c395300006085d00801d69005100806c498c48004a080031d00a28c801008010a3440bec800e9e7088009a0b1a14005c08169f1000334800c,
  0x80d481000280804002d600001a08000ad030fd480400800971179afc812c3f4fec042c09ad0400560806d2b0014308010080635f0142b08030201e1000023f9a8400300275140048031294036a01dc58002c0800167013b7080ba08024d701439c800a0800f17008e68805a0801343069f5481460812eed0006f8800419f680005a082ce8700014480380800d4f052aec800a1005d800c208002f50a840c802a0800a1f0036b080d60cdc5c007808363d1000114802419826400440803379000e14801e080f529001aa8809008032350336988024096abfd000020805a080048b02689c806608003dfd701e08066d1286400340800e59514aac809c0862d7300012c80a20802cb70125d08114080023b00898880de0807669000fb485a808074ab000634807e16e700000404c2a8003808011d100a0588030083de1d000418802a08057d10012c480a01b84e40012d67fd000480863a00030,
  0xd4b9900004c2b87800240800065080007f02958100440807e4300038880280802047019ae88078084a1d30002b88006080030505c61c802408005db0255cc80300944d6d00000c80246faf8c00420801567147c18801808002e30490688014080012500cc20809a080e2bb0003248002041fa8007c30c6300060080d315000e708006080075701280480a49ce4dc002404e494000a0b7fc0005a73c314000851ec0c002e080c0910008a080c8b023d00100080015d080031d020851017c091dda5000028808a5fff8402aa02f2b0000e0814741002c148010080108714db4c803602d138001ecc9ef400180800377040c14800608000d3118c5080380809af70060e0803008002dd5469408096080632f000274800a08010731d46008138080058f00fe10823c080ecad000ba880060631f400a208011d70012e88054080977f002720801c08001b708002a502bd2900485dc7c800185bee58000e09b8dc00c6,
  0xc3214018608028bd00c39880be4404fc00b4080300d002c1c808408002cf0056dc829c166a9c004e025508008408006bb5dc9e0802e081e94006009f53400e012fe0c01140801dd711afec806a080001d09a3f880361f0f14003c0806439009e1c801808013bb00249c802447856c003c2e89e400180806d99003dec801e0b78880006084b7c000e08004c10039208070080041b089580817c080061700bab880fa08008c300452480a8080dcc700015c8056081189d0035f880360804625001de4801e080165500fa3080342289180054083756d000420802433b9b800620800db749be548082519b10005460139800d80abca8005008033cb005408804669531c0060622194005a39b838007e080383500cabc806e1e5500008a081dc51001bc48042039b38001210746402580a0b1400e408242e90002e482ca08e0d800b4,
  0x1bad4002c1c2f5c00a601b8d000540331c8005404f98000780802ba50006f08042409adc00966ba1e0015e0801d41006854854cb56dec00220804be5019e7882769ecbec000e08092f3008b4080240810ccd003f58801601bc24003008038b7003f24804208086c50014e880420802f6f09fc548020ad671c001c08001bb05ee848030030c84001a0806bdb00077880122901ec001c2a617400e44f41cc00500f79ac00ae9fb918006c080279508a7a08016232be40066080002f1a8a2880b40a3b00004e819ccc000c88272c008a5e033800320f92bc001e083d5a1000148802e081add70000e480360800e1d32dab0800604d2440020080c1db004a9c800abb125000bc0807c370006f8808433fb3000180dbbc0000a080582b000804803209de2d9000008806a060d740152080630d009df080ae,
  0x217c34027c08525bf00024480300874c710000ec800cb83f6c00222e7e380006080357b02637c803008000bf03897c801a0803b5f00bf38803a0800a9900942c8050080e32300036480d208000c508007e10123d100a60801231001b2480fe054118008e08052bb00311480120800c7700187880140800503014680806408008c30ebb7880503a0dc800be5b49ac004408c0b8d000014804008001af313d7c808608024df0a3b688070045c18010408010910022608148304dd001aa06704401e618c09000080800bb90423a080b4080062345dca8800c08280850000a0802208043f902a3fc80240efcf4004a08004093c61c080ea08010390018bc80d258700800840a6f4000f05495200030080110b008380800a0e639400200312a400040393cc0044ac9b5c00a608017270646b080060826f0300026481049ff90400180802cb701c5dc80040800283345f9c8014080468100f70c8034,
  0x8005290064f480342115b400c8080172708a79c808a080033b031ca8800c15d6c000180807217000470801614661c001e08056e700dea88008023f38004608019451467cc80a21b32580120229c38005c08015bb2f8ff081ce0ccafc0078080043f070ccc81cecd0d380252082d59500014c80a2080006510d9c0804808006170aaf3080940c62280008331df8001e08aba4001608073e700e5b080140813a1700020880220802a2f002e1480120800905be818080da1922ec013e063c100004421bd800a28aad9400060800713010c98804e0c503400360800191009f9080421c79040002616868001c080007f0800223081091002a080003b08001010b0e1500c8080006d03238482f2080481900e388801a0800eb90285dc802a68ab200006080028105898480220800d850021308074ae4658008210de140014080602f00043480400800ab526a03c80307b6f2403b0,
  0x8312ad00043080424596a400be08002a105859080560800d4f005adc8210149804016e110318000a0c98f40006080166d11bea8803683f37c00300834e6700069c8008080038f2c93a4801c64905c00360803217001fc8806685530c0032066ab800960802159002bcc828e080c6cd0003b082be08001eb129904804e54f838000408004d5d78470801e08a324000c0814f4700084c80080800455003424808808016cf000f9c805a5715d8000c03efd0002a03aa64009cc583a4007e080095900a42880e60806d7b0003ec80dc6dd7fc000608000e900fe88806657560400320800b150049a880fa080047f0ce22c80129ee170006e08056d50080d4800a44e80000720800577002d84806e080451102434081a80804a7d00075080680801a2300a420806c08007c303c7a8819c06c9f0003c0d45c800e4168ff00174082292d0000a882ea0c5b9c0018,
  0x8016e100f99080360802d710693cc8024081557d000174801e08034a5009ae0806203baf400de0800d870216e080c409df0800f20a38bc000c0808af10015c4803a080ac390001c88042100006b2fc69481460475e8003c080016f080035f0194e1002805de1000960800493035964803808009a9041dd480220b5290002601c13c001208048e50058c080940800af3025b1881622b3f8c016e0804963044a18820a0804b5900ca4480a22e296000c60cdd3400080801db702864c801808148a9001d54801e24aaf800100800119010b18806e4a35dc00480800a75008944803a08001e704e07880360800fd1031c5c800219bd780042163f64004e08006d932019881b008bd24d00002880940800b1b01cc80806e080715100022c8018080079d0057a48012d0fb100012080095901906c801e03dcf00078191c0002b6086fc6d00011480481a5224001a40d170001c0849ab70001388014,
  0x801efd0246f88048521fc8001e0b1f04001c080103f002db48008051c14000c0edfbc00840660ac001e08071050007b8801e77cd8c011e08002cf0378f0824e0e40a400961d27c800d608000e9039b0480d202cbf8002608024290014b48046028aa0013a080061f003904826a0806c97021758803abc514c000e0348f80042080093506ded48064080f94f000294805404721400380801d5300292c816c0717cc002c08a794004ca3542c0012089c83b0000d880120800043080004703797500c85d1de402a6083668f0001288130080035f090378805608a973500001c803408164ad0002948018043eb40026080083305252880d00801d89009a388026134dec00040800fa70019ec80d2032c70004808002650098a080cc08014b7002478823003d258009008004a905c99881020800b5d277b1c80180802c81001db4803a0800f4300102080060c58440042,
  0x80022d049458803c043080009e0357a4007008011d114e2cc80260ad038001e08009a3017c0c801608001c91af4f08018d2fd8001281218d00018358a0000880800841003750810e08027a703edb4810e08020270027d881b2091cac022e02d068001203369400a80805a9d000314801605f5c8001803c76800d232f31c0012080170f003720802638c6ec0058080610f01aa3c80380b82740036084de990000688004080062f00408080440625e8000c2972600024080ad050005a8802a080215f06e53c802aa37a10002e08002577440e48074080371b000b448046403860001809557b300003085040802e190846a881d408032f9026ac081fe044e4400de18b178002008003f5003ff8803c0800f0b028c908010082c2390000f080120ec40c005c0718cc005808000df080015b209bd5003e0800dc74a49f8803c105b30000a0843add0000b48032,
  0x80c24b000b70808a06d77c001e0800f5b0b81a080d40801f390025d8803a081096300099c800e96b438005408003f5003bc0800c0800047080019133c9590070080033b2bc42882d8080026b4b2a5881560c142bf000004806a805b18001e080fd19000f0c80360800b7b2cf550802a0800bb90027b4804ab1549804123638dc0014080064100391c800a0800b650c4c98806675eed400324f4338002e0800acf1c812c800608024cb007890800e080685900065c806608004cd02b9a881ec580210010e0a20ec000a08071e1018a20809e68a754010e0801777000d48803608004e11a866c807c08688810001bc800c0800043080067f0770c500300f714c000608000c505c2e080540800bcf0037988014088e1950000b08034025f08001e7be4540048080011964fbe4806c08019ab00819c800208668000fa5c5674008c08026ef00683c808e0801565006a9880e008029c300947880825830740180032d3c004e,
  0x31364008e4d3be005c608040eb0485ec81800911a8b00004c807e0826ecd000278802a6489bc00161806a80006081782100036c80501ccb3400040497c40066b662f8006005c328005a0800c892903c480663d2eb80044080566b00113080460800f43002e2c802c080103f0bc644802803fe7c0024081a86300065480201a3654001608a75510000d8804e080a35100042c800c08063e9000a44801296bf700002080080f03ce8c801008006df03ad7c8048080035b00504c800608083a700027080680805281003740813208000c57fbab483e48f4cbc03de08016f904ccb880100804dfb000528806e08001eb03f8a4800a080899b00c378802a080060d5fb794802008003fd1c68ac800a08020c502d8a0802c0800e57040048805a0800869007004800a0801c4b000a80800c0caa58001e78738c001e84c1500050080038f019a50800408bfb45000018801e0821c530005348036080163909f8a08018,
  0x8006a10cc9f080542a0bb80054076ec0002412bfe800240811179002610806e082887d000404802e0801c19005118805c05e04000100275a0002c260d28008a080018d08004c70149250066a68b48000c6092b0001c0890c910000a8801e0648e4001a138f6800b8080f731005b08808c1cf8a000fa0b303401020c3438005c03a0d0010008000ef2943308114080097115d698818608001eb00768c82160512100192080007f061c748008c3938c0006081f55f0012108024ac352800183c42e8001e080098f00c4948042089eb8001202134400540800f474e572c800a02eae80044080e7dd000190802a0218240012086de35000118803408027170006f0802a079f7400e6669af000120800eb9180f1c803c08036b902c3cc8070080236b0330fc80a4040e04000a07ada80002080087101c19c805e361b78000e,
  0x81e265000d5c80260800e71001be8815008004096f62f8812a080090704263c8044080b5a300094c8018bdde1c006c6bd5bc00063ed53800f608016eb0bab8c801202ebc801a40815623003290804c08000e501f2a88066080d82b003ad4800c086214f0001ec8008085c9fb00015481360800089077f88805a0ebadc03d4080155f1bb9bc80040cd344001208004810477308012110904000c08007db19edd480440801b4f0179e48004080be79007734800823ab5c0084084407b00019c8022275c5800780c23e8001a0563bc0058584a84001a080016125d18081300e23e00026c7423c004008063c10002ac801a1351a000046ebbd8001a765aac00160959635000018803e7b7bec007e63bb400124080bb1f005f588218080063d413a5885520800a31001f548070080080f1f22048014080069d00697c800c08058f10009bc80d608038330624188006080b131000a74801e,
  0xc24a0006c0801dc50c04b88082080009713446c80260875091000038811808079b1000b28803c081c34300009080146cdfa8007ecd1a440024080467b036704801e080007f17dab8802a0801147040d54805a07f4600052cf26c4001e0835533000180800608142db0016bc800e080043fad90c8804c080004708003a9043bc101b624e70c03c2085c831000050803c05a4d80138069fb8003a3ac53c007a4afa80025608116170033cc802c08002a10800679009b6d000a08078d900292880300800199359ef8815e055ea4000a44eb1800080801b25008d68803408001510597c0803c08005090063a8808a080048b409f5c800e08002ab032878809a08007c3002ab48014080047f0d070c801802b4cc001601faa0002c123848005e08000c508002510360b5067a6bb1d8000a6dc98c005408ac9ff00005480126973f8001a27c9f4002408001af08001bb0129c5000a0800dfd001d588018080949f000198802a,
  0xe7284005208031ff01efc0802401fff80032057e7400b4081f0e70000d483ea4d4ec8021c08000490611208022118cd400184af9dc007208001c11c4538801a0802af1099224801e0803cb501143880520800a6f022e0c802a0800bcb01d8e080c00424200030088f8000a8080011b00d11080360801223008364805610b8780022080017b1ba77c804e08d35d300001880de080578902b28480d2b26ff8001e0841ecf00006c800e047980005408295b7000808800a0800a85007efc801a0e5a500024077638009408004930167a080aa086294001c080a03f004614802a08082810153c0807e0ee3140032230a2006a8085152d000110803008005bf04d530800c042d58000a0803c01027ad4803c01c4340020080057701b05c804c08010b112c12c8032080008308000c50a8d910004080207d0046f8802c08018fd1cab90806655af8c005e081eff10002888012023b140032,
  0x87bdd0008808001b700a6e08048080056502ddb08006080083f27662480243a944c00427909c80030080ebd50003a880d2080016706b19c80f0020244001a40eee000601437a0004601c32c0642035a300030080016f1f9f5081ec1cde080002244b7400280800f0d43965c805006112c00428c096000123c54340024080085316274c80360332d80066080059f0b566c80a20800a7f014d28800c08056750039208054375748000c1beea0001c080ece900010880660802cff000ec480020764180042080594b000f7c80365d6868004c080072702cf70803c03d4e8002008028d900462880840a2250008a08145ed000dac805e345c0000a8080006b58e3908030080023905faf080200ff3b0005a08029e3000b6c800602d9700018080055702dfe0807e0c28b40060024cec004608005d500364880620811b210011848198,
  0x395a80030c75cf8008869ce28021608028130017c48420080157f23b56c8038199c04004e082480001e0801e2f005bb4800c03e29c001814a2ec007e080020b14c80080307e1220007008dcc000500801c090051e0804608356ad00038480980804d83012cac814208004fd10d8e080e6677c8400180803ba5008774800a08003f500c450802a4fdd3c0014080715f008aac800a0801105249b40801e02493c00440800c1101348c80040808af5006d2c800808bd13f000014801206ea4000340801025016f08805c08002e7082060802e1000427006654810e08057ef000498828a0800ad90833bc82522dee300082080022300690c800c059f7c00d2025fb000260f0c640066ca0358005408000c70faa908052080004f05a744803e0801a11000a3080460809203001ac480b60741b8001e080e66f003a6480040809efb00ac14804859e7dc003089b4f4001a,
  0xcb4c9800280805083037e18800e0818a7b0000ec81620df7080048344318000410a9d000241bbaa800140dda80006c030748000a115614006e02210800065eb5a40016080081501ab8080800805b67000880812c0803bb9000d8883606fa688038408032e9008da0800a01fb9c0006080020950b8c080204ace000048080035515bf90800c03a6a800400802a01003c188018080002f08000350963d9001e1478c4000c0b361c0012080151f03e25080260810b2f0027ec802208000df01d220801208323ff0002c4805a0210180012080f8a100279c801408003fb01bb5c802208046d30247f880240829d070000f0801e0e2194005416af7c019a06525800b2065a84003c080539f0155ac800c080268f0009cc801e08015f7002a78805a048da4001408050e301a984801c0804531016cbc804828a9ac003008001e745df2c804208008410022e0805c,
  0x90cf4000c335494045c082a4ed000524800a095ee4900001880180807b3500973880140801d4b003470801008b5f0003c14cce8002a0800949004fec800808005fb18af6c802203dad000300801319008bb0803c4b39a8002c32a9e0005426a6c800703000003913b38c02c08155f30007c0807c402d0801140804409000de0807e34f56c00e408010f3002acc80021eed0800540800a7b005110804608013431012d4802c0271940018a12b5c014a433ec8002e080687100078c804a1170b8001c5a9f600062080570b001c9c80c408018b30a03ec80a408028490067cc81c6359f4003020803e0f03f574802e0801c450076e08038080013900cd90802e0800025080002b0db54d005008012370021d4802209f870040e081538b002d24800608a1edf00001880024e46fc002a1417f0004c08000b5017f58802c0840b4d000040802a0801025010dcc805414092c0006,
  0x8168f1001e34804c1f54a400c252b230007c080236b000af880020abcec001005aa8c003c08001e75a099c806e08042d3007e40813608002e30d9fbc81106d53ec001e08029110075e8804608044ab003b64807e0800065080015b28e091016a081d82700062c846e080095f2eb34080540375f8005212537c002001d1d400424f4f9000180800e35642380802808b419700003080d8080012508001b7041581005a08193db00093c804209565a50000188024080004789b200801814b2f000e408064db0004f88024581f400072082604700051c805c080c0bb001d2c801c082cff50000cc807a0801aff003ce880300857799000088803a0800409063f9c80361dc2c800b410000433c3e1080060800bfb0141cc8048c81ec40030023a3c00cc2e416c000e827c2000100800d0300c1808054080202d006b88804a223aa400ca7349d0036205a3340220063d74004a087ed730000988066,
  0x800089080029302f3f100fa0fff3c005c1ef70c00ee0801df50136c8803203ffac00a208002410200c0801e08021fb00313c801c0800b23016fbc8008029f2401ae02c9a0038608098c9006d24800410f9d400864648400010028fe0016201b294000c310efc006608012730ceaa8806e042b1400100c5e74000e028ae00124080035f249b88801294d124004251e0d00056080068300b35c806a3c9e70015808074000040805c470016988024b871900006062a8400320800269051400800c0800bb90442b88034084853b00018080e60800241007d5c84ba08158ad001740801408001fd028558804008c1d99000048800602ec1400c838332400120800c6d002fd88024081792d00067080640768780020595808001608082d500906c812e098e00010809685a10000108010080021d529bf0806e02c08c001c0802a7305a1448038,
  0x29868002a080696500b1e4803c080b3770001a4801e0800119028410848608003fb16059c8020080013d012ebc803c02efcc0028080229f001af480260be81000420804ce70080b4802204e918005c032c30002a01e2ec0012080ebdf000118801c0802867075f60800e401c0c00d0220c2c002041b454003a08005cf08d630800c6f3dc8006208b557f0000148036676e2800d80800757023cf88004322b9000f807e580006a080273500135c80a40317ec01c2080215b02456083301cd380029a0802eeb00109c801001ee4c005a0e710800360800f2501df1c8054cce7240018025d1c002408018670f480c80c80801acf03d24480220800101045f18800c080033b050100801404f13800ae08001e706cadc8004263a9c007e1a5a2800360801183002ba4806602acc0006802b4b000180803acd00c7c0801c08019a9002328808c,
  0x809f89001790801006a890001a0800e35033a048016080262700279080d80803d73040da080020801445001fcc801e0800f0b058de0803c1c6948005a080128f0e306c80160672d800bc48adf000180800265018b208022072d14004a540c98002e082218f000b1c80140222ec000c2c27d400401b97ec00180805ffb026e7480420808ce90110b880e4787a70013ea2948c02b206135000840a882800c008003ad3ed2288312512afc000817028400240a1c2c003c080c857003a3c80220899d00098080b9510004608018080982f000350803c08014e7013f28801808137c30003c880340800d3d1413608044083728000ab97b4c005a0801a7d019e90802408317ed0001f8802c080055d003af0803c080043f127318802a095a4c000c32d0a4002a0800cb53bd368806c08009591f10e0801e080275500695c806a080d2830024f083980803335000ce08154,
  0x9253990000108046080011921060c80245ac2640024080069d03a32c804e311b3800149126d000100800dc700939080141ab16800300b81d8002a59c99c001e0800fe90037e8800a0804955013dac8080081ada300122c83a8027eb4003c3f757400060804c1b0008b0802e02abac0012080582b0194d0800c081507300070880a21cd394012e0800851193fb8801c4c7640017a08be0c700003c805c0f92d40006138fc80006080a2790002ec807608c0f4f000030801e0800443004f44802408005ab047d6c802a080017f075eb8800203dab400c4040dc402a2c02eb800fc0801efd0035f0850a41e874004202f288003c0800fd903bce0807808004a9078b90800a08011a700ee5c803c0804f2d003cb480480b6844001e0800d011f249880c68c849400300801f97007ca4800607d3a0001e080259f067974801a0decb0002801f8600008,
  0xa1cf800360800061080015b04c21d0330083128f00077c81740ce5f400b401c1ec0048725464001c08006ad12915c800c081c2c70001bc8042080042d006bb880240800059080009505b8c100920c9464030c08001750109dc8108085277500016c80100836c5f00038480485212ec00020801639024640804008040f7019ec080060800e7d01e66c809008003d100caa4803c0800089023754803c0637d4007a0800049080016125e13101921d914400fcae8894004c0800049031434802a3dab98001e08024df001584804e31d49000720800065080013702933501082d6e7c000c080016f0ebc4480180842ad3000504803229cbf0005408018df005198800c0803b9b000730805402cb48002e035afc0008082f19500005c801e08d4ee1000020800408027c503fc18801e08088f30126cc840e0f21c002d20c85e402761010f00028080b07b00a260800203be04001207737800a85833d8015c,
  0x9891c000802de0c001c08012cd004f7485d2ad0de0001e0835ea9000064809a05f970001808001c1049e00802a1785cc002a8f515800669b787c00620800e8f0c1c1880a008007270067c880620802c77002b0c8022080028120dd80806008003e507fbc080320201ac004e09298e300004080340801d9500241880e401e390009208001cf54965c80b208004930046f8808c768010001279697c001608097150004e0806c08010f10172c880020c877c00d00804fbb013614804a25a1b001ae01e354046e080db17002178802008eeb80028080023b065b08807a080028d080043f00ee6500e203b250001808006d30658208014378ec800120763cc001208014a100d690804c080092f5f614880ce0800b9325a38c803602fb3000be0800df30118d4806002f9040002080f5990013908042080009505011c8070080146b038b44801e06c1b0004e08009eb02ed0480e6,
  0x80157f000d148078080bbf90005048066080006503cca88008080028d008558c09c0203b000a608003f5097c5c8102155ee0010a0800a3938681c828808000df080011502546d015ac2fc88002408009ad025200806e08003cb44596481b45e0b3c000c080024b08002ef028f75001208002831f06808026636c64002e0f0fd80006080013d02a684800e405b3000b8372fc000540801cb70b275880262f7e8400049a422c00060890809000078800e3185d40036bc2d3000100f9a50000e0a6aec008809282c01b613624801e2081cb7100029c814a0cb8a0007e08000350549d481fe508d18010808000a302e468801c080142105f76080300a050000440800e350060088010901ba800540801fbb00cab0804a080095f015dfc8082072ca80030080950500250880c60813adb0000cc801a0aeb9490000088028080007f08000c101e6490044091960f00002080280657f000a2,
  0x8000c108003b308aae100543c2a48009c08000e906564082180817c6b001e5080cc0802b7b003848801008004810f6b58805003e968001c9a1b80001e082bda700015c801401eb5c001e0803d75002ea080220806c5f000fcc8140364fc4006602759000184c94e000220bab04001208002dd96d638800c027660000602e8e4005008225050005a48022033cf0001a0803fbf00ff9480820800c5b043cc8801a306644065e080003d0fa1e880aa0398ec004c9ffbdc000c01c1f4011a0834dad0001b0800608001eb03fa5c8014080aea70047cc806c0811197000464802292a600000208002390959e480220801607151ab880840801b59017d9080620800b51186e3c8082034c68002a08003a9619e3c8020274fdc003c0a4b24003a0800c11342858805c080083300ad50806c08000ad080029307d579002812c078002a080abd7001fd4802a08074b70046e0801a080062f00ec54801c,
  0x8003d7004da8805a080034700777480460811eab001518800c0800e210297f080080800095080091d01b7610028038a90000208029f300304c802e0801e2f035790800c08020a10037c88018080206900e898803c62103000060800b47479d84804e049f38007e08000df0800355023de5001209cc78000802b598014e08008bf005a24813ac6749800600807e71006778866c08e112100001080dc0801e4d002868801808001f70147d8801e084e41b00024c800c66d374001a084d7d700014080581986f0003c08000e90117a88024080969d00057080240802bf90aa4d8803208006f704a344802a080033b021ef080ee0249b400680849cdb0000948006080033d326c98804608777d30000b480a208eacd30000488006081f8c5000cfc802005ef4c002a14a418001c1963b000368b0df4006e082483b0000b880069cc30400a21a4518006a0c599401940ffae4031ec059e00016553974002a,
  0x11da2402d60800ce54102a0800a44f7e40002,
]

theorem S0 : RSFrame.seg 52999995000000 52999995997802 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400010451454404515554515514515514414551551511555555555514445455555555554555555555551555555555455555555555555555555555555555454515555455555455555555555555555555555555555555555555555555555555551555555555555551455555555555555555555555555555555555455555555555555555555555555555555555555555555455555555555555551555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555551555555555555455555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999994991808 0x0 D0 7648 = true := by decide +kernel

theorem F : RSFrame.finOK 52999995000000 52999996000000 52999995997802 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400010451454404515554515514515514414551551511555555555514445455555555554555555555551555555555455555555555555555555555555555454515555455555455555555555555555555555555555555555555555555555555551555555555555551455555555555555555555555555555555555455555555555555555555555555555555555555555555455555555555555551555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555551555555555555455555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999995 * 1000000 ≤ n → n < 52999996 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999995000000 52999994991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999995 <= b) (hhi : b < 52999996) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999995 52999996 RSData.cov b hb hlo hhi
