-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065326
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:56:05.3461+00:00
-- url     : https://prove2.me/submissions/f12914e6-f22d-4b9d-9cb0-a3551d99147a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065326. Every even n in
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
  0xb7468900000480460802b9701b720800808008530059b080840803143014d088058081b875000438803c145aa0002008165c70007a0801c14fe38001808009d9652ed8801808009250baaf880a408002ab014080801c642288000e08601a50001b48004080121d0054cc805c03eabc00460806c190032a080a4038c08001e092ddc0004769c2c003e0870609000028802808000b3147dc8801e08006bb322cec80084113bc0070313e54007a080bc99000518815c03719007ba01b5c40032054868001e0803455001da4805e849a2000020802e2d0149d480040281ac002a0801c27030480801e0454d400680813cdf002b3c8024224264001601d40000120810d11003bc4802c081fe850007048006080059f0480588016080219700ad64801a081bfa90010488028080148d066e88801e01cddc000c198d2c000c082464100086480320b1c28000c08022750063a09574,
  0x90d88000a0804b13007bb4804a0800a93228140801608068bd00137480140838c09000244800a080002f0ae858c08a08001fd24801c800c08083dd0010a4801e08044a10098d080122c736c00720814b4b001668846236d284036c080158300ede480140800043080018d8a990500040947f6d000024800e08016e1031780805a5be0bc000a02b578003e0800b11292e9480b4080006d033cd4802a0800dfd023980804ea2c84400120804e79000c40800a1f20cc002ada79d800125ef47c0014063fbc000a91eac8002c0803145032920803a065cac00141620c4004806ada4007e0801aad0025d88006080010f080023301aac5000a6266e8002608007e112224c800c034e44002e05f5c8001408026c90859d0808a5a2f74018a089a6c9000018800808000e93366e8848a0b4bc4027c03aaf4005002d164004802a83c000a0801091247db88026031ff40018,
  0x42483c00060803f5902a9f0801a553994001e1633c0000a2c865c0030080169f009ce48018b47b9c003c0ed5c400060fb6e80086034a8c00600801e0700121c801e08004d503ef50800a3fec94006608005813ec01080300cfbd0004a08000b30800139024a95001267757800400b3958002c13454000640800119b0c088804808000d3028ed8805008018d1002648805a080044f0122b4803601a5e8007c08003a902a4b080b408020ed0015a88002085a26f0000648066026ee8000608000a776649c80100e89ec006e0806db700925081da064ffc058c080da5100204c800c08003b303672c800e08000c5090ad0805a0800a7f0abb3c808208051a30003188024080016f0800407016ad1003608306cd00006c809c09bba4001808005cf94e204801a2e9b6800220841a0d0000848014abc80c000a08002f90051d88026080c3a7008ce48042080c4bb0012f8800c080043f003e8080cc,
  0x84cb9b00005c802e080008b08000d303f9c1002c08013f90029a8800c029db000340801e6d038ad880300850980030080022d013ea8803e080b5d5000e248058080021d025824801e08003593098408018080033b0800851004711000c01e0a8002404a010002602bef4002e08001610136f8802c0800985005e9080240804d5100e4288088127a2800960801aad02da8c845808bdd9100004c819c0cc8dc024e08008cb06c8f880540802627000d00804004e1800014068458002e08003b900dbfc802008004c1080063d00580d003a080018d017a18805608028d9000a84806c13ec7c00340803eb900c78c8014549af4004e18e9d8000a08009252107a480ba08001cf0120f0801e0527340032027eb00034067638000c084a6f300015080ce080204d00196c806a080010d014e80801e080040703b27480122411a00024080015d0df1b8804808020c5000bb88170097178030681943c03ac0804a6b039d748024,
  0x80039701af7c80a4080107b05c4bc80220803091004bd880600800cfb032fb880266cc55c00b20801d1b02c718803206d45c005ac53c8000120809cc10001e4804c0800833001f4480380ced740012546c70005a03ba64055008006795ea1cc83085307f400060800133105a40802208000e9181704801a08017cb005b18801608001df00ccb48012080060d033798801e080004308000ad11ebe5001208097f700031880200804f750024b8804e0861b1d00002c8010080032b08007730055ed0036081d2190000908054032358003e0b6ce4004603498000066b36f400620800623004cd0800a1918d4003808004ff003f7c801e080394105b3f0801002841000a80800665008580805c08002dd151828803c08000530738708036d2dedc01a85dcaec0002057490058e08181970003c481b637c9b80016082b1d50009fc80380c719c00222655a80048080047f0f4248808a1d4d8c0074,
  0x2f80c00a81ed0e4004c08b96650000248054080c93d00042c803e080b269002cf8801e08008150e1ddc80228edf5800b408029ed001aa0800c080042d00d90882dc0805c39000630820407c2a8009608008e152fdc48020389b04003602ad30002808001b70103e080c20838c7b00005c80160801b310ac7108066080017b2a66cc802003087400467346e8007408011c50a2df0808a0315040036080ecdd00031080301e23f000120801ead00232c802208b3c8005c08111ad000ef081ae08004bd10f3d4808c059ffc007e0856429000140804e097ab4008e39b1d800120316bc05220800373065520825a064f0400060800577267fa08016053ff4006e08ca051000088800a1c45140024081f8c7000624801408005f3016f048016c83598001208001c10568bc807aa6adb000280809ef9000b4080026e458c00280892e1f00009c802608000355cb6608046,
  0x3376c009a0800a49002280808408d5367000048808c0567e0001807145000181ec4000010022c2000180e9df0000208016f700dedc80580801147014cac80960800871001cb080c02a8f70005608002ab00ab2c822007a85c019a0e6590032801f7a000b0066680001601fe3c00200803235001f348078080006142e32480d208011d7039b80809413bac8003c3553e0000203146c0016074cd00038080009d08001a503ebc100040548e8002c0bae20007c0bbf68001e08038cf0153fc804427f8e400700237840048081b0b30002c480720bdbd0001a0802b33003574807e14bea000ae080037700d0e4805a0661d0001057a35001b2080484703089c819606dce0009e030e5400a6140dd80108032d7800980814c4500101880127940bc00c4080fee9001944806e0850d770000b0801e,
  0x51d2800ae3d5bec01aa081b7db0002c880f618535c02b0080040900414c8012084566b000078802c0a5380004c08008e108009eb0018d900a208010f1260c34802a080023303ecd080060977ac001e08008db056568803008004b10230e8801a11908c00d8a2aa4401440816ef1001abc813201fdd800040805eaf001b908126081c4bf00024c801e03e748006e08003c7006b148006080135700aae0804c0800527016788802008026c30006f8805208010e726c37c8060080082700425480085d7ae4003601eae800483095c8002408024c50108b0808e2a6fcc00243d8a8c021e09119000a00804a03000a5081040802e85000de8819008052a5002418801e0800011862554806c080081500fabc8078080b1050031d482de080051b32f5188060080024b01f4a88006496aa40046410970004e08038e3000b4c800613bbe8001e5fe854005a295788000e0800d13071b648024,
  0x80078d27ea80802809183000320a1384009a0800a130049c88170616a980372080031d16521480480801c99006b9c801c03594c00560800e710029608054073b38000608016eb00e804801e0803e57000710808202dbac002421f9cc000e0801cf300611880240802cdb0310c08094045198001a5b65ac001608dd8cd000078806c08021970330608072080933d000264802a0810be50001c880240808c81007da080120801c8b003384801e080004708001a5164e810036080605f0002f480602ae5ec00a20840e9b0000f081620803ebd00138c836c08bbfcd00003c80de080269b000b88803218aacc0024096b8c00606c8ecc002ea31970000e26ce54004c0800b57006f54802a080d6e10071588044671420001608003a1080052900a77d01a00401d40018115b0400303eb30400780d0f340022080092b0b56b0801a080cb63004f4c8028080585501a874800e6e0ed000cc,
  0x4cab2c000e080344506fce08010188f400200067fc0003a08002390696e4800e06de50001e4ffafc0034080f86f0009cc8024091e4e900003c803e08001e76465f880a06437e80002082a6650005fc84aa080018524c1908018056a800024019ef800040801d71076b90807e0801f4900339c802a082af130001e080180800067080048104c5f10072080005380982c80780808f8d0124d48006081a5af002130801a08000df08001fd04aaed002a0851bfb000038803a080553d001194808a08002dd0251408060080011b037b00809e0800509006a3c824c04ad9400c00801f7515acc4804c08028310011f48042080019900c8d0800e07ed0400100800745019a94804e10ee5800300806ebd0016088230180000dd9a3c881bc0b37800004080d62d0001088018080db11000798800c08bf7df000030801e0387e4003c0202a4001a0374d80052a84f8c000c22df3400188b3efc005a0345180014,
  0x3e53e8001008025730f8988804a023df4000a08000b5052320802a08005296598d4801e080023b00e3d080084334c000a20801f390894a48022068f2800780813171002b088006022fec004a080079f6b0f6880a008030ef0138488116080726700034c808a6d652801989775880016080607900d2b4802c08001b707d83c801808018f500a264800a02a1b00006085222300018c81040805c0b00102480be0800061d71de081ee08016c3042cdc82be0deb48006c323fb000040815db7000138803c08000e33b4d50807a087485d0000348054267bb4004009fe6400561e4ef800040434a0006c04a1780086088303900002c8172ce50c80032080c59b001754801c0806ff500645c80420dccc800540801b8300c1508024026ad8009608059f300a5cc80060ec850006e06fe5c01fe08470e300015880221a481c00060830ff1000048801e080c7630063e48018,
  0x809220008a1109f4001e2b4fd0001232d57c002a0803ad501006880120802b97072d2c801a0803cf701e040804009174000de080408700210c8002080146b009580820a04966c001c0ad51404040fc9a4005e04887000120800035080003d1d3335009c78bd54001861f10400620801e0100532080360807169000d6c803a081223500444080e60800f6b0028ac802a0800cf7006aa0805a080689f001e1c8022062da8005c0802353003a708058084840000208003c7c956e480640802c9300ddf4806e0802c0906df88808a08564790000bc801e822e48006a965c7c007e17455801a608003ad036f7c83ee027450021c0804285021bb8803c0287a00002080078d1ec56c803008005ad0219c4802208002f900ce2880122a510c0012459db0000c45f3a800540800e5d0b12d08008080028d034a608030028f0000540802dc700990880120f77d40006,
  0xef8e0004205d0fc008a282588005a2123dc006e1751a8000c2441e0013e0800281006044824a650af0003c080123104ac58801e08002ab06e70c80b008427c90000dc802a0800db704083880700801997006a3880561a9e2400640349a4000c187224005c0809cd700aed480ea080486d030b5081248d9e8800260b3f8c0214080f5c9000294800803a0dc00060801b0512eac8802246833c005c22487c0090080003bc8392c802204eeb8009608035b70004d4802c0eec0c019802761403240800cb500164c801c0800515006a7480301b18cc00180800377007914801e08fc955000018806e08000ad0a6304811e7e342000140802f5100a7f880ca080028d007764800608016691a8e7880320800647004534802808008293176c48032080036d00554080a2081ee1b000104800c065c54001008089810001ec801a12fd70002e1a4e4c002a,
  0x80002b07887082940208c80030083c24d0006788024080000d08006fd12828100140648f8007208052b100442480061d1248008a0812ab700177480060810e470001e88018080ce8f0001d8804c0801471115c80802c08006f7009488800c0803b3900c4108024091b6a30000288036bbd3bc0054083e28100034c807e20a188023a08002e300c64c825209a21530000208054389948003cbe0a8000160801bd7028fbc80367422a800020824f890001cc802853ec74006604573800301403e8009808b816b0000588076237b34019429b204000a3cc3300078676c200092634264005a0801ead00f668801636b004001e07f6e00048080024102fd30801a08003010cc48480f4080102b044b5c81807b336c0114029124000823d64400dc01da6c0002080215f04bbc0808201db2c001229fda800740a43f490000108078060ac00010,
  0x35ff400180800c8900219c80020838f0001e0800ae500d36c8022059850000e803bfc00060a1df8006a23b26c015e080099b193cd88196082349d0003fc815c0804043005364800ed01ac8000a08002dd385f448026084b3230001b880300a7f38003c054820000c0800d212c6f78800c080033b005a10806608189d70002fc80e408023ad01f664801c0819dd70004748174086dcdf00015c81c814e6d400cc08004c7010d94801a08001bb0138a0804808dd1000120c8c9ef000004803c08000c718530c806607aaf80018080181d05c8b88030c7c34800160804f49002cf480aa081244b002c48809a11f58c00fc03924c00de08090530003f08336080172700306c804208023f306ea008018028a700074080033503423880181089c8004e0801f0f000acc8006161ad0007008017f51ec210800808006a300ad608024557578005e08001f7207cfc80200d7f140046,
  0x4ea0000ae19cc94000a080759d00057080660830b4d0000b4800e08173e30000e8803c084f747000070807c406608018c08038a70020a0816e080098f00b43c80080e1074006a788d600014052b880024d43b90005a080161914819c857c08012fd39f1f480360800829002338805ed7d36c001e0840600006080eb07000264800e080041908004cf0066e900420800185065ffc800a720d20011c0800bb90204e8803a071afc003608472990001f880801638b8003408002dd048360805a080289700a2248230080dc93000ac480f608002690141e080300b24c000186758f0001e973784001684f618004e0800c31020fc4800c0801f01044c04800e0803335009e68807c01bba0001e4886dc0012080001f3fb880800c08008cb128538807a0800a2162e1a4804c0297840020479b34002e080016f080029501a94100fc0800151025878803603525c024c80aaa40240,
  0x2631c001a102458001c08010bb4e61b08056083706700016480b40827cf500007482e208007cf0c3278813e0ab1940036083d8430003108036cc541c00060a58869000008801c05496000780e7f3000060800b4711a114802408000ad5457fc80cc0270b4029a0801ad70afa10800e08024850275e4800c020f6c001209c575b000008800427b3d000320801237000e54801c0800035051edc8026068098007008005f33104e880660800883d72a04855808002f93c317480a408031ed002e9c80402006dc000e08002a56c4a6880603f47a8001e0dfe5c00363a4aa000060802cb30022b480240841f330001ac8004130df400ba063c30001a04f36c004e0800fb500a34081e40801af306f7c8807e08057a1000324800e0801e95007520800c08004a9082e98800a0800c07016be4808c08051f70009f4800a08002093609a88032082c06b00005c8060085fa7900010480640801d950a9f74800e,
  0xb64a8000801ef88008a20ab0c008a080037301b5f080f42634d8000c028b30003832b7c0000c2ac968003a54d74c001e17e3c8009e3f8b6400880801367007974804401e85400520bc100002c01df6800c0080013908001eb106289011a08003b900bd7c813801ba04008a05fcb000340802513000b2880542767e000186f4ef0006253e6ac0016084b70f00024080a8080015d0fc5d0825208024df00248481ee034790007c0849d800320804e5f00253c80a008012b3000c0c809c08000350533dc804a6574e8001e0f35ec006002b4fc0070090508900003c8096080000b5be00080440800fef003008811808378ef0000d8807208005db9b379c801a04d3b0002808001b1036ea080680a265bb000010802a082a94d0000ec80ba4b34a8001c080015104071080180800209013f2080b60800ab50017cc806c08bbd3b0000448070,
  0x3bf0c001c080025717b614804e080406d005fb88006259c8c002608028bd023540804242d5ac000a0800e4b18dc6880de0806bff000294801408f7dc00160801edd02fe98801a4ab814010008068e10162e48032080305b004d0080600800059080077902954100280804c33003cf0806808004fd20af2080580803a2700411081b8aa35000244085a2110000d882b808016eb03d128807a19634c0058079f5c003e026278003424d9800044080007f08000890269f9007c080018500db0080c25e3424004c073194002487ab5400141aaaf4000c0800043080067f060cdd0006abddf0005e08000491446fc80200800a490e297c8018080546d01820c80160801cb50228a8800201b76c003c08003b301235c80de08063e90127c081484d15100120080004f194d3081522f4d54006a0b5cc802300801565124478802e080096b009f24801e0800d3f0e53808050acc4200046080e47100030c8036,
  0x7f42c007809a63c00040802f4d0091a480600a8c3c004802e134008a080044301c72880c20800125122ee480d008022e5003a748038098efc001001aed4001a0817983001040804e01db1c0118028f2c0380360a54004c16ff4400140947e350000148028081e701000c6c801e0260e8004808328670000d880a2080d6c70002f4805027736401d20220b000e6055654007855cf6c00120802ccb0073908022092e93900000c80201f71ac001c0800107080011909fc6d00960977ad9000018800208294590000948006089a5bb00002880b2080b26d000e1c80841aa93c000c1cfbfc00c008072d9000594800e080233502786880a0080c313001e1880b008007e103c0f8801e0804a5d00041c807c0b34cc000208004a34aefc0800a080010d03267c80c608023270085e0800c87034801b80800d1f008e58818a057324035608041ab00a6488028080f7bd000b58800e,
  0x4fa6400300c0ce400420198d800064044b40018080491901dbec803608000b5669480805008000c11f0520801608001c15263148060081b089000474802608001f303611880c42285a000900801087008a008048080bbc9000c3080b4080015b08002ef03e419035a08073bd00096c800c36e37c000e2d54a0001808cdf21000070801e08bee5f0000348052080052728875080540803299006708811c080063d143f50804c09b53db00001880123719c4003ccd859400501ca0740028080346905499c805c08180e5002614804601dd7801be0815a57000ab4801e0875775000190800c0841623000088801008072670099788020080017b038ba88054c1e1d000120800b6f3b2084843825703c017a02181800700801145000fd8807e027774001839cd2c0032198ba8002a080091d03fc7c807c1d259c0024780cfc00780802f41009b7c800604aad8000c7192500026,
  0x80011b0105f080060264cc00200bcb4c00a038b04400140807295002404801608003770445b0800664d10c003604831800380c4a3800240680e00024081213f00183881380c21f8001608116170005f485a61ed6b0000208162c70000ac800c23b42400042b9c5c001a080732b001318806a0800a97003804800e08001e7483748802208117ef0008048036471528001a0806c55001d0c81000821d670001bc803c557214000608006110693c0806823ad30001808041b70112c0805253e92c002a08025f7003a08800608007d3003564801417893400541b350c004208016190056988024080028d00d2e0807e0856eed00008c802a080834d00077082e20840c750000648180080161300281c809c081938b0012d4800a08000074536c0806c08037d502146880181c627800300800cc70039a8806808018b90022788036a8be94000c08003c70054c4801c080335f0355748060,
  0x7a486c006a314e200054080028744ad38801a0801bd700122c8040080402b02d4a480ec0281d4018c17bffc017a080006d080007f05ab2102d00800dab11744082f4053d8800104c92d800260800ab500a5c4803a0803c5304846880120aa4b400385b136c003a064350000208009fd09cf34800a0801ad5015ca88036080002f1e5e44801a026f08002807b97800420803cc700369c802028c3f4004608fc8800060837bcb0000cc802420b16400080820e55000224801008002d7092274805a0800ed51f1520800e3b686c0010080124103d8b4801856f31c002a0815115000de0803c0801ddb03181880d8354be800309969a8000c08000290e1000801808002510ab4b0804a08008830022cc80220b95f8029c08003350044c084bc080622700bde880587e21d800320827b95000514800a080163900276080122db9c400ea06be980014061f000028,
  0x8041f90071e480940800049c3a014801208008238a29b8802a0801a2f1939bc800208f6b57000010801c19fcf8000e0800b570013dc80040802e330014f4800608011c3004ae8800e083e51500004c8018081009700010c801208021a102d9388046d888bc001808000e3080042502e705009c08000435ba004800c0802419006d8c81500412a4004a080375d006538809c0808293001100801e08006410050a4800608001df083348807e01a9140174080432700559482141a4f5401580804307018cec817208078ad0022f8801407cf30002e0595bc008035381c003a0800af123e56080b6080049d3255a4801208a1549000050803408011810117a88092293a7c00282a4b0c00a2080396b01a6d08030279810005a0813e37001ee480aa1ee34800846757000066080044906e614803a08006410c6fc080022776f4000c0247e4000408019ab0024b480c00800047080024134335d001208051f70039d8805c1d90c00066,
  0x3b3e94000c0c1f8400de02264000160ad88c0006029bf8002a080e27900186c805aae9d800030b540a000a4083fc310000f880c4080004708003a907a851000e05a3bc005e080042508004fd00e779000e056eac002809a3d4005aa5184801340801655059bf0819c08005db01def881e80810d0f0003e882e8070718001cc4fe60000c020f8800180800c11001488800608172a900117c80080806dc3006034804c0800dc716f95c80b61b06e8000c080138b01c4e080165ca12c00240bf61c001e080015b04f29080980809c49000680801e1901d400061494c8008412e3f00016369d74003008011fb001a7c80121fbd8000ec080aa95000268801c10989000120800083360f9c8002aa3168028208010a501033c82d4080049d003c0c80d20566b800540802287001e3083d40800d850017688042085698d0002748006080a6df0007888012,
  0x8125e7000374804808007f7003a84812a08028ed03a1b880140e728000a008016ed0051c0823a0fb454004a093898001e08013d5000b6c81060824e6500015080bc080c51d00024880c0081da9d00030881541efd5002c00807ced0018d080483217c0000c72fff8003a080047f3469448002084e96d00007080060882963000044805e080089f051708800c080006d0bc97080420800313126b64802a0800fa10b854880428523cc000608045bb002f2880360800115080015119245d0050080309109575c80ea5810c800f60cae1c01c608bc74d00009080a208018b3043c14800608000c54b4ec080120800373009c6c803c08790c00060802d49007c98808a0802acd03ca44800c080031d080094801a0800329004ee8805e03c00c00a8089f68f0000e480320217b800346533a00014318f98001826bbe800d607628401be021be001320807969001c4c813c1eb4b4005c4e157c009c,
  0x8028df000d68810408596c50001a080b285b00c00ba9a4f5800140802d1d00076080600800d3f00cf208030082ccd500010080240b2264b0000088090080158f00aad8808209b972700000c8122019750027c080469d04cad8829e08019c7003dec807e08284ad000060800608025cd01ed5c805c0802e03056344804c038a0c002a888510008408001b129cf58810a1d76dc002a080003b080028d08980100400664800042080a4d10023dc803208010f1002cd88036080443f0008e480240801b8300ff8c81b0021e3c004e0809b3500fb1880780807f610037788058080015b080044502c5c90006082ca9500006c80420d342800bc09b74000220800049080058106dcd503140881d7300008c82820832cc30000d080520d3a1c003208014b1005308800a0589d40006a64f28005408007370c5100801867ee70001808000df080018d014e2100561dfe04001008069970002dc804e08001e718ba18803801f7d8000a027b4c0014,
  0x2f0ec019e08001f308002ab0076a100d8082a5ed0001d080240844b130000f88028282e28003258ae0c006a08000530628e08002080139301a9cc800c569cfc0064080065b005b8c808c080c8cf00016c8006129508000442e3d000540809b59000828804ace72fc0076c55b48015c53b11000483002a000e0080134510be608076045a2c000c080049300b3f48006080004f080033506243100860803c53001a6c80220800cc709570080200247c0001c08009e3002ec8800608002410160d480b408004d5018b4c83781e81cc0218080e3c000a0804cfd020e20802008322af0000a0801c03088800980835b8001e0dfda400760804b1f003a5080020800df308869480aec0a010003cb95588002e080001308001df1310dd008a08065c50007988002874394005a34e13000460810dc5001fa480141124d40030082773f0004648016080263f09a290803e67e7340016,
  0x443898004e08034c90042cc804e080023b0062d0800c2f25d8000223f8b4001e059e88000687377c00840801813001c0c808a080033d01e790810008005150cd17080600253500002080548f00538c8288080042d40e73c8064bc1bdc00a20b1b10001a6ff7c400520800e5900499880fc080051b287be081e6380cdc023408001cd00bf94806001db74000208001b7020288801235b7fc00700806b8700bf04800c080139d1cc2b480080800083080015d0237bd002a83d75800c4080280300a92080200800815005e6080a82b29d000166d1064002687711800360a3c7c021c8dfea401ea080028d01b2a081203b06a0002012bd2000160802327034d348050080333501906c800a50e8c0000e080002f056f9c805a061070004608bb66d00002480fc08002a545d0bc805002e7fc0016083877900006080927743dc00600b84f830000048270,
  0x8cc499000074801cb035ec000e0818c010009808004b3584800240c5010006e03199c000a080568d003540800e29f24c0084080095907b55c81a21205280162080031d0383f4842c0817ea900245480120846795000498802a0803f650004ec8048080035b01f59c806e08f4b8002e09bc64000608006a301c5f0800808009eb00e4e080840d2c3800cc083fe8d0000408042080065548ad74801816bed4003c080017f08002590108950018080006708000d3034f3d003c2e559c0042861aa80042cf03c4004208001250127a0800a08291550008ac803c1f0b6c005408001b731952481340305440052650820023008000e5096d4082d60850cbf00006481c653308800600810271000258802c080016f02c5d0806a08030850040748002020948004208572d100004c801808011d7001a8c8028083d6af00018c801e150438003c080005307bf60805002eac000c401d4180018,
  0x1c302c003c02d12c0030080be5d0019bc812808007db07a96c80d00800eb700185481a4080eacb00027c82f4081e58d000624800e08003cb00ae8080460a81bc008a0827d6d0001e08026080018508001eb0342d500524384b0003e0bedd2d0000048096080050b00464881660800709027aec8026080392504517080781775c000060803775000f0480780802507003344801849f4b4004808009c7003994803c65262400a008040b100d5fc808a04b1c80042036a14006c080dd5f000114803808c7a810000348040080013704263c80080803f4101d45c803a0800287012f78803e0cfddc01420833d3900058881d4259a40040808000a3089bb0816a08138b3001b5c801012942c005007054400584b5acc000e08017f502e910803008001bb031510803008001e70238d080900804417002bd0801e6a51f4003a01e3c0000c3a4b0800380805e2700fa58800c08016db0021208028509f10003e,
  0x6e834000e80fab30003e02843c0130b1c5f40036080025908db88805c0802f0500a3908108080058f00cc20816078b5e0028a0804f09000334808a0adf5950000088082080640102298c80368732b8001e08043eb00e6ac803c0abf35500000c8038080067901528c80e2080b7ef005ca0801208009a94a0bec80140e233400a208001af022ff081620800a63774c0480de5b2430002206431400063e9040009026e4a0001217ae64002403da94001a08000c1371f80804008017270b34008014137638004614c0dc011c0710bc04b0080075701396c81140813b49000fac802a080049d2fc5888034080107b447630800208002410a62ec803635dbe0007e4272a4001c1dbe0c005c099f8c000a080023b01d52080541679280006708144005420364c000e08015cd001648806408001af066de0802a1484f400908b746c000c,
  0x80199900fa3c8012080f5c90002d8800c08002ef07a44080220800a99355f8c806e080017b41d820813e040c0c02760807f190015f88030522e98005a082daf300058c801c0802fc300077480840804f81011634804a957c5000cc10000671aec28801e3f27a4000408005a7042e7c804208020510050d0800e0804b8500064c800c0855dad000134800a080121d0472088054080389900d800811ab73c0c003009ad03500000c80a20e1d98005408000973d9380806e08003970091c4808821cb7c00de22d1a8052a02b22c002e1f56a8001408085e1000500807808178c3000230803a0802ec304e75c809008001330560948066080a3790004508006080119b001fa4800c080919d012114801408068870005848024081dbf300047c8072080540d000368801c080594b00f000809e080e0530001fc8022080008b08001f7285d81000202cf5c0042080be8d000988805e05d5c4006e2610a0006a0be2e400c8091fd83000014801e,
  0x6991d400b021a78c0004085b933000054801a0815e0b0000c880660c146fd000004803a0810895000168814a080037100b3c480320c364000180a62fc10000108072b6ecf4004c080538f009534809208013f90055f080660800829069274803c7187bc00c00718dc02e208001910094a8824a15e6ac001e2a6b58004808000c11f9fc8801e394b6c0026080010f08004bd035f8100100800185066f60800608005c90747fc80260800fb3001328820ad3cc3c008e081666d0004c8815c080006d05b4a0802008000490733a0805a246af400242d403c00181d5fb400340846b350004d4800808002bd025afc808a26e82800401d1858004e250bcc00264e2140002a080098f05680c802e080134900111081bc0c3fa800202d98480082080864d00b30480b408087f70014f4819808007790103d4815c36caa40050023f1400467d9da800140802c5900b630805a,
  0x8013ff01bbd880480802d650328e8802aca5764001c056acc00c201e808001e03917c001e038d7000a608037d5000f3c804e08001cf00abd880180800b23001d28802408004253511b0802a07b26401b808008690076348126263d40003c085999f000058807e080529d00206c8334080074b07dd84805c022a3c00de0cfc5000040763f8006608006bb0482c480260e7a10000a06177c002a080037300a398806c4230f0005a03941400360b805000a808002b31258e080540800bfb4ca02880180800295031c38802a158e5c00260800a3d0dd7c8804208006ad1a0f4480300808bd9011174801e7b52d80066091a5ab00002c802e0a686000fe080245f09280c80dc0880663000024809e0809ded000a30822c080103d00fa68825e083c0670000e48018085483900009c806608000ad030a20804e64532400380805dc70006648022080055d003bd0802c0802c410474388052,
  0x18603c001866ce7c00600800d850564b480a4341594002e5e2360013a08034910068548120080114714016482e208001f7008ae880180803acd015208801831dc9800340800ae533fea0805418b088004a0e74c4004008029110544448030080215b00111c8012080a56d00216080ae04c704003c02cab400120505c8003c0802a4f000690800e24b794001c08003a100a074803e020720001c696eb80098080623b00036881da0800a9700159481622cef40007008ade6f00006080b4089b59900001880365820cc00360800427080044900d9e10030080326f019140805a01f5cc005c22cbec001c080793900210c805a08000890d3ba8801e05ea4c00f003807c008621eec0019608005170276b4819803c39c002009572c000c080020b080032b006e25004204025800220800647722244800c0873c63000054805008002696430f48040082f9330000848122,
  0x418e800700fa518001e08165e500060c807e080006702f910808c080134500797880480800a390173188016081b3e900045c80e408003df3fb2a4808c080329f0056a480c00273f402380da0ac002a0800593005a48805c0800e170086c080041089d8008608005110137bc800c08007b500a79c8018093b2c006a080004709f630801a083122300062c8022081ae9d0007988060080044f04f21880b69dc27400340806faf00048c80120871de9000060834402531800b80812c010001f880c6083823d00021c80c2080103f005ba8829e0bb3bc0180161574000e08007cf264380804c080052fb043d8801408033cb0007c0800a0e6b8c00020800dbd0014c88018127b0800724042f400ac080078d6b2efc8048080040f031cbc802a0800a21206478801808055a9000dc880028eaf4400160802273026478800208051a300f1dc8102414ad001d808003fb25f5c080bc035ba8012408173710001808006,
  0x5d628011408002bd08006f70071c100b803ebb0000e1804e4000403338400120e18e8003008000c102b428802402a660003c0800529005dd88036080b6830001ec80b40e0ab400200803e05004f4c820a081ed1500074081a20800eed003f84812640ac70003611e6ec002c08016190017cc80a2086c86f000058800a09f559900000c804a08004a3004f00805a3b8a5c0028080526102bddc82c608019db01f3d0800a08201350003cc807409f46c002e4d2c68004802926800560241ac004609379ed000030804808080bd00fb408066025c5c002601ce0800a808127010026c8800a0806fbb0069cc805c0860ec00044dce2c00aa080064109f8b0820805b56000bc249908003c08af5fb000070802e327a1400180803b2103894c80c808009fd0537ac803017483c004001a184004208010e7002df081c4080841100978881ea080524b00e4cc8026,
  0x257b4c0064080c6130052ec805c080057700e20480584f5c2401a60803d7b0003988052080d5fb000204825a0800047080011b18dc01019044b7a0017c222368005e05235c0050080040f02167c8046a7dc00001e08e62eb00005480667aadc80014081d111000410801c08001bb10cd5880a40585d0003c2220e8005808004cd1cf458804808064ab000ee880081564180004127f80009e02839400460805ea500400880320800259231184803c080110b01728480340810e1f0002c48038754aa40220080010d115d3480421665c0003e08055b70113cc814202c1c00024081fe490013388044021b9000e81d6460001e080004908003f10a3585007208047a5012a80804208010930065f4805c9c7364035a08008f5149fb080aea1adfc002e08015252ccec8800e12ac94007c272a0c00500827be300028480848e0364001608012290ebad08062080384b000a648162,
  0x92d1a700002885f20800c0701455c802a01c68000c20806f8f004d0c804604f77000061c7fc40012080004908cc4080560808e73001844803602388800060801a7b007a0c800a080083f645ee880c852bc3800ac046e60002a080a2a900042c801e080b3090004508020b422d00094080094301eb2880086bb138001e080daf50008d4800a08001670fbce88002294a4c000c226e2c0024088387300006480900bf20401c208d6faf00004080dc044658011c0822df90000d080180801349026420803005564000a208073570004ac810023c12400c2033c68002e08000ef841d6482de0800c5b4f7260801c04189800a40557e0004e0803be100139480425612c0000a73ea5c002408006cd003774803ccc13ec008c080554000a080033b0800509006e410068077d70000604253c004c3aa82c00364fbde000182e24b0006e,
  0x1be8680024080018500c390801a0800049059114808208007cd75a5a8805402ded00038090740000c0801c4f01e1e88012080143306bd1480160803b9b0578b8805a080abd70098c48014036a6c004e0800167028820800c090098004208171b90001ac803603d948003a08000a30bc55c804808030d101a994801208010390101d0806808016ed00c520802208133cd00015c807e08000614f2a20810808005e72f3430803e22856c029e836058035c08003470069a080e4120fb8009a3f8244001a05c750002e226764003c080031d0059dc8006080003508000e31578910014080bf330033b88040cdd088006e02f68c000408002e308002ef0389f500360d618800802cb3e8000ab7d91400500399f400fa08018ad0881d0802c3db938005e056b8c001a363e080018220e38003408069c100591081100805a1f001970804c080099b01d4d880f60802a6b00081c801a,
  0x4790c01de08007519d79d0804e0800409072114818008043c700036c80080801a8700087480240c9e037000004808e0809caf0005a080660804e3d01860c800208018a706413081324f372400c0297d3c0006080396b04aea08004080006d0c06d88074080107b0041908070086e8cd0000f0802a08001a508006d30105fd0062081f5fd0005c8813e073e1400880801edd004c8c80e0080050b01252c802e08017631b4470802c08076b5000448804608afd9900002480060802173003420802408033fd002148800808047b1013708806a08020690008c482e4080843b0003bc81ea0237d8004e08000590558e48020080193101d0cc805e08001a503d8c08020019f000004036b58007405b9f00070b7e55000a8080191521fa20809603f71401020800e170061508002080136900e63c805405d82400220825dcf0000c0800e164bc400a808002a10e239c8022087659b00003080680800943025b40805a3d9ffc0492082421d0007288208,
  0x81f8a9000238808a081f67500060480dcd350cc00123c36a8004a0236d4000608436910003088034080177b05f0a080146b73f80064081b2db000690801ebc3004004e08042cb00fa38802c08002f90079c080940800529076638805a03f5340014107d0400183c1f940012468dd8011a5a5b0c004241b4f0001e08006fb229b4c810605c298001e715644001208240ad00007881700830ebd0001a8817e08003c700d05c812c37f8fc00de0807b2b012108827c9fb8e000740ee9d8004608024af0051b4802608001a500b420801e08076b7000454802e6ffc7800980811435000118800c08005c9009e00808e543384000e0800a9901319880ac03b0100188068360000606031c002a026c0000040803fcd013668804a08003ad3f458c80060810f370002c88022080024b0155ac809c080baf10004bc80963b1e7002360a99ac00cc,
  0x80112d2663c080040808ecf001b788008c1bb78000c21d550002e08006a300d2848032080a00d00b83080900800b5126a1f0810c0801f8500976881b20833ba700070482a4021a5c004e0dccb0001e086bc3b00009c8006080cf55000198801408002690300a080241eaca80030d8c6b8008e176b14007ad8f598036c08003f5024370802e080010d6a992c8038080015b01a374804608000e901fc988054098d300038081c585000460801c080043f052668800e40d6a400524cd0b8001a0800abd007e04803a080012537284080023d471c001c080d39300231c804a08017bf0a50b080160860fcb0000848060a41c6c00aa1634b00064407bf8013a087a4670000d4801808003b9458944800a8baaf000d2080094f39b94c83c60805395010f8081da08001f7013104800608022911242c0802408001850ae948801407d4b0000a088a8bf0000b4805a0805e6900bdd880800800b57019df88018,
  0x174e20002a81af64005e081fd0300093080180800d13007aa0804e0800af316d1cc801e245928003c01ac70004a080491900628c801008000c5036f24801208003b900f0a8806608a3540014bf70ac002a0b59d00070080ecbf002f1081520af69c007808009c72788c48066081e649000ad0838e59969402405d41ac003208011630018b080720455d400120b1688003a08014b10ea09c8008083ff590004b4807008104990001a480480800fa10386dc80240809ef900042c801e0b6250005c0800ddb001b08805a0800347013c04800c082ee1d00004c8034082157d000cb48018080008308001df10a04d00663e749800260801a230019c4805e2fb74000b090ce20036c08001eb05798880a6080064701979480686a044400360800a63017a8080040808d37000eb8805c07fdc00058395610004e080062f2d524480480800443004fbc800607efd8003204e0bc005a,
  0x836b8100007080d20802a2f00067482be080018535fff0801c071658004e080603700056480208bb8cc00580800eb90ba48c800e09ee90004008a8f670000308002080259704027c800a701ef800c602e85400aa1e1ac80298ad557800bcb14090008e07b84c0012080114700c5d0800e36f19c0042080061714ab90800409545a9000018805409e460009208008ef046b5c80423a22f8000a0834dcb00012c805408033a1007d4c802c0b4ddc0042080020b00a3a08006080075701129c800408008e9005b748032019958009a0802a6d0024b4808408007b50035ac80c6021120002c0570c806a00800293016578810432fd8000660800dcd003dcc8004a7e8cc00421b2f88000e02386c002245fe580038130468001c089272300006080200306a0004208126ef002c9c8082080990d000438802c032800002408003ad096a28800c,
  0x13dfb8001ac0a6e4009c022a9c001608008ad018090801418e128004208040f70004ac802408010850042ac80400800a6f3f24b4806e080078b00d1c0802e0802f270101dc809008057c50054e4802c07d314027402349c039c1addec00181c0104001a3595b8006a0816b77001e3c80d4022e940042880c88000a0878be700014480180801367000d2c80800800f53008b4c8048080214f00792480a008000830ddc7c8020055bc400240800337004e5c802a032c78002e05df2402f408007c90337ec819a019c000064038c580030080016104aa788014080618b012b90801c08011fb0073c880440bb870000a178404006601ea5000500800125080013301513100480819f970000e080760800e59002ea480141fb4cc0012080326b000c388054080002f619a0080101679a000aa080a759002834805208009f7003d688122c3f44c00180802d65002d7c8012,
  0x80006b023010803801b4c0001e0801723000f4480600809c23008b54818444664c008a34825800200800515019be88084092260006c0538a8008a83a644006408000250ea114800c5eb81c006c08002650080ac8012080013d01645880980800a811cf9a8803a10c38c0002080335b007030803c7ad2f8001202683400f6080dae7000178805a08019cf025c0c80c408001bb06570c807a39d178006a084804003e1e011800702030e8004e0805a1f001be4816a0820f6900017880489e61f8011808003ad4aa6a8809e080048b00519480300806d3f0014b4806c2c05cc00f44bf80403e61044100082080260f05706c8018a44ec400560807051001090805e08000710445a4801808002f907d31c807466004c001e08051d302a1408010080004f06f360802c0ab81800041d3dc0008408003a10268688152080394106f52480ca08164f5000780806c,
  0x803c7100204c803c01fd3400ec11e4e40060033f0400161e5970006616ee7c000608208310000788044d4b99000d8b2bb20024010766000280b4690002a080175d0a5d2c806c080020b020d3c803e5213d8012c080e4f50016f081aa08070c700e7d48216c3cc70002e023574000e0a11280016082e44500006c801208020510a4838805008082df00bb2880580523c8000c0316e00066a2ea3c00c20c3430002e080594501088481ac0802fc3008ec4806001fab4009c35758400120800779002900800a04c71c005a08006c5a87248807e24125400060800bb9470f1080500800af10710f08018080018d1a52e0801608004450d6ca48018084b9cb00006c8012080201b0052208012110db400480800089023184801202dca8008408070e50066008066080529d004554806c070f7400c6cd41f0010e0800827004b3c8282,
  0x3ce300094083747b00025880fc023a900326098c2c00fa138c30002a08000f1200ea4804811d4a4006601e6c00050089f043000020802e0801837030444802c08007cf2f1d0c801802cfcc001e32de000004080038f004ba88008080246b00408880903e8588001e0808eb1000a34804c377f94002c08004fd02d704805e7b8460003e1a34d4003a08001a5056f7080385a8780003a08000ef00f2dc81b8080008303868482080817e4f00078c8026080011908001cf0ddcc100220804f0700c4d480180867301000084800293afa800dc08018eb010590814ad58bbc006c081261900449483a2053e20000eb2a75c003008001bb007f9480121da2c0001ed567dc00360805777028388801008000c108003b3023e09003e080ed2f0063ec800a83e2a80032089fbc0036080018d00d5f8801eaccbbc00603d11d4000c080009d02a0d4803adb1b900012,
  0x807a05000f608024148a280042080043f28d3c48044080169300126481aa0b0258024610322c01e00ffb540028080904f0004ec80ae0800b8d0a69808014081594d000128802e340b0c003c0dfc8c004a03c95000a833c62001983abdd0002208028f70147fc805a6b2ed800260805077002f9c80580b5eb40066083a2010001508002080524b00337480040803d75009d7480423efe20001808015bb0016b08006095a7ab000024806233dea0000a062de4004208002cf019458802aaceaa4010257a4d00114089fb802e808000116ce778807e0816a410000fc80180403a400321d2b980042477f940030080025940321c801608004c1023b9880500806d99007048800605f3fc00160817f5f001740801e09550f300000c801e0804a1d035c5881a088d1b8004208000e5080013301edcd013e96c6b80106080a6c9000f0c80e6080321700e5308030,
  0x82763b000b7c801e568a8800c0272da8015008034370022f8831248c69c006e08003c703e668805412b450007c0801ddb000a68805a097ac402046d0f2c00d4080e7f1000154803a0dc1a0002a08004cf00efc480ae0957a0f000030807408006fb0067e8802a2800e40006917728000607d554003001bf7c001c08b062f00003c801808008dd36ab848030080e73d0003b4801488eb9c00240e4874000633bf78004c08358910005a080c2046d54030081c8140474035fe4004e02b8b8001808001f7162928801c1d55f000068902a4000208530270000a0800a0800da3002c4c80720836adb000198801a0801f49002b34801808cdb550000348022053400000c0803b7b001068803608001332f9a0c807e080016133d38080840800e871b793880440ccdd0005e13b774001468b45c005e8de8b00002081d80f000a3c8016,
  0x989b800366dd6dc0038083938f0001548004091fc41000024803808048b90006f480de08010a501f268808e08420cb0000e480381b0404007008a3b4001402710400060802735004ca8800608025e100505c80120320d8006c08045770346c08004080084103cfd8800e0f7d9c001808002390073c480160800ec300f5408008098830001008002696afbf08048059880001e0800eb752eaa4805008001f745fb14802222a3a0021c0801369001ae88044080093554c8e0858e023ddc00060806c9b0104c88156080245f001c7c8088059c34000221bb78003608002bd01c9f48004082dc4d00009c801408006bb0409cc801608007130465f0800c08003f50795a8806c080c56b000f00803e0801087092834801c06444c004e0803c89055470805c08000a308001191ee3f90058080012500f67880680801525000e7880a628f92c0036062f400098080902500053080040800665a8d54880200868fb9000028800a,
  0x3f2f80052096050100000c807e0840a800324856fc003c08004e1929c6c80b896a22402240800dfd2fbf04801c08023330bac0c8084082a28f00018c801e0543480012080004722419c80320b8a600036c7b6bc0078080052f004384802449efbc001208021b500690880340801ca508e3508032791fe405fa080023b070418800a15b2740012058da000b008010930073408076779db4003208037ab0010f0800c0800b65004c88804006cbe8002408002bd307a10808616427c009a0506d00056100004f1dab54809c0800d8d0bcc6c803a080052902c838801e2665d4003e0815c41000940802e0810b2f005514802a19dc70003804d360001608000ad1dc34c802c08054b300bbf4800403378c002c08007bb01f294801c0353f4000c055e0c0026287da00082080079f006c84801edb43e0000c08010211b049887ce025b0c005a,
  0x802c590398f88100373bd80030080100f0aa77880d26c432c020c0800b03003bcc801e082952b0000b0804c1a749800781e1b18001a02aafc00c41551e4001808000b37b2934801e080013d080082900cc01001a0558d40036070ba0001001f2c0001e05f334003208022ed000820800408118cf000f18801a09421a50000148030080015d01aac480ca0800bcb03f570802c080063d095c9880460808cc500273c800e1f3af0003c030ed80034080a493002490808008086cf000a10803c08009fd004598804c0800cf700408082480945b00130080059500c9f080fc080114706d758853008aab33000038807608009771336d4800c0805cc300069c804408041cb00035c8036080071f26c440801e08045bb002fd4801c083f2390001d48026022d80001e08008c301d7f4800c080cf6100065c803a080e40b0037c8803c08005170470408008533830004008003d7019fb0803e022534003a08000471043408014,
  0x80715d00563080c4541848001e03a32c000c03191400380803067001da48004080159b13701c804e0637e0000cd780c800780805c75008dd8801e01da54015e0801475004220806008339ad000220801692b56c000c0804787031f4480240331d4000cb4c06c006c093d6a500000c802499015c0032080a62500248880ee401dcc003e08035810044e0824c080280700c398801208034af01041480340e65bc006c080375d0008ac801e0801d09001518804e080018d02420481e2307348004008da82100001880fe03c37c00c408001c917b9ec8194080370104e4dc804606e1300002080122300b1bc806c0d59c4000408052ff00039c801a034078007008007b5002328802008022b7002c98807e01bd4c00100570cc001a08017e10188f880524062b403c20800b474c83a0803003b2000016080020b01b5c480a405c834000408002090ecd3c803e,
  0x80020b00bcf4802a3bba700038080286101bb20808a05734c00a00800b9b0029dc803e08001c91c4350814208000b501824c80480800e7500381c802c0800251080033d0369bd00e8021264008c0801faf00cd3c826408030fb00165480460801dc500e0288416081b77b0001b4800a36976800240a8ea000180819cc9000510800c080a82900c82880180446e800500800ceb774fc8808a3b7454001e0827113000998800666db14002e08055e700567080242d4128002c01bd100036080037300f32c80100800f170b811c8056081f6a5000578810c050b2000c204a99c00b219a208003c08047fb041a0080bc47c4e8027605005c02d68c3ad000300802fab00197080c6037b2c005408003470f4b34804c11baac005c09ed940016236be0006c080039701c788803c08004c703df50808408008331c9ed8800eaa4fa400360802135001f00802404bda80114,
  0x64ce50001008002dd0ba9308024060f1800a20ce84400bc0800cc7223724804e4ae6700202080082300312c82ae080064d026bd08216080007f04238c801608dcd4500001880622639bc0030c38a5c006c220534003c0949c5700002c800a0800815068430803c080017b0f8208805c0808fc90033e080400427e000240602e80014080025f4eddb0809a08016131d541c8018080f02b001704800c0800ceb3e8104803c02180400480849b7d000114800c0800dab25d1e4805a08001c900b2e080247c7298012e08030e500052c810005322c004a08001af080024b081fe9007808d7f5d00003881e676e42401620805dc70024f8811808002a1587298805a0800a751fb7d48012677820005008000b3080013903ae810094053f58000c080028308003590099c100e40800779018f18805c560cc000cc9a6f4800a6080493d0151bc8012105078004a0800d2103637c806c14a08c0016081b2a70007e0801e,
  0x10006d3003b94822203cf600246022e0c000c08212b3000144801208000a70344b8800e080658d00307480069aa8d0007c5b0938002664df54004808016bd0f94b48028080078d0097ec801a2960a80030094b68003608056830013e4805208071690001f88026c4528c00246b87840006080538300cbd880040808dad000540803e08092c30051a48018db8a64006a5e7f4000189f459002ee11a3fc00540801bbf0012b4803ca07004000208000df01c390806608049450121cc803c0bbed4001e08eec070000108060080357b0039508060080141b001e1080060804f67004a74806c02ccbc00d8776fd400900bf5981000004802a08000950800101301499006408001cd0eb8c080aa0dd3ec005a079b58015c0855ca900010080ca2448fc008408005510135e48048c5498400360803d3300ad28800209ed9cf000014801e080036d01b4b8805489f3800018,
  0x8394210000e8801804d10800040801b311c49d08050143d10002a08008690192ec8006080183713e2f0801c08001e75e29a8801a0800be1003844803a080095f162a50808c01fc1800101a4b8800140800101080010f19e53100640800ce56bff288084081d891000f00812c08004d513e40880fc0839a790000908056080426105081c818634727800160805e8500a44c811c07cfcc0082022890019a081b14b0019cc82a61ee53000e4080004f02dde8803a0872bc5000144803805f59c004002bfec0002084f6430000a0802a08046450046048012464c18001c126870002008000a7080065501ecd10028081d12b000960800c7650d80012080e5210029f4804e0de04800200805bf10241a8800a08000171b65ac80ea053760003c0802a8b0091088092093f7c3000014803c08000c508001fd039bd5017e0d1eb000141ae9b8024a08008e9002b8c8194080283f04fabc802a029f4800100800593008ef8802a,
  0x8014e700256c8166080f25f0008a0802c080cb290038d880240805171000e00802802f130000608017b906869480720243c0005c12531800dc0800757014370867a080444b0014a4805e08188c30004e08006080d6850055748006080038b2b1b68802c080051b44f7b080600804937000590804c08005fb14e998804a0803f7d0225a4803608313ed0001d88042080003d211ff48010ca9a7c003c01c584006e05866000180577900064080001f8abfe88050080722f00051880a608063170017ac8014080004f2c8f6c8066080650b001ee881180fa788001a08001a3008edc8064088ce090000248122081c987000098821c08ac2ad0000208070080006b7b3180804e0800fa10115148042080116f0239a08050521cc0038a05b694002a080009526b3e8800a08003a9b47494800c08018df0b934c806e02ca500046067efc003c048414003608001eb0436e08020081719d0000a080ea0800cf74fb20c818aca8b580038,
  0x800b5707b3d8808c0801c450a8fa0800c028438002a6b96b400706e8dc4008a284dc0016a0800287a50d4c82ce6c8850006e089d63d00004c807808080ad0070f4817a0812323000cd08016084b7a5000054800c5ef92c00380b5d74010e080044f1a64408036080bb690002148004044f1c00500800239d1606c8054039f2c004c18087c003608000250b0e8080ce08d7b3d00001c81720802e8500ab00800c080013d08001610bf659004e801b4c000208015d701128880340802db304782080300801655022380807a080026500638c81fc06b97c025a0800d2d002c208064080024b08002e3006049002608019a907b4948052d65138007e084d5bd0000cc800e3fa510005a166654005208133f70002b8809e08017e900443c80660dd170001e080074b079ce4803a080001d080009d7cc50100126489e400080805fe7008644802a0800b5100458880d07b3d9800545f4d50003cd1a4c80026,
  0x80049d003294801808028bd00f18c8072080074f1d7840806208002090119a48022080120d014148804208001c1075fe4801e051b58000e08012fd00115480100803f3b03ebd480120800199009bb8805c077420008a328b8c00660804b0b03bb00804007ab80004204428c0032080152930cc08802801b558006c0800241209af080660355d400120f5e80003808280c70000b080760a6f0fb00000c811a992d90000608675400263d3868007c0802659001260805a08006a108006df003b050006085ff39000060807e2effd400140807439000a34807208004b19878788024080013708001510b0ab100ba2c2e64003a08010e70134b882820801343382aac82ba09471fd000010807c92f4d80002033214003cbb39b4001c0802a13002ed4807a2dcb50001809992000466312b4002008023f9001d248036080135d118738801e080021d00a784806005d23c003408192590002dc8006,
  0x7f3300096174664001207fe40000aa988dc002a0792d8005c05ca20002e080279504f9d48030082d39b00033c8048080087103915c8044048e84002a27da08000cdbf320000608002090800679007175010843d42c00160800a8b00163880d278453c00aa0803b2d0069e08370080028d1d4b4082940806e81000738806e0600bc006055139c001205acb80064080013d0127b0800e2e5044000c01c4ec00222e4b98003e08033fd018254801608023b100e370802009eda9b000010804202056c001c02937c001808043f900060c80600a935c002c33f5e400284f42ec00d40571dc00429c8ab0008a080474b001c9c8022067608004e4fd63400800a45e40010051d8c084e0817995000c80801c105ca800020e414c00460801da5021d68800e01f774001e64c4600046,
  0x796e0000e0812e47000ac48048636514005208007c311eb90803801c2e000366849ac00064892c8004602eb3c0032080605f0002d88006081576d00317c80120801bf700a4f8804e08009070d5494809a3d96c800782ab7a802d008004ff7e436884d6b6e58c003a0800eb9006798802a0800097d9599c801208009896832b080087ed1c0006a0804165005e5c80240800dd54021448020c94d44001608006790097088026038ecc007877ae740042672ae8000464fc50005008012b50d36708006392a140048081f8cd000104801c1991f4000208002a139a3788040034608002c0ca520003c6af7a8000a081ee7700057c804a48e3800082080071f28bbf4826408174eb000684826c24f094001e4ec6a0004c0821899000078800c08000b319e450806008001fd080049d00b671004aa7f80c001e4e8d2000f60801e01145abc8072,
  0x20903c001008004ff02ad8c802a08011390baca8801e03d6d4018e08002b301b8f084e60f5a04006408154d30002dc80080ea49c002e08004c700baf08018080015108003b9035d01000245bb9c001e085bb47000040806008000e3080049d02c6010018080cc8b002b108040084e4ff00003080b6080ecc90010cc801608081530011b88012080028d009b64800c081bd3f0012cc80960d0290004e06c00c000c3edd44004403a264001e0800167009d588064080012501f77080180804513000de080182a5cd0002a0800515041f6480026ab7780028082ad9f0005b8828a02200c00d00804a450362f481f40805c3300a9c484260817e8b000da080120802ff90561948028064dac0036082c13d0006c0800809a46ad00001080100802a5f00d71080500803acd0083508016080246b02252480260ac75b7000008803c0801fff000b80801008011ef0b682080780800b030858f0803c0808923007998803c08148000b40800329008448803c,
  0x2bddc007a0800745003dc0804c091488000e0800977538124809c08000656dac2c813e08002bd058c58804c03564000ea79d3040246080006108001df3be3e1001810000f107347080140800841003f68801e08000e904182481324fc97800160800599002fac806e08001f303d520804808133cd00017080422b9abc0064d7d804000c080037100a584801a08571d500003880700809743003e588026080191b00ad148006080567500a400801e08057610005bc8018314ce4000c0921a6b000014801e0b1bc000b418800800300949b801ba08005cb2a1df480980d02c400342d38ac02d849f34c01b6080116f003e30800a90621c002a08026ad001278802407b36000423c3bdc017661fed0003c08006ad002d388010090948f000018804408000fb01b610803008014a1001090806c6878180052435774007801af04006263ff80001608a722b00003c802c,
  0x80075102e6f8800e04c4d4001208a40e300006880240e9c3000060801615002d94806008d29cd000014804e08188410001a880220800c41890124803e08005810411388046080032b722dcc809e08032a706c560820808000a71b1830801e083112f000204803816e2a40006080d70b00120880100822d6900070880cc697ce000360a01a5d00000c8068080026507af5c81c204072004d408025cd016478802a080010d00f9c480284f1a3c004a045f80006a080135700693c80120800557031878800c4aac90003c08000b3080025101e9d90108080561500031880321a5bdc004c0830db5000654800c5cda5c00d2378f9000380801aab04c3c0802e0800905014a54802608003c70059788030080c8ef000a2880360801aa70014448054ab2e3400341e1a04003c12d194000c0806193011ed4800808008cb0c34c480ac08e19400f0081eab10000e48012080011b0c3b40819e080069dbe193480140fc3940094,
  0x15db6c004e0d9d10006c08007f72f43d88008080359900050880068ef55c0036045ad0000c40f498000a083621500012c805a08043690022b0801814fac0008a080036d88d43c802020cedc045c080151704ea3480e408003f500ea5c800408003e50049bc803c080887b0017dc80260800aed0465a080040800407265f38800e26df1c004c082830f00006c803c08037490451448026090220006614af7c000a081121300114080f6080368b0164f4805c534f7c015003f4c400cc0e8c6c000c3851fc00b8085f2370000cc800644a8d000240fcfa8003008001cd08002d700fd39002c241c30000a509e74007408024670055e480e808018b91c3af481ce08080f5006318808a05f94c00de1201c8003233b4dc004e08063e9009b7880469fb42400080802983004e7c802a203ca8005ea318a4013208000df088c9883cc027810006c,
  0xa5a38009c0803139025ad0800c59fa7804580c3178001e080051b0135f48004080357101056c8096080161500aae88084862950004408004c70080088132025894002e1b59b8002c360310000408105f100379880728eb83400148b8e3c004e022880001e4222b400ae9d1e8800d808000df0761d880a236e77c001c0808da700c24c804e0801247001ce08068970910000a0800061080028d14ae1d004e0800c8310e960801808002ab005e5080780800bdd00c78080720800d3d003f3c83440803dab00089c80d00a2f04b00000c800803424c00780801acf006e14801608b3981000048800c08004e10084f080b401d9b8006c080035f2a1ef080120800d2d0ee7648090082bc21000324805a08091bb00a45880242b86300050545ab0005408026590d2ba8800a080d1410086ac801e08085630005e882c001c558000a168c0c0054080045d071784801a0f51c8002e,
  0x80b21f0027b4803604a850000c0c064800540800373069b108042080a603000e4c8008080314b033a1c802e080725500162080420800b2d00189c80140800b9b397024820a5b2320001c0895080012186f0c00020800dbd0c404080160804b65031dc4801e080023308002ef04c66900140801273216950801c06ae7800540814fe70001b08036080036d092424800c080943f0001a4802608000a35d1c00802e0805f2700414c80140802e9707eb3c804e087760001c08000533bebd88110cb97580028080048135c95880260362cc00ca06304802c49e65b000444d12a800de0802b4f0008fc80b808036e9001254806208032f9001e88803c08491d100016080f60800f4d0bff8481ea080b3a500486081a60c28e4003c0ab16c00188541c4003006527c00100802a8b015e4c80669cb3a0001403b2b8000aa3c5b4000208000b3022660800c08002b33a66b88076083c05900015c802a,
  0x6e646c00300886bc002a0a194000209b21000054080df870004e880900f0c6801e68322ec00160a9ec005a808959bd000110801e8ca97c000408007730bde7c80f87b901c000455590c0036080010fb9413880380800c770029c8808801ebb8003c080008908001670726f1000c09777cd000018804eadf5d40012085896f0000d8800208004431720b480280814a1d0019148086080c3490001a8823e2b9be40002325b68000c0827ccb000080802431f20800160800c731cc0148014080014b1e229c801e01a978005a0802f51035ffc80586065ac00140262cc004008004cd0092648024080011508003a90283150054080259700fe7c80060214200024080044f021e8881020810283002f348050088254700002c808a5aad2000b4424028009646bb6c069c0276740006129ce8005e0802f2700050480060800359004200800601983c003c,
  0x79594000c05ec0c00280803c1700f72c806202d1e8002e080297502c6c4802009d3b402d40280bc003c0e01fc004e080ef93000fc0823c529558023802eb18000603237c0020a835540064080007111826c807a080187701b5f081242b86d800b41dd5a0002c08027ef032b7880220875e6500008480140801da70014248012080098905c5a8803006881800181ecb3800160801b9d0b0b2c802608000a3065d70804e6b06fc00580800e4b013adc803e0800a6f016c8880160247a4006c08000131b240c8096118cf800fc080076d037d40835c06f7d801840801253339000808036fd0000820bf2140230080cb17000164800601f2d0000a45a6ec0026625850002e080438d00051c805a08002c500fa20805608018551b1954800608005b300c5a8807c04f5f000869afcb400520806f9b0003c0803c0800d87536088802a,
  0x8008dd002de48006080020900bd60800e0800d4f10736c801c08b1eed0000248038080037716f424802e08000a3154b0080540805b010214c8808c437e400268080102b00231080260c52c23000004803404947c003008031d50016ec8116088b70b00005080400801aff06d950848e08297d70002bc80de08322e100017880760800df30089948008080028372eb0c809015a5940028080092f279384801e08522130001b08026967e2c000482b4a4001208001b7032178801402885000660b81d40010080008908000b30a55dd000c0813b1d0007d4801a0846cff00003880284ad228002a081c11d000b0480a20802abb035eb08062080217d01ae3c819e06f43003941776180014080202d005960803c54abc8005275c864008a022bf001105424b0002804c38000020e6dc4000a080188f0043988030751698000612e76c003e080026500f280808a0800b5d8354a48004201d5c0050,
  0x2979940018082a1210007cc80180800e210119bc8088093083b00000c80420806d93003840802c168f38003a0789fc00201acb6c000a08009d90019e0800809d419f00001080340800dab23b278801a08ca597000014803a04f500000602cdcc01e80edfc400c4b26e6c00063726f003e6062a14000a0801e710048f08002a3c234005e0806a690003f0800208001cf019a148028080073700af8c800e08002d7006c808006080319900100480340934fa500000c803c080277303851480380820a89000d7c80360804eb300464880d0abd6c802dc08001bb0973e08210080591b0003c08012080782b0080dc80060802a1d00273080740803b1b016f58800c08c009d000070800c08002694345788060105ab80078020738036008003d10060e8804c0ea8d0004e025f5c00140817513000d9c802a1f03d800581ec4c8001e0801d9914465480209548cc002a080004908004070708e90016,
  0x5e0e84003201970800223f368400364e0c180002062a5c000c16819c000a08000b50164e88084224b2000080d53b000100802fe70074d0805408000ad080017f2808a9001e19afc400600800eb900897c8020081133b00053c8022080031d548b0880120822e3b0000fc806208002cf04f06080220802ff5042b048026080089f2f3cb08010080280d000b108006ad346c001401f3dc0036603eb000420298340058188a9c00444c912c0012994730000c0816637000118814208004c11b236480842cfd0c01080802fdb080acc807a08016ed0d6da88378080aee3000418830c11728000660a073d900001480660802e19012068804608016c301b54c80060795f00072081eff70014f480308ef1ac005c08003d1006854802a0800c410035008094058e7800780816235001008800c01a730003609c506700000c802a08002b320445080180803e81000ba08056,
  0xbc73000d40803373014858816e0803b9f00170c80ea343828007e1a377c001208007d30157b8804608023bf03057c8018080aaef0002c4803008013492ff88c8048146bd4002408001151699d480c89256ac052c07ca7c006008000f1081714803e080061703e26080900800b11027040800a080232f00759c801e0351f0006c02ab280002080c6cd0004dc80540806d3900046480540828b0b00037c8042a6a2400022080a72300018c801e020f400006080026b0d977c801e08023530eeab8805a098eb9100000c805a0822f87000db080140486080006a9b89c003a219798006608000b5041db480180415a4004ad050f800a20591d4004e100001156fe8880100805f47000588804a0224b400121c48a0007607db8c01387ebe2c032c605c3c047208000e9017fe880300800a7566b4d8805a0caf14000e033ed8003008c7080046,
  0x4b981000120809f2f0003fc80a46f45ec00300800773044c24801ebe397800280a86a800300800fad01024880440825d3f000350800c0800593017db880a0c7fa88011c080011500e860802e0bcfac00262e52f8001e080146f00307c80700926cd700003c802c080079f1ed0048012087b600046089f34006c0800c5b40c28480fc0802b4f041cf480f208046430045a080a608043250017ac811688d82801ce2eaa7c008210dcb801ac17ea50002a01f84c0058029cdc007e08733000320291ec00641143b40008083a58f0003f4805208000ef08003770616b1001808008f50109208036080da5f001e0c80c8080a70f00961c806a0800a3d257250810a083a91500025c8196089e4bb0000f0811c093c675000038802e08005c907425c800808003d1055594808408008ad002594801e0804b65001798801c5b6410002408007f7002d48806c08118ed00225080c605d78c002a,
  0xa54b780134080016700e530814a080075700773c80223ca4580102019d3400900a6caf700000c800831510c003a080095f003930802c0cee88008808006f73d13288002081893d0005fc802808049d300194480620801d7d05cd50800a9f2ff400720839089000048800e080195108f054802e08004070116a08056ccb53c00340872ac003e0801df5000c708096081039f00234480644114ec058808002810c2a24815c638a5400380805395004544809608000890542d8803a0c4ddc00da5c6ed000120696740022080566b021c4880140805cd70004c08010cd45e0002c40aed8004e036a240012080085927fd488004080079f73b300806008025f70009c080360804e1901bf3c80e651b6a800160a656c0038080009502b714801808198af000cf4800602bf700016d4175c0102b0310003000821a0900150082b81000025549690c1d608dbde1000074803a,
  0x8006df009d1480120800607002a308036080189d0e393480600803bb904167c80440819ee9000a1c802432e8140024080082332ac9480120803899003508801e16e50c00228ee1980020080245f05fd38801c022b30000c080143305eea8809c08034450041a08048021e70005008076c3002c908076acfc74005c031064001076a63400de2c8350002c0806fcd007f88818a61677c02a00914d5700003c804e05f95800541e3f0002f40818569001728806608326930004ec804a07d09800060759f4005e03711000360800eb10da40c800c13151400502440dc004e048c70000c8509a8002255557c000805cf5c000c0b09bc00280801dc50043ec802c13dcd4001e14ed98006a03c8c400f004368c001a01a3600030080025f00f68080d8030830016e08001cf01354c81fe0870ef100002880a0,
  0x24a1bc005a979118005a39f9f4022e0803b9b00b4e880283e4168002a08475f7000294801e08000890800305023e39000e0840d4500013480360254f0004c1e2448008608c335500002c80480a6f7c00ae08023ef000ec080060800ac108848c804608061ff0064c8800c0ccc300096082169d00008481b807ff3401385e9ba401322ccae0016008013f90044a0801204796400180804ce700c36c80240418d400020371c0003a1e2db4005a0800e87040e488030095d133000018805a080657d0002dc800c28ccec0008b6c404006a080092f012648801e202dac0014080f1550057f4804601cd88002c0b9d40005a676b74002a802e380028080001308002571011490018080049d0ffe58806008000e9080013d0b8f3900627d1c4c0022080031d01689081a00241f00010080015d0e11b0802c04a37801bc0800047080010fba68c1020a089ac403dc,
  0x21ffc00440ccdcc000c080010f00d5d4800a159438004e0817b990002348036094459b00003080267a254c009a088d7af00003081fa080051700b3ec82a0080251901ee0c801208008db054808804619169400bc501f8c009008006f1549e0c800a08000e9da2800804e0809c350076d480ea08005ab8e90b0810e0c76ec009ccbb86c002008013ed03ba448010080078d0031bc800211d89800760802185024ec48038080dc61001a9c8022080fe03000b88808604174c00b40801ec500b614804208009d90032c080060800d1f02860c83fa8f2ec000e4019cf8000e080201100577c80ba5eba78005e3afeb4002608000c102f7a080240b0cdc9000008801e02f75c0006080109100c070803a0462cc000c02898c007e08165f7000168802607c87c01540862e51000024809616a748009607497c018c08043b500f27c805602375800121000eef000f74800c,
  0x806d4f002bc080fa83b404003c080d4270033cc80c8027b14001c037374007808008dd11cab480140be5bd700000481e6081be5d0001a882700802ea501e4e8829a08b9d7d00007c8040bf55e4000c080009708001fd08613d0018081636d0000cc801a08d6237000028804e08003f1010624803c28d86c0028081ab01000594800c084a5af00003c800c08001990c90848020084f2670000c480040800dc9018324805a0819937000948801e02b92c01b20815155000748809c088a107000070801008020690021f080122880cc00061fcaa0004a08eec400be0499b000620803f6502902c80ee9af8900020081c283000af080520809c5f007cd480080800cf10016e4807c0800a930dbad4804e89da6800801975a800702157d800de0800233080065500d80d0216587b200092291e140018040ea4004604aa0000748c79c80022080cf890004a4805a446460001a0800e2100515c8010,
  0x80017b08002e7010aa9006c080036da280f08048100001f611aa0802e0814bb7002b44808c080204d007f64801608099950003c0801eaaf154007808000b349f23c804e08000c504f72881640825e850000b08058080004f080006bb8770100560800b3f072df481f608009070513d880f26f113c005a08096d100b150819089a9f0006c77f2680002081434b0001e4812c0800de714fd9480a8ba958c0016049e00009c082767f0000a88020080e449002198806404c2c000120f3504005a080082932cfe8809850ecb8008a8a0d6c00520800493003c00806c2341f801103736d801800fefc800d02fd468025409d84000040800cb526bb4880064cae44003c097f74000676f8780042c0fd8c002c037954005404510400c4ad90640114086197300003c809e0801efd0234288028080e7cd0042d880140c014000060802267000eb4801eb92f88009c,
  0x801b310157ac800a0802fcf0007088066200c9400c0114dbc000e0800821006a008078080078b03b4b080240a514130000088010022998000e082b43b0003a480280800443039f3c804e08005f30a66e0806e06392c001c020e2c005008065f3013eac80280807b55014514804e189900003c0802eb70070c880fc080008b08000a36a185102820800557004a7c823c0801b370d5adc8324083aafb0001c4800c230e24002a0279a000580800119065c7080140803fad04f2b880160857b29000084808a9279a8001e37ebdc000808007bb0667dc80289690b4001e0803d370107d0802c2098e8001008027730018a8800201eab4001608219230007388020a131980078028a68005a089e29f00002c8076089f28004e08007b505ad5c80440801e2505bebc807203d4b001ea0ab11402720899c0d0000388172200dfc003c0801d7b0024b480380ade24001008002651cf0d48002,
  0x31b7d8001865f45800060800c0b0020fc8012cd4098001c08005570448e0805014e100004816e290007e080088301738c801e080076d059ae8802e13614c000e08002dd05eb40806a0800a99009744805408003d7182ebc80200801bf7000ab4807220b76000220805245005a248254b4b54c02ac11d68c029e080030100b8e0800c080002f853c98803cd259100002080029308008a5006a95000a08000c108001b1032a49006221b36c00b40800c11166b74800c0ce3540046081b8bf00136880120803ad5006cfc803c080010f040254800c18b9f4009c288cfc0018081b2f300072c802608039830314c0800c05cfd80012080004706ca84800a08003c7015090808c0e14d8001c294ea0008c0820c630000988042080341300181c8042037f00001c089768100001881b0610a58045e08006f1002c3c82ac02128400121a30b0001e0805029000bcc801c7e08ac0020,
  0x80121d011f5880080e7f380024080011911d260807c920628002a1af52c0048080103d0ec39480320800f67002ae0802a0201f4001e080026b0343d0802408c6dc3000028804e0800949548a04801e1cc6f0000611738c0036bff61800ba0800bcf01268c806cc7dc0c00160800167071640809c02401800f20800b51087704837c0800e2700179481762df040000c080095f015ce88018082b5800240800ffb592450805202721c00ce0812c010038308022080007103ad34802408000d307ef0c801a02191000100800617037f5080ae032c640024080025f010d4c802c080f265005a74807e08006a100e6c8808e0800e5d002694824e0819afb0015a0807608a40bd00003c82c4081249700018c8014081b407000b9c80160800d4f04e6d8819208002f503c114805ac276c0006e0da2fc000c0800ac1006754808a01ffa8003a08004bd03b13c8032080e2870006e0802a0bd1fc002a,
  0x1e7764000cb3621400600800f4705b554800202362000460800c0b7854b480a8076d7c00620828e130001c0880e0802ea302178c805403a3d40026080079d00ff10802a0e0ad4002208008db7907b8804a5c933c002ebdf37800205a7cd8001808008f5096218801e02b33c002e081124f0009608030080483d000cc0807e8fe674001208006a101eea080021637140078080958f000184802e08186b30000f080360800fef54d8e480060800277147be88020080008341286880301a24f8001c080090502298080180817591001ad0802a027f0c005a5a2e98000602943c00781f03ec01d4080005975873c815068f88c004a0803059004130800608004fd003b8c8036215f08002408001070e2510805a154de400dc219a74010808022210078e483060806371000a98800c086d967000150803808010af0222e0803a082acc700008480b46d7d6c0066,
  0xd6134009c08027350b5ca4801408069a3015c4480108ac654000808000df016a24806608001e71933408030080076100676082327258bc004802e5e40138084f22300006c80240811cdb001194800c5ca21c0024329bd4000e080260f04c258801e01bdcc003c263f14003cb3aa7c003a08044650236b880088af96800ea080bfd5002ee48076788958000e08005e703561480900635a400c007592c00300802ba50a1ddc80de08001c10084d081ba100008b06f9cc8032080078d606608801c0801499050fa0806c06b95800560a379c006001e1cc001c0813f6d0000fc8258061fec001e22c4b8013a08043eb0022f4802a7b4930025ecf4004009a08001b11392c08032080207d0018948018080026903415480040801597006ce4801a080083f00407080040806da5000c1880320370cc002a1a6c3000220803d21032ea480140506840004,
  0x821211000c34805821837c0098204f1c001e080013dc3c9508088080175d00ff0080ae081a3f50002ac81d608003c70bc848802e081362700083481940198a400be1f61b8028a083264b00005c80241d734c0004080150b00435c800e0efa58000608019150cfd3480101d62bc006e0800b515a66d0800a116124000e081f35d0014c08006080006107d26c809611fff8013608009a9c5a1d480669a0c500062080e81b00187480c008021af0043ac80dc08001eb01ecb4808a08004692970c0800e45071c000608003f5052fa880127a8ffc000a080020b007e6080200775600004080119b008f58801e082421d0009e4808a0800119117dc8803c080fdeb0016508096080718700711c814c080622100491c81000809cfd00198c801e08270a7000e108014080201101dc6880ca08005a7343f2c802008002651e78f48358080770300abcc80d4080205f0037f4804e0416e0000c0aa726b000008804c086f4c9000030814a,
  0x80036d60c970802e021cb40002cd53b0004c47f80800569f8444001202018800ba0c7a4210000048004080045d019f2c80a80f24540080081008d0004e4807e03a7c0001061ab20002602c57c0006546ce800b408199070000e0800a0a4c4c002c857c54009a138540006e08831c00c40916ec00a29546d800080801999118fb8803616805c00caa5ad2805f40800b2d256560802c177f88002a0904773000034802e347bc8003c0c9720004808000e3017730803808000c14ab7e0802a1becd4000408bf37b0000848050408c8c001e08000430502888060092826300002880280c7a880078080346306f018802608001cd010d2c80d2085d83500018880ac059e20001e08012310031ec800c080046303639c801a0807c3700044880280800a671b6948801e08003e5057b04802c08009430052ac807e02a5c80006,
  0x59a6c0008080df4b0002bc800a043350002c34701800c408004bd0388b081c2030b4c0030093d53300000c83ae0807db7005eb080e02eea1001c601fb54004256b6800068080015188b6d0800a080151f00174c80420801f390535f880144b2a70003c081f2a10008d8800a08acc69000024802c423aac007806a59400062894b00006056f2c0064080f583000474804494e6dc006a08073c1002be0805008006790691c0801008007bbae6d208032080238300206c816827a54c02fa085986f0002788156080b11f003b6c8046046a4000542b9068000608077ad001c74806808005cf048b2c800a08047ed0006d8807e08001af02052c80300202bc003008000c73b0574803c08030d7042f54802c08002c50cbabc804e0ee1000084243728002801dd18015c08001df2288d0815c0802923000ac8802c080b27b000220808208002a102507482c40804cf300b7b48002,
  0x8001010e7700807e3e4eb400de08000fb08006a1017249006454738000300800abd180f60810e493a04009ea785b8040201bd84003a082b9d30005108060434af0006008015cd07353080502c75f0003008000b50211f0804c2dcd0800780872e8700019880060809b2f003d74800e04d3e00088080062b00567081a408093f700d788810e08005d11e3f5480264af6e0002408432df0000388066080010f0190648016080049300f120803c047598005608006d937c48c8006dc0c70003a79ac7c0078c89c1c01aa08040f9014598838003534801200833259000338800ab9253c006008bef45000054803e0802d9d0086d8803c0811fa5000410803a2494d4001e950280001a08003ad6df004803608d888100002080a2036484008a0b50280004080011921d98080200807a9f0101c0805803d4700098ac082000600818c710006e081020802fab00241c8004,
  0x800551006888800c08003590123f0808c0805921016d688046558fcc013207213800328cce4c00d64d359801100800a7f003f5881d211252403fe04ee38003c08000e908001c102b18100ca080060d004ddc80322094b800220814b39000174801482f16c00160bfe50003607b21c00304be6f4005a0244b0005c080744100030880b8080f2ed0030788006080539f0046748030085ec1500009c80080805f3b002954803008110410005548096080c775000ec08024051cc8010816e3b800460a127c500000c86ce01d2400022080ad53000354800808004550307c480b2ab4758002a06b7b4006c0465b40008bd010c00340803cb50211ec80180801a3f004644803c20eb3c0030080032b1bb76c800608001b70c5e50806618ae84000c0800713018e048012081b623001f68803008013ed01c3f88018080015d1f86d88020020708001808032a702b3d88024,
  0x801e170d81e4800c08008290050fc8016adfbe000600826f03000960801408013ff00d1d88040080037108e818801408011ef00acf0801e08007371c363c809c08001190557bc803a424518017408000ef08003730288c10090080013302f160804a08004437a84bc805a3fd13800180801345017de880340f9fc001344fce3804b60800a9300253480100808d29007a04804a0800ffb002348806a080206500fe04800808013070b817480300813e1f0007e4803408000bf030f3c8062c4e11800466188ac007a077608001208022db02d7e48070032a2400f208005270090e0805e097344005609f154f00000880460800f17384a5c801a019e88008a0200ec0022043560001e0801e2500114c80300800b5100218480720800119080018502dc61000e08005f300d48480b807d574001a01a4e00054057758000a070e84004e0428880026080028101d74c806408580c003c080064901c4ac802a,
  0x52f12000b43a653800340804d9b0006308060087cd0b00003081b81ad9e0058c289f08001808348c700031880141d7d90003408001b712ed18803801fec8001c08211e10002a080480880f870000f080500a91500004080285d00bb38801a13b94c000c041d4c001008039ef000d74803c0800f4d001bcc800c17ebfc000c08057610278f4808a080007fcd7940800c08f0065000018802408016d301c8608002034954003023420c00ae1ac860001608004fd00327c8090088eff9000024800e0823fbf000b7880e4080004305c17080e408023c5003d8880820805b190223a480a40802b550b469483ae8a08000268039d500018080017500b70080300810963000120802608005151facd480220800883003e70808c0216c8001008017e1078168803601c70400080348f400a6cb58f0015605553c006208042f1002b6080b408719b900003880220401c40008,
  0x91e21f0000248006080017b08130081200801ad70410408062058c64035e080059f2b74c08110080835d0007608024085e54d00011880342f3a90009c02287800c21d6a4c001208004690171b08048080033d004700800c080268303fe38802e057c9c007a5bb478000695a88c0084080f661001964801ccc960c002c08016cf00a81c80280805035000a4480080801db30119cc8012b1be1000780f8a80004808003df007c10808a0803f67008ecc80460813dbf0005d0801e177894002a080044505ba4080f8091970010008005cf0284d0832408015650ef98881260801091003b9481aacf1de801221e93dc0036b5bb38001c08000e905cd0080300800727affc208054080e22d001ff8803008019a301f06880200801f7b005c18800608005fb19a134803c37b3dc00160802635003318800217da64000c080055d57d2dc806c080008b7832cc80522e85d0001408b022b0000888024,
  0x80049d907eb081200800d85002210807008029690099f080081185a00096d82ad4000408001b702cdb480c2143c980046bb2174001a080229d009bf880280663180044082e421000890800a20c61c00e60d7cf0012a08008292050bc800e127e4000040d8a08000e01ba7c000a080025f0e8b18802a6f04bc00181990a400020801091001180801ccff8e8001a0dcb1c00240801733005adc83ea650318000a2fcc94004e0800269007a5880300800517025f6880c008006a10064c883b021e4c8004618309c00060800b6500cd50805a080013d00c42c8014080f01f0039bc803c09394a5000014805808011d7062904801e0628b0000e22894400480800905002f5c8012080035f1a9ae0802a080c86b00088c80e2080023900700881b80800dcd027bc8801c672120001e6710dc001408086d10021ec800c03bccc005a32947000b2,
  0x8001a30609f0803e0509fc000c3f04ac00f4080429d00590480560b1774f000008803a0802f8301b4ec80144d0eac001e080093501fcd08006026e240022080036d021300800c0811147000408800e09de5c00488d796c004008001150b457c8186080085f180870813e0444fc0026db8558004e0815a5500244c8040080131900287482f490b1fc018608349d30000d8805a08000b5080048b02163d004a080443b0003b0800608be40300005c800608015c108f128803a06e03400320800aab019a60804206288400701729ec0002366da8002a0805c7d01943c803610841800483d493800ac0806f4d0025508254080008308ad28805a0809145002aec800a933060002c08001eb07ec088042082337700025480060806ccb000ef880100802ea5035688801e080014b02475c8008080f6dd005a04802206b29800205bcb6800120846c310000c480340807ced00051c83e408001c16a442480f2,
  0x8002ef01dc44801e0813b1d000e0080121c8d1c00160800a490dfef0808008016af2d3fb0821006c110001608004eb14fd54801a08009ad005270803608b284100001c803423052c001834fb240032019da8002e0775a400540c9b3400600800a210f8274804e0800d4f0278b8803224a45c00e808001fda0a2a4836c08020fb066e048030080086900bd3c803e1a3d80000c0802983001ee88034062a00001a080089f1c8004801e1535b000040802141000b8880240802e0300bf408090080006508002b3027de10324af0e4800ba020cf40008059264009cd4219c009a0801c13081dc880080800b29001b5880280fd54800080800277080028d0080a90004082c5d500009080080800337005e60804e06dc94002a0c7150005409c8d6d00000880240800065080007f0377814012176a1c001601db5000267b3d1c009c083a1cf00014c80180a0a84000c08015050f2d14800a,
  0x800a9700ede483fe0830d7f0000e0800c08006556b6558803a0802c930051b4802a02ba4000e00800ed1013400802e081d49b000c54806c08030c701b4bc8006423b40005408cf2d7000018805a08002dd06c9cc8006081af170002288024102990004a247e4c005e080325d039840812e0804d5102e3f48022587220002c082c23f0002688012082943100006480160801f010010f880660805bb100084c8024083421300021c814a0800bfb04ba5080541c4f8800440800b47029da08100080018d3c37e081820d469c025e09c5e0000a080035511871c80020801945001048802e0801b9d0012e4802a01a658000c084256b00030080320802b1300085480308b496c0028080e969000d5c82700fddc400267208c0000c09ea58009a0d3f74000e0801e71001198802408b1c8f0000b082d00960b0011808003fb076ec080680800cc70174b0804607c134005a08509d70000908032095b1c0048,
  0x836e8f000528801408005e70060e0802a051cec001cb24ea400e0080357705ca7480969554d8008206641400da033a1001680aa92003640803b9f001d88808c080015d080051501784101081cdab000061942f400340888fc005a0bb2a8000608002510cc054801abca33800dc02187000860804603013e2c800a08000ef016ef08002aa044c001608003a902fac08060080037703240080b00818f3b0012e080540800d550012688004046470001208001612583fc80de0800ac100e8b080800800371160fd081a2080003d08000e504121502be082819b0000f080142dfed800660801c8d030a948064080303b00a584803208049df03e9508046509d3c00da08001df035cf081260eeb8c00061000011144f3880ac3ce640000c105648002c221810007c047bc800aa5f40bc01b60802add0129088012080277302c314801608608800304016580066,
  0x8001af88a2ac80120914df700004080225149a400506b528c00281154ac004e0808acd00d4d080086d586000360800ab541600c8060724f6c007c08697c003008000d31962fc800c0801a4d1e8a6c8014998434001e0813f990024a0800c0c0b38003a9b718c00620801f670497508030ac361000060802f11035fa48022080025700a3e0802c080a295000fb881024f467400ca08011830084f080962e937400202516a4002460dc7c004e1196e000180757f000ba4434ec002808003d10046bc8200d1234c027a09bd18006e52532c004e147ec001200800043080047f047181014808028d9000ed0806e08207a900029c8010137db4007e08032590376688032082dff10006048046080177b0031388030cbf238000e6a6534001c0800265044afc804a01d3c0004e0801a3f00131c806a080797301713080600800185711ff08024,
  0x1001f40036080055d0045c0802ac28cd4005a33a4e800425f3a0c0012080275f00fc9080540803a6d00871880140804d05001940803401b108004208003e500e9ac806c01d4cc003614e5300062091ec030000148034028a4c05600800f3118493c801608001150473888030080007108000c7391f0900200802ac5035cc8807c0806571000660803c08006d92ad128806e01d66c00880800083167d6c80f055701c01100f9afc00c008003290475fc80ae0811015002360802e01f044001808021350030b4801415b44c002a0c2fd8009024e008003c081553f000100804ea581940010081f3630007d4801a08646e1000070805a08dc64000a080dff10002e8800e0800acf09e90c80524ceac8006608008bf00903c800c0840a35000144801e0875b800720803c1700096c8036080f413000678815c26c46002c4080050b0122e883cc03f840006cb37d680002,
  0x800125080040f010ac1007008176030001e0810409782df000028808e08010930509dc801401c45c004e346048004806bd380016080201b00a20c80d2080094302c988802602043400943fb8bc00540800a57011a8482f64a4bf0031808c626b00002080ba0871cc0022a8acf80014059f0000360801c19002adc8022024b10000803cdc0001629226c000c08012410e21ac802402a1d4001e08004fd003b88806608034a500b66480b00800d2d0031b480f60800b5d082060811e5efa4c001203db00011c2c8678007e080ec1b00136484620800bcb006ce880405c0028004208009493d8eac804a01f250006408011f501a80880380800fbb018a8880043a1cd0001408038c5051128806015c5480004080024b017f408042964fec00c0201d74003208009eb00b408801c064e60006e0804f75003bec804e080033503155880b40218c0000a,
  0x80266502e6d4800208009a3003f28802281a26c004a0380000196080995300059480e60800191016b388070080018d08006cd009859007a0d786c00be080014b0564d880200800c41002098801003595800c60800dab001b84801a041f48011202fa5401269c16f801740817b4f00024080142908a8002e0802abb000b7c80020813435000928808e02a5dc00248c95ec009e113fd800340bcbb0008a1e7854017608187ab0009d080a8082020700172080840819bdd001fa880be044cf401e2081330f0002c88090080011900d7a88174083ad390000508190080004708008bd043e91004e0e2b24001ec5821800060818dcf0002ac803c0806727003a2c80141553a4002e364e30005008001910dcff0803a0800b1109abe4800608026c900df508014100002f6c1d688024080016f3f6880805a08360850000dc8078080023333aacc800408080ad014bbc801a08a5200022d18a4c000e,
  0x244a6400140800e1d0ae614823e0802c0902b2c0801208001510800185019efd00b6081545d0000d08058061980009e2ac4fc00640661d4031841628c01342d6e3c002a45895000346a7ad8004e08007e100207c8012080028101501880021087b400f60806b5f009338808808062dd000a988086035f8c0022831df800d8080061f0664f8810ab39954002808009770017f480300ab1db300000c80200800e7105e24c804608001c115faf880685eeb08000c08002235061d0803aa2cf0c00568a1d90006c08001613e4028854c0b4b20006013d960000408000590ea91880660800557a1ba1c801e08018d1006bd0806808003770caf4082400800ae7019b40805a0807859004b8c801605382000140837fbd000518807008013c309b95880188c49780060080003b052f98801808001b1011c58803828f5f80022080dfc0018080011502cae48012039b70002a,
  0x802cad0119c4800e0802b4b014db0800c1d28880058ac099800203c02080034080044f00e1c08020382000005a0802e25001904802e4308f00014197f08004090412801940da360034c2a3468000218e2cc004e08001fd01a3f8803c080358f00e530805232253c009e08003a9006710801070a3d000a40800805003c38800c082687f0004d0804c082fd9700061880120801b590020048002363df000120801db700a7148016080161304bf008072080af7500224480140e2534015a19f140024208d4cbd000034802209b02d7000018800808053fb00dc7883000fa478015a91265400da0800eef0b1400804208b46d7000074804008003d70076bc8066081b10001a08003b38385c4801203f3c80066080275f001a2c8016080d2fd0002a080480800c8380f31080120806697017f1c8008080031d0306ec801e080644900b8608036080d9a500683c803a320100004e,
  0x81500b00216881d80800407287fe8818009fbdd50000188174151cb00014037a78004e455e6c00d608029210445e080a20800d2d002d0c808005fc24009408000c708001a5029875002039548c003008721f7000104804608028df0124f88002080cedd000af48024a8f71c00420800fa1007208809a080549d01f38c807e080cc1d000378807e080023b47a57c8008080d98b000194809008053ab003e3c813608018f514121081400802db502c1b0833c08002412d4fd8801e08003fd433e74804e08003df0050e08126083a2bb000314802808019cf00171c806c1cfe6c000ed988b0001c0844f8001403a81000820801fe7154af4806c080092313f7f48084bf367c000608012b5008b80801e14d15c000c0cdbcc007808013ed001a0480aa080038f00f5c8800408004550037e08054084ad9b000108802a02f09401020801a030662a0803c038148003e4f775c0036080107901b68081124214c401c8,
  0x80051500e1f0812e0811c03002494804c0820e5500129c803e08000710708a080302336000070080063d037e6083140805675000508802e081d50f00147c81a08b630c0018083ac7b0004dc800a073a8800121513d4003208f3eed0000108024027b980004080a1290035408026080658d0006a480900801bc500082c8096021308012668079401005c478c00aa0800287012488802408001f3038a40801c080c5470003d8801e08001cf4bf06c800e0800455034870801c08000e5080015d28d2c900022f8e8c00be080ca01006588803c0811b63001500808a08008dd1a078482840e9b04038408017e900410c801003fcb4002a0802231028608801e09dc2c100000c80240fc39c001825493400420432300020655450000aa16f94002657821000540800b3f002608801205b66c004008010a3096774805601a8d8009a080013d08001c9016f15002c08020ab0aaddc81f608001c1010860805c,
  0x23d8d4000cc8b25c002808001750225248078447654002a080008b080032904d3d100080802b13001180802a0298ac002809988ad000024801a080d3b1002218801608013c303ab9c8096088950006c08029ed00dc388014083d6af0000d080400807c370003908030022650002c0800b2d0265d88010080b3800125f81ac0078a42a64009617bed8005694f474002e08001bb621330804e081169f0029ac80f0080266900759c8002562bb000300acf900064089ff890000d88312080539900044481b61f3cc8025a08050450004ac801e8b6828000601b88c0028080004f1cc71c80147cb154003a0298500048080040f1e9600806e64d05c00460800d550052f880020c8a1c007838b2d40046080006d080023b0e902900381000049073838809608096a9001cb4807e0e798000040800805037d288006329304010201bca800d2085cec017a,
  0x39db50008a0805b97003af480d80be0f0f000004810008159cb000534806c080959b0002ac80420800ae5003810802a080010f04b744800e01db40001808002930d91f0801e080f0790001dc800a08011a10a91408050081e4db0002608028082d34f0001b08072474ffc004208002953922f8814681cb8c01aa1737e800120369f40004090150100002480260800c4103d6d08036777a64005e080079d004fc880960812a2d00248480b60844b0d000050819e437474003a080004f02e9e0809c082b73b0001388140738fb802040815bab00062080643155e8001e03240c003008012971abaac8008080062f03affc800a074478008c0801c19006040809a08000a308000c75da915001210d8c8008a112ca4004a08026ad010c4080a8080085d04b6708028080543b001b60802a32bdac001808ade2d000054802a0802fdb07d4d880722a036c00ea0fbf7000680800fd129e04080f008001cf013ca086d2,
  0x80046300fcc080cc08007cf007f68810408002ab08003fb01012100a22ad56400ae08001075e2580806a0800137459e1c80025083280028080011b022bd8805a08358d90001bc80081ab8dc00340800223033e34800690b2e0001a16af0c000a02e128001eaf95fc007e08011f500d3e0804a0802fcf0239b480b40617cc002e3aced800e00801a7b0037e88540a7937801da0800e7523de84803c080a10f000b8480240809ebd00df3c80340800eed00648c803c03d6bc004a0811cdb0003a080180e36b0000a0800bcf0e910c80180800cf10543248024080062f0023c4802ad2cb70000c0516180024736bf00060080d27f000510801808000b308001bb0ad94100020803145003ebc80180800c250057c4801e08000d308002390116b100880804d2700a8c08054080080f3ec6888030272e08007e080059f00bcf4802a08085fd00025880f0080004908004c106a429010408000c50df700807008004ff010b608030080015b08006550128410338,
  0xb812c0222080b68300029880a007bf180048080011ba2cd08807201c86c0056860b7800580800d2b3dfea880d8080038b01f4e8803c08002a10eeb008072080174100ca2c82540801073001ed4811e51bf580054384ed0003242099400120805f5d0256d8801041b788001e0b4c540018080235101bec4801adb0f68004876dc48000a080049d06c80480aa8a20f000340800d8500dc08802a250794002c080178d006704806a0800fe91e397882f4690780021c080028d06a6f8800201f55c007e0801d7500770880b42067e00022080020b00cf2480e474c4e400080815a0d0008ec80186116b400642fb0ec001a3651b80018080137b000c9880660b58ac003a1693c8007e08000d3184be4806601fc2000305112000032080139d062b948024224eb400286d497c009208000e5029360821402fc5800fc,
  0x4b234004208012b902bfe0800c892d580054082512900012080e4d78b78025a08004a903808c81840807f150007ec804e080276d0249008050847f600030ac9a00007c05a6780014080401b000f20814808010af000ff08044068d2801e64be08c007208047170003688022082414b000204804e01c728008c08005b3080064d003ca1004633174c002a17d6c00008085c9fb00019080580800c1103eb80803c059dd800ae08004b100624c805a0318d8018e0807b9b0009748052080033704b4c880f60b4a2c00ce0417b000180801e4f012c808052080220300bcac80a8633dbc0002052558006408000e910cd40809608003df003ffc807208032090008108056084e5f900035c80b808007571e330c8018755e44015e08007ed037178800c0809467000230800c080014b080020b08e70900160b9ff40006080006d08001e7092f41002008028490a0d00805808000896cdb3080500800af1beef10811a,
  0x803925047ff8806c0388c0010e68f41c0148097284002a08009a90159c080060802ba9002a9c802c08295f10000a480061d8930005e08b52a9000024800c3b355c003208002f90f34e88058052578001e080294700b19c8120080092b1cfc1480de080020b080036d013d1102300806295000530802a0267bc00460806fd3007650802c27948800a0038d480122083070900040c802a0800067080017f03ee41009a08019fd011c7c8030080a3af006d14804e080009714feb08036d59bdc004402f39c0010080146b00d3d480b61422b0012c08000fb41b83881ec08009ef04fb2080ba096d6c011a08000e5020008803629a31c00107dee0c001e0519f0000c0802d4d02ebd88012081e1bb000bf4803c08003a1014ba48020080521b00068c802e080016f027360800274f57c00d608085a50056d0819a08009f7001eec8010b9bbe4004406920c00ea4181c000d8080058f09a81080d6,
  0x86faa5000024803e044cc80012060c1400a208000d30800257015e5100ae2a133400c40220ec00960943e001440804819008a788102081eb39000f2483ea1413c001080805d05004410801a0800af100d904800a0815b69003258804a08005bf013a5c800608024850041f8806a080004907f04480663570d80050327b38002a0315a400880800c4116bda48008078e84000c87d444003cb6cac4001608567c70000488074081d4050012d08228080015b294be0819023e380003e080195100316c80601be654013019131c0012080ef2f0021c0800eae2a94000622f538005e09e8ec003c08031a90399fc8062563a20004e08039bf000a3c82e208095050055c08118021b70001aa2c3040004080008308000f111b3d5002a0802a1d0205808012088902700006c805a021f18006608217c007a0800abd0158c8802808009e30840188062080675b001b94819e,
  0x1a6db000400a9ad0005a080704f00540c832c0a3f9c01980b9455b00000480e809e964004402e624001006260400141ed754005a0a2fa00004080430701b2288026081b7db00026c803c02a74c001252519000042bf248003c0800773001e30802609e81eb000014801c0800c9d19f464805a080035f00d6088018080045d39436880a808004cf16f0f8802a29a654005c08007c9c1edf480a0643614008608070bb000da0811e088eaed0000cc80aa080044f067a90808808082f1013ec0808c092a3a5000028811208082bd00036c805a08012df00bdf0806c45b5380182080025f0bd214842a0392a000240801655088ab880200c9cf8000c9ab700004e0804bbf0081a48034080024100c21c802608001a306f7f0801008002ab0067b0801408004c7133d0880241ee8a0001014cd00006607e714002a01f32000300800d2100468080aa0800a7b007e1c804c,
  0x46ad1c004608000e50701b8802408000c708001bb01b30100b4080010703f7c8804420065000220800305077184804e0801181145410806205e6cc00d8080a0e500822480300810e4d0024ec801c081ab8100030c804e085dbcf00013880360801f49000aec80148c4634001c089ba3100003c804805a51c00123c07f8002c0976fb9000010801c610488007a0802d8900496480b208007eb3d0b608074080ada100065880ac048c60007a0802dc5000754801e38baf0002e0808f1d00026480c0080021d07aae483660813c15000168800e080336700079c805a6c56080058081072900130880e68dddd4022203204800be03315c005601b8b000ba1046cc000422c8b4006804030c001008088a50007ec801e86fe08006c2afe700008b5acc0003a03497400680845305000044812008e076100001481a2080006108005ab02e8a9007a08d2fa90000148076090fb910000488014,
  0x6b3488003402f400004403068800360810be500013c809a15df08004808000df080010d4e9919002c03337000369dc6f4002a250a30002808004d50295e08032080224b000adc80a00800c77021714800e0800a7f00a42080189d63f0003411e428014c080121d001cf082b208005fba39dfc831c0800407041274802a0801183096f0080300803f41007f2080740c93080010080503f00895880a80ddb380092080490300082c809a08933a70000308002080a6b5002b0c802238b3f8001209a3ec300000c803869434c00c001ee9c000c3f9f640094080026b0100a480080816fff00237480220fde00001e32dc0c00300800a2100738c80f006bf940068081e5bf0002a482520800f53005e70847a08135f50009a4801e0828d8d0005208028be51b00008021680006a08014a10028d4801a08ca9fd000068800a080524b00105c80960889b030000d88008259588002a,
  0x8001fd00cf0880780801c330d248880660804f1900095c800a08003d7051cd880080800133012ef88070080116f0048d880c02979180038080006b08000b52d8db90016a9b714001a01cfa80004080155f0832e08074084e2510000e8806608009ad1c889c80d034868400380800dcd3b7f148028080cb650019d4800e080f787004b108066080024b016cc4847ea41e88008c080005308000952fb571017a07db24007e080022d008720809a080b1070001bc80c8d3349c00060ac270005a0d697c00064f9070005808000c70485a0800608131cb000a5c8030080098f4fefe4808008000e91457e4800a0805d65002b20801e20009400ae080003d080006b0cc1090054080217d00ada08006124554001808002abc0b10c80960800f17001d5880ba0e23d4031e0f83e802a608001df27aca480121c0c98008c6ed8c000e2081fc19000cfc803608000a301e150800e8688f4003c080f0f1000434802801a0dc0062,
  0xe9cdc0078c91f440014100fcc00280800047059b8c802602be5000160824ca90000b4801408b0e930000148030080413f00065c810e08014d5000b80804c3e5f6801940804ed101754080d601f07400660800f4d26caa883ba0800347023c3480ea115e00024c080059f0143e8806e07907c002a0a9928000c0802345002c2080122f84a40034100004305406c80540839d750001ec800c082caad000384806222e3b0004815fb80021608008bf00484c80180322cc002a08000e9080015d051c71001c4f4568002003d0b801240ff390004401bf0800b2764dfc00540819b2f000204810209af38020c08003d105bca0806402b3c802de01b57400162742f000120813391000c54803207e7780034080005302f940811a0803fd3020f34809e0802c09004970803c08008218d36288078080a1a5001e28804e080010103d8bc802417b3f40006,
  0x3991440050d24a9c000a3ba768002a082077d000d2c800c080036d00564c801a08009eb8e84d8808e0801c4f005ed4802008006c50766f48018155aac00a0025d3402220801f9908a498804e0853fbd000054804208000a7080017f021bb9004208002510c9ad4833802350400060800e750069b88018753ef8002408007f7596fb0802e01ae8c00de0846a030000d880265530ac003a51d818002c3873a000460993cd500000c8060080289f08142c80ce63c1d801b6bac87400c0021d9401200801625002c8c80be08013ed050e5080300801543073b9080180800da3056a00806cad14f80062479e4c001c5f663400420811aa1001f988012080049d02ac5480f63f3ee803560805441000a1c804e0800655008cf08058080467f00d2608002271ab4003408012370bd0fc805080a10c00c0029e0c0006080229f00156880224bb49c004208006cd004ec0801e,
  0xd9be10004e08000b304395c801e28b6480002135a94001e08008330021b88010080dab30061f880780801115026868801e019884001837739400140800ddb170abc800a08001cf012d80808c080635f0006f8805408015f700f74080b80800907001e30801e025e9c0066063708001a08055b7017e6c804608029d70007f880801276e801ea170e8c00380800a815dfc7c804e1ed528004225091c00908369e4043802677c006c08010c11ae1cc8048080110b4e4d0c805817cfdc0030067884001e080079f0149a0800608004d548decc800602bea800840800101105fc0801a03bf8c00900892f1b00002c809c333b84005e7b71e8000c06bca0005411af78002008123650024b88028a7b81800020891c8700003481c039e9dc002aa96710001e482454002608213790000c880040800d130084c0804208c76e500003c8078,
  0x8007d30f2e64802a080bbf70010b88030081bbb7000ad88004080004908000c709438100f014fee000062a5afc001e084a4590002b8802c0801639011f00800a080eab900027c801408018fd0039ec800a080109304afd08014080887b000bf8803a08001610df7dc800e082a84d000548802415bad00070080016f1ce150800c08000a708000d3a6642900080eebc800760800047080006d03f69d00fe080004f0ced4081ea08a59ef00005484b63bcb8001040709b800580752e8012601bdec003c0800d81001ca480260807a5f016e68802a0800283551cec80060816f1f00012880182809b8001008008830021d8800c0802afb004650808c080521f0002f8800a08001f745cb94808c08b354900001480220809b170035b880440809319011a20800a080277f012f248024022f14004a073bb001aa0839aff00004c800c0841ac0034080263510185c80320803c0d022798806c33e6e00070080002f04c20082ae33e73401aa0292f00280,
  0x80043f4bd80080a80800b470a40108020026590010204b884009a0808ebd00ad58800e0882140040080051526c01c8014033d1c004c1d025c005a8583a800141de100000a038544000615942000060800eb707e234803e0786e8000ad426740576080006b02677881560a4ba4021e484a500024046ca8003607090c00228540b800180d8df8003208b79d300001c805a16853000780800f950437c080340546d8003c080003b130fe0801e03030c0008080100f002df4802477e93c0048cf9c34001208012292f2928804609569400325110d800462973b4001a150938002e0806cc700021c81040390bc05f80801faf00cccc8050c02804004c0266ac002c0808d23000dcc80400e4aec0066113b9800b008000b301a0688004080259f0236108008080071300c1408042,
  0x8018fd0189a8800608002594cf0ec80060804b250014a0802c08fe255000058801003d6080050225c680016080103d00108c800608000fb03e73080240937add000018801408009853a7ae08024080074f3bd148800408007450081f080680800b2d00afc0800a08b20c00c208003d1007f88804c08018710dd37080660809ba100021c836608fef80138051df800a2080019904e6b4802c175b94008408015672a7a74800c080474d0139c4800a417588004e080195b08505c80620800851003418802e080016704a7848018080103f07101c801408ab48b000074809a080015b0d2210805608001155e72c480660800371058fe8806c026fe0001001f500004a081a0e700028c805a0800119019738804c0800dcd0146a080e6129e8c001e08017e1064928809c081387f0038e0817ec56a3c0062055be00252081264100317c82f40800347004cf4801208316a3000070801eb937c40064d1058c0018080014b03f2f4801e,
  0x8000fb0b5724803014dc8c005424d2d400942d49a4002608001c90f6950802a04bb0c0010ac47cc000c4db05c001e08000130e66b8802c19f610001859e780002408042f10017f880187c67980060080c7bb005f688072122af4000601a8a8003608082c7014624803408004ff061ecc80fc0800a6300843c816aa48a6802a4080068300843082dc317da800080801511053318805a081de4005e136ae800320817c650003bc803a41dae0001a081b4f100118c80160e970000260c161c00184488d4003a080291100da70802002a970001c08006550faed8802a549fe4000c08047a5003a14801408028db000a0480360802593000f9881ba08000df080025f06ac5d01d04e103c003a025410000208b66410000ac807c08813af0000e480ea039540006208014d50abb44803601c5d004fe39f5ec001008014b100a614801e,
  0x5b078004608b4dc00a8080028300f99c800808006650201c480480817d4900175c801e08014710092908004080052f00d99880181fdb38000e0259ac001c0800013080021d0c0e05001811beb400422c9d900008080f94f0001c081180803f5900f810837e30dfec00fc080051b3db69c80249bd1ec002a08005810bb9808014027f9800a808cc61d000028800c06d7f0005a080de610004fc80120800815002be8801805f828001e06452c00360805633004cc082be080223101cd54808a5ab3900004b0c9e8003e231ba400120800607030038803a08002a10800515005dfd002ab59bc0000cc20d1800080828745000d28804210f85c006a08009c71d8d40811c042308009a080061102fe8c8132033b7002c008125cb000ef0802e30693c00329c03700010132d5000ba0808a4f007314805430df7402c4d21c44002a081cba70005588026,
  0x87a28000a080491900ede4800202d890000c019fd8001808611990001e8803406c0c000d208001b705033480d2325a2802d008007c9004f3880c8049688002a0803161014d64800c02367400120800e2714b9188006087a6a1000074809088537c000608003a12d770080885a0bd00078120300000829ad70001e2ced0c004cbfadd400020800025172b68803c02e9a0012608fa1c0030bc54fc0034080018d00dbb480c20800d3d00429882d605b354001c2d6e1c006039686400060354480024080004703aa70801813332000380860b570001908094080a0f1000198802a0275c400180c7464003808015f703ae44802806de0c008c080325d00f1cc8040080a3f10005ac8180080031304fbe480c20801db7000d18802a467c2c0058080023b0778a481b60800fd10ad1d8807a100006b70bd1c8012096320000c,
  0x234e30000a0a2747900000c803c08050470011348024082076700081c80fe0800c91173f00812c0800517098f7884b00800293009db8814408003fd033d4080280418b000261a921c001c08673df000024803c0800ab502f844802a08092d5000d208050586880000a0e4714000e0800bcf02497080400800b0301dc7080740274180064a580a000302bbb40008c457da8001c08221470002d0803608dcd33000024801808005fb0a55f4807a152b60000a6d9674005c08001010a5a34802e08e675f00001880240800acf57f390802408251e70000788020081320b00041880b4529780002a080a3a50052cc816e03ab1002141813f8006e0814d8500016c800c0dc93c003a021cc0006e080051540276480be080332504987880a20819a3f0000fc8294275e8c004208016d90df63880300800f6708f0888060022cc80024080040f005370805c11e4180006cbbf6400a2,
  0x800f25015c60804208060cd0140dc822e0bc1c0006e084c17d00003480724c138000240cc5c8000434551000968f096400bc5593e401420800a39162f788134057b2003360800a610072f4802807944c001a10bcd0006a08000fb05403c802c0802c81033ae4802e0810c1900496880084960280046031f5c005c08032f300eabc803a083e6dd0002a0803e0800dd302764c8004082282f0000cc802a080030108f77880a208000170bb1dc800608001eb014b08821e10ecbc00f40a2776700000c801e0803d9d006d98804a2840a40034080bef30001a481160708d00156080251303f1c4819201ada0019c080da5f00031880744040c00022085602d000174809e080091db438c0802a0805297000614805416877c00602db08c001c4d2734002a08029d500b6288018081a7710000a8800c080bbdb0004b0803e06788c004c08053410004148096080ded10002108050,
  0x8005290844e0807809aa10009808000ef1bf6808024742af8000a080079f0e55fc80240b8adc00260975a59000010804e0825da700008c800c0804b65041e34802408002ef00915480240804b1f0046fc800608006a3035fc080eec27b04003e08002c508acc8800414a060002608009350740d4801c0849d5d00003c802a19f4580092080049301121c80de5bea780004192a20010e01b93c0080080032900d5a4801c040a4c000c9fcf24008c05ed2c00d83af484039a0deeb80230080b5e700a528802a08018d102f7648088d9ff5c00cc08033fd000fe4801e080161b0184e0806e0c60fe70000048034280cec0006045c900032047cfc00b4374f9c000401be3400360800df32d63908018a829a0008c0800a63004fb88010080f21b000948812604d69400480fb67c0026306e0000064784e400180800617565d3c8052,
  0x80085902fb24801c0911c4002a4ca160001a0805a4d00157c801c08001390347dc805c082a5770001cc800c080109d0096bc80580804dfb0088a480301fdeec00860eb928003c04171000068f3014008e0800eef29cef88120080b8af009ca880320807c310015ec80061253080022080056501b9b4801a0815fd700010080420a01491000014805808006fd07b68483f20802f41001b2883c6080044f371b34800608006cd0081b0802a0800cf1001844803a4a7a68000c0801a0301a07080260800d81043684800408287c50000cc802408004eb00fd5c80a40801de10232f4801e0800a49026210800408082d50006d880180800095017b6880080800ffd5bcb88800408193e10015008030080006508001010ba2a1001a080a9430010dc80880800ce30469bc801e08036bb06336080080438d0002e0431f4007208094e700021080ba080763301967480840b5b6c01e804b704052008001eb3196ec803608005ad014448806208167f9000944803a,
  0x18e0a000080a9e700018073e200010074f40002a84d22400260801d690a76208040080022d097da080ec0802063056c4880160803ab700a1dc801408005090318c483780749b400cc0e410402eea32e5000100800ed10cf210800e0357340022082f81f0001b0807a0c8bf4000c080a7d1002fcc804c08091f3003bac80060820635000a2080129eb104002a0814741000198800e7825f4005e303330003c10035170007c8800c080002f48a380802c0800871006b9880160800d2d005514800e0800cb308b8a080040807c8b0011b8800c0800209016440800c545d4800a203ffcc00549fc384000c0533f4006e080366b010e28801205417c00366f101800580801bbf0c7b78816a081f037000c04800a0800be90031e08204080222b00f6a8801a0d4eac011e35a048016837e948028208016ed007d4c8024080028708003f502610d00aa3eb7080006,
  0xaaeec0062166420005208009c76ae30c82c41a9784000e3488c8002ea3506c001e1d568000209a2a40000c080003d080023b045f59004c0815503000450801a080910300f284802409e67400220803dc1065490807e08017092a9cfc803e2d96b8003a02fb5c004a2899d0001808059bd0005608040083a50b000060806c07f3c8005c0800af172e690801208001df01ad4c805a080398b0196b8800429c130003c08009f76e4c788068080931f0016e8809682926400160807603000c3080bc711b0800660800665025684801808025270114bc8370080010d080017f09d11d00a40b4044002e0804bb3005dd88050080011b0b5348811808135fd00019881c8aacf58006808019510092f880220803d850029dc80326862c0000abe9e24001806b8ec00381e73cc014e09b490005a08000bf5b29b480621aa9c8003c0800dc70444808030159ce00040,
  0x800d2d01658c8036080564b01b8688010080046300a218801808004d5024ac880089e8a18002a080540d00203c803408003a137470c802608015430803308048036e00001e72076c001004590c000856a8bc00661aa7e80004243b40001a0fb1bc000c08009fdd36e4c8006928f18001808bd6d10000588070cb43480018093e5800ba080017508003a9022f450044083684000c0801fff0e546c803c08d572500002c807c09b43c00fe080015100a778801204d65c030a4a55f0010a0cc20c00f01ff3e4018c08013eb00251c810e080737f0005c880301b026800348fd1800012506c640024099e9b300000c801e1643b800240800da3002670803624689400301eebec001e0803491000d0880240800c73002c40804ac1e934002408006bb004bc48046387168000601fb3c0024020d3c0152021820035e,
  0x8229c1000b00803c0806023002e28809001d2e8001003235800180800d2d013398800c0800239149700801a02461c000483b53c00328595e0000a0802159000d8c805a080538f0004088158080065b0047388034080b47700078080cc0809e3b0002e8810202658c01886be994040e081c187000d18806c0807f3d000460801c081e87d0015a88048080003b0800139098d79004e082715b00036c801408003f56a37bc802e084ce6d000048804a0370e4000ab81df000c0080187700771080080815065000ac0805e080119b002ff4809873f04c0018081224d00013480281bd164000e0bf07800c60e207c003c0800f950011bc80467659a8001e03d3ec00a8042f6c000c11ea04002602d59800840f2b70004e0dd11400280800bdd075564801409115c005a0a11c8002e0807ea700063c81b808670990000448376080dc0d0002d083ae03ff6c0038,
  0x80728f0002e8800e0800fbb0013fc80422bdbb8003c2d6260019c0800ab50d9788802a0803be1000d4480080801d950d1114800c06b0d4004e1112f00012412dcc0018625514002e0846ceb000360800207cf4c00be0493e0002c048fe801fc08373550002108008d9f9400022080475d0044dc8014861de4004c0800053080046903cf3d002a0ca9c802d808011c50172288036080207702aa9c800608007b504754080040525d800380801855005fc88064233e8000660800e2f0278dc8002080351d0239f08040826e30000c080cdf1000ca8808c07d000002a6b671c00a8080ebd500017c82fa08c5e93000058804296fc74001e472718009a08003d13417fc809208040db016a50804c3ca548003c081c9d3000cc08096081c7ef0009cc803208e0b6300001081c80800bb9244820810216fe140004080019908001b10a84a5006c0800b9b00209480780803eff013fec8026,
  0x80ff2f000150801222269c00300841aad00021c80020802737036a28806008005b37cfd78800a43620c006024434400440bfb3ff00000480700800dfd127e3c802402d99c001408009f500571c80ac51450c00980206bc000a080028d08002a100666100c80800e8f0060108094081a197000cd882ee0656ac006c080029308007c9006a2d01c408006bb01b6a481c8080158f0bfb3480d80801877024574802819091400800bdf94001608008f51c19d08036081393f00057c80020800455083cc0802a08001c115ce2c8012080003b08b9e8807008029a101dd7880060802c6900084c801e08549650000608164025ec8005e080059500492c800e0800061080015d14af8100662edbe4011e48ffa8001e08002950a4b8c817018637c04dec2dd20004a7f524400042a2f1c00120800d1f05cb20808c0800d3f5dd838803a0801a7d05aedc805c08318b30000648034086cbf30000848014c265ac002e080d50d000210803c,
  0x196f8001802bab8002008010e72a7ef8802217273400320971e0002aa1ff5400b2295b18001808027e300a728800c0804cf100c060809608006cd00ba3c82060c0a78005208092b90002c4809c0800dc701ae8c82a602a0c001f82adef000a808000654b618080020800313097c04800c0c6134004c01bd8c006c5d62dc007476cad40006034300003c080ebed000118808a0dd8fc00060801ee300095880225dc42c0090080e7cd00024c8002cb8600003a080166909456c808408000d3546e7c80c8081930f00055c801e0803095001b888012080a1e30071bc802808001cd11fc7c800c1eba8400320811c3b001fa8809c026e3007240804a410014b8802a1e9aec00123f25b0003206acdc004807fe7c0016277b9000140ab0a5100000880d80802f290026788024080031d011ff080a60800083029ff480a8080664d0020648042,
  0x8000d31a04c0803203da84000a37a7d8001e08000df08006ad011755001e0800cc70659d08096080146f0017f48006080091d1f8ca880362f59740032083cb1100006880d029ae28001808002a51aa198809e099c7400be0810e1d0006c080ce082dcf10001dc81ae2b3cc8001808032170929b88132d9baa4000e03092800840682f0000a18096c001a080031d598418804631a9ac00180800aab1185cc800e0a4b1000460800bf503dfec801e08040b7012d9882c62f5d0c02160801ad705e250802a090242700001c803c031b4c00360800083080017b040839037253447c000a081db070003c0801e081bc3b00120c802c99ded4002e080007113af10804e1d5d04002c0c23e81000004800c02eaec003c080dca9007004802216d65800660800233b8d544802c09592c00280800859692e44801e0801607039528802408093c70002d0804808003ad00e58080060801583000aec801e,
  0x804bf10004a080c40800bb7205de88072080062f0033b4801ac3dcc00046c68b7400320800a99006170801c0b0808009e09e64b7000014804608017cb0ff4b0804e023f94000e080074500f548803c0bfe600006138554002ea596d8003c01fd40007401d03800520a9e3a300000c8122080025f08fc30805208006f72ecfa4809608021970008a0836e4d41b40010080005997e2f4803844d1b400720398300006021e54006a3ed2d000c203fcec00b208746410000a880bc0f5c30016c082a880060080025f00bbf8804808069b500277880300f1158004a0ba28c002405c42c00340266640038080013302be74802e27dcc800183d0188012204d35c0028caac1c0380025354001208000a308004bd024551004e0801645002c2480a20817e3900265080f6dc02c401aa0ac810004c0812649000438800c,
  0x82ff9300012880220800b9b10a6dc80560d1938000406d3500060019c50000e080046902bdbc803403906c001402680400520800095033000800c080077300295880360e0e2c0024080040763be4480682822bc009008034bb043a14819615a938003c026a600060972420001e0801e89010df480146b952400540bc48c001008a72c0006080191b0043f8806c803eb00002080235304a3bc80360804e95000ca0801c08003f10046688026280a8c004008000359512648012db052800bc022c40004e04630400900800e8f007754824c08013c30183bc847e0800d552f1b10801808253f70000c080060823fbf0000b4800cb83644007e08000c50800577038b210042080136d001f8c80ae1c92c000148595280022080158f02dad4800c1174bc003c080ac63003c54800808015492a316c80240b422c004607032000140b58e8012c,
  0x807e610006588042b923c4001808007c904f50480582bd1e4003c9bc36400140817b9900015480400800ec30027b4801409aa6c000a103d2800e40800ffb0015c080b608000bf080013902f415002801b0b4001a1c5f7000180930bef00002080720593740084080010153398c8118075774041a2be5d001f205a60c005608001f708003a10083c100240804c07000de880a208152a10001fc802861c83c0074080892d0008748018c9ea44000a03c9a8001e860e440132080138b023bc8801a3b515c00065b7bd8003a0808a41010f8c801e080a74d0066d88020080004308001cf09cc990022a7be24000e01b9f800660805efd001004804e08019c705c7a08028640ef000609a5f3000080800049091c0080c00806e93000380807c084871b000198800edb4f240030075f1c0030080742d00d3ac802408a951d00002c803002672c003a08004d50053708644,
  0xa03144016608006d387f87080c60a713c00060800089087af8804208002c5061e54801e8b8378001808000d308001a507d779003c081a357000090806c080002b0a3c68801401c9f000060c44cc00400831f1300006c808408013270251c480ae0796e0000603dbb40008b4626c004c080139d00203481a6080b5ab002620818601b1fc0040080c27d00630c8042238e30003604f89c0024080040f3087fc806e0800b7b143fc0803a08010c94fb59480a20800269038658803e080ba25001a44800c07c5f4017890333c001e0856b01000078803608c45400260816505000790801e08044bf0236e480280806ca1000d2c8032033da000a00800515005d6081d601d7c4001208005fb0750d0805811cfa0002c0809665000928813c01a1f000a2076df40054080969d000f84805008e3c6300001c815a0e52900174034ae80014080110b0253c0803011eea0000c,
  0xcb452c00b80800a7b040df4801e02d37800320322b400220802d1d000de0800c08cbc27000048802c0801f5100535080600801c4500443080180800af17732c0802e0dd3dc001eafd44800320804c1b016f64808208001c90090c080060807cdb000474805a0a3980003c080026b00ead88030093dea500001880560915a4006c08018a7000b6c805878945c007a080ef6300598083520a2b36500000c80740800d0109350c812608004eb6f938880a075efe801be0800f471fe1ac8046081b6eb0002a0804808006fd28d250801e081b4250005648068080980b00c2d4804e021988013cb653b0006005f5b0002408021dd00688880020809d550001c4802899f114002608017c907c588801e08278b3000064804001c344001e0800377007dd0802c0800313045a1881f88d278801aa6d09f4011402723c0072609bc800f60265dc00220805fc50004c8800c36f7e00002,
  0x87e2d5000038809c0802443003cb080729d034c00ee080017f0110d0806c1a8a28000c08000c50236408014080d7570006b8800a55e54c000c08003d1054ffc8032080332b076c8880660800eef03f1ac805805723400420880980050081abcf000f588028096048001842d66800920785cc002a25c8d0003059bb700006b76e740030080657d000cdc830c29950c000a082254300028884f8039df80072b23c74000e6c4228002a0a0fc4001ec94c28007e080f96d00097480340800a130e6fac809837694c00046cee740072a40aa8000208002b3080042d00e715002e02bcc80048160f98003808641ed0001a8800c080fa0d001400803a0801efd00cc3c801e080c10300a17080d408069e5007288801851b338002e1f979400a4141f4c00220800427080059f003ff1019208000e95be1a480800c31c8300000481bc4157a40480,
  0x2a86c000901112200016021edc001a938b40000a0806377026f3480300800097287dfc800608012310dfec080080a6570001606c51c00080800611d0ac2c800a0fbfa0003e187a3c004208008592e5fe08004219a6800cc999b40002c0800905002f6880a00486d803fc3de630026a2a20c400ae080002b080009535f2810068080ba65001910804808040210022608052995a540060082b177000594800e03f620003c0802fcf000ef880a801ba580028091848001808131950011888044136b70001e40da2c004e09bde80036171dac0024936dcc0052105120002a0804d05000f8480141b3194003c08080030003a480240800371234574802802862c06603ce2d400840807cc00868c4ac000543666f8002e02262c001e0e520000140803029001598800a080009d123114800e,
  0x1f134000e080c149000580802e03aa1c00600a5b04008a653670012608004193acb0c8134086898d0000648250821eec00066a74f0000c0824a2500007880082d26c8000608afea300004480281e9324000e2812d0002a0860e2100010480340f8a9c003003c3fc003e081eea7000218804808004d5007228839413bf0000025f6d940028135fcc0044119dec00585d46bc00b0038b7c007205e19002b62af1ec00124385a00050081909300190080340802263025de88030081e20f00151880e6080025f015d4c800c08002bd035b3c804e0ec1080012080727f00af54800a08008a5530880810e10f56c004a08017091f8df0800a0337ec004832a45c000e14e87001bc0808023009ea882740801faf03255081f4183058018608004ff1f3aec801c05f52c0048080017b159564806608003b30456a88074,
  0x80244101dbfc800c080cb870002bc803a0f0e400024080667d00808880ba0800c7711c574801464607c000a0801a230063d88018080146b02a8b880ae0801c3d010e24803e549340005a08edc1d000014802811457c0030034194000608044bf01a07080bc03c908022c0801ef7183d8083300800a49001da081320800e4b0a3e6c8020310504000a08006830e3da8814c08007d31528f080b40802429001598807208000a308000a70866fd00601735340012c934a0000c5a3488000608001250450c480640800b51146acc80b608017e1003928801c65cf70006c02adf80018080139d1908a88044080008b0b4c8080300800151045020803408025e100688880aa08091ed0002bc803cbbd17c013e048d10015406fbe800ea671ff400020800c5b006910808a0800c89053564844a08001a53fe2888036117df400460475b0000ec927c400221b2c100012080009d08003f5038b450018,
  0x81a6ff0003608086421cfc003c0a38c40010080125f002d5480320800287012a88801e080059963341c801e0800c770099e08036b1750400466dda4800380804fbb005908811e1132ec00a408059f50003bc82820801d4b002530813855d680004e4efd54002208004ff01e4e080360800c7300126c814a0388200018060b1000380808da7000b008034080042d00c46880b680ce6c003a08002a187d188807a08c5dcb00001c8042d763c00088080055d088830801a08128e30006a4800c08117130000f4810c0800425012534800c081b2db000324803c0887f31000024802015c0c4000a038598004e0bac3c006608004a93d9f808056080214101313c80226f717000ba42c69c008a108eb80276080021d011a8482ae080189d000c40826a083e4830001948016080092306a5c0800e670c94002a15b710005a037604004808044830008448052197268000e,
  0x8003fd00e33481ceba540001928c8ecc00420801a510027a880200803acd001ce88030080121f0054e8801e0800647008ddc801e0800e710131c0802e08024670052ec808c1faabc001208003a9005c7880420801247095f8c803c08000f108003d102334500060800779b2a8a080460800b990048cc81b610ba3800261631cc00360520100004080293f000e58801ea14ffc00601aeb0c0026080085daee860802a0a2e8400068c26c000580809f8f001fb0809c080e29d0058f880e008004ff0079a880483f2b18000c0805675000650803071d8b000520e730c009e0800fd902e630805a01e244002208003b308a8588044080059300a0308160144b7002e42a6c6800785401e800240f6ef0000c06f5c8010007e40800840802c23002670800c08308b10004f880740264100052a6aacc01d60800943024400807002fca0003c0834f4f0000488024,
  0x1da1e80448080f0770001f8801eb688e4003c0803ea10197f4800ed9e8c800340800089134ca0802608113950009a4800408001cd2e05b480200305b4000a0f98b800da080e611006c14816e022b980010080006b08001150680e900140673a0004c0800355080043f00dcc9001e08013451031dc800e274b70001c0800107080026b01978900060436ec010a8346f8006a080006d030e94803e3afee8000c080b1410054508010080032b006810800808044ab00038080ea0801c4508acf4826a0801bd102c0d88340ac3368004e5f33f4001e08000610589808002080acf900aa74801008005aba6d9dc80061ddf900042083d4b70000b4804a0801c8b001d08804608007e1007f8c8092114388006408000b514244080260800293061bbc80a60800e950075d8819e07d25c003c0800595065fdc803208013f9004a30800608297a3000074805a026ff000e20800053ccc57c818608042d300618080503bd76001a2,
  0x815a430011c080783657b0001c0199c8000c132600001e08092ab00152480ea08188090001508002080032b055a1480a24e8cc8009c082793d00053080040802f8100c5e880487028b800180e45580098080057705232880a008003f50e73d880302faa68006809d958008e08001750cefac80681deb440016196b300050080096b006b30805a0815fa30003ac82ac08003d10186ec81ea0323d0000608a0b2b00003c801208002c50135c080420824e950002ac805608095b7002f30801e08002e305ba2c800c0804f07018184803c080094d17998480be08013eb000b88821e08338690005548024857b7c002808001510aa424801e0801b3700bb08807208002e711df248072092bb0002c194e2800d00800b4700e35880cc080020b0f47a0801208663fd00002480260800bcf02ea90801e3ed53c006602153800c0a5c77800d023893800d2080af8b0019d4806206f220015c,
  0x4406800520801df9003084803c0800d870edd148032080de83000578801c08004cd4ac2e0804a76806400c6080006103c8c0805a22e50c00225316d800069683f400020808f5300b578801c057a80000e36c29c001e6a08e8003008009a9221198826408001bb8b2d00801e0bff8c00b2084654d0002a080f814d61003d8080031d02fcc0800a0801aa700c5ac808c576484000404e9b4001e080562f000cf080360800097018cb480d44a853400600800989d4a6ac800408f78400540692dc000c08000f10800313054e35002a0808f71000360800c0800347080059f0055f9001208001c100870c80480803d03000cb4804a08028bb00ef00802e08608bd00024c8006080243d00e7188050089abdf0000c8801e080033d010cac8022367d58001201cb0c000c08012c100a47c808a080089b032268805c0206b000226c14f4013a080108700e72880fa08002d7cc0c84805a08004b103fff08368,
  0x80083305f7f8801c08167ef0024c0801407a308000408055f300f2708002080014b03db34800408051490181ec803201c8a0000a0816d770004d4802a4732680140098237d000028801e0981d4003c07a1ac001608006df004f9880020809af30048048018725b84001ed204b800e8080010d9419e88032080082701f4148094080003b2d6294802c08381b500023c8088619b3c002a08002e712903082d27771ac00460801d71001b6081e68acad40240081e05b0000cc822208034810539d0804e7536fc006e2261a8003c4328e00022028a3400504554ec00480bc1bc001e080619300bd50801852f840000a080094d006264802c0b3c74003a2caba0002008001f7022ae08016080163d00579c8026080205109480880300800c2f03d7988048047d980042080788b0004b48042028d90001e01aa64000608000d30248d8801e3af73c008a,
  0x82d36500093c800e08212e90000b08060617c500204080019902d84881f823d1a8000608005170adc14801c28b5dc00420803d6f049e90800e0803f8b00484c80540804bf700032c801008034f100069c802a080007109d2d8800c17eec0001e0806f1f00090c80240849c1f00011480480800e570013ec8030080133702157c808405e4ac01620eee00022e08044fb004464817c05ee740042080f02b003ba88082063ef4002c080067901132c80120804f67001a68800c09887000100a88d000b427e658005a0803f3b000cfc808c07bc9400a0b497740132080abc100ab48810e061374001a08002ef0bcae880481d2a4800061b0104005a080065501d488800408019ab02fb508098026bc0008ab128b40012080071f001f188040080010156de58802c08012bf1325f080b8177cc004860800623024cfc80fe0298b800125081e4003c0800cb31df30c8012,
  0xfa608008c0802ab900e4b0802e46bfcc0032030430007003fbd00012056e1400aa0800eef01e118801208016191b58ac80720827c0d00011081fc0aa98800f88009c801440800dab4d3720801c0816e9b0003488018a7dee800301086a800080800fb3006f68805a080015b155234801e08004bd0593f8801609a56bb00000c803c08e374001208005ad4ded1080e60800b6500ace48300087381d00019c801003aa7c009c08004274080e480020803215019cb8806c08012b90025d080660d5f44006403141c013e7abd40021008324d1000060800e08018070d4dbc807e01aa9800829ae8dc000208000f108003f5049e81001c080159b005d18801a2a8bac00580626f4003008995fb0000b480080801ab11386a48016367ba8002a08006c5005dcc80560809793002098800a020e8c01c40586c40084325d44023a080a553004030813e6ff20c0004,
  0x1f761000c020fbb0001a041434000609e82f3000010801c08016c300af08806608bcf15000024802603f320011408001b700e4f8863c08579df00004080f0080298f003da0804c08000a7080013721bad900140800c89941ce080360800de701e31c802204077000320802a97057fc480040800fad0020ac8026079e2800220279240006080c280012080061f0070ec8002080004703bec0c03a08013eb005184815608001eb01b4e0802cd3986800282babf8005a0800971173f1c802437b57c0014081b9d70017d4805a0800e1d4935e08004080064d010b18804208006d9223b0c80ae4340880018043de8001e4b987c00840811389000654800c03084c0212080425b001e98801208042070145dc834608009a900b598827808002e708c168804608522cb00030c8012080121d0cf498800205e3940022b58990006208126ad000194800c081054900029c80040800a1f0075b4802408022e50208bc801e,
  0x800751058a04801e0804111009480801a08007f700d9dc80660800c9d001180801808a7ea30000d0801242d64c000c135a8400b8abe3dc000218af6000480817a8f0000b0807608156f1000384803e2596d8000c0800b5d0402d0800408acd800780800e9b003d9880680804bb30236f8804e45455c005407ce9400760800eed3e098880fc0814543000de080420204cc0018080016f0134948018031b6c003e0760c0003a0804fa901299c8018081cd9b00008486ae08131e30000c080020200a400306b497400b4081d647000a0480242b41a400241a3914008a080130d0ba0b0801e69a27c004602f988000c5bbff0001a0802acd014e4c803a08012c13ec388800e198e3c00649ef96400120800827013740802c019bc800060709cc001e080065b049a20802a04c864000c05503400760ff4f8002a3fa0140042,
  0x8008f511b248810409aa00019e06319c000c0800e270011bc80940802519001974803e0800d8700af78805a28792c000a0800397004ec08012080022300c6b4800e080888500040080483398f0009a0802821009504801a2f4c68000a080017f0250ec801e0801445003ac880080216c800420802a0100bcb4801803359c0052304fb00012080031d01875c80240fe424003c0805bf3000aec801817dd8c03a201b4080078080a53500100880de0a3738900000c82b2080001d0fbb68809c0824cef0000f0813808006d90cb9408006080385f008604800e0801aad003158801203d5f4003645a68800220810963000174803c0802add063bf480683cf034001008002f5047cf4800e08008f900cf40804e080038b023654803008167d700085480242dcf74005a08112ed0008a88018080166901f6e88072089f25100004c81660808ba900b29883ce4b767c011808305d1000204801a080457f046ac88016,
  0x80044f013eb88064094ab03000030800c08024dd10f518808405b0b0003008001374696508008081210f000400800a080249b0517748002080008b08001c101f0b90018080025100749880d80a3e08005208025f9003114803e0800959029438806a049944001421300400700bd66c003eb5705002620806c5f010ddc835a17215802fa09019a500002480080e0b0c003011a094001203de700006723e44002e999af8000c089682100003080260800a9700aa1480642b463400501ff75c001e0271a0000a08009357e67ec802c6eab7400220836b2f00021080600803b2d000570800e051d8400360804fa5005ba8800608005db09755c814e080026500d08083a40d61f80118,
]

theorem S0 : RSFrame.seg 52065326000000 52065326997296 0x410400000110500114000114141041454411055451515515411410151445451445555411555455451415551551555555555555555555555455455554555515515514555415555555555555555555555555551455555455555555555555555555555555555555555515555555555555555555515555555555555555515555555555555555555555555555555555555455555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555554555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555551555555555555554555555555555555555555555555555555555555555555555555555555555555554555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065325991808 0x0 D0 7977 = true := by decide +kernel

theorem F : RSFrame.finOK 52065326000000 52065327000000 52065326997296 0x410400000110500114000114141041454411055451515515411410151445451445555411555455451415551551555555555555555555555455455554555515515514555415555555555555555555555555551455555455555555555555555555555555555555555515555555555555555555515555555555555555515555555555555555555555555555555555555455555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555554555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555551555555555555554555555555555555555555555555555555555555555555555555555555555555554555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065326 * 1000000 ≤ n → n < 52065327 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065326000000 52065325991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065326 <= b) (hhi : b < 52065327) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065326 52065327 RSData.cov b hb hlo hhi
