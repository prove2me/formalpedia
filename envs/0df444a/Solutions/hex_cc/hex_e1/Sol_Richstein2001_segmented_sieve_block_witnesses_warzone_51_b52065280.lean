-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065280
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:48:58.941436+00:00
-- url     : https://prove2.me/submissions/4d850f1b-207d-4572-b2b9-cc00a2d15cc9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065280. Every even n in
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
  0x800f4d0010bc807e08005032df540806e0801b2f0014a480160800611231d388036080fc01005f1c80081f8a54001e030c80003408031910034c880800519e8000620837c002443acb400040803c4300570c804a080083f1b5c78801cb237700062216acc00040803b2d00042c80e6276368000c0800e2f011d408058aa5e3000da0800ae5004844855e068f200010080002f080075104bf01001e080397d00b3c48030080026506cd44805a0801039001d70805c080067f007f58806c084d5090001a081ce082439d0002e480b40802011008d04801c2eacdc005a0271b0003808005f3002b40800a08103ed0004d4805a0801fbb00e05880060803d1f032ba4802a0456a80008079748002a0804d2f030e3c801e02f9080010080be790001c8804209107ad000024806008000c512573c802a7ddcc000aa08017f513bebc800c072b9c000408002e301c7c4802c1588fc002e01a2381610,
  0xdd0b400060802e3f027790800a0610bc001225b978002c0802cef053da0801030954000c04bdd40003008002330218a080b608030bf005014801201dd10000a080008911109c801e9cc00000b4165948002a164ff4000208001b129d2c0802a080016f009c748040023bd40014087ee4001e080762d001138801608188a5001be480500800b8d001b9480345047ec00de2926f8001408133c7000dd082f408cbd4d00002882800839551000168828a08020ed0021d4805a051f40006413972800120801d9f00f18c803c0800287005994800c0abedc00c20800bcf197b40800602600c004801e25c004c080b9dd007494802008058970003d4803608007e1004460801c08000ef06eaa8801e080047f08004b1006d4500660de7e000080800f6b111b90801e083196d0001dc81420801cc9008f10818001d910000ed23ae40484080007f080012503167500561cac8001a2,
  0x8000590398e880246d3080000e55cbc4001808bfbb50000748024080042d553634804085fa4c000c0800407005dfc8020085256d0001ac800608019fd000f9880100800161d5508880680800e27029de880d846f17801c6080ca75000684802408003290a3254817a97f020004e03d0a4002027494c02c228824002f008009890c68e080220800b2d064f4480180241d4002a0b3da800200802f570096f8813e11748400180a487c001008043e100378c804e1b1410005408002b3006588807a06be64006a080035b254b8080aa12f41c00460800e3564f6e0808c080ffd9005c0880285b55b800200861b6d000038801e8c4a94002e01f260001a05c6ec0040058b540038294734009a08001f70188b8806008008ef34cc0886a40803c29000800803a0800617d755e4807a095488007c01f7a0002a0819c930017ac80320216380036,
  0x8007450e1d28807e0833acf00007c8022a05738006e0bb8340172055f9800480833f8300016881400801583000d4881d808145430037f8804e02ce5c03360e6220018c03f0d800140fc4a0007c06bf280012080010102dd5c80020812a0f000400801e4aaa9400160661c800fe0801e1300127c805408a406b00001c80840801327016a3c80300803455012e5c8030080006b080013d11df65000a0800107091cf8800e0803fdd01e43480120308480034080289f0486f0800630456c008a154770003218836c009a080002b08000890dd6e905600225980004080566b00ea3083300845095000090806602394c004a0800eed1e49f0807c080f475000138801e0809f7700027c800e08367eb000520804e0803ae50031248004080328d002484801e0800e6b0297008080080036d00860080120a6f54003449a5a4007a08040b70396808028ae0b7000363ba39c00600a104c001e,
  0x83ba250000b480660835f8010208001c932e59c80260423b8017808005d500979882c0080aa9500b9f880360803eb900d6fc806c6679fc03dc08332a10003cc805c28c97c00340808bf700354c809c1ce564002c08a83af00001c8012106418000c05678000241b83680004080177700a950802a2679fc002c33fe8400101b576c00e0084a84001608019810315d8802a081cd11000a748002080a3af0019608036080d6c30002b4800c39b26400300801c4f002a148100082fd8500087c80361375b0037e08006d90030cc806e210de8004804bab8002408192370000a080040892cfb0000a880421dd77400320804f87019af081a2b5422c015808040f90009d4802401fba400b81fc56c0078080004308001c10a005d00a867508400c80ee87c004008000bf02ea4c801a0800335260c008016082544100066c80386f727c0018080013703c5748006,
  0x8c0ab000cc081e84b0000b88298075fd8008c98e010019008001990e4a50816e08116a500366c81941548a400e20800b9302a7c880e67d719c00547d75140048020a3400f60800d7909c338800a083d45700003c80180801bc50029c4804208003cb036c9080660a74b4000601a148003e03e56c00300f8a8c002e080236b01ce0080060804a7d00236480080802a65032ddc80060800b5d02775880540801ad7180a70801601b9540050080f42b000cbc803c080855d00178480d201a97800c62313ac01ec29ca5c053a508ff000287d0ca0000608cdab300002480120323d000141bddf80012305df4000a04e750006e0801e2b00710c82a00569a4004c023ea40048080994000e080de970026b0804e0ad68c0010089112300005480182ea31c002a080002f261b70803229d794001c0d75d40030,
  0xfcdc00330081ab4f0001a083de0802acd000fd4804808005d10ada5c800a0800259020d00802a024e4c005a09af0800305ab0b80080080136d000b9880600732c8004c5238c00018080002f06d590803c08e504b0000188018083097f0001f880020cfa6c000a0595b0000c0803e110112988026ce444c000408019cf00312c8072167700002008002cf00514080120294ac000c03cd84006438000037c6d0cc03244496800760824ec50007a4810e52b8d000966bddec038407473c00140806e9f0003dc80a6258978019408031d5000980824a2834c400c8082490b000524807e080003b0438a0800c9370b8003c082225f000110801c080103f0070f8800c08000a302bf80808c224a380034080001fb85c008092046fb400460c6cf000180f87600062081c4ab000124800608012fd00abb0800c0faa7800349b8cb00020,
  0x1e7a400120801543004998801e2d7404022a080707900149882520334e400be08000b518c588801a39d2ac001008002ef0800773008dcd002a0800cfb089f408006051eac000608018b90012788030081448500172880080b1ff8007202392c000a08002230c0fc0801e0802e5b0008c4801e056c8801460814e0d002ecc800a0507a800a81b1878008c080501b0004c08006085d8a7000044801c08026ef00066c804e0800175032fa0804e11442c000e1967a802b01f24f804aa5095bc006e081d86100087880b84d3cb8000c08001a52c0f1080320397c4007008063b301f4048056297320009c123538000408da22700006080061fd8a40044082daf9000b8c80102a0894004a0801f0f000a18803ca3b22000ac04f0f800120800139080015101bb4d005a080023b01f4708050404f50002a03565c00180802afb0071e48048083a0402be,
  0x8006112fa90084ce320c64002a117bd0003808001850d2be0802208b8523000024800e08fa5170000408034080005908000bf234fd900500833ebd000668817e81e9c401e608aa1a7000030800203f8cc00360ef000001e112dfc00780806e0300128c800a081259f0000c08036080402100429c8020117524006c080158302391480360800dff004d5080784e69e00046080586d00042c805c08028030064f4800a0803f3b01a71880f608002950ed864805a0800fd3000f7883e608044f900223c800c0e55ec00120958a00040080007108001df0460210042080c56f0015b48192080016f08003d702cf8902be13575c003e1c14400018080015100ea508004080c9890006a8800808033a3082b6880340803f0d02e830801e020844001a0802dd30023e080280801b4f0b5e30803e01daec002a08018df08a280801e080a3e1002d5c8060218ddc02d00810dff0028f480ae088d6cd00006881b62af724003401a184003c,
  0x6e8df400c8ab555400d60d2dc80266031a44019008045550180cc82f001a0a401120681a8009c0805527000a50800208076210006ac803a100007f0eca18800cac6620002008015671403e080100804be3005a00801408001bb03aef880841a9a10007014b89000aa0816a23000254806c8f80e4003c0801139038f8c80660800a1f13fb80801c08000ef080011b03382900021a0954002e23ec6802060800ffb0139f481b002029c02f2080100f0024d88102080189d00291cc1026dba5000024953bc004608027af082e00802a0800823389994802c01f81c000a08000c10800241019741000e03cfa400760689e80020094fa8004e06753400300800977006c04818c03128c00643ecbec006e04a84000240800a39004d08827483f0d0006e5859c40022741bd000143a142800240800649004580803c0800d0122df388004,
  0x444000074080501d0007488022085304500006c809e0800e5d00822880280803c2900e538804a30f7f4010008007bb080085100288d0036080d5910001c8807e08054490070bc80a239c70800fc0801a6b00219080080801d3500920080460802653004a34804e08003b3013128806e042e14002808002f90066e480020753b8000c5bdef000e408000530557d8c0c01b5a3800e40802c2f031a8083b42a7c1800582c05c800543411c0009c0801d1b068bf8819a0e321c0016082b67f0009d8801e08000fb00fce4802608f42000280800283067bf0814c08036e900b1f8808a081212b0001948006022eb80012086126100016c80b20649b000200a29d0001c0801655008d18800c2a438000e46bfaa80048080b8d50032e88008cf7a3800220357cc002408001b1080069d00ec05000c0805aa10005c4805a019bc000c0070d4000240224e800cc0800ec3027de08006,
  0x15ad7000360bd15c0078080139d1cb2ac816401e554014a08001f300abc8802206ab54004401cf34001846d5f4006408c51f100009c8008086a51900002c80460807dad000af8801402ee70000c240448001e080aa390030a480580818e71000ef480a20801c270b33b8801e09784b7000024800608000fb080016f1ae8c1005408000bf0800617034279003006c5880008116cc8004e16f9fc0046081569500018080240800305053c58807408007510063b082e801af800040080326b000600807801eed0001817946000020800fbb006764805806b0dc00485d5c1c00b482032c001a0800d69030200802802b4d000364bae6c00144944ec007c08018d7001014800e03fc0800fc89677002f208d8e27000024803c0803b81001d7c802008052bb011f6c805a08021d701ff408004080da9f000cd8806e0d4bdc005e234720007208000e303e1cc801e,
  0x80538f00b66c8226307320024c080a2af00202880b4100002f8539e0804a1a708c0094082987f0000b4816808000fb080043f03807d0018080a1fb001f44804e082383700019880502823b8004c7935f0002a08000172e0284800e08100610027e0801c10000ad2992c8801a08035330006dc809008043e100086c804c10e44400cc080008307086c801a266ff0007801a440002262bf2c0038020c8c001e0800f47003170804803304004080803bad02b4508396080103f002d14804e4797880052826d4c008a04b09000500ddb90002a1727bc0030087b43d00002c805404bb9c00ba0618400016083d9c006c284a5400c00808041011b5c801e080009508000c1045601000c08001190180188008c1c43800400808da70100f880ea08001bb05352c8002083680000408000ad08003130a08d9001214651400480816efd0007a4824e0800bdd0264b882b00800347004818809c,
  0x800bc3002374801c01be7c00a81200cc00ce07bd78012a04b0e4001e0802479002ef88024113bb0002a0e8b84003e3d604000240805deb0089c88048053bd800120a716400220273000020080322904a0c0801c0800469017808806c0800af10b211080b608009f5002b4c85e80800089028c3c80e42817dc01020f52a8012c0804783012d90800c32b528001c080011b0800137010e010012080052707104c801813e33c00300805639003e948066158b80000c05107800306f0f48003008029e300d278802a0c911400740802f57000554804617ca600036284bbc00065750b8000608157b700114c80122ac4c800140830e9f0002b080100803bff000bd0802008ef5c1000050803408021e9096678803e0b99181000004804c6a110c00300c525c00780803fdd005e44800e083a7b30003c8806a08008238f088c808c08016db0013f48138,
  0x800aabc4c138801e08003b906d31c80a8342c3400f629b610008808001a5c4be40803e06535c00240809cbb00c3d4802a0ea088004014f47800a807fd58004204368c01bc787df404b82800005c8e39480041f376400369ded08009608011d101e414806e0801609004c108072080195b00097c80480800dab111c5c807e080043f02cd8080180b7bf0000a08002e70097bc803008546df0001ec801e0800013080022d0c21610038083b0c5000070804213d5dc002408028db0017d4805e080079d07471880c60736140116080018d201a7080b808022670055808024a55988005a08001b161bb4c80480df5240002080102b02b0d080040803bf500097880140801c2b0380c0802837977003bc0800607006ad883940800257b3a15080bc080047f0031b8800a0800407055ecc803c080009733519c801a080073794dc388030129668005a0a516c0010080332b00342c80020803c0d006c20802a,
  0xb6910009c022f3800120800eb90dab8c803e082f047000208800c02d8e0007ea260bc001017ace40018d268dc000208003710108b0800a02d74400120c5d18005402ead0002a081651300039c815c030c0c003208284b9000bc0804608008cb116e8c805a0800185021900842e05860400164b1fc8048c0800029063ea0802008010f10820a080221c584c002c8dfecc000c080033d005474800a087f65500007880180803b9f00c4f88012084e06500015c802ab1baf000080dc3a0001e0800e6b0f7574802a0824d6300013080a6080074f0029048026021a780016080024b05d084800e1ad2f0003606401c00de08000a30e3fa88004080130703ff00800621c56400540aa25f900000c803c0800463003abc801442b4ec005e191070002a1732d40054080c697000f9c801a08002413f32c0800a01ece400268471e0000c,
  0x80028108006410061e500dc0e8b0c0026089b8eb000020800a085785300009c803ca43d54007a1e80200108107ad0005e0802a13005ff4802a53c280007a1e39c4001216cda8009424f0c000543abb8800920821c6d0010b483b808ebfc000e08089fb00a2b880040800115080016101f561002a080465d000ec4805a01d71800320802cb7000dac801c0bb02c0092d6b21800cc0800b5703de80836007e5c00012100001d3c521c8046469290003002f79000060829b3100048c8036080010d0117a8801808016b5076758804208011f505168480420803e6300060080622f4f4c001e0800955004d0080520801c8b1a961c803802a634003a0a7cb800a4064bb002fa08002c501d2fc801c03ae3c0020080275300403c801c05ad8c002408007c3570aa4800c08096d1000564804808001b7047b748012183eb8001808000d3095aa8802c080b2c30001f08010,
  0xab4940030080df990075dc802a0801b230028b88012093d1c700001c800608310b1000068805e0360e4001a0801aad004868802808e2c9100001880200800dd3254c98800c2153b0003c081d8690000f881480806e2901051882e8080103d00298882340d4cd000020800727004844800c080210d005bdc800c0b6efc001e019d600096080ec5100433c811e080159b1fdf88800202000c019002d8c4002601b78800040800359008dc0806e570b440012238f40014a097b1400100396e40048080163310d5ec80802c462c000c0816b3b00094c80ee08008055c41c8800c324e700032089a28500010480520800a31ac92a88096080082301efcc812c0628ec029c51fd4c00c65a806000460ad5ec008c080142101a26c819c080062f00f564801ea6d8f8001e080016f23687480a41a4df4001e08003730369b880780814009003358803062a6b8026a,
  0x54b640030080085d02ee9c804207ec1800300777d800140ac790007e0b8714f000004801008006bb00cd4480800804c0d03e64481ea080079f0e1ea08198080080f052ad081380477000032667b7400b4080480100031c82f809973a1000024810a03ca7000180800ae5005900801e0805fe700b114804c118194000e03bd1000d8a431e00006d2181400425fa050008a01f46c0010080468b00c534800e075e800088080010708003fb013d1100240eddc80014080017b00d700801c068dd800740ab02001361c68fc0186bb5df802ea38219c005208010e700f7b0801e0f884401020d60b003c00359d000485711a0001a03afb4001e0684b0002408007eb003d788042080e6090002e48016080008b090dc88030080dae7000258801e08023d5059e5c802008008c300196c800a0e0a780012041334002c,
  0x8002d7024fd8801406f410001609ef7c003011f3f4004e3a117800360803a03004944801e1000035148c2080300801b6b08ab408008108f1000289061e0009007c2c00042491e5c0032080326b016058801e08006ad00c1ac80400802fc30a47b4810208003f5005388808c043e8000060800293010d6c80360803ba7001268801e2261d40006024ec0001e01c9dc002808019970017c4807816e27c002408071f5013b0c80080809d3d005524807e0b74f0007021705002280800581352a408312080074b282b1c82ae08005d1a630408196084c3db0001a4809e080046301ceb88018080006b08009fd02381900303fda6800280b8308000250371c002a08005c916c82080300803d2100b6c08010082349d0012608014080b087008e288018042148000c693bf000640464b80018080023915337880560800c61001a5c803608002a5005360802a05a2bc0028,
  0x8004bd4070f8801628f5b4008a7b8a78001e02d87c00ba024d08005025e058002e2248a4005a04d058001206f1d4003e37f6b80022080063d00cc5480f8310d3c01143ca75c009c0801a8701217c8120080032b01bdc480520801ec1002070802c081a64d000f6880227b26c400920800b3f00a3d081fe0c3a94001014dd5c007208003b902f550800c0801ca5023f28803c16f9e00054080010d01927880120c72fc000cb3c10c001e0feb8000780801a51060390801a0812bad0012ac8054335abc001c08030b9003924803017f8a400180236ac0054080038b02a39c80cea670f801020761fc006409f6f6d00000c85a8080c81d0010cc8004080b393001fd48026b95af8001c0801e6d02490080300800c9d03d92080180802ff50280b0806008002bd016290802c0457a800280803fbf005538803c092190003c,
  0x2a820800680334a800280e3a480042a84ecc0032080011912845080341494d8004e08008ad00ecf4800c10c734004208004e103d29080b40801ad5010bd8807a080051708006d900440d002203b85000ba080023b080025102cfc5000c080006d35429480741eee1c000a05d2580074082760003608038e300059c801808008e900736c80160800283d685b880900800053080021d17b36900240800d850a7bb081680800329070b608006080d1410040ec8032080169f001c70847e08004c100605480a2080ac5b000630802608057e500fdac80040955de900000c8018080613900572480329a7ff8000408008051e75008038086050000a08007550f22d480e0a08b14002e3317a000b00800139010d00803c08010bb014198807e13e0d4004e08036590040f0807e1b6f8c00d608000a3080020b0390d901b2080050b0547c480d008000ad053124805a08181f90011d08032082e3490009ec810c0800a67536ff481941784ec0222,
  0x1d19d8001e080aee50004ec805a0809c5f00043880a202fcdc010a0800cb5024880816208772401c2bfecb801020803fd300222480160890d790000d880120800f4d07d49c80181291a40054cc384c000c087e49d00003c80500800d0f01b094802a08019b5001c0081b6050dd401f2083962b0006d0806408007e1002958802c2db2d000d0023af0003008004b11f5d508018080045d009ea0802a0814f390006b480329a11e800400800679002898807203858c004e08008e910e7f8802a028fec00420f3db0000207fa6c00460815ce50003c08032080022d11dba4803c0800175080035f02948d00400800be152101c805a039f9000805161d0028808001e75e042080788f3b30005a081af5f00193c80a208265fd00006881a40800c77039c50839008001070800755010d31001c76f0c8001e08024430f56ac803004ab8c00261433f0006004bc5000042cc3b80048,
  0x397a8000100800b57071ca080d20800a1f001cd4804e086822d000060800208002876c247480640805045027dbc80667aa88800120815a990020948018082b685000534805a01bd8000b408029750079388024080035f0800745006db10110083e237000290805808012292d87008098080062f2768f0804e14c9cc000a080011906e8208080080006708001150d11e1000c0802f7d00fc0880f01bd11800a8080062b0042588408080850d002648805a05b25c00161019e800020800abd7c7cbc8040080004903ccfc80480813339000a8c801208cd9a3000090801808000fb0800293015781005608ba2b300001c8028080631d011ff480020802f0909c68081d4083ad1100054881862b2484000a087108000608722a10000248006080001f080002f223da1005c096128000a08012b300bcdc801a080326f05f360804c8cd108001458472001de64275c0056081f0e7001288819e53435c0016080010d08001cf00e251000608024790016bc80189582540006,
  0xef4480054080164501296080060856c3300012c802c0807705000f7c80180800bf51c7c2480420b850801d20804d2f01d39480300800d2d2586b4801411536c000cda940400400b8cec00ce0813e1f0005788022080010101df7c80180800a3d0c6d8c802c0804ded00037c808808007b50095f4809c080085302becc816e0801b2f1204f882a2732874002e0805189003b888054c77d300026081340900241480a296c6e0002e3d449c003e1285880006087a4f10000348046081de19000330806e5a753403ba0f0e20001008001910b99408048029e50002a046e6c005ca0ce74001e0808c81002948800a0efb5c0072080082100b67080020a13e93000014800c0800f4f00fbe4800a08002ef1389c0806608002dd00915c805a0800dc904df40801809ef10000e080162500d0e4800c0800ddb00190c808208006fb0024a880260802089001394800a0922eff00001885e23141fc001a,
  0x80015d04e64c822608003b97fed3880ea035cf40038080079f00cd3c801207679000789005e000222e22f40008023dac000c08003ad010f4c8066080030107eda880100c96a8002c030f1000460a875c00da13d6f0029217316c00360800a4941df60801a08aa840046340260003e081b9c100087480606271dc00060490d8003611dafc000a08199a50000a88042080004f080006104a335005408002dd0136ec807408c22ab00001c832402ec1c00b4032ccc00eabcadc001540800dbd013e188014028f300070022d100018080c4730004e080240b4d6803088406e80018081fadd0001a88012080048100b18c8016180000b20d1f8807209be4a300000c80420b0ee00072080004708000c104c83d003e0864081000140804008038710005408030a198e000a8da72d0001211fd84002a0802eeb01dcb8800e1469cc033a,
  0x2e730c007e08011a70d9a30803c205be8005808019b500808880140807159002c80816c814128002608006bb0030d4801e7c312000340afba8005a0b1f84000c0802b5506cabc805a08038d50028f8803280e30c00281a1384009008022250279b480020bd2e0002a01f13c000a08078ad0026b88066913dc4001408079070054bc818022cbdc020a080193303a25082a0080179f003370804e02420c0054080a0c900032c8004406bfc001431b86c000a0801a3f00175880420858b5f000204806e080096b4180b8804c08016d303f1b0803e0838143000074804c10000a723045480061b08700012081b8cb0000fc808a080011908001eb01a299000c2aaa4000420801ebb01b69c810842b064026408019ab000a2c805608011d72d1568800a08017630b2d04808072e3b4002814226c004a05b240002a12a9fc00600804223006cd48076082272d0000c0821e,
  0x86dffd000048804a08003b95c8f248088219da4001213c74000b408037a3002988804e08001cd5ed634804808001e708003e501341d000c0849207000174800e080121f00744880720801f670897a480300800ae70064b4806c04450400cc0818aa30001e480e416536400d04651d4000e0802fdd01a3c0817e033e1c0128080022d01f93c80785478ec017a46f3f0032208009ad005ba4802a08046cf000b8880240803f3700e6108018080017502310080080822963000230802808001d30848a080660801ca5000edc8038080042555bc7c8078786f44006a08000b506c9608152373a9c01020800c2f012b3880360800c89008b34801c0806929000fe480a808005c907af94811a05c2500032cbc5c401fe7b9050004e080038f00e434801c0876eb500006c805408006fd085a4c800608000f10280f8802408002333fc0608014029258003a08001cd008634801208003df6d326080a82073f0017415d99801ee,
  0xb8cabc0042080f27700011880c0052988002e08002652ce1f4801e080ba79005e2080184a7870002408017e9004518804a83b72c009c080fe2f004bf4811215dc3800c88a77d800160b2f44002c080a6930003f4800a12441000200bd6500076223b6c000c08017e1000a8c8054514a940096055ba8000e08006df4206a4813008028610020ac85f008042730010ac8070083805d0000cc807208185b70002e8801a0801b8300c554801e081395d0006e8802e08006470a46dc8032185b2800c62d4e64001613a3d0000c0800cb30124388002080249b02cb94808a0807f15000d00804609bd99900000c8096172008008a08041cb0006cc80da080083f003280801801cab0001e0801ec500452c802403590c002e080063d08cd30811408003770043088080094a8dd00003881e608016d300164c822c080002951d95c81f20800ab508a240804a08073570093ac804c01ea440006,
  0x8004eb0111ec806024863c00160800e7d0e946080d2080105100fe348014d8cdfc00702a52d4005695af380012c1f9b40070080032906660c8062080026514c50085ec084773b000228801a0800e3b0011e4806406aa04000c0800119023c7c80141dfeb4000a8a2328002a07959c00240800e872b8c0c80020805da30018f8810e080010d619dfc813e080062f0046a0803c107548001808000a302903880102987b800720802441079224806c08432ef0001bc801e0800107267c60806c023e38000c08021dd000ab0803e456d3c00f002d4dc001c05469c00300292d4000c04ed5c0006080013d0dbf488036080015108002cf01302d0030c76f8c006c086f39b0000cc80f2080289f00091082201112d000141a991800420803b590087dc80460a1748011008afba30000b880de111f7c02b00865a97000174800610fdd000f00878d0001a,
  0x8028d5001d54800406033c0048087b7c004a08017e113495080400807dbf000e708042db1b3c001e08002652211f080082b81400006026fbc005403970c001203338800180801bd9007bc8804e18ab0400460802b7b034290802a15a43400060801faf00b4f08072080129700174c80062800003885cc0808c0db8f80052297114007a080794b00fc70801c08001b709f4388096080fa0700350483860800a3d037ca084487bea3000181e6d200036121824001a080006102efc0804c08003f1080047f010159005a0808ed300102c802a080947b001da0801e03b4cc00120837c0001e08036370167c4804408001cd01c25c803c0807a0f0130cc80d80311fc001e568b38000631243c007c0800aa961cdf48068047dac001608007e168cbf8800e080079d13f79c801c11e8cc002a85d49000080805e270012a0800608178a30001ac801608008c305de58800e,
  0x80f6df002b708012082123f00059c808276daa800420a81f8700000c80140806997013c94803a088dcfb0000a880a8080009d550488806203a8940022080089f001ad08014073108009408024f5014dc080200800161603e00802e080089b4b8c0483ae0800119080033b01975904f408010af15fa608072083ec2d000214800a1d7c1800028efbf4006015ed5c001608011a500880880480802f4b0099a8801a08026d5007e2c800c0e37a4001e2f9de0002ab1077c005e0804603000930804a080580d0023e4801623e350002ca3eb780010080326f020bc8802c080043f04e640800c080328d0004d8805208013690014ac803e083898d000238802210d5140014080011b01e9348018080039700e0fc803008118fd000104800c080068300f55c804208000b50f4eb080220946db300000c8026ba90a0013007ef00009c080bef9000348805a03f00c00ccb80e6c0362081f13b000a7882b20805bf300dcdc80cc,
  0x1b1950005c145d98002208008cb0303e48050b019bc0006075e6800583e24880018080d60f000948809e080022d01ea3c807c08029830a51bc80e402f37c0014058b040006091b28009a0807ca3000624803204af80005a77efcc003c1af804001c0800923005ab48062080150b075a7885100800d8541be6880820809cf100606c824e0d9b58004c080004312c000806808003cb004af080300800cf1001fd0804608002691e9c0c800809705bd000014805e0807a050127f880802a30e800240802a9701abf0800a081c9c700090c801a082d63d000088801008003054a71f88036208f74003608b95000500196f000640212e80020080103f12699880640803029001680803610a5ec0024080007f08004090b546503c0080062f75b64c80620491f8005a0800649018bcc83880810c79000144802608088ed003f9880522ad98c007e76c9f8007a1923dc005a,
  0x86fe9f0000248020080102b00c94c807c0605dc0212080fc80144080769f000ee080640802e8508ad3881380284e800440815d2b000260802a080655f0008ec80221ea9f8003e08000df08000ef04bfdd001608000bf030ae0804e087db970000b4807a911d7000a808000ad080040907b981000a080006d04176c802c036b0c01180b772c01e0226914007208771250000c0806808044590053f08024080015b015a28802a0800b6f00260c8046245fb80002023164008212024003c808000470800049117fb10162082af790000a480b45a96ac00b262e0200032080033b00aafc801c01ec6c00441c784c0060080014b0800581024c1d004c08000130800449156e7d0018085012b000084801a0801b250008c080720401fc00100800841007ddc800c0a980c00ba245730003e03a4bc001c54998400c23ca62800ba08006110eed3c844214d18001b20806d0d000c4c80a01791540006,
  0x80002908fcc8818a0815e3b0030b484220801f91000f408160080002b285c00c00e0802f7d025f24804605c538000208007270ed0bc80040800ef940cd1c800e162310002a080013306d9848012080af800400800c95178f088102361adc01b6080005908001150d6e19000206f554001c6f2eec009008017ff0167dc801a0807807000448801812887800a6100002506d58480ec875bac01181fca04027008411402b4ca7ac4004e08023ad000d30800a089f085000054805431b06c0002dc33f000120705a4000a1f14480062080028d8bf22c801ed56f88000c0879f25000040800c08690430000388076080a4c3000a44805ca17d3c006408005ad4ea794806208080bd0038c881c0080034707c8a88026027f3400280800cbb0028d48066c65610008008e01e900001082d45504e800020802275002cbc804608002cf014a18803808005b3036e4880122db92c0040,
  0x806cfd000300800c083c40300007880020810cd300175480300814615000cbc8064080b11d0069b4803c0800cb5099f0c803c080bfad0001a4803c2dc33c008a03c840002c3b08180034091080001e321f24004402137400340290dc0012099510006202515c006c033c7c0046080d891000b58807854f438005c08008530321e080e865e830019a081eb510001fc80a0080179f00c69c814a03cdf803ea0801f8501bcb48008479944003c01d0a4002e081a0cb00051081400805fe3001e1080be90c7a4005608004930225b8804202a044001e038e78000c16a930001206a0f40028539c4c000c0865acb00018c8006080534500a5d880360800b6f237b7c804208ddcef000048804a080394d0144f4808a0800b2d0348a0802a08087c5000c148030081143d000794800c081da9d00034480c0394ae4018c13e14c000a0ade0800c8,
  0xe1414001e051d50001208a2c1900003c8062a8de38003c081d2cf000fb08040081076500237080126c620400ae080268f07b3f0803808000950406a0801e1e6ff4003001d854001004b08400120803f3d0555c0800608006cd04f4f4806008d4573000054800610000d303a18880264a78fc002a5f4718001eb51d64003405a02400020800aed003a6080cc08367010003f8820e08001bb01251c8008039644001019a8bc002c06c274000c0800e8f0e0c5c80042785a400180806fbb00078c800c08002b304f11c80144075b4008a0800641005fc0802a0813b8f000f5c8064058d4c0056080417b009da88288b19308039c0801d7103ddf0819808006cd04ad808022080dc2700321c8042080040f01c188800c043920000627bc7c006e080395b001d488016080024109c48c801e08002ab03e850801408001c108009ef0083690022353c4c00305b8f840042,
  0x27ccc002608005fb0031488052080a3c70001a4820a082378300030082f001bd6000581cc3b000920800a6362232481180807063004a3481ec083f31f0000b481440800e950380c4809c080f21d00495c8002565880000608332ef00004c801e10a30800643815700018118ec00008074770001808008efbad000807e08012b90637f4800408011c5002b8c80064f3e90001408016d900af2880e4080001d080035f1bfb01029e1e2ab4005c08b5d77000014801e9b195001080375400010081171d000d208110087e27700008082a4080103f01ccf88074085b517000070803c0834eb500005880f608017f3003f5c80d2452e78003a5b0674000e08000670b585880280c8238006001dc8800380800455017c4880046e3c100002021e44000a080010f013308802a0800727bd5904808a080195b139a70803c0800419007ff880ea0813ba9003c5481700800503261bec8678081a7a9001dbc80f4,
  0x10329802b605717400c8020d1c002e080108501d2208092092a5c003a07033800120814d790000b4812e02c078008408003b3007240807802c8900018042ca001ea5a917400060800409d85dc0801adaed3c002a0801369003e3881f208175330004c4803a080a4690004e0803671bb0c003008375fd00065480080403b40084059024000408023450010bc800648dfc800d20800bc31715c4803608008333e4468804429bdb0002a0c850c004608006d900aa7080320828fc70000d4815416ea8c0338085d18700011c82080802a6b000d7480600806d2501286480d2080c253000180807408018eb000a78809408000c703d8f080d8080071f0278408026081cf4b00010c804803473c005808002f9044d3c801a062b0000426a6384003c7cc4a4007e08002ab005f78801208073810192148028080162500c75c80021a5db000281f5540001e,
  0xc5283801740800347c90520801e02b93c0094080035b190b3c803c080220f005214800c0832bd900069c802408001b700a6a4805403d4ac004a08010f106f3f88036087344b0000a4800c080422f001cf480244afa74002a0802eeb0007e8808e02c5a4000e080028d051850804208017d502fec4801008009250e86d4801e0800c7301e2d0803e08008ef00e6d481ea0802fe7014ca0820a080049d007824807208007370052988006080028d08002d702e0bd0014080030517bdcc8100080059335f304800eb7b828005e167db400ba4810c802b22b6bfc002609e8780052095d04500000c8032030650007c085c68003208003730cbe3c809c0800d2d01620480360a6330002a0800b3f03a91c801808022ed0013cc808a0c24f800e2080024102316c800c082acc7000ce48078044124002a080007108001a30447a900740fda30001608002ab0800359005eed002608000b31ec338800c08003552cba0080a0d839c00044,
  0x81b01100023480060b5368001e08008410093fc80923011f800240800017080032b14c8010004058c9800b00800f5b001108808408105d90001d08076080c1ff003f84806621124800505744380102019c1c00a2080e1e50011b0801008033b9004530812808132e9000380802e2ae8ec000c087da590000848020080cf07003044801c08007f713d4fc80840824df30000cc809c30000037a664c80a408026290ae0f4822208089db000b18831808099290001d880940269d0003208002e300c3dc80ac23540400380818eab00031c800a080018d080028702f61100ba0800b293ac86c8014082c4c005807c5b4002a0800f6b020f70801408090df004208803c0800a630692b0800408000ef04eb2880200c9ec8002a0800a610061b4800a080016137af40800630db9c0048125c6400d242db00017aad130c01f4081964300089c8004080552b00039c805008010734cb50c80120800d556ad99880ac0808641000c00835c,
  0x85a1bc003c150bfc002805e05c01f405734c017a080038bc3b68080ea133c84000a080305501981880a4082eccd0003d0802e065e2c003c79d3ac005408007c9cd6c14808408008bd0206348072080280704ca5880bc2083f000a2934fdc005a04101800182add3800160801b230ecf7c820c080032b00947c801805d7ac002e020a1800260806751001264803a08000950a8f48804801c308008a085831500003c804e03f2b8017408039a1020fd08012089e74001408008f5013624801608000a711c9e880a4b554d0008201e39c028408001af08001c10fb2f5013808097510002bc81360343c8002035ec4800463abffc003e5853a000a80a34f4d0000108028080151f0048008020080010d044240800a0800a8505915480143da1f4003a7d685000b00810e770026508052080370100cb34807a0b3848051a025e6c0018,
  0x8003a100ce988024177880014e0831747000264801a0fc5b00010080230b015a508024080095f0253c8801863fd3800d21d96040014080793f001e348078080bd5f000db4805e08001fd008460800c0800683033108802a58b5340026080145920627880f4172b00028408003d721d498822c08004ff049ce083000804799002fa080b69946cc006a0814f210001e0800c08002390138788020c9ddc8000408001b1018300801e0809a91001e6c80020800943002bc0802a031b44002a080009d080013702ba790006080244d00187480184777fc00240c93ec0064245784001e0800bcf40e1b080b402ccb8000e0808f1d001ba4800685430000540802405002cc8801008003f5033c48800e12f98c005802378400081a8984000c08005ab25d39c8028080002b080036d0ef24501a640bc88013e1bfe140238080069d9fe91c812c08001eb0078b48002080082100dd6080060c0f5c0018,
  0x82b9810002748016547e60003602217c0078080993d00276c8036082c9fb0003d8803c025e60018c081ed15000318817608021f1019574857401c8fc00660bba58008a026064000e03c2d8004803af780004080046317eaa0800602fd6c002408028670044348054084bf850001bc802408e7aed00003c803617a6f000621ea09c001e081a3b900011080280baf60005681cfd4000c0924847000014801e0800c31010ea0801e080035b05d1248012080008901b8c0801e01a43400040e513400f010000b502082c815226fc78008208006d900dc148008080e83100065c8072144a00006cc59428001e502d3c00d60804de1027fc080ea08045c7010164837a08115cf0000e88142cf26dc013408003d17d6b54800608755290000808028080038b0079b0805622f89400121796e000645abb3800380af678002803e8680008,
  0x800a99013538801201a3bc00166f6be8006cb8e24000140800e3502ca0880c40800347004ef081ee08043f100a594825021c0b400fe0801223455f68808208041ef001bcc806e6c3b1802ec27f120013883ff700032049b14002204402800027e8dbc003a08000e34125f0800608007cf002574804206d740002c047a98001e1a572c00060803e650402e0803c0801aab085f488012080188f063ea4801608002e7080037701033900180d2858009005d108000e22208c007e6b9890008205da7401863a0fe0008c027d48024a08050ed00a31481be08051e30002f880480801dd7021898803c08002390a453080b408006bb00c118813e2e930c0036040de000a80803d2d0288b08016082e3270002ac80500c0dcc003a1351b000260802d07025594800c0738dc008e5d80d000300243f0002660b594000c,
  0xc631bc002a08b954900001880068e92cc00e00b61bc0046242730000808000c101e8c080840801b250077988006080004f030cec806a08002b3010758805408010033dd550805a083c7db00006c805408036230026c4800c03ee5c006e083e600100080224b00636080de12330c000c0209ac01be080006508000b5039171008208039bf037e2482b2080044f0b4ca8805c080594b001390800602d13c00d23db140001859239000100801d630008d0800e08001d32b300c800a07104000080800e5d0839f081f60800c0b013d6481166f8b78010c080363b00330080a2b540dc000808043e10331dc802412a84c00460800a9f3fdbd8800608000a703d4dc80861c94c0001c080015d0d14d8800c82c7d004384e2d000210284d600002080346901979c8024080f8b300079480280800199092acc800208011a5013ac0800ab7f33c0012080002b080033d08b7b90032c27464001e,
  0x2e9ef8006408004d50b2260803ca82d780066080025f042eac803c0801db301cfec82a6080f293005aa8804e04833c002a18e9b8003e17f8e40042080e0f9000398806c544e1000900f971002f408072a301350882460805e310002bc803608005110e79b0804c073ed8003226f2640058080a27900054c802c083bf95000044801c08004cf1bf864803608b91e30000188018b06a4800f0080014b01828880de081278b00111c800c080b40b005c4c800208001cd8a4ac0810c05f8680198652278005c08007dba9f3c0803c029d2800580d47d80018080077913a388803865ff1800c00807507005338806408003550b2b30804e08000e30ed77480ae08009f5004968809e080524b000fd4817e080577d001b008044080309500b048806c080048b040420820a081f1dd00068c81500f4a540096080033b053e4080340802ab9000618802c08990000d80806ca900041081d40934a80016,
  0x14b1c400180914dc0072080275f001458817a081aba90001a4803c34128c022a080001f6dbae88030081fae300167880062cb2a4002408047990023bc80220801b230fb64080e008327d700020081c20800709b1fa4c8172080068511710880a2084e7150000e4802c0d21dc002a08006c501b0088058d8eaa8000c08016db001c20800c065988016a0801feb06660481c80800049080009d07fea5009401f3bc000208028ed001e28801219bd3400524c419000ae0801511207e7c80da01ffa00136022374002a080485b0028e0806208042d300298c815a080263b0774d8814c038590020803e580000e786164003a0809287001ad0802a2340b400420807e91000bb8806808023e3069bc8805a0ce26400042a1164001a24050800ee03279c00121c1e9801160819a0b00032c802a083fd93000578803c080024b090ce0801c10002e7130f9880b00807673013e088030,
  0x8018f5052d04803e04f858000c0806f17000200801c08000351d107880020805d95001e5c80a04453ec007420ab24000a179598000e084ec4700011c80b2083402500007880143b8c60018608000f1010c0c8198080504500db7c806601f108001608000a75795ac809624be80002408024f510a3b88048080766f0008e8802a22f55402d80800269149aec80960f2dc80102080296905d88c809a045cc001d6080345702dd9c80240802a4f007a0c802809f522700000c801e080024b0800335007ec1002a02f364003c0319d4000e12e51800184d8a18002208000bf21c57c804808066400ba629ee000620803a1f00cbe480be7660e00228080059908e350801433e2a801c2081a0c50001048040034e9c015c0804c7f02220c80920d12e80024080de3d000b80804e08c0c0700007c8058022e84000e6b4968001096a668003006bec80006,
  0x4138a40170083fa6d0003948088028614007e0800aed057c60802601d10400540817e33000f448016080b1b90009c0800809c9de7000010803008049df004b50802a08569a700031c81200e95ac037e0800a990a15c0819808169e10000b080280800679003540800605abac0086689018000a08005090242f480060800871061f38803c19a8b001d6080c9c00ea16b7d0004c085ce8d000048801a020914006408017bf04c8fc80063ac050000e080538100205c807c08055b1002934800204eea80040080c8270001c8804402da10000a08b433d00006c8026080079d01fc708064081a9c9000618800208022db0ec074813c0815601000a2c803e08002c545f83081a208f13c066cb02e9c0014087b5fb0000ec8048080e5850005bc800ac7f188000e08000fb08001391bd1bd006440139400180ce904005a0843735000180805c084115b000368807e34dd34000c1180e40010,
  0xa923f00078033780000804349000720800043558fc4c0361696a00028045ed0000208000f10800199021d7d0072080026528db188022069f9c000c723a4400ea058b7802d808023ad02c8e882080801a3f001278802a08089630084b4800802171c0070c4694400f608001150133f88002071f74001608019b50555a8804208000c10800107046f8d000869e82400340803e1102fe2c803608006cd015990801a080045d3055fc80ae0800a971491e0805827b250000808002dd230d2080ae08009f708dea4806a0800cb512a2f081880327a0019264da94001002628c003208000c7146e78800a080ee19000744802c30d3cc01182f44bc0126034a10035408019a9099408806e081c513000c948084026414010008121c1000b648072132060000808332d700019080a8b2acc00004100818003cac3ec000063c2334013a24cdc0003a,
  0x48b7c01500802eb1034b8481a604a05002b20804bf100270482c2080fb4700046880180804ea10019f88012085a2830002948008cebdec00a2083e3f3000640803c1871a8001c080b8f70001b0801843cc2000122f72f40048695cac009c01cb6c00541ece340012080269f07384880c808031c70014c8801e09b53c00124c3c2800041b5b50005601b61c0006082930f00008880d205b69c001808010b10271f4802808076f10002ac800e080467f00c598808e083806f000054840e12e280002008000c1056e4084c80802209003730800c080020b2578a8800401fbf000300800665380490806c0804333002c88800208009a300178c801e181408003cb28ca0001008001d363fa80800e0809af700138480243832c400160802ea3000690803c08008cb749d488002081a6ab001b7c801c03a6ec0014b4db740012081fd21000950803c080158f0013a88004,
  0x80004907e2c08094079d58017610be4404f8991cfc000a081e3350005e880963185dc0006080259300e1f0805402c0e8004e427b0c009c08024190046ec800201c9300012067a8c000a08001b7044c88801a08000e902c78c801c080252701a7b4809e082e7350009b0804e1f945400220b93d000080801d5d0078a08076080700f000414802c080076d0108ac810601a55000440805d79001e3882e00804fd900d2d8823c080031d0075d0814e08d09c00e404883401222c32a8001c03b010006eae4afc0046080b5bb00106880544b94e00014083233b000998805a2fb93c007e08001cd4813b88036081a6bf00010c803a064188003c082e7a10005d0800c024a08007e08000bf2592fc80020a01d800a608002dd15ee8c804208000a30364f8808c08287a70000b0803c1577a8021608003a11098ec801019ec3c0008084605d0000d48070,
  0x66ac20000c01f638009c0813300012129ccc001a02e8080010080010d9b7a08801e080092f01a6948032080741b001928808a3566fc00241357fc0078080337f0014e480040705fc001a02a590004e0816b9b00253c810e0800101013b3880280800359171d98800608000b509201c8038080445302cb7c80100857ae700003c80360806f9d019fe0804208015f7096384808c025b34000a0800137080022d01bd51005008029a101f4508154083be45000438819a18304401920805c2f014ad082d0905210002808055970002a0806602541c00380800e5701a324824c0809c9d003be4800c0801f7502ec0c801c4b06fc001ed37100008c0813bd1000718803408003013865808012080154300686480060803ec9005130800622086c007a080ac8b007610800c08006231cede8800408b5f0000c0801dd701ab08816a08017ff003b5c80ac080055d01d58c801205cef80042081e26500024c8002,
  0x1b2e74001801d82c003c75b58c00b008018370a5d04800c01e014001e0803d33036628803a0800f47006bf480727b1a4000b008020c302bc60800a08008db4520ac80249109a4002c7259ec00180cbc2c002ab928080004198420001837f17000aa08077030014748030080055d0854e480ac080091d001b5480500aecac003408008ef01c95c80180801a6b029cf4858e081701500195081bc350bf800cc10c500000e0753c40084058b1c004220c4e800220231e400380a0aaab00001480642ef734004e08000df027b40801a768a24008a09cc457000008804e080a65d002f44802808012af2c5bb4803626f460005008623b7000200801008011f5008520802008005039415a0802e080876b000414803c2d91ec004208019b1001ea8809e0251b40006079700000c084237f00011880285b5b58003208016450107d4884a,
  0x319b8000694ca24000c0249dc004006627c00261bec780024080051104f990815008003b3009a708006080882100062c804e0800d6903984880ac0800565005cd0808cb85bc8044437a710002a61b61400460961eb100003080aa087ea4010e0801aad0383e0809a109f44003e0800f310426d08016080078d053bd480021f13c000a801e830001c413778000808007791c27888022095146f00000c8038029dbc002208070f900f1b081b80983c0000635f7ac002a08214b50000a0801c08009f5004ea880180802ccf000a988038080580300a8c8801eb5489400d604b360000c0804e910123a88026bcd2cc001208010f13b8fa880040802e8507e4b0804e09c7ec000208002f50c7130800a0800d2b001764800e077a4000e208b297500005481860800af1002bb085f00737f000cc0801feb0013e8803c04118000360c3d940010,
  0x815c8f00033c81be0800047080020b1536e900720826b850006bc833a07c59000f6083aeb500003c801e08001070800233026d19002a080051700b9948006080023b0113e8804808002f91c48c880200802ec10029a8805873723800120801aa7013b0c803e1d1a78005a08005930613648036080024b012788801c0410d0003803170000f0080260b003760803c0800dd50248a880a2080ce0b0019b4801c08075b5000ccc80200800a6f0f20bc804002fe1401409bacec002e033450017a080025114dce48330080b989000d1481d408045ad00428480200800cf71b5f8c80220848df3000210800e63b09c006630ebb80012571ec400a6080b2f9001b78810814c8680026080031db162148058d046f40002080015d144e48801c29c850000608005511297bc806807694c002a080c20300064080a00800025080018d35ca01001812f0f0003c7b55080018080e97b001a2880027ee834008a0f19900054,
  0x80011519a05880060801d690f855c80020800df30483e8801208003cb00413c80162cb278003c20ef80008005a280001608001610513cc80080800151a47554801804138c0010080021d01f194802a07c620009c0800b2d1649e8806e0d14a4002e598d10000e08708d9000034800a080006d0a3e008090208c20009e080909b001d7480dc074e1402dc79b84c00d802b47c0492080109d0067e0807a09103c00220800dc7008aa8801408010a3022400801c08235b10010f8804208012df00cf0c800e08013f91c1ae88048062c68003c0802069019ba08028237b1000560805f77000794800c14c744002408003a902144c80280807f7900051c800608a1ff3000018804a0800ceb557264803608874910000b8804e080136d01d36c804008025bd0040bc800e14d230001808005a7058a00801e08015050f3514808e02545800327a5f8400280801d9f03c2ac831405893c00c4,
  0x8000df0747788032404ecc000c08398cb00005c801c2fde04001a0801319006d30809608154d9002164800c0800095156bfc803a0800f43002cb8800e0801ddb0068cc80160800f6712ef1080680801fe102a680800c907a18001c0fd83000320ec7f4007e08006530565108100263e5000988a3f200790080033d01bd80803e01e35c009601b87800123513dc001008007eb011b8c8024081b6eb00111c802a3fce28002a15768c00ce01d1c8002abb3ff4000a02766000087f6b10001c0800167243a08802008139b50029688016b64174001426e15400c008017cb0696148040080222b00771c800202c24000400804087028bc08006a7ced4001e8cf6b80002085215d0001b480dc0804fcf001344816a13140801bc080385f001fd08420080076d01dd1083460802eeb0006e48006092bf6b000018802402db100006a53bc40036,
  0x30084001808004a30481ec801a0800101aa9830803408001af08002d700dfc90030080006d021e58806268b3e400a20271a000340801777016c6880120c770400720923700090080146f0a0e90800608070390010ec8062080030531a300810c080204d0016f88084080122b000ea081f202edc40048080193101e684810a080db3b000bd8800c0a49c0002808150610004b0803c0803cdf004e488108053628013a080157d00207481c6100003d51b1788002081c1750001dc8060080427300080c805216d10000660800d81003774808a0fd1a0003e08002b301057480060800059d3bc38804840d318001e0956f7d00001c8048080024b17d0d4802e0800abd006720800832df100010080683b000b70801a0800cf1026cb480de0800089025b40807621573c064a08002f9080055100c1c1009408007510058f881aa5fccac0026258128001c080015b080036d0362410002080371b0036a4805808011630012fc8026b054c00004,
  0x801af30c9d68804208a88dd00006c80ce080961f0001b880de080becf00118482e20802755052eb880540800a6772fc50800a0b69c400300800329004eb4804202ee480006953d0c00562b4bc0002808044ab02805082fc15147800c6080aef5004b9482560800a3104fec08078080011b4aa6f0801407f9b80094134280001e26ff64003c0828535000624801805e20c00120800577634098800e2dfdb4002464765c00181fc22c00129023c0007608002bd12c4ec802cc414c400540802d9d0086e4807c0261840066080155f0052b080900801d750319b081080e0b200050084a4190000408010080001f08000350b98e100020801247001f048064081e1f3000b0481d608002570893c882287a5a68016e0800b3f00238481326154a800c612757c0066084439b000040808808000b308006fb01b3f1008408017d512a5788014080018d026d80802a091aa400101496dc003c,
  0x8003b321436480360800c8304ca20802e080028d0dc974801208409bd00006080d821fbd000600800841015450806203676c008e08155f30000f080625a438400660800b8901d380802a0807b77007f24815407c0bc02100800e270033548104085756b0000648040080329f004794801808004070640ec80500b8e04001608001a522bd20829c0a658800ac08078bf000a50800e881494015a08000430800101079681008c1e2698001c08000715d8fd0800604458c003008003b9040b6c80b40391ec00a808008cb00198c800e03f9500030081695b002a5080420464fc0040081903300018c8008080e717002044800c20bff4022e0809a75000a7881fc083d19b0001508042080058f1ca6dc805a080f4a9000ee88090080006108002ef035f2900320802fdd065abc800a0801877040140805608018df0d88b48054081e2290000bc81120a2a68007a0804ded0081ac809a0800fa1003ae0805008000c702fc0080160800c83001464804e,
  0x80085d06f5c8802403abb0003057c490003cd73a8800280800cfb3132a880863ed2cc00063aad500022080da9f001bcc802621f520005298a4ec00800826ad300008c80d002a99c00020491380070083e8930000a880ba07cfa400fc080bc2300387c821008778510000fc804808001f316632c803608001a30cdfb080ce89cdbc023877cc7c02900b673400540d803400100804409002cdc80960800943003090800e43ca6c000a0281a0002c08009a3040288801208003c73d2bec8036080184d0ed7e8801801ef3800d208283630004dc8004080034700d4f4802a7315080006080264b0219e4800e13c120002410000473bb528807c080055118b52082a208012cd00facc808e05190000a82f24d0000e080044301ce5c8226177c7801c4080026b02f9c0800ab7f2c4006801ac8c002408000c5327aac800a0806803018a80801a,
  0x803eef005e94800c08026cb0051f48028080236b0e2194800e3800002080003bc82f9b401e6f8f8c009033b14400660d2f2800a008000c110c818800c08009a9445f808026080018d05a80c8106080032b3490388008021b3800c008068e1011ae88078465ea800fc0b7790017808001e7007bc081a60bae3b500000480ca080cd49000660806816ef500004080010f00d12880bcb392f0001608001f309af44806e08327310002c881a242543c006c080ba290047c480020801fb501128880180ec25800ba18cff400704a14a4007a0808293001550809a081a16d0004a48048100000d08000a790b9c50014032bcc00461332d8006c0a3e6000560807721000d7c80ee032778016e158964005ac8812800720801543063abc80b00c8bbbb000004836a08001fd093c3080c8080048b7f56a0803c9cd9d8002a0801bd9000ac4800a080092500330080e4c791e800060801a6903d1f4801a,
  0x80061f00420c80600801f8503e7fc80180800133194f6480500803c97061de4800a08006f1013bc0800c0f1278002471e2600102080bd5900017480060891f0000808520f100004080be0820f2300009c80383645dc0016769d28001e08001150160bc805408005cb03b49c803036e904007e08000df03d39880240803a6300b5208006c420fc00320804799046690802a080296f000c5c8010afe0cc0054080065500327c800208004690237b0804602ad4400060291a8000284c35c003a080006504830080a40fabf800040801bc5000bd0804a22904c004806f5bc009a6038e8001a14fa1c00c416b1ec016808001750570e48162080563f0005b880a8080332f03c468851018baa8002404c2f000500803d6f002ab08012355d8c000c0800607769f0c80be8d3a08002c080051bb6ba60802808025ab0a1bb0804804344000140804d9b002dc8808a,
  0x80004303c7f8800c02d6c00032095954001c0801d7100d584812c0800d814f5e34801e0800b51541b908014023528005408013df0056c08012c1319c001e520ca0003c080266f00522880240802ea3005ae0803c080018506a688802208288c10001ec80082bf2dc00180800139080029300fc15003a082d40f000210809c0800dd3001ae880602fa3a8003c0528c003f201bf2c01bc0907db500001c806006cd6c0064080027701f9a480503e5a7400180803325010804805411ebc4001c0800f6b002184805a04a26800bc0800fd1001580801008008ef0208e081ac0800c891e2bd880300801ca50008988034080082336a1408002080099b00da1480401d93ac0006080263b003ab080b4024138008a081c5a30000fc800c7ad5c4000608001370202b080440801a6b0453e8804014ca78003e0810097004714837e0ebbb003de0800f4300f2cc8024086e11f00002c805a0836a25000338803a,
  0x406f38001809d5480014080062b004d90802eb6006400364b1398001a08066eb00034c8004023cc4004801be7c003e08033c1001b40802a10b11c00f40e46e400a408063c50139b481420819bbf00010880aa0800925066d1c836408225b90010bc802627ab50001c4335a8020c08000df080011b012381000a1242e401e8125ee40016d7c370007808372dd00018080067a814c005608016bd0018588046080085d017ae4806850d9c400a00812d61000144805c08008290042a4805a198ac0001c080026b1f01888006afc164000801a60c003408008e9022104803c08005db185e2c8014080ecb9005d048004214bb4003808035a100091480123da4b80016d18b240056080090702b5708022031b8400ba080122900aed882480803daf00a9e882bc08bc98d000030828808003b94bd0e08008bb3550004608010850065f4808084fa3c0016,
  0x80d0bd0002f4802a080015b00c3908006080017508001bb050eed00360810ad70007c8806008003a900cbe88012054234003e1fec0800ca0835a6500011480080802b7b006a7c803a0429c001627a037c01e6080014b033ed0806808004451c9f6082ec08000c10435a882be02649c004208010f303ade8804211b374001240cda0002008781c90000e08010080007f08000fb407b81000801ef10002a08181ab00017c8018080248500131c80040810fb500129c8006083108b00004880080806845001ef8803c08000bf0800167370a91002a08010f1018af48030cd467400060802d430afb5080460d33a4002038674c00c601dea8006a0804c0f02e6d4831e05e0680218080139303c998807e454c6c003a080232700067880f8080028d011918803c08002810b6da080cc82f688003c08003d10494b081de09a313100000c8032080071f00f3d0803a70f74c0002086285b00006880240821563000fd0804c01cf680078,
  0x833acf000228801e0800c9100e364802c108e440012080051b01b67080403eec500018080380b00e400818008009236acb00809e28ce04030cb732fc01b60807115003ec080061aeea4001008013ed011bd4801e080abf50096788002101384004c081e30d00011480b008001393d6a3c829a2dedf800460803bd7002db48054080191500c894800e0f8c380010026988003c2be3c0004208000c70128f4801e080729b00b400800c84727800c609ad940066171570000c85222800180821fe9000c78802cbefed0009c080b2c70085d880520818b9f00119480da0800517183aa084440856a5f00020880c0240398027c110a20001601c2b400621091b0007008010fd001d10802a080365900f954803203c4e80042036794004208034ff002050803c0a40bfb000008802e1a0d24002a01d3e800140801ad5015c8080a0079440001e,
  0x2453c0078082965f0000a480842892040058080095500f24c8024683e8c0008097f3c002a08001194f90288036080164f0022fc801608004810121b0800e0800665002da4803c0800a4900274480224dab8800243782700068080116f146740802a08000c70161fc83f60805d65001280801c14ba58001e08000c108007550197dd001208001df080045d01bcd9004e0cc6840048080111529daec80121893d8001a585c5c001825efac005a02ed8000de08007d30038a4805e26542800860803d33006cdc8496845c70009208061130036f48040080116900ac1480329b1c58001c080074b1b41d0800c0800161696bb8800208005a70128b480360854e83000068804cd5081000243b959800783e36b800320409ac00220803b7b0008d0806c062658001a1a0bf400100fa2cc006008000c508004cf036ccd026608002cf00ad38800aa4769c005a08030790013508054,
  0x1a2580036300bfc00660801115001eb0809a7cc854004808006176b9694804e080398b0003f080180802acd0ae4808008671ab000be08040db000ce4804401e6740408080091d05f56482640800943002084800a080102b017580805a086daef00014480022b0eb800a8d5f29800a01ff098001208002b30c4a04806c891ccc003c02814c00665f5398003e08007b500be248010084108d00039c804801c8cc019a08664490000288012080037120002c8010d20da4007e0837e2f0002588012080348b01d3ac8018080062b03c6b480bc08018c709685c801608001eb0329a08024080002b080006b0a03c9006808002b30801c880fa08005cb0047948014200bb40028080267b02543482fa080009d0336d88024123360000c08070ff000a9880020800d3d0242b4801e01ed88013e082760100007c810e0800ae5187910822e0d657400ac0805d0b0009e4808c02f254000a080073701afd0801a,
  0x14f1e00058083aa83000510801804a940006ec5c41401140e453c004c080aa1500bf1c81d44ac9ac005a08059ed002718800c081599700081080082dc460010e07ea9c00fc473534003c0800c0b0016c483a2080047f00c790810e039d3400040801aff0014348036080264b000e40801e0803b0300141c80021364000058080215b055890802a08816650000848006a40b50006c0802773001548801408f45000480800409b0f0e08052080cb990001bc8042403cf800501000017a1ff78800a7293b4005008050b700a444819003bb740020080026917c3fc801e22db48001ccb0b50005408000df0266b8801a5e537c03ee080015b00cdf8818008122f90035b88060cd384800b00319e802261107240026080023301ace080160807957001a04802a02f220005004be800006080c38500955480280802e3f017f1c80501a5f64001e,
  0x800ab50019c880200ad0eb10000088006bc7e540124080033b1d50ec81ac0814ddd0009ac85680b667c001e080008308007c901d40100060800ffb4f370480184e0a140026081784300156880be08024b502448c8050080080f018d1c802a0802b6d009e7880425a9bbc00100f9a14003208039eb0058008040123a8001920800bb70285b4800c0a824c001a0800a7502c9b080ba080af0900583c80b8039ce40042d421580044b2b6e0009c0800ceb24a6d88360250658002a0a70740018154eac00042784fc00740802ce90bcb8480040c357c004e080061113911080027e724c001e0817a8f000130801cc29c28012625668c00c608004e13da1c0807a080124101762c828e6899f001ea08012af06c60c80500804219008bf48016080017b0647d0801e08039a70239c48036080014b189768801a080a03900062c8052080a793003030804220d6b40078080e525003eac803e,
  0x80991f000cec8040875a9c0018082dfad0002ac805008028df004684801e080654d000ba8802808004430ccaf8801e0810c9f001074803240f07800700800581009048821805e85803d213cd6c007e065e58011e047c34000e080a5c1000bb0800408011a70128288054080a83b00daa0801e0800355016074800c080235100cb7c803808001d3019f6480480807f63006dac801062b5e401100809cbf0016e4804e082bc0d00031080c40e84580090233cb8000e0c1c72b0000048052036738001a080009d08690c807008498d3000054809e080094d0bfd3882b0080082706c2e88204080a141002eb080b04516900090253c70001eb6da9400280822f5d00027c8008265cf4001001d3dc002a0800061300c00803008014990020a0802c09696800702d8bf8004e08000b508001010482ad002608215c9000280813614a5dc00360a6c680074080004f0b734080308da5200034,
  0x9628ef0000288162080317f0238248078080003508002c5062e55003cc29a7c003008310430001ac801c1417d4003008020b9008b1480360801da5116358802a1f506c003c798864000e08015490778f0800a08006839173f480848e407c005a08088910003c0800208002812539f480102c406c000e01be80000a08204a7000abc8006080229d002be0805663d7b4001c1c2954007e08002d7017b808006ad7b94006008008e9031164842808067bd005a94801e1c188801aa06697c043005604c006610c848001a08002dd304274800408002b30069cc809608004d50135c080560802abb026264800c089e84b00001c8010091a1ab000024802440e30c001201ad30004408000470c4798801204cf1c005e0804d290042a88044080006708001015cc6014012080042703c14c805e080016f080019102af61004e0800d2d0039e4800c080d12d005fc48066080011b0d2a20805a0817185000234825e0800125080013d0566d1000e,
  0x1c8290001c080cfef0001688018080009d03eb6880360801a4d127314803642a8f000120806fe901edd4803c080275f0c26dc802c0805dd700054480124def280064084a753000450800608012b301d61c8042100000d080004f2028014012080051b0201cc808a0800eed431a48800c08000c16f9e7081020808e6300047480980800419107fa485b21077c8035a0395d40004080480100059480c6080068515fdb08020080109143bcb08028084db270000c0801a08000e50e3e94800a0813c870001988032080d3c900367c802ea1c928003cbc67c0000e0800329012f14800c0801d6301d614802a0802af106bba8801008003c7051168802008008f900d1d880182fbf180010080021d01231880480814a470003a8806c0800a9300c4e08066027a8c00060358f800ba50886c001e080715d005148806c1d6ac00002089353300001c801e08008bd009580803c02139800d23df31c004208001b10109a083c0050d20012c,
  0x8bb6190000648028080009d08000bf3577bd000e6fb7d000040802719062e98800e0992740024bd697c00102e37dc0018080040f0f2de4802c06184c003c0804f670124c4804e080018d080029500bc99005801d29801f80804609021198815e01f88c00d8080398301d284852c0804b250010bc80a80800d550363e4803c0802a010a8c3c800208019fd0c1cd8802e0987fb100000c80140801d5304d95c8004295f140042042558001e0bb914002c080cad90002248030080079d00251c803c025b5c000a71e9680036080088301abec80140800e7d12f01480180804b4300fed480069a3a48001c01a1c000aa07433c00d80802629004d1484b6080006d080018d041451016808097d300218081aa08027350119cc80c018045400247d91bc000c438154007c080015b024e948018c5ee6c003e080070902cee88016053e740012080083f013a88802a0803aeb00768c803221b2600078,
  0x8003a900427c801c0dad0c0098080334703b18c80180800b8d1680a4802480fa5c000a2f733000720801393244ac480380813ab70000dc805e080a283000ae080365e4bbc00ba3d4700009208008270af8d4801c82a4e4001a0a2fb7900001081e6da7ba4014808005fb04f08c821809c95c01de19f06800140805b2b0013008016052bb401e0080074f001fbc80cc0803d2d02ce748020112a24003008092210072a4806a0800a570471488030080005308000bf65f5f90012080329900594c80020a2380002a08362210007f480123ad078001004edc800140ed7c000240b25f8004e0f5324001e08001b7799d60808217a75c07460342d0023ed6debc00060dfab8000e01d2c40016080249b012840801e080022300c864800e08000290e3798803c0802e570285d0801c080247f02815880500d223800ba0ec8cc00163c17e8006e,
  0x22e18000385afe30004c08001070213d8800801b9e802be0853ef90002d4840208009778d5ba8803a0808077012c548002080115f026e30807008105e90001b0800608000e308002870144cd0006080146b000eb8800e1cdef400420806db7004d3882ce0730a4006c2533d400187a77bc000619561800206eb138002e080195b0626dc801e08012bf00d590800c083b080008080c83f0056f8808408018ad078be0804802bd30005818f06000c603471c0068080061102b6e480660812a63003de8802e0654b400a86a2dbc008408001b10a54ec8048080064701008c82120805fc5000f1080a201e8b400060800ed500280080820800359121ac480200aac0c01a20e1bb800f8184a1803d66c0804004a0800bc39588588040212958002a080e789000d5c800e1abdf8000480865000420805e130063cc801a0826b63000fc8801c23c2e0003e,
  0x806fbb000f70802441c9f800a608002575221a4800601c2f00008080e2bb00740080220800a6397653c801208008511689d8806208023d5067c1c82d4080e91700087c8050080007fd8b0d480480253fc0010080078b014c94801208007f700bf8880140fa9f0004c028b780024c7cd100008262ba00054092968005808013810057a8801e08163070000b482660800bcb1858c080d80569f000460801c55033cfc800c0213e400120800eb1051e2880542c9a6000680800071080021d117491010008009ad058ad0801417273800907eaee800160802dc5001284803e035ea001c0067020021e081a459000464813226bf40001e085c9350000748016080a7d10009d88012094049b00002480540e14bc003e915770000658b2540048082e7950000f480940800ed1018c5481b00803fad02988c80420bde280050032498002808017e1007c08807a08029a70104b48142,
  0x8001c101140c80320801c2b001918807c808170001e053c1c001e080048b08007cd004cc9006c08000490da520802c087478007c0fd770003c08d8b8016a0800df302033c8016080061701b4c8805c0800125076120803009262890000408016080a693006564806c08031d500ddc48042023cb8001401aad0002819b9c000c008045bb00a14080fc08010af0189a8809e08015c5011a1c813010fc2c01160800c77008c8083b284342c002a0d82e8001e08145430001a4800e0800295009370802808000b3080062b01f3e10032054bd4000415a6d4003e086c0d100002880700799f80044071e300048bd1cc000be080363503af1480aa0a280310000108178080238f007c80805001c960000c08001e7c213e8804026afd80038adc438001623c3c4018208000ada41ab8802a079c84000c40439c00d20801ab11145a880700800f250017588108081756d000a0882fc,
  0x74b4c40042080006d083ac0800608004a30093cc8042080cf4d004290802a9d394400060822df9000f90803e070b5c006c0800ed50126f4800408025d9029ab48042072570004a080316100155c801608010870215d080080807d9f0007a0804c16c158005caffaf0001cb8d20800022e866400820384f0004e08059210163ec8002080006d08001eb077151009a0804c1b01b0cc801a080044900ae38801c4ec570014a080298f001b2480660825feb0000f0800e26b67c00b20800f5b01a5b0800c05f808029a42336c019403cf7c00040a8d740042080065b00c6f080720802605005a54803c041ed4002c26aa94008a080091d00269880e81aafd80014ba3f70001e19bebc0042105b5000226cd9ec003e080181d006d9080d80800cc724d600826a08001df073bec829a28fda8003a3b8a4c001a030b30000c08227410011f88076,
  0x8025b100321c801208005a70034f88026072fac00060407000028329850003004485001ac08699f70000c880340809bcb002430805a0d550400021df608001209157c000c0800f0d40e94c801247964800120890bc00a803a43c005e84b8f8002a06f4ec003c080018d0677ac800808755400a80840d2900044c80b81c5414001408005cf01493c83840803445001834809cb489e4009410563c02360800595004190800a01a304000605a2d0006616ad5400800800bcb01a05480d63eb93800180905661000048803c0801c4f01c1d080500801e01088c9080e208001df08001f701563d002c08039fb000acc802e08184450011e880360800d6900491480a2080019102e338800803a8f80042080311901c8d4806a08021410099c0807a15ec3c00b40820a3b00022c803a019f500120080a09900111083021dd35c047a0800a49022868803a,
  0x9d3bf3000008803c02a6e000420800cb9025fc482588e228c00ba05dae801240800139080029502211101cab56abc00ca083bdb5000138800808008ef017ae8805878253800204738a8000a080bfe30004748012080020b03b910803810aaa000b2080146b085434802a080102128ac88806261c59400c0079a440028080265302b68c800e02b1180018334238000601b82c006a13aef801163168c400f608025cd0b3950808e22e1ec001e0cefb8003c0800d2b011580803c0d37e80012080078b0454bc85f6057ec8005a07badc001801d99c000a0809497000c008006081a9d5000ef480420802b33067c50802c10adb8000a08872810000cc803c08034010009e4804281dc380030080118102f568800ca5a7d0004408036af00b9488028432828001a02de6c00c40dc08c00260413b00042030d940058,
  0x3b7bc006ab5837800267acbcc004c080281f002484802010624c00643ca44c00c6285030003c08013ff020ce88002081c055000154805e2e19e800080800a990138e8806408001370a12e0802a49887c0234019ecc01400828213000214807e24390800100a33680062041aec00a6025338011c081fbe5000d4080b80836d7500039081fe080138122bcb4806e042e68003408003a19f43b08032080319f0453a4805e0807133006c908014034f4800904d3998000c0269b0003a08001fd0c182480f808001f3068d94808202b8180078090fd801ca92ad3c00880804aed00b72480ae194838002408042d300b79080060dd52c004a080009d387050801e10000e3092e0c805a08069c1002fe08082080013904218c813293ad280002080fceb00013480a8081f0a300008c801228b28000640800565055248801a0802ff50014fc8036,
  0x5555e8007e080685d000e1c808a0591180030080a1ed0008e8803004c788002a0807fcd002bd480320801c8b03ed50807607f58400542e9bb4003e16d72002346f4f5802c2cc084c001e0800683003fa8807e08131710001a48014b5c804005806ed3c018c031dac001e08ba889000090802c0801b7f006de8802a0c92fc0052143d0000086fde7000640803b030007f8800c0800e2f08c97080241fb9a8003e08052a501974480969381e00018080ca7f000d30803a11c52c00a881225c000c081075d000354800808008330a166c801236d06001080802c0f03803081c215e63c02f422de6c000c080457f00a924801694902000bc200b480046072f9c002a1ba518028a0892731000094805a58a800001c081bc5f001338802604bd04011808151cd001ca4800686f1c000602884800062,
  0x803d7904f6548006019f1000184f3c4000120800d55001cac802267a20800380949125000028800a77c70c002a080013d0804008032080a9930007fc8028089d75700002481020801d6300aed881da0c8acc026a08130eb004140845c08046790101e880de416f04002a5e1a1800144ac710002408b4e1d00006880240805fe7020d40803c2e32f8000410000531491c08014206648001601a5a400140802ec300fb2c80a20800a1f003100806c080047f008ea88046081d50f001824801453de8c009409f834001846aa0c001a19f288000c0804d29000b9080ac6d7778001208023c508e134804a080038f004b40802e11ad8c015203a7c0033008077f90027a0845c8ccaf8000a039fe4005008041ef011c7480542021cc003a3a8588000c1e63c0000808014e7010030807808281cb0001c080600800aa9111800804608004bd003654801e,
  0x80114706d15c808245dc08001208001cf080061f00936d002c09c484002e0800f6721cc30804a345934003c080099b9b705c80d80218cc004008073930008648042083d0fd0002d086d40800f7f00717881e40800281c80c408002080266500874c80100802bf90014648002be616800461ac0940014db1ffc003404629c008647a0100022048324002029da94000639a8a000540e8e38002401a27000220d0ecc001808010f30117cc80320884d80028a659a800b03986d800044325a0000e08000fb3f106480160800f47127c6881a00919d801660295d4012805e654061c18bed4000e026ee8006a09f593100000c801805967c003c080035b0329048032080025980e86880120800071244b04801827b614000aa585e00012080044f034c44802608000c50974f0800408031a9002d4880ce0803599000c1c8048,
  0x8040a900ca8c804e205cb0005a0802da1007a9482166733500036bc6d840002080015b00b3608036d057fc0036957548007808004a322e148809a2b53fc000208006a3015f20801c1ede780032082975f000914806c0801b3100503c8238080962f00351c81f408019a9016b7480360800cb50300c8803008002d7044ae8800a0800c0791d124800c08008ef0ae0fc8006059c700018039960000c0804d9b0003d8800e40c684000c0313e4002a1286c00034081f73f000df8813e21318c00380801efd00214c808874148c039e080017b0573a080b81006b001520800083080034706d925000c0826a970001c4804e01e6e8006c080002b0c0f8080040d684800561efc1c0076c641a0028208010fd2a939c8066c014100014080673701451880280d38180002078e5c001208ff3000420803edb0055e48054174f04001e0890331000038801e,
  0x830305000474803c0acc74002c029d5c000a0212d00036080051101b354801e526d28009008043270017288050c03ab800647c32000056121fdc002e05821800080d3d1802b20800b9b00a274817208000610e78a0848008006110571e080181ece1000381d0f000042080230b000d34801c643b840042080007108004ff038941002608009ad0186f48010080c019001164800c080568d00b07c800208058f1006bd88060081a07b001e0880e8150798010824bf880044080263b014b108012086e1410000648022080b15b005e9880d802eba8002c080014b00f620805a08000710f877c80122d55b8005202fd8400a4b5cb5c0066100003d0c58f0800408004bdb68368801a0942d77000014801289b730000a118c2c01040dec7c0010080080f0329dc805a08011a500dec084a033778000540800dab2a9638801e075d4c001c0a8ad4000c,
  0x20b32c00860800329023e00800607d8fc02ca08014751128e0802402d758007c0800a81009ea080fe2ce45c04000816ceb001adc80ec080472900855480344310340014080403f0095ec80360800265026db0803c0ec46800100803a15001158804402f7d000400878c55000030804e0ec34c000e08074b900035880046acb30013a0c839c001c080010f85ee7c802c021134000a08423950001f8801209783c001a076280000a019be4006008003c708e11c808608007e131f660807c08018b3094f3880440803e006100800a9f231300821808033470030d080182387600010067080001e08041cb02c94c807a928e70004602295c000208005f37dcd40801e0879265000034802ed927c8001a0801639012b2c80a8081b99b0004dc801e080011b67cc288030080059f009358801e08009770019b48022084f5070000488024080025f8d32408090546c600006,
  0x8118b500095c800a08001af080022d017479008c08025cf03fd708030336710005e08024cb003c0c806e02d30800240802659001e50802208014a1256d3480440802add007664807e08237f7001058814a9610640078ab4c4c003608026cb073f188010031db8000c0800257abcfc08054085b7990000d8809029e7b8009208000a303f24480760800b4790b808801e080298700e214805036bb9c004e080aee500131080220800133020a24800608005570122a081260801cb701130483c606d8a801d0080862100069881300800d011cf068801e080181300a0a48024080c65500015c800e0801b410029a8800630583c002808009ef00771c800608035dd03f0c080660802c090016ec80060457f800aa01b37c006a080034701ee408014080175d0841d88006080431f0009ec803c081704002208003d10ac0b0809076f7d0009c080312d074bc880901ba908001e21756c00240474cc000e08000e308003cb0181590016,
  0x483154001e0800223248a88801c5565c0010e269a8401465052c800a008dfc5100001880902399b8019e081569500186c80020801c7304d998801008099af000348801e6192fc005c1ec7f40006082af970001e8808e082ca0500012c80080800287079a3c81a408013ff0ace748036603b38001008011450017288056080349701e31c81180821e4d00039c80800800dd51b647c8012085f84f00002880a008000c1018a388078080336b0313f88186080b0cb001a0480f025f4f403b4081d07700069c8038033dcc000a3067b0002c18491800220805c5100d55480200804db300d57480400800277041f7c8032080108701313080224dcff4011601d5600048061130001e20bb5c0030080010f080083f0130c500364feec8004c080009506c1b081d00fde5000b80800089023a608104081ff010002d88474780070007c0805eb701195880480802f290096a88006081d2790003848020,
  0x8000b541647c800408149b10015b480563e3750002e0809e17000bf481c40800e1d014b64806ad2b1d80092080bab5005aa4806c0800acf011dd48094080152929bddc80da7a0a4000102a6360003805ee70002241c43c0054023ebc01fe8745480308a39dd800180803f8b0017788006080dfb5000ea4801c18aaf4000c0278c4002c080241706c79480de080b5730001b88012082d5890007fc802808856a300011480d806243c006274c1700078080bb69003a408094165be80008066f68002208017b910209c80300852c7b00012c803e0432e801027190e4003c97601c01cc0800a1300fec48062080a6c100187080ca080eb070007bc80a808327e30002dc80360800bf57f71c0805608053fb0002ec83600f60bc003c0803419026aec800a085e3270001f8805009ceddf0000088048dadc58004008020690812e8800c08006fb16350080a8080009da7a1b0803e,
  0x3cd248000c07a3a0000e08002f90800449004d55007c0c5d24001408596830001248028082d059000a5c80cc335544002a035c88003c080001f08002dd1de531005a082b1e30009e480140801279002254810ec5b9780036082c117000364802e0800b2d79c3b080180bd540000e080ab9d00269c801c08205750004ec80d2c3bbf8017007d19801ce08008bf0039bc804608041110003c08044080cd6700033882d40829fab000330804801e300003c0800c77079578801e0305f40008080085901d2b4801008003130074dc805c08005e7016954800a089df000444c2938000a0800a6f496e9c8002115b70005e144d74018004469400060800a31002dd880bc0801d7b00e5908154082043d000fd8829650a34400be0215a00018080003b5a8c10800e05f9d4000608e948001804a64800280666a800260800f67007a44817e1e84000012080006708000f11dde7d002c,
  0x1fb58005e080f421003f24804e080029500f720810a08000df011d7c81f80de93406dc0e2b9c0074080206900136c800a0d4358000e0854b510000a480482963b4002808038c90029f480024c0898004c08021fb07203080380804ce700bda0801810ea10000c1ec1e8005207effc0012080bb91001d10801e121ca40054080139d01fe9c804e2658f000300801b41007e90803608004eb068c1c80320800dab006aa080903886c00070080083f1d60a0803061ba800074a440b800040830ddf000150800e6aadbc002e08033d301cba8802c16de40002a08a4fa700002c81cc08003f5004824801a08018490de3a080900800b6f00278080120b314407181e73bc004a2eba18001e043e1c004605c370001261ec84000e083330003a0800c2f0914f480060399300020045dd000c669ce14000431c7f40042,
  0x19b780012918e1c00440a7b64015a080e4190004c880d82386380008080112d0418b8800c08323870007d080180805ced0028c0809418e238009c080012504602080fe08013f30201c4801e08009eb2a4ad880281c9cf800480f1bd80096080071f0048cc815e080063d0d612080e40808425003b68802e080006108003fd039b9500320427b801860cb7ec006008005cf1bcdcc801e79e1700078387c2000787f583000889b65e000bc0805e0d000878813004efa8003c02ccd0000c08773bd00004880a4a81030002e02795400720800a8b0022508138080121d01fe00822a08002931984cc80f0059b0400400802eb10006e48018080d2fb0003248020054b0c016c080040f0748148006080129712ac0880180296e80066082c68100012c8014080016100dd2c804818fdac0010047a9c00240803c71005ff4803c080076d06d53c801408036af0073c48042,
  0x800b29021d2c8080da90ec01d840662c00aaaa1e000210081321f001b2080ae3cce14013808009f72d81d48064116364009e081b9730001f0802808032e90039c0805a093874f00000c80b00803f0b00274480062349a0004002bce0004a083b19500052c816608004b109b6408014080017f00cf0880fc0868a00010080007f138780802a0801b550ab7d480203bd46400dc9b3ff4004208009a30049b08258044400002c08062db001c2881849daee0001e0800bdd3663fc840e1ccf68007a086d2a10000648012080890b0013308018a8710000d006306000c812abb000340802051002b68802609491c001803afc4002435677c001208002aba5248080480810213000d708016022494003208004cd045860802a0803925000cec80182f9f44000605bc90001208005c91cbba4802e144c30001a080900d00068c80060801e2504fab08034,
  0xac3ac01800817eaf0000a48196080b8850015d881b802c9d8002a946cf4008208002ab3773a0800e11962c006015467c000a0803a1f007cb0800e08000670800101088f1d406c080e5370004dc801c080adff00029480660800b5d0185288006265f44000609f8a0003608b988b000024803816522c00220800175080031d0339c100480800ad90ac17080800498d000040801003013458809602e50c005c019cac008a04d1b00100080015d01dbb082fc0805c4d000dd8835e08002dd00caec805001da94019808a7ce300002c803a08019970073c8802c04756000123c55fc0012080038f0474c8800a08109c006601f9f8000c340aa0004a02c2c4000c0840b1f00008c801c080027700d1ac80380324ac000a0805441002a18803c080364f0285c0801808001b108003130263d1003e0801c4f018a9c80640807f150164f4806e080127343de108034031ed800c608002ef02af6c803c,
  0x811bc700162c80da0801183009970834805f78000c6080077900a5ec80340803ca700486c802c0234dc006466a7dc00502a25e40010081f75d000a14803c0804be300e3948018081a8b7001bb4801a080b477001bd080be080002508000610ee50d0036061f6800080801a7b000b0880061a12e4000c080028100a7e48058954834007e0bc7a8005008078a10028e8800a080020b08002e30566f5003802e75c003405cbec03c0080875b00039c80ba08cc8802e801c69800a2380de4000608007270334c8806c08146cf0010b08002039b5c00400800b03004b54802c0816361002b6c801e12adf8000c3dd060004808014450eaa70801c08000610c9d38802c0800f075149c0803008014990017e08042080f47500205c808408013d52aadb4801e0800097052828800c080089f029800809c080061f0ebbe8802804f428004a08053ef000c1480161be688004a1044040496420e580092,
  0x2086fc002e080510b001020801802e2900002080d0bd000bd4806a080009d0196688068084545d00005880280804369004338807403cf500004024738000e081b9bb000184804c080d23b0002dc80aa080eabb001f008040080314300108080240800d3f00b9888042080015d48597c80660c94080060ba5d7804be07a03c013e086362b000050811808000130800095c9180101ca0a6664000c157ffc002a0801e2f198400811e08006070146dc801808061e100b1cc800c0842fe300011480446b06140024a5d4740016080021d0fd9808036089385900009c800804aa8c002a031810000608002b301ce448028080007108003b90491c5003c08001b7029b44804e0804d8300e040801e08001070333fc800e0801a051743e8801c080006710a310803e08002bd00697c8030080157d007ae4803c0800f9505af14807c080150b048bdc808c08009d90c31e4805806a8e401820806a7b000448820aab809c001c084919b0002dc8144,
  0x1b0f40010083cc9b0000b48062131f9003702b93b001740800043080010f04f30900300f9d98000208002570e13ac801e0800053082708803c080022d3e6930801218a93c002e0812af900033080261c5fec017e049a5802ccb13b9001480feee000740ccb1800180812aff0000f8805243a544005a08000c101e0f0805406ee9800440800119016dc080a0080738100030080380cfaf0002e02d69c009008017a5053bbc803e41e3a8000408081430029d0800803518000b40800755003b78806a66ff9c02a010faf400080bd2ce900000480182441e4001e057a88000c08002570065f080041784e80006363b7c0014080012501847c80820805a7700273082c408001cd07f308849a093a5c7000014800c08085a5015a9c803a5b60f8000c0843f4b000150805008012d1018230801e08ff3c0006a1eb5800340800151080019111d7810002,
  0x80978700e86880420800a7b6c167480363e308800200241a8002801dbc8002a39459c008a790a400008080006d080025f198551000a0800329063d748054087df530001448012080008908002571f95f1000e39ae34005e08002cf0229c8803202d40c004c391fbc006008001c1b989bc800c04323c00440801bd901285480460339f00084080285b002718808a0800eb72dfb7c80687d6524037008020b103068481e612c078013a084403500014c806c139f3c000a05d348001208005db03f084803205dbb000162acfcc001a4f51d000780803a4b0041c08078334790008e0801d4b16119c80188199240168308ab40158081395d00094480545c19c4004e08090c10008c0800a32940c00aa08004450071988046080ab05008994802a08001eb08003b302f809001208010e70b6724800e032468004608014d5002cac804208003e5029bf8800822aeb80042,
  0x81b8770004688054080147500ab00810430f02800ee1ed14c0116051e90049c08002a16b200880180802b3d0b8ba881220578cc0016040068001808d5865000018801e095e58100000c8002080a0ab004948800a08000c708001330ba055004a4800002c44d38c01e08012970a867c80240263a400a25b5c68008e08003f1021e3480601adeac00500801ebb00132480120b0290f000008807808002ab00dfd8801608aa59d00003c800e08002ef02e96080820f43740146894ef006120d5e3c0144080132701c34c80be08019b1011958806608003b307982480360809e3b0025b0803c08f4f6300001880543800003c68ed0c032299f0c000434c0a400020ae76000640258d8004e08001f70e049c80061060b0001810f5c0002021620000100801619001860802a2e8594003802323c000c02330c002808003f5005ba4807a200240003a0804c0d0377948012,
  0x42d38800dc0807e79001f8081aa2c697c001a16c0d800d0922248002a081e97f0014648002080ed79000200801e2bd05c001208b6c350000a0801808000c703b4d0800408347170005888032083b7830004948036080207d0019488012080061700c90480127837d000a28848840016080037301206080240801f4b0087a8802001c6d8007801b6e80054b2b7c0008a0299a40046080496d0022e080260800295009de4804602acd8012e0695fc04c2080151f01f97881bc0801537000e308178080001708003972c4c0100440805527002458801e0890a400220802203003108804e03fe1c002608005110042b0805e0984e4002a080163d2f1f0080a408f3f8002808002bd360918802a39c63c00181e110400380802077019154801208ad30002808000df01da00800e080232f00de74800c3f341c000a080232901c398803c08026590f5f4080c608160c9001a4c8006,
  0x8170e7000330802c0800359080058f0086a900280801b25000a68804208018d702459480060800871005e38802a0492cc005a08000a302b290802a6639cc00420800f0d174a08805a08005d50196a4803c02691c00085b88240042086fb270000388054192f70001e03841c002e080782500121880ce06683c006408000d305ca6cc026080352d000ff881a408022630884808294080a351003a88807808001c9016fe8800408001f701a6a08006080074f0fa254801495d35c00160d980000260df9b4004055d754002a08008cb22b720801808019fd01599080ce02f9e4024074d934000c0805945000494800a16bb28003008005ad29452880480802e37000e58802408003a1358290809637c6bc007a08008bf3f0a708018041f20001cc4ea68001208002ef0276b480a808021b5000954814c080251300062c80640803c6500074480621589b00006047c3c015a0804423000ff0838c,
  0x80187f004ba8805a766044002a08000ad02700080240801bef115c3880180818587000228801a0b3f7401440c2114500000480128d4c88000a1191b4008c0802135001264805208002bd005ec880bc26696003be08d1b1300003c809807febc03540c395c009008e1db500002c80a202cd5800160801fb500456c804e08017330394e08012080363506546c800c379bb40036080016f6254e8802c0800c73002e608088046bf00054080013708003050187090002094e139000014803a086d93d000150804210deec00120266e8000c085d2290001b0800801c2e00006049ea4007e0802479005558816299b0cc0036080f23b0001888042080007f080026503ed5d0088038a840018081097f001a4c80020800407010d608672080f971002abc803a0824e9500028880480800edb0352c880e48f2170005008622d30000b08040080006708001c1232a71000c035298003808060f5019e3880720806ff1002974800a,
  0x8355f300012083483ab870001410dd380088314628000c0b4000002ad7603405a2a9e6980022080625f01b03c8092082f90b000100801c146b9800320850be100005c803a080560b012cf080080919a00024080139f267cb880600806ebd01a248808e080fbe90010148050da84a400060a6c30002e13d19c00144ca8dc00101ba0bc003608000290c060080c83f64100072080bafd00025c803408000c716a79c800e0800175355d98800a1d18dc000823a8e4007e0809037000ec8804602b29c030ca61964011a08073ab002490808c080619d0004d8804856fcd800300719f800460802e19000a14806808007f700205c8078b3d50c0382080067f05e6f8802001a348001808001af2152d880ae6aa7c4001e03a2d000840825c81000838802e08004c79f31d4804809cf6c001a0b1ad8001e0a574c0022,
  0x8783b300003c8108080018d84447c80120800c07067b00804202070c000639def0008008011470012108048787a6000180800aed2360f0804607a304014001ba3401320800fa71c75c0801c2a38b8009e080813b00454c80e8080061f00269480ce0802db300dc60820408011830031b8821027b7b8001e08082310004fc80102bec54008430c564004e12aa88005608006b900264480066dc18000462d8c6400780805b250123cc805a081ae270002d0802c0804603001ca8804c50bc20000c08001150110e8804e0800d55026994823c032a7401980820ab3000cbc805208000e91a9a60802a08d866d00002480120a96f8003808000e3080011b02fe490028080b4f70001388014200e00000a08002650186cc800c11a774000809588400220800469008b8080300800a61d66aa0801e1e369c000e0f8428008a0cada400be080042d009bb880ec0800287165d608040,
  0x2c1d5c004e06f0d8000ebcaff400ba08190250017f8801e24e5340016080001308000bf1784a1003c08006fb029658800e080ce8f005bac80640804fff016c2c851808000f101a0d481d80800a67169a048048080483d0016ec8002211e50009008922810000b080100bf7f00008753200001244f0840046080013d1176f0804e03837c00240800c770402e4805040c154001803c674002e080003b08003d11611c1001841e230002a03a9bc000cba3dd4000886be7400ea085d5170001c0803c080065500da68804e01e5fc00c62d9ce0010801d87002d00800949008230800675083c04560800ce50061588102054a7c00040804ed101a5d480300a3b9c004e08002e70247b0800608006a199c504801e0800209015c188018080683b019f68806805f428002808186d9001a28801a0845cf1000094808e080bab5001c988018080003b080013d04c3f900ba08002770bbddc8078,
  0x802c870701f8802201a3dc006608039e501c5a880aa0ecf5c02200816b0d000fcc81b80a81f4013608062510082f880a2081943b0006cc800808058f900cd94805e0801393005fe8808a08011390a599c803e080789501179880340800511086430807e08018d11d54ac80625fe430003ca81ce8002409cb50000601d11400280804ded0024cc81b00874dbb0000e48074414dc400240800527007ec480420851cb90000a0816008013d50015608002097f4c003a080bfe1000138800c08000e50146d08114080041b0cd2a8801208000619ba1ec802aae9930003c12b4480086453cf4010c0806d7b0073d4817c97554401d828b264014608000c1052b20807267289c00f62bbfb001ea278ae4002a23e488002408004fd013b60801404d4f8004c04572000080803be10192508076026d54002c026a94001808002a500568c800429d87c0030,
  0xfeda800b4080059300483080aa0811eff00049c83700801d390053ac802a0801aab049de88012086009d00003c802c50923c001c08025190d91f480980912d1500003480183ccf74000608003df08003fd00795900360837f0d00007c800623dd10004c08000e5080038b0133f900c00800fb500e238805c192ec000460f4c740038080210d005ec4808a0802c3901f510809a08011a70116dc804401f2ac00360280b80018125978001009ee3802b2080713300689482ea0815f3d000280818428fab800780884d8b0000d8804816fa58000e0820ed900007c801e0802f11066c20803c0879fe700008880540816f510017808016bea2bc003e2f9b480046080165501392c804e2274f0005a085f5c00d20800ce3023f28803e76648c00420ca6b801620819b7900025c801008025bd0023f4811008018e504d0e4800a077c40001e080008b4ca8ec802005245c00ee03f3180008,
  0x8100b10000f8800a1d079c0024080fa5b001b6c8054156a14000608002815ce24880980800ae710fbb8804c086f6890000308042080035b17c5748086b9c920007e41d284006a1d8e90003608038410009e48006080c3e900043880480ef6e8004208001150b837480f20800f6706f0e081300800b030e244080320803581008e24803c080025f7ca4bc805e08016ed10fcc8806608005b30c5cc4806208000a30c0218810608003f508111482f60e4e6000825103e400b018358c00100802203111d2c805427ad0400720800db70203d0815e08061b501a3e48018938aec00060804bcb003788801008002a5081408801e0803dc900471c801a1876a800a20502b4029a08005b30242b080f4080154900dff880146e0d80003001d7e0000a080009d04dbd4808408008bd002e74806007599c0042080bcff0027c080185a82b0002a080398b00a6a4803c7bfb4c003e08005cf0029488058,
  0x8000df0394748002080a4f300027880100800035c3f5288050496c180090080bfdd004648802405d7a000ca080019908001a50e432500501a1d1c0096080363b0085408010080024b00d0e0802c0804307013eb880429ca88c01560800e3b002698863a080275f00c5dc809601b018003c7452000050389560000a18a50c008a08f9b8001a75215c004008036e3004c4480560b5265700000880ae08000fb55afe4801e080e73d000bc0800a0457ec006c0825ec50000b4801e08002f90316c88012589b6c007e0803d91001c08801a021d54003a0801981107d30800c7567c800122e3fa400540802659017f04803e2c33b0002208011e701d4b4805c19de6c00160816c03000d08800c08021b5014d9080b00800b57001bd081181cb060003c080040911afa880320812be3000eec8022080006702730082d60803f0d00120c8080081c1170006bc8168083cc250005448252adbea0000c,
  0x887f3b0000288016080026503399c80e60807051000250804c0800fef029da880ae08b0bc002a080024b080048100f469000808008270027688078057ab80208080075108c2688038080010708001df149349002a0802a5505df5c8022020010006e0b743401300509dc00d80800d550d37c48306023ec801f4413ab00040080001f3e613080060800d6905cc0480244d54c4002c5cd6ac000c08062dd00166c800c39e2f4006008008e901334c80160801a2100b388800e09a84c00420803853005ac8802813e408002a0487d40012080026506360081383cdad000060801d1b004314803e0802f4502ee2880480807a2300e6a880d8093628004670cfa4058e023be0020abe5bdc0014085083d00003480348c4714001e7923c0003c02d5b8001a0230b40018360b6c00121b04c000289a26f000841be8f8000808001331234e88046,
  0x800e5d00235880020801c5504d94480046c2ed400500801ddb0018bc804c080509f00081c801a01d8300054123ad800043244e0003e08016a912532c8064080052f1f51bc804a0d125800060217b40070080010d0a10948020080163300c4c4804c08dbcbf00003c80320800ceb00bc208022848cdc012004c10401be3568a00004080033d07fe4880f0456af800260803c710041148018080227500dbd4802e2a17a00030080194900c000805c02d0c800d608021590011ac8158093c0400060894a0002895313000c2022724003c0c121c011eca03f8003c080062f72c0608018080018501a5b0807a08085f9001c0c80ca05cbf8005633597403240b6c4400ac919d34007808332d700087c80320800185141db8801e0800a7502347c80120811489004bb8803a0805077003e94804e03f888002018f8a800160928440062,
  0x801885068478803e73477c00aec5b21000300801acf002bd080240837a210000f88010080068300b3b880120899d9300002480562f1ad8004c0800bfb009a2081e801c510003c0800089028628858008018711d9ef880140800c7700433080300af4f0001e06b93c000a0831a570000c0808408003b327dd2880080800d21445888802a0802d6101fd7480040801a0300cbc4801208000a30cc978804402ed60007c08010b10891d8801ad2634c00cc2d10b4001c3b95740012304080007a080040f01a26c80e80800209144dd4803c18963c001801c52400020814699001450801c038058005408013eb0019b0802608009fd002f44803a0c98d0006097bb1000d8100000d8304008030252c6000680801741034510806608062270062cc8036080b1f1004f288022080543b008ea48080080130700841c815603c148001e08012cd000ca486d6080177706a5c08012083ac6300003c802a,
  0x6087b801ce080137b00d574811408016450011d48192028fa00126d25134002e0800017137ec880020802203001264801c08002e3024a2c801e08000c5a4754080a8091019b000030802a0800b575d116481881eeaac01020800065080011b615aa900220882e2f000024801201aca0007e2c5ddc001a08002ef5dfc7080400835a3b0001b0806008076c30021f08018080005308000ef12030100180308d0007e08c279700006c80b64f95e801f20853e1f00014c811808002ab00d3748182080133702bb50801008006ad0cdf50801808000a3080025f01a7010024020418006c2159a000f203ceec003002903c004608009e3077eb0802c0803703029e18803408006411ec45082227b6ccc018e080cd3d0001f0807e0804a230123dc811e28e3a8004a027d840028080035f0d58c48026020348011808055f300076880300f48a8006210aa5c001e1b4088004006706801b008009230040688018,
  0x8012bf009b4c80440969ec007829296c0012080092b00bee880160802beb0182f482c408002d705255481220860f0100007082aa0f0bf4002a080011503160880200803d73002f78805a0806cc700061c809492c2a400380a522c000cc9ea64000c080585d008294800a120f780062027f74001c088e6a900002480380808d0b00081480421f2f98000a1eca440036078048008c127db000240801b6500f0288070080051b0917888188080303700bd5880b408b787b0000b082ca18a3240250080491901a2d4801808001df08002a1024ccd00080804e3500f644801608031910008d080d8080025905172080b608032e900d3e48042080f941001c10800c08087bb00ae8880280801c810124f880180825fcf0006a8801408611bd0000d08040d48d1000542ccc880024028ec00066080792b008f34801205c7300060080acbd000510800e05ae8c006a082b1f50004e0803603b6f400b6,
  0x802ec3026270800c43dea80046080d92500039c8042080159b09d96880ae1d0c340032080238f0b120880f475402002460803821000474813a087b20027a0806ddb0005c482ca32e908000c02e140000e01c2ac003691eef8002e18c6b4002a0800e5900bdd880181b991800e008108ad000178802801f218004a8d5744000a08040b10431a08044081523300020880780954e80022c1092c00060800f4f144768802c081715f001f00803016d2a0001c59cec8006e0802e33025634807210478800120347cc0070080a7d1002e748132080002b08001cd8c6041020c32d8f803000538e8010224b24c006c080026b36c50c802e08003f50b913080420803aa903483c8030029454000e0d4a1000ca05fcc40018080538f006b4c81380800923b3c25c808a1ee11801080801b3b000f1880200801f010055b8801c08032a700c060801e,
  0x399ec8001e080008b080017f01a145000a2d6888005003a9a8000a08001b7040d948054080033d004d348008080018d1d4c7480b2080002f08001af07bc7900c89fcb08001c083228100012080560c302e900000480604ac73400be080055d1ca0e8803208016eb00934480700ab8e3b00000c8060515bd400f20801885004c90808a0339ec00d608010af0080d0805c08002a500b2d880587e83e8000c02fe5000140801307002b78802408003370636a0808a041d7c001050f634005608038570011808046080003d08000650d8415023a0800655008e80804a08988c700001c82028b9788013a06731c015a246540005aae4c74000e72d130012c08011c50151b8828c0804f85002b8080142a9a28003a02d144001a08000fb044690800a3a997400189a0d3400120800565002f58801408005fb00262080a80800665019d508006080541301993c8036706a380024080975d003c108030,
  0x4a661c00a80801f910fb55c8008080163900ac6c80360804261002bd0801e42d62400360801951074438807c080014b08001bb040e91001a8f5964000c06386c002a08021a1113b30810c01dbc801520c523c01da1289200382087426900003c80da0801db7007a38813854788800223193d4001a08002570814c0800a080002908001bb24bdb500260800773034de0802208023ad00adf4801e01c8600134080036d0079b8803410b570001208019491ad2f4804808010910010d4803e0993a000280542700062035f9c000a09052810000188038927578004c15735000c602841c008408018431c8abc83920be5b800100c0228000e080059500386c800c090509700001480040806f11000444803808003b90090ec80220814d370005b880bc080093505275080a208213850000a480360805cc3005e40838e0228b40032a63940004c06ebc80006cfed2400aa,
  0x3ccdd000105ca570004808022bd0030c080840a5e28002a16913401a4031014035c70ecc4003c0807e4300335c800448d9d400560829e2100017880224a7abc0014080280300083c804608000bf080038f069cc1002c080025700e438803c3861d00012047c84000c68492c0132080033b047c9080fc8c1158001c08003a100fc608060080006508000838f2261001a30307c003615afc000dc0801511007758806815cf6800220800cb90024e48060080122900be2c80020803e4100221080283f20a0006c08ae28002a08001a527a61480442648bc002a080004f0800071405359009406dc50008c0800c7700428881cc080621700630081e60364ec026a020520011429a73800480801c190061f8802a0800cf7145d1c803008155c30003fc80080499c4000c080032920e504803a087ba51000048801a5b1c2c001e15f058000608001c94971f48040,
  0x804be3002a8c83d00f972c00a2080008908002b30be981000c08064db002a48806c08004550038108008080214f00b1808012090e02b00003480700800d1f0cf33c80c6028bf000903131d00192b466fc0158424c9c00dec9c5c00018065410005e08066610003b4800e08333910007788016080107b031a7c8014081a4dd001544804c0800edb12c7bc803c08122c90015cc80440973f4001008031f7015b648038214814007822699c0130080252708fd6c804a02c87804c60803cf10007448014080045d010acc80220803e6500a1a080120b3004004e092d60003c7a4b58009608008c301154480bc02a25c012c12d15c00160800641002580802a080517100467480440810e8b00139c803603a0a8003cb455c0013c08001df0451c88054080c7570002a080263c2dac0058080020906b274815c135a4400a2080064d229098800e0801607078a9c8030b199ec001e,
  0x83a9a90005e0802440b39800165cf5a400060800043080043f036c6100e6087a221000194803c0be43c000409ed24001a080cad900022080180253d0006a03039c0050080c2050039f4806a080035b09694880380800191009088809436027000140805f95008108809a08129d30007d480c60800ad9010ba880bc056410007008007c35cb110804808056b1003600812e1cb5e40042daaf20006c353278026e0800551011b5c80f28dbae8002a0802f4b004694808209ef1000140801d6302f2a8801e0800ed5023b0c809a0b458800203fc938010207c95400c4080057733888c802408008cb0c7f748072239d60015c080035f50cfe880f8080051701f3d88028080085d080085f002059001408000290f9380800a08009fd03c30c80620802303027c5880340804a570378c0803c0800e7533be6880684e6fe8000a08a654004206fea000d40800cf10d7978800c08001072da120801e,
  0x1cbbc00060288e800340800b5d00f9908014030218001c080009d080042d028d7100027b982c001608018b3015000800e1f411c000a08000650562b0811a08114f50005dc805a08000bf08000fb074929006e080c4cf0089e48126868b4002a4080202d00fd9880a208016cf01f9a4801e08132f1000138808a3277ec006c01eedc0264080033d009b64802a080a87d00021080201fd75000540814539003148800a04ef2400200800a1300abf48072831d90010208005090ebbd48168131dc4001c0808af1003cb4800208009a9002a408210080101f0424a080284f6050013e0d9fd400ae5b4b380006100003d050a0c80b00bbdfb50000048022219c78001408f76df000020801e080f8f900085480d2080594d014bc0806a0249cc003203e93800060824f3d0000dc803027fe2400642dd6bc0038080299b01586c829e1ee41802703b3c28003e08032750007948036,
  0x25c48000602ca04002202e5a80054080003508000a30c7e01008408006f7262158803802451800460800175080033b04fefd00200ad5dc0066919d50004e0529b40190080283f02e77c86741ede2c0018485b6400040ce79c006007e51c000c01d31c00540802a9d01068c800808016f71f8ff4805808008db0dc5b48018086158900027c802c08018850f316c809a65bba800120800565060d74802a0802a1308f820801e0800c6d001794800c0805e2700170480441754a400c60800af1006ab880180488d8004c025e9000c20cae0030000048012cdcfd80030024ba8000c08052430281f080301e32f000b801b18003441903e8014208001df56c07c800206205000545ea0a8000a080151f0033b4800c080062b3ff174814a0801ea11330f8806c08021e90cb5b08056080035b00448c8300093dbbd00001c80ac08004690ac7ac800608030fd010fe0800e,
  0x800fd1013698800608df04b00002480a808001bb166a64805c080f60b001d44803c039154004608002930bd390801e080013d361cec8168691a9400541f3c1400181e2a9c00e61a9800016608006a15a1b6c800ea9796805a4080037300c690813a08099e50017e480703bb47c0006080010702193080028434840064080064113b24c80302f4fcc004401d8cc004608003135cdf3080360804d27002ed4808a080075700be5080686c8ba0004098dae00036228ce4001a08b29f7000040803c080c8cf000508802a08028750329ec80724d88b0003c0803b59064c88815a08000b36af89c8456080010f227fb880e632c9a400a80804c0d01819c820808dda4005408131a100024c8062080001f08000832292a10048d348f0002a153d8400100803aa506aa7c803e0942e0b00002080125ea54c002208006b9546a38800e0806949000274801824aa44008808004270041ac8032,
  0x9cea000187454d00008d19c20001c0840bd10000788008086ff8f0000388006ce8ea400061e2a8000701297e0003013f74000501a0fe0005a4ba06401e4080f6050000fc819a0802b6f0b37b0825ccf9b28001a08060f5006884833a08073c90039308026080025700f94480b8c9834c001e15be98000608029bf05af548014141ae4000c29002c002a08079690017d88028392a18015608025130049a480060800959004470803e08000830753f4c02a191ce0005e0802c870050ac801a080bf710011b080be08007bb0466ec80380811d110001cc804e01fef800e22720ac0392080080f2ee2c083180809ba7006950801e0806b59000604807001c134001e08002ef00b17880200b76e80030080164f002f4880160801e0b04db7480da0a413800d001de980032082e3ed0001cc80340803edb00509480080806f17003a34802a087941d0000688010,
  0x80003b080007108beb1002a06692c00280d7eec00c2080107b1b6e78801c0e4f900020053270000a463fbc001208182b100073880801e8368004859b828000c0804b6502eed0801808184c9001d20804808001fd080035f02b9d100480c7300002808000fb08002a10558f1000608002ab0d98e4803c08007eb214dc48384080059f0f536480fc05391c049e11ee9000fc08136e50000d8800e021464000c080c8ed000dfc80283db60c0008c74be400ba0805171000a1080060800515003afc801808001fd080064101109d00120800aed002dd080120f6194002a0808a6d007df8801c08033a10005a0800801a41000ea0802afb001b0480881ef3cc01680800dff3506ac81bc0ffc3c004e0819a2700016880540801a7d0a61a080083e97100042b798bc00660802231023f0081020800fa1002f8c803c080264b00406c807c0800355008724801408074fb000c7c800a080715d0035d080e6080027702636c80b2,
  0x24a18002a5631f400a2cdb70002b631389c02cc080157d002c6c801c23b86c008c0807c69001afc800608079ab000220801605a03c001208a6f00056089c1db00002c801e144338005808008591a9bc8802a0803b1b00219c822e080083f008c58806008001613fd0088014100003d34426080520806c2b00092480020c75b8003c6a5a00004e229ebc02d4080011b08004eb01284d01a00809ded000e7480841325e4004608220df000d68801a2dfbb40052080033525a49080320da2dc00ee080179f00c81080ec058858002203504c0042080119b0de270800808012b9000ee08060069ca0017852a61002520675b4004804ab14002c080269b002bcc804c1dce14004895e53c0122081a771000178838e0801a6b052854803e0801a2f123020803603c5e4000601b42800060800517125d2c808e1b4140000c14ec08002c,
  0x18c69800c4080430000e80f32402f2080059537fbf0811008005ab002d50806404387800140801ab90bde208022514b0c003c080009d22a43c803c069e7c017608083e9014e40805e02ae4c00660801327002d4880440800c25001e70801c10000252344988032277c0c00780800089080011b026ee50046081553f0003488036080062b003dec80140867d3f00003480fa69ae3000540823623000be880c20800511021d4c80fa0800b9914d87080ec1ac5d8028e180904019c08000df05f8ec801a1a5bd0008e157ddc002a0800199013c20805607ec5c009a0a50c002d8083820f000070808e080178d00b904801208000df061ef08020081850000608001cd082d0c809418341400421e11e8003008034bb001728800806fbf800340801169002100802a0801b4f030ce480260801afb000e20804808b5cc100007080106fad10000c08001a506a848806e0301b40012,
  0x38930c00120800eb1404b008018137050000cbee838000616204c00580e38a4000c08000df03b7cc80020802e3f000a60800c0800cf70422c8806408020fb00090080060800f7f05715c806e0800751002918809408025f90023d0845008004a903b6108186081351d000c2480560367d8004208300a100058480ba5691e0001e0805cf900f8fc800c024cbc00161f3020003c1ba458004a0820e5500028c80882f03f402102ea0c4003008001eb2b3eb4800e03a1c8001e1b2edc000642f4a0005a08011a10fbb1c806c27f63401002ecfa4002c08001d309f04480b4377ac4000c18ed7c00180804df900217480d802e25c003c08015c5001d24800a08003f119b9f080080819891000340822608021b30015fc802a08008dd0041a0807a0802f750006dc804e08006cd41fc3080b2080007f01cefc80385baabc01480800aab0486e481563a4a000104,
  0xbd0804002008004ff002c2480120652d8000a07fdc4000e080d315000448806a08019a3002e4480720d84b0015e06886400c6080061f003b38805a0801a690dd75c80220800c5b001470826a0803c1f01fb3c801e0226e000120801d5d00b5a4800808374f900023c805e08008a502ed7080420800a8b00abfc800e44e7f0001005a390003607ef84003e04da3800120807d3f00544480660800bc3006d788244080081500bb508348029700004404f418001005065800360801b2f0d49ac80260802a25019820803c0826fb90007a8803c08010a519a410805a0802ea500079480720812f3100033880280811fe30002b8827011d88800020fd1ec0036668f18001c1c38c0008407549800620807eeb001bc480641113b401865ccca000aa0805a0d0006ec8024080ad3f000eb4811e01fdb8004e08030a9000bc4838a540d9800482389080032,
  0x7a77000010080017b0709e08030080101f1e8280834408007ed00b1688076094c1b900000c801411fa74004651e328008a0817fd100021c80663b5a2800561f867c01a4162f6400042196cc001208001a302e518802c0800ef930a600803a0800481005ed4816a070d38022e080195b001f0c803a08156a700016880360526a4004e025860000208020ff0058c4802e080001748828080080800907002dd08018080013708002410182c1003a08187490000b4804403a9ac00361e797800460802ce3011784800c021864001e08265790000d8806208502401a207bb100084452bc800f028fd88022e0811069005154806208006a1080085d002c19000a09569400325dd2d0006008009ef04237084e608c84c0016080904f0019c8800808009434631a8804c088855b000090801408021730343e8800608003d707b0d4803a082538d0002b880182f13d8006c080003b0410a08012,
  0x8000fb394f2080600806db1014fa0800c080034700f3d8807a19069400780800c8303dd84833a06e5500122080f3fb000b2c81300800d1f059dcc800e3c6e3000420829ef1000644809008c7ab100002c80420800107112558803a20b7ac004201e6f0001a0268b400040cbe5c0024082aca3000264802605ac4000a608000b501e6e4824658a68800020991ac010e08042550003f880100817e43000378800e2de6fc00300ba7fc0016098880006208002e300579480400866395000054800608009e3d07eb080680d43600396080166f004eec825e0802755005df8802a0801b4f00b644805408005c907fd2c80040803001004b2480180649d400201904e400ee080015d00c04880c8080046302d8d88268080952100fcd8800c100003d762ff08032c9f89c001e0800e750340d0803c049228001c08003fb42cf60802a16263c004e080150507e4b080183f21c00020,
  0x80035b087168801208a0457000024803e080bc23008a98804009c408002608120170008cc802e0de720005ad7eadc00500836b7100022c803c081b7cd00014c805254d3500054080005308000ad254539001a080823f00adfc81de08023530f5ce881566d4f3400e6025120052c06e718003c01f110000e0884840018080a855000644804e0e0498002877ddc8001e08001f392eb54805008001330231048046080044331d2b08008111d600024027dd8001e0802e1f017e7c800415b58c002c0aaefc0078080009d080036d01c2f5001e0800dfd0628f080106a3d70008615fea4002402a3c400420803109004b3880c4034350011c0880be5000088814808023b106ef8881ced3a40c00e67cda2000220800a1300f7d4805a080029341bfc88060d29f78002606fc0400061114f00018296ba0012c0800fb554d9e88016088f8ab000084801e,
  0x9b5e4b000014801608002c503280880380261b80036080130d001f94801e113750003c080155f002ba8801208000350a1284805e10225800cc080bdbb0062a084280800833222bb080c6082433700062c801608001f700d698804808005290dab08802419aa00007a7ff5dc0016080c0650007e0806e034dfc001c0c1cd4003008012df01073480c010ffec00120dea08000e0801fbb00120480600b451400160800377035c40803e0801faf00653c80dc08002511a3e1486446317140004080148d000eac810a08016f90055a880460216cc0056db24d000646e01a8006c0800133080015b02d9f100f20809cfd00282480106d077c0012a11168004209bd5400261bda680016080047f003204802408022e100155480960800869003408802008001673bbad8804c08000c708001c1076e61004a031684003a080013700bce8802a0803ba701617c800808033790137a480221cca700024,
  0x800cf106f5fc801c01efb4003c080026b080035f02817d00680419cc0012080813b0001f0805a04603400a26c5f78006c08037c9066f40800601e25400ae0833c95000128803001ac980048080025101f4f881c0080096b004308810803256800800525e800a60801a35000bc48032081337900027880b4023bc0021c0803eef000d78807e0801279182b9c804008013bb0f89048002080266f06c8188004080ab0700cc00803c22b64800600803f65000438801408003f10155e0800a08001b102da14800c01ea74006008008dd00480c8006086c42d000048801abdb88406880653ac0006037c9800203803d80058022578000c253050000c08033fd0006a8809c080055d50b200805a1ced440024020b2c0014ad0bb4000603a750003c080280d063c6880540a3ddd500001080360807d1d000db480b40800d13002054800c0a5884003408c2ae90000848224,
  0x80b269003ff0817608030bf006e2c80428d832000180804d650031f080940800139010d88830e080033b08004c700ed8d00a808035ef00044c825c578f94000e08151550009988022083712d00015c80b611d0380076080030501e0cc801e07653000060899c6100006c80901024d4002409891c016e246ba00014080023935e9588036049e2c00240800fa3034d6c802202ce80004a02e7bc000a092438b000048807a082cc2100013c80d008013eb002064805608116e70007e8811208038990007a480147942cc004e0288700030081869700029080cc08023d50035d880060bf534006408007ed01d43c8074085d58f00012480882785bc000c08a414005608066970038a8804608002932e410c809008002e318f7d485be0802363000c00802415f40800203bf5d8000a080018508006fd00c2c5002008707a7000194801208011452cdd00800a080016f02475c80020865ed300005880240809d970044e08036,
  0x8f1a0002e08018fd0037d4800c02d03c00a80800ac1a6a9c4802a127848008c0801ae3026b1080820800ceb0024cc80540800e9501b9b48024080015bc9e76c808408045310013bc8026200000777dd28800a08078d9004e0c801408051e3006eb4801e04399000360a77ac00ee08003a903265880480801bd10513a88062080bae3001094818408013870dd2d4806c85b054006808000ad08001cf2969b500ba037df0049803974000fa08079ab00635480140264f4007ec30c580076125d84001ab83f8800044dc700002c08a302b000068803408069d3001d4080240801c990eb4888002080a8c1008dec80ba080033d06d78080460bc39400d4080a5df001c34802a1c8e48007608003d7019f8c8014080224b0c592c801c0818e9b0004d480181000011cff6cc80141fc3e4004c08002418178cc8090080dfc300453c8042416328003c080f5f90061208020082b4750000a080fa8cef74004e,
  0xce394000242037d8005605588c0510080125f0429648082080011b0800191010609003013dda8001802c4a8002a080f305000da4800e022738002e0801727001e6c810e16f0b00012080649f00159c80320801349000d8880be16055400a20ac9f800ea43c224001e08000ef05d6a8800c08002bd025440804808008ef04bf9080141e5908001c08016cf03c870800826fe40000c08005b30090888004148da0019a534574004211a7d801b0061108037c08006a301f410828a9d45ac00221bda8800560314b40004626e74008c01c9c400160806647000b40800822b110000625ee4400a002a53400080803a15000434801c080031308cb2c8008070a540016081484f000d20803c081b1010018d8806c15b9100038524b600118064d10019408000c102105880040c5040002608003b30104b4802a,
  0xd13e94001e0800b1504baa8801e0802149004edc802808006110542948006a87b30007808186b30004e0803c08a7d7100001880600800949007ff88048083ade70000d8802a9e9afc001a2e7e30000a08003d1c881c4801808010a300213c8062080023b08007cd00975900660800c9500c8cc804654741000120813ddd00024c801208032cf00c468804e080260f0a1a84800609528000240800377005a78801408009f7002d5080281f4dc0002a0800d8156abf480660eade000ae0801625101e4482d20808909000be083a008012b30030608014080025708003a10146790004080181d001ad080062bee6400360b3d18003cb15f40002a1d3d84008c57c29c002e08cec4100007880440804679000f70800c0801543002878805e08002bd046a9480180bdef4004a05ea48004801ab8800a004cb780032080f82d00081480600801c8d003944806608003c7052dd882d034ec08002439ccb000b8,
  0xf437c00240800e8700a85c80842654ec007e23d6580004033c600032adc02c004208990050000b880282ff448001808001b710b4c88012080569b0003fc80180839a250000548092197bc000581c7430001810c620003c5c2608006208d2fc054a905850013e08004a3003d8c81509067d4003818c65c00120800e2742c3208012b73b6c00780807f310015a480180800b2d1cf43c802208001cf08005b300b3e9000e993134001c08064ab000744804e0473e8003859d0280004080096b0066908018080011b019440804808002a50626d0802c0ac29df0000088046040f14012c06aca4003208000d3023cf0800a08000a7080017b031285002a0d5e58012201adec005a08025730055f0824c6380480052080152b029f048012020c700018130aa0003c09631800d81b7cc802846447b0031804304000ae,
  0x3956c000c232a14000c0802e0d011704803c08025e10338a48018080079d0da55480c408004a91fb18c801e9606d800080918f8004e080a7230004c4804e08112610002f08084125818005408fa400040080039700b1c080cc080376100172881aa05e23c04f8080048b00765c80180873379000024802408024fb00fb04802071b33c000c5cad0400180803229005324810e0820fef0006f880c00809841000208802a0800c7300262480a60801b3b1e6f78807a08134400821000025080009727d351002008001c100a090808a22261c004866e164001c0bfa5400aa080010d0c3dc0803a65e3ec001408a016b00009480460802ccb001f0880960800fa70759fc8036080005303d980800c08015c11490e880080801367000f68807e08008e111b16c818a0804c93001f388480084cfb100004882a84cbf28001808032ad013ca88028160548006e044e34005202ce98000228a9a400c0,
  0x80045d3c73808084051b2800060807255000294802ad2559800260a6c34001808020fb0013ac810c060474001e5ab958002008001bb056f4880b8268cc800500807bc7000b488040080786100e928803c080002508003b30ddd0100060658d400240800a990034d4801208026ef005328804e6f039c0012555d680050080bb090001e8833ad00164013a435c4000960808e690007c482d0080524300814480d80806c5f0015dc80400b50ec00d20801a0503b760801a0800c8914eb5c80a608cfa000aa0815557000244803a0800f4704b46880060802b9702edac80060804021013ec0800808002e734e73080100de0f0001a2e041400a2027f08002e08043b5039f3c80020391e8007c07e9c0006c08005030052c884fe08270e9000b04808c0803d2d01e79481a80800c110cd4dc80060827c05000078809802432800940800d4f0032a0803e0811381002af4803008000b5013f248078,
  0x8002412c61a8801208001df080045500918d00260804e0b01b548809a082af97000c248006083ed4700004880600f20e8008a37848c01320807e47002b50827c0800a490ac21882a808011fb1e0638807208039290020d4802808006d9251d84800c080007f08001cd03bde5000208002e70dee4880840d8710015a080037712c7448020086e3db000044803c825ea400120803b23003d40806408010a50bc68880de0406a400fc08001b7015594804a0764f0000c08e0b0d00002880549fb39000c6216e2c004c0801c3d0028d4807e024b10000620952c00500801619006af4806408000890800097b234dd00c84d7d6c003a021918003808017330017a8801263f4e400c0080715f006e4480301d749c00be1218d801d6227224040e0800083080010f0e9f21009608050ed033694800403254400240818f05002634803e353c7800160e50a40014173c54006a34da00007801b3f00048,
  0x80a699000440803a068f3400a80800419003f8480a20800cb3065c8880f6acc73401860842dc10000c082b8080253d08b350802c0d5d88000c08038470366a0802a3496dc003a080dd5f0039a881a60391c4003a0800de54dc80880320e5b8c0034768f2401820cf66801ae0800e750134c4804a081a5690000988042080b5ed001c548018a2c62c001e08b684300008880a280c65c00420800acf00e420808e0800f7f002e8c8024080094d09e5a480380487640036080c17b0003a0800a0862d710000e4803608009d9746fa080601661a00054080159104c8788024086740f000030821608a763f00009c82240803ec9000dac80a001b6fc0026114f5000181d494000480800161175df083d2080156b000bfc812a3b08f8001e0a60a4006213a51800064f3a8c00a808005d1126c34802405056c000c0803121002f6c8016080102b2720d080080800e3b0206c08034,
  0x80007f118e2480860943645000020802e8290ec004a082be190007f0808a107054005205c4480018080095f011e38805c98783000d6080c8e3001f8c804e081dd5f0006d88006080006d1dfa0c80320800c2518e3d881ae01a79c002008003ad9b779c801e080c4f1001040806628b9a40046bef098006208004070147bc817419354c00fa03da8802ea080008b4255dc802a3b29a0000a38859c001e08005bf1b7bf0800cb89608003c027e40003008006ad00b5e0801e080012500dd7c802c2596dc00640800c5b00587480383c1cac000ac29e80001208005fb2b5ef483b61fa110028c0de288004a24b05c00060800dd50544e88028080afb7000bb8800c1ac970002a04b24c0018034e9c002c2b78cc000c118784003608027b3028c908042545134005a214c48001c0800209196b00801408bb98000c,
  0x8024c500279880724a6f54002803c6fc00063c5d780014080010f312620803a01cfa400f07ebc1c015e080dcbd00257081e608030230007f481b408003d100791480062841f0000c080cd15001ea8805012bf98002808013270d7688807e08766c0002080004f0cb5e880dc0365100008037f4000060812ac10002cc80100802b4f05841c801e6d4b38008a59745c016e05b03801f40806e7500d400806c080040f0089d882aa0a949400320448100040080059f1beaf08054022398000211a3bc004e08004eb39d8b8801c080001f080020b0bc431003c022d58006e1f4f3c0046219f30001e4d547c0032075490001208019a900496c8054902a5c015c0ed0940004500d24006c080094f3379d480c00801b5507aa0c80260800277071b4084360820f93000c6c8012080013d286bf08054080075100f018803e0300440010,
  0x82f1eb00005c80120ea320001e451454002e0927b91000018802cd66810000c08069c5001b888010add2e8008005d938000a084c2ef000144800205eba000544c2bf8001011a468000e06b21c00300803dc900121c801208022e101899880669c161c0058080026500c51c809e0808ab300d580804229b42400240ca15c00d20805411000370819e0995b404180356dc002ab42cd000ce0801b650605cc801c084ce4006e47c360008805d450000602ebe4001408009f5036c2c8012086f9350000b8800403693000320805dc700032c800c04030c00d6306dc8014a080275f00d29c80f0080337308a324802a94aac000f00800683185a60803e09155c000a0697500008080035b8eef40806608043cf0008a480463ecd780080049a9800041f5ba0003809911003ae0cb2e40066,
  0x8ada8b000074810850261c01da5d33d0008a080030519a1f4805e147180001246c764005a59245800080801ecb00129880360604f4001008016090acfbc800c01b3cc00240f4b24006e08871c90000b080520800805004614807a080efdb005e7880d208086cf01549482c408020110143fc82ee08003b933c610820a16e4ac001608146f500141080781758000068cee5b0002e080006d108cb4804a080574d0003408004080204d01d2f880020804d27003754807c0801f9103bd548048085ee4001e080004f080018d031a11001806fb40001408039cd00a978802e3c1464007a4d28980028da6d1800620d53f4001c28be1c02220800101020ef88108080021d00f88881803a123801c20806367001c7482b208001a30f09c0805c511fb8005e0801183006e94800e02f0f0003c0a328800340800acf1996b0804a10e05c007808022a30b477c8024,
  0x8002f901e63c802008f178f000014804608004b10180d880320801bf714585c801c08010510118748086080374f00f850803a162b64000808001c100f5fc8018080062b0143e4801c053994004808031910013a480380802dc7001bc4800608006656dcfa88010080041902fb98800c08004c70800551009cc100ce01bc2c01ea08025f7001110816e3898ec038a08053ff03516081ec0800dd57e1458800c1a0b5000b00800445003d9080542d6b98004008004a917bd88802a0801f7505d9e4800e026758000608073ab000ba4804e08035ef07325080060b114c009a08006fb07e5d08014a6007800060801f7b08a7f48028034f74002409351c001e898578008c08068390009b0805a08011e7003fd4804e048320002e084436f00009c80128f3a600032be5d04001e049400004206be84005a073978003608006f7089164812a08c954b000078828e0b9ff4015c0d335c0110,
  0x824e7b00019c829a0800427038590801e08023a706322c806434155c00185d5ea4004208005d5056658800808008bd01a828801e080c5a70007248010081e0cb0001d480140800287565444816235f92001300800257042d80803e25d32400c60805c1d008558803a080043f080074f005425000c08110870002ac802608016130777e08054b433f80046197ebc001e071790002c03f328000c080f3af004c4080160960f3700000c801e0b3ec80048048e2800180b1708002a0814b0f001fa4805a0803259001ef080780809517001fe0802a080999b00197480066caec000c206e22400ee2e176002b40aff4804689c2bd80012482a040088c8063400181f0764000639bf28000e12c784001eac11a000220812e7700153c805a080060730b0b88042,
]

theorem S0 : RSFrame.seg 52065280000000 52065280997270 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410414004514414004510504514504514551450555455554511554115555511555555555455515555554515555555551554555555555555554510555514555555555555511515554415555555555554555554515555555515455515555555554555555555554555515555555555455555554555555555515555455555555555554555555551555555555555555555554555555555555555555555511555454455555455555555555555555555515555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065279991808 0x0 D0 7541 = true := by decide +kernel

theorem F : RSFrame.finOK 52065280000000 52065281000000 52065280997270 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410414004514414004510504514504514551450555455554511554115555511555555555455515555554515555555551554555555555555554510555514555555555555511515554415555555555554555554515555555515455515555555554555555555554555515555555555455555554555555555515555455555555555554555555551555555555555555555554555555555555555555555511555454455555455555555555555555555515555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065280 * 1000000 ≤ n → n < 52065281 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065280000000 52065279991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065280 <= b) (hhi : b < 52065281) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065280 52065281 RSData.cov b hb hlo hhi
