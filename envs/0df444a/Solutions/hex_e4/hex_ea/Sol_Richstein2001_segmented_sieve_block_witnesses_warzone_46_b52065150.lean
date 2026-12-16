-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065150
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:32:51.061719+00:00
-- url     : https://prove2.me/submissions/b2f8c98a-10a7-4176-9b33-bead1f24f11d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065150. Every even n in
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
  0x8018c70790f880360801bd900749484340800133257b94825c080024147dc0c814c04cf1c00580801bbf00d0a48062080144d009ec0805e0801039000ffc801a14a230000a0f62ac008c08006ad13dcec80541ce04c0004080747b00dd34801402d7fc00160835e000e40802eb70025688054086e3db000150801a531b7400360804963046ed080480800b5d0ff680802808007db005a308006085737900003c805c080025f0800593007cdd011e0851c0d00003080ec080007f08001070317a906300c46e801740800c5f0b0db0800a177c6c0014080266500080c80040800f5900390c8032080016102994880181ed2b800285c8ea80006081f3fd0001d4803c080358d00059480b408001c9080035500939d002418c93c002a01e120002421cf48000e592bc4000608f29000a2a0684c006408006830052bc80321826800030329620002808000ad2240d08072080094f1b288c809606924015e4,
  0x801271002c50803416ba9800500801ce100633880640800971355200801e08000b3080010d07b9e5004e08b5075000018805608a680d00005c81c8141824004e080038f090ad0805255edbc003207758800780240680004080432500051080421dc4b40048093f54001204576800080801f390ebd388034745860002a080041b08004b100ebbd0066100001708000430ee3810054088c0fb0000a880740d5590003a04b324008402ac0c006008019b1000bf481262254f8024e08005cf060d6482340800647103ab480280800161080016702cc4d001e09994d1000018802418f5d00006082835d0002948026550a18016c1234e0005c51677801300803e1102c7d880980569c80004080ee210008d0802c0825cf900080880184103c8016e6b1bb4002a080edd90001b88034080010d051f30805a02774400080801655052ae4801c741d2c00060804c7f0209888038080034702cfd880d0,
  0x8ee63f0000288064080003d08001b70b3c4100140800295006428801667b354006c02b5fc000e080c24d001148800a0a1236500000c80060814c81000d9880080807b4f0002988048080143b1b14a880640800a7f02e590845008001d3143d3081f209402c00240a266c001408011d102e33c800a0801c09130ea88020080586f000c5880b202c91c006038411402b2520b60003808032b7000910805a080427d00152c801229dc58003608009a90205b4800c080543700089c8012080033d0155b08058080006d1f42808048080329902727080147246b8003a0800b2944910c802c081651f000184802408318b50001f4803cd24e34000a5774e8002c212b3000060812e6b00017c803408027ef0981b480200938fc006c088c71900001c802811ebcc01165f912800ae1bb1ac021001b88402f4082461300122c80226212a0005a28b54c00489bfff4006e94cc000018,
  0x876b4001a0e08d0004608004b100bf7c80a403a0b4005a080392f0253d880540800cb300124080b4239fa800caa0134c008002ea3c0174080015d065a2c86ea0800133014488802808000b5025b4880120802b330c93e4801828a7b40002080031d01e5608004080032901ed68800c08000bf0d6ec0800e08045c701eac4800a080046304ca70801e02cab4007804470c00ce080a5850008988012ba6034002212afe0003e8bbcd4001c0802f5106b34c8014080362301673c8010080b609007bcc80066315d80014081da8f000710801028ce9000120800a8b0b9574803608002ef00c780803802fef00082085c79b000144818008527050000e48386080045599400080ea01b49c00e208226250001f880440800e57034be080120800f67001aa480160800443004410801225964401c47c24f401c8080314b000bd48004120edc000808013bb15e474803a08002d701ab688020,
  0x846787000064803c0808491000cbc80840804091007d44804802e10c00185d796400220803383071d3080600808db500567080320800821096c34800608054d1033e208010081a8630003c0807a09f55400940790a400140800b65434e3c8016080043f0fb9d080385626a000420815145000614800a1edab80044080076d963f40803c027a48004208113b7000e8c803c05bf0c005a0803a27014278802a0811a230011bc80402e8f6c003895bc9401424fa91005e80800755068d0082106931e000140316b8004e0836b650002bc80120809b77000b08800c08083410074e08028080d2fb0089d08002081129100028c801e05bc300060080a89700295080040800269062448801a03862c00700801229005c1c80bcb238d400160803c89052530800208014d500313480160800025103620801e095278b00000c805608001e705d59880a008001b1080025701c459005a0a062c002c8585740064,
  0x92b018034c08002b379dcd0803e31834c006a7e6120003e4316a4008808020650ed534802a080023b1f3b00802608052c3007edc805208247f30000f0802c0801619003c38800431b7b0001a0800ed5548554802e053520004e08032ad049ca4803e17b088003a080033d010404803c050cac001e8ab22000680805e27001850809608042f10020ec808408045490004dc8040080008908000d3344c7d001a0587380172080055121bd0c8360081ab9f0002f483f20bd2600072c2df640070042d4400149d91b4001008000b308000d309b335000c0808f1500042c80560518500006080028d0159ec807c0226a4001a69c12800062382dc002a081000f002138806a5a125400480792fc000e2b6f78001c3ac98000024c42640126495490007051ad10000c0801afb000e58876e8ccf7c00c6082ce87000270806e08001fd21e96c8030,
  0x80010f07eae0819a14ae9c003006dd3c0040080086913236c804e080374902bc508018080ba2b002a008006080010d03ad04803c08000b3080058101f555009e0811a130016c080366cccf4005202f310008009bdf33000010808e0804c8d00270c801e0801307076518805606bd14003408001070333548002080657100044080102201a00054080004f0f6b88802c01f2a0017e080017b00d0d480c8271dd401189e9544025a08064030005b080962703d40058080007104b924801e2ccec80288080006b08000710973090108055908006e19a524006001aaac000c7a0cec00160801697000a68802a0800151080023b016ac50038080139300409c80160807897002fe880661d8f14000e080060d15a1c0809608370b500032c80a6080028db337a883920aad7400360937f750000388082080d4ab00042c800208044a10134f080220813dcf00048c804a0774b800dc01ce60000608024f50d53e480e6,
  0x83ad14000c0a784400920ecc98001e037654004008071ef00045c8006080ca4b0003c08008087ff750000b0802e026904003c0801c55004884801e59aae0000e0800fb31559bc804008002572b26e481680802aeb005c04814a08003a1049560841a08030fb02298c806208000bf080014b014939001eb2efbc003c025f1c003c08005952e895c80042c187c0056b54ac800040ddac00036081ab6f0020ac8024080013704f2fc81b8080004918957480420374d8000c0d31000024080008b08005270280a9003408001cf146c7080980800c7304e5e0805a0800e3b029d1c802a336f8800dc08000d3798ea0804210000258966c48012532a88005c0800287052d00803c0802197011fa880e401cb4002640800557574ec880340804973000570812e1b1f2401fe36a058001208001b109236c80760349680018080ab010007c8803c224b800060080007f08a0c0809608095f90001a4805a,
  0x8038d701e834802002f174006005455c004cd1625c00267bb200001608044bf01937480065976a80020080040f0066b88034100013d09e6a080388dc110000c72f0b8001c08012c11c0b6080840800e2f423b58809608000e30aea14800208028d5000ec8826a0801ce100094480a608012fd054468803e08017cb02ca4c813e096e30017e081a5330000b483aa5addc00010080027700b0a0803008612ef0000c080241c4388000c081bad30014a080080808fad011dd08028020e80001829439000301f527000f808006854f0d0080100251a000260c8a94010e0629c8024642f184004235a4a8005243ca04001ebcff2800620803bcb05c33c8034061a4c00a808011d10016bc80fe0800a9f027a9080180805f7b027fa08004236c8800840643500092080131900251c80fc0850449000094824625d19800900216680022,
  0x3f38400380805a0100046c800c48790c001e08002d7cc1618820a061c6c003008136b10002e48040282fcc007809bc25100000c80787afa24000608102ad001338802c08004e11eb050800602f47c02447bb31c002636ac10004c49ba08000e278d4c00f4293c9401c208003fb033ed082901b947000c4080055d076ff8801e0801e89038c9480140801efd10ef5c8022031a400086080016f0171048016080006b08001330545e9008008054f7000958802e1b8c04003c09bf50500000c8024080041b04944c800e09ecb0002a0803437019064803a091853b0000488156180000b24f48c822e01e18000329ac664000601afb000780800251043d6080060d8b6c00be08001fd074658802c0800e5900fac080ae976d5c0532088c800060ac2fc000261bfb74005208e587d00003080080353c0000c0cb2e800be0801fa50d45748024,
  0x800bdd0018d8800c0800dcd1374608008030f7001ba0810a6f000b64801408005cb006b0c804e080b59900020883ac08007b5035ac0802a397734004e0804fcf000690806c09900f10000188018054e580020081b149001c1880120ef7bc008808364ab0001d480a408004490088dc80820818c350006488246080dc0d0045b48140055ae400180813027001eec800c08058f900053c801801a1f400120cb6e0007808018c1014930805a1009fc000a0592c800383fc4b8002e0312e4000860710c003a08003b30800745003b890008d6fcd8005a08007e1013e8c8004bf433c014605cc0000fa080028d15549c82a00671c403c008003473e1c3c802a0800cb50035b8802008000ef01d2e880580800935096e58800c1717b0004a0417c400720a2165f000008803a08000e3099264800e0809e8f000238807608037d507655480080913e490000148066080151f11e1e0800602d4940004,
  0x817a130000d8838008032cb000538803c030be0002409b0d80046086b66f0000fc803c080035b5a32f480060800cb900bce8807a0229b4013208020e7010eb0812440daa8000808091ed00e2488010b133a800aa08bd31100001c80220811b810008a08020202f60001e057b0c001e08014e306632881540805da3000f0080300801613039060806802dd10000a4515cc005c08049b500099480360801a4d004a688040080753d000558800c08003d7019200853c92534801c831dd28003421beb0000641694c001a0204b0004c0807967000e8880860802cad07ea6480ea1b1ca8002e1b0294005a9eb60800440217c0000a0806a9100024c802a0800139278d4880120ead14004e08006491c8018803608015c513c8b4800858accc00b225d2f8007a26abfc003c02abec0064080083f0056dc802608000bf0800259094ef9001c810a800084,
  0x381dd4001e080cb090072f0805a01dc6400c60800abd7bb010800e080285107e1dc80b80c6abc002a112bf0008c08059d10004888034242af0004408065e300ee4880120800ad900509c8018080326f002a64802408056ff009d54802a08074b7000f28801e0800c77080a34803021045400720803ba5000428801e0802a4f000964802408003d1591b9c809c23c03c003c0800e7101af24804022aafc005a9f70b0000c021048000c0803983001f20809814a710009005add000840813865001838805808014a1001fc8803862903802d4035c40020a084c7f300003c801e080013d7b57f080623deb3c001e0804ad500937080720363640064021054038c0460640004080010f019584803c08132d9002394802c06f41c001e2b34a800180835e3100023880760803be10042cc8012082f5eb000288803e01be5400300cbb5f70000048042080032b0052e882b0,
  0x22620002c0cce78002808005651dea8880140236300046080036d1e35dc80e60e0ac8004e080108500233c80d69485d0002c0bfcc8001821fe7801aa08000c701369c8052264d50002a08005db003aec80120ea0d800081769f8002e08010a3019efc8116672560005808015b502a7b0821e08000e50df3b4835409ad2f300001c807c08438bf0001ec8060027b7c00120801271021b70801e084584b00009c80083a1b3c003403290401ca08030b90015688012073664003c10cd2400160f2ee0011008175db000740801608002cf0329f4803608003d702e1e88020079838011808005815149388008094a08001e09d054002808017b900246c80e00853b390000c4804206905800100804f8500970880560800ef906109480dc08003350b7d2c80ae07fa880018080098901b048815608006b9614694853a080325d007bd88014026d80009a,
  0x2501a000f803443000160800511004314802405e9d400140800c5f1384f480544bb0bc001003ebd40104080022301a7d4801c0800335007674806e0456b0004008a337f000030803003057000080aa180002e2943e40006448338000856db980072080130d00a3248010487494006008010790015b4809210f2200030080040f3af4c080d856d0d0009408007550e8d5880c6080b8af004524801e08041f3029d60838408008ef01fe788488d737c8000a1f4c1c00140250e4001e0250300016080004f0800059123ce5002612a68800120800c0b392e6c804c0826d4003008f9809000024801a040658004808091f100a02880521dc0640002060f7000ee080045d097e5480080f7db4003c080380b03e0bc802208008ad002448805008218930005d88024080de7d000a00800a081bfb5000384808cb64c340034082e2710000cc8006,
  0x245cd800060800305008a34804e0810a410006d0807c0a68a8004208082b5011e74802c080019900ff44802a021d7800420562340004070b6c0078025dc400ae065490004a0802e970068d4805840c02c005c126b5c0024080017528406c819c101094010227ac500084080070901de9884a0a4c968000a155574001a241580005a14855c00482c8acc00520800329044418802401e69000a208002b30800407008065005a02cc5800a22920bc006808cd6400221abb00005cb945f80022080134903a80c805008069e50026bc8118054a44002a500be0002008f360003c0807dad00042880060800655005f74800c6b7484001c080072797ca04808408000c5011e2c811c037024005808052730007a480ce0a2340051408005e700586880140745d0005208003b300d0d4802c092f52700002c800a,
  0x8020b100363c8032ad668000a808d4d9d000070805a0800e1d00289c81c80800a6f004edc80480807be900d87c8046080002507d55080029e6a140028080022d036fcc801208005030060188026080f17500011c80283b760c0090088a1c002a1ba51800622496ec02100801127029414806411c9ac005404b6b4001204f23000080805071002bc0809a0857f050000fc806e59e45000102087d000d2082740d0001a48036dc00800074092fa91000028802801fc9800300801fa50b806882ee1b684c01f4080017f0126648004080257300c14480480806c9b0003248012080091d005e98803c486b70002608004250044848022080022d289e608030019800003208177d300159480060802eeb006a7080220867759000084808c2cd6040006080362300e5588190080062b0061988270a6d4d8017c091b537000010803c734ff8000a085ca4001208a48000a4,
  0x80725500087080360801093069eac8008087d30b000124802a088577500004080be0801d53008ab480300805bfd00462c80800802c5905b78480583ff294000e081680d000cc8800a0802ff5023994803801fbec01da06e1a001f00804561038e80816809333e7000030817408002331157888002080f38b00098c8046707b38005c3ab280000a61c35c0038ac7f24005476e884004e08040eb0124e8802a0801b37001714803c08b698f0000948036021b80002a08005c9058a848036080010d31604080f40800665347c5880c0288048008c0800c2f07e2c0804e0807d590015d480040b36c400021e341800b4080020b6df370804c115698001421ecb0008e0803bd7018624800208003b985e7f0803692ff3c005e081b9c10000d880bc144f1005dc0800713008e58801608116f30046bc809c0801ad50358bc8038080235303d9248006237e1800040405900042080101f001fa48054,
  0x8008510751c880420803be3045b4c82900257d400ee0801d35002ce8804e0800b3f203b2c8018080ca010030b4846e946cb0002008001b10a41508096033a04008a08142610005b080b8819000001e080263b002fac8098092037900002c8010080bd9b000564800e37bb78003601f6ac002408003df0800a49003a0500102a7b3c00aa0801d41000af08168080312d002da080a8081ca470001f08010080387104c7d0800e0ad014002e080004f0539e8803608718d30000fc804a01991800b20835a4015e080cfb5004088829408d9ac3000050836001f3f0000609377af000014801608009f527e8c88014080819b003350801c08082610008e8800808804b3000158800471bd400048080052f061fb0800e08008f50103348034b8a40c002a080009d02ee18801e09c12c002a08244b70003a881321fc7dc02420800f5b072aa08072081393f00185c804c0801ce10007a48002081cfb50015e08022081b18d00048c8006,
  0x800517014d18804abec66400062405a8001e08071690015d4805e03a92000380854437000070805e08001cf0104ac80661b0828005005dbd8003a0800d3d049d4c801a09242002fe080841300029481680819f25000f3c802a08001fd118f808062080570500880480160bab10005c7825480054180002514c290801e08387f10000ec801607d4d800140a0460027a0802e5701aea480ce50f9b000ead79dac00540806a8d0023e4800a0800065042d8080065c36ac002408038cf002bd4818e0800eb73424f0809c080024b0119c88330080353b04b488804e080a37b0096ec803608090af004e10802808008151a57a0803008006ad0210c0806e0a0744002208003e508004ff00f8a1005a05a69c004e1cecf0004e0803aa9000ce48072080010d016410802608019cf001b4c8070080f66700606c8008090124002ed598b8000c0686a000080955d0004c0ebc380030,
  0x9ec6f1000010802ab6ee640040080e6ab001f74801a0af708007223a754000a0895981000090800e3ca364000a0802ba30009c080c808064a3022c30801803c68000940800265058818808c0800acf001cc081900475e00578046af000720800eb93240bc806c0877839000124804653afa8009249dccc0010ad8e9c00a80a4e8ff00000c812c12a974000c049f440006080035f03df68806c209700001a03784c0004080025f09d3bc8048021d2c00aa080024b00d520806c4043f800060cb30c00040872dc0032080022301fdf080a008a3fff000030825a080095f09ec8c817421f134004c0800dff0014c4824e0801fbb026c8082160801607006adc807e08000b501a58880100803121036e588012083c35500018c8012080e2750002d0800e722bc4003c02dee40004274a1c0084086302500003c801e08007f7349b30803c134d180090,
  0x2a6a8400220f1548001408400f3000520805e25cd34000c0800f53001464803e0b771001ce0857d4055e086c2b7000178800a252804007208001c9b377808048024ed0009c1a6d7800080805273000f88800c08026ef0cc010819c1cf698009c08000df03a620800e081bdc100079c80124e7460009606e6cc0018080f521000bfc804601e5b800244c0950001e594c3c007808001f3018c54800cc00624002a0819bfb000d088096073cec001e03fc9000500803edb01fa50818a0215dc01e60cb670000806746000160856ae900015c803008b53430000248050080b875004ab48010193bb4009004cf8c03180800233006c9c8074080664d001a2c80c00bfa8c000c0805e2d01685c803c08004ff0e2d4480ee080012508001390942910050029570007667be34000c08527d10000cc801e44a2d00024110b08008c,
  0x29b4a4000408010bb001494807e0be578004e08013eb006d5c803c0820c2f00006c80602021c400260816bfb0000b8803a18ab3c001e029a18000e1289e40022080a2af0002888020080ce2f0043a880340800af109f3c080322161cc003c080038b1d28dc801c08005f300a794807808000ad08001eb04d79d014a080038f7638d882e22822dc02821874a0000c0bff2800440801d7500154080405952c0000e029ef4000c745d7400520800bdd0a9ae8801208004fd0ad5d4800eb31658003008008836049b880100800e2f007068803e03bd1c003a17e728007a08091c1000e9c80185df29c00ae0801af3044d0880be08045550298d4812e085518f0000a08036082dfc700020c80420b98700054080275500dc488010041898000e0800425007144807c0800ed50186cc804a080008b06f080805ad5e2cc006c080328d0086ec805eb0e2d800080d6c28004e,
  0x1c6d580008081c361000148801e02045c00461ed2c0005a1cfa64000c1cdacc002a28296000560804d2700cb3c804c08009a92d9f54805a0800a990495188050080663100065880a608003294ecdd482ee3b826000320800f470134fc80640800185080051701494d0012081b45100123081620801a7b001b848348024d5c002ab4724800860807f4b00cf74808808091ed00804c80361441e0001e0802135004bcc803e05f578001853e4d800180823780004bb58400024ccf558003e2c95fc000a149358006e01ab6c00a80801c8d0039748018080743f00029c80120800c6d0039088054080098f39c640803c080002b29720880100801c73026958804408004190bb160801e080332b004b2c85640a83140054080867500250c805a07a8c0001e02dd1c01ce11e988012687235c00600801f49002edc803a08e6afd000048801e0800ef93342548008,
  0x8118bb00014c80480803659031abc80300805399011374807601c0980020080009d080042701bfc9000608067ab002d74807c50d36c00060809c2b0080b880180806e15000588800608020e70029c4801408007cf05702c80281c4a3c0114081eb390001ec8116080290500e63080640800c310012188246081281500014483064a0df00228080e2ff001e008002080566b00037c802a025a48004e0832b4002a08b9e7f00006880b8080166f0040f8806608000c501278c80fe879080002842e0d00018165000003e08009ef01b6d48030cb5fe4000c76d054000a046cf8001208860e300009c8018080059f02031c802408002ab015b7c80a4086222500004480067f9258007e080307100e174802408e0a8b00001481ec08000ad01ea2480ee069a50023008028bd013ab081a8080025101026080a4080065b00266881a808004c100505881042802400024080052f07c70880480802e0d000938800c02c410001c,
  0x81278b000154803c0ccd9400c041c4bc0024180000774350c80d608dac4500006080502e210002d03d006005282e8ad00198a614e0002808007cf045c90803c1150f8004408269f90000b0800444b8d80012065acc000805582c002208865000a208004a9006bf4801e08004a301ef30801a4d7a9c000408004551ab3a480081aff8c002e0805fa100ed18800e08456530003ec801208035c3003d18807008006bb0e01a8807e0820ed900158480360800d8d047160804808038ff011e50801a08003f106136480227594980018032c28003e08009a306ba9480220802149032808808c0801ec5043550801c02bb18001ea38f3c008a2039880048087509b000198802a0810a330018e4812203b120033a058d040012215d4802580821641000138808401cc50005c0fe828002a06e8c40018099fa9900001c8006080061115b4888012,
  0x8e8f13000070803a0803215000ffc800807399c000a085498500007880120a6180900000c804a076820001e080ba6100317c802a2b2070003a080242900b97c805a08000f14299a880aa77323c000c0836e8d0002d48018080183b00205c800a3958680002026f84000c08064270005bc810e080bfe3000340803008006b9084da08078037730004e05046400045ca414001e08020e30084f080ba10c3ec01c202c208048c08036ad008880816405a428015a1ab49400240375b4009e0800a7f10648080180d1f30001002ec50000c3dfd8800200888ea30000388070080027700e6588018080058f01db6880200800599156d288054080253d0025a08010080017b0a794080180787b0000804fa80004e58fd2c003637dca800100223f800368cecd400061a856000020802a8b00d6548016080fa25000e7080180800329036180807a,
  0x800f9508ab348008192c4c00040801025468d8c80ba080005302a738819408a680010e9ba3a401080b9a4c01000d25f400184e4e240020081b811001f7c8036080694700431880820803b1100351c80064c45c8001408005955a3ac0803008013ed05e5e08042019b44005a0805fc50060288022080194509e54480f08ed874017408001cd2b409482e8081e58d000eac802cceeb440016081bc37001c98800e08039a100506c80040d1ebc00783072fc0068080113922532c80240808ed30011cc802406ac7c004603c498034267f2e4000e09e648001202a56c004802693c00420805a67000a10804808039910006e0808201c05c02704975d4012c080083f00651c8026031468001c0f4920009e086656f0001fc8042044620006008001b100cda0805408006470030c880120800ed1002984800c0800a8b29e5bc8042337fe80144,
  0x1f17c00440800cf1034e7c80520800305009bd080c6080003d72a68c801e080139100322880c8095faed0000288090081421f0008f880d29431b4003a02214000380a0283b00001080280800c41046e0080420f285c002c0801855000c04802a08028ed0186508028080002b0bec80808c0800fef013f8880d608008bd0021cc8050201adc005e0803607057660820c060fc801ba08012d10020ac807408011c30033048096043e40004001e840013a1024fc000c0800c610089bc805208000fb019770808c0801a7d0061e8808e0800b890114848030080a3a5008f048012157ea8002601bb4400ac082507300083480b4055e24002092a76c000c080029503b7ac800a080008b01f7a081341ca978007e08a51400ac08025bd0156e48050080259700896c809609034e9000028803008002a50323c88046080546d00075c807801e774002a5200f800e603c244017a09c87a3000008809a,
  0xa34a040006536150001c0800a63aac7788050080c5db006f9880ac0800067080034704218100480a2e10004e087278500003c804808005d1005304803008018ad25ce8480860800851001d1880b40800ffb08027080720e510c0042d77ed800a00801b591dd5b880620a9cac000c0a76440004094805100000c8038080643900574c814a080244d0102a080c603eb4c04ec0ccc8c000608001cf08001d302c051002e0800e87003b348014080095f005174802e203cd0006e080063d05c3b4803a080279d01ecc0801408016130010a88046025cd400868ea20000340d6f98002608003d10892348016031f20003c0800c7313f72880300801349008418806c08000df023730804808173b10002a08092052f5400a65c1ff000420802b31000834801ea13d3000da67da940064d0ff74014608123230006388090445d0800fa080010d092a9c832c039c7400e80801a210cb0948078,
  0x802c2f08accc822e8015b80066080013708005db00cdbd0180083941f0001bc84ce08248390005d080320803b590006c4802208062800140800115011660803a04e804005a0800137080015b084919007a08d467d00001c804208004b1025cc0803408006c5073ed8801408002ef022330801e445b74004803315400160801b55001fc88014105f50003c0bb7f8007e0802f4b0863bc808a82ce58006008088cf00bf3880120718ac001c0801a7d000d5c80ea01ccf8002c08003a91e2cc0842608003f51525fc8036083ee970002d8800a2ae664005a46be40009c08318e5000078800e0801543015634804c08078e5009a74821e082882b0002c880340c5eb00054081c693000408800e08032a7013b948048080017f0834f4804c055c44005a080092b003ed0800e0800b93001bc4809697ab48007e0800d8510d86c8048086fd400660800b8d1cc450800a0802c0f060f0c80180864c4300006c8018080103d066ec48020,
  0x57a94c003608003776a8e7880dc1c09e0000c3e1be8000eb18f7400161aa18000860e6b9c0010189da4003e0800b570d89688028cdc39800d20802ba300051c8008066d640030497224006a0b66a0004403eea800ca0800151080015b01335d01320804cfd03a3e0800e08002b37624b4801e1a7698001e0818ed70000bc80360801537001e20801801c6f00084080025991b7d880423c1c84003c080bbb100042480300803be10022f4801012864c0006080090589d1e0800808000b308001394ad3d1001608000b503d644803e0227d8065a0800f0d0081648150080b3ed002c8480302e1aec004602eb4800320b68340042080c4c9000b80800a105264002a080043f0b1918803c9ebce000020803e0f0003bc8012080fda9000208804608fafc002c0855fe500014c8006080131925cda880349ce8e00024056e98002a08001a500c6848108,
  0x81256500028080160804bdd00f45c8002080074533af7080220800bc3690e7c8056181520003c08000c11b4be8801e08002f505779480300800d0100988c8078080033b009c8c801206e168003439fc30000816094001b608ade405c20800829004590806e297794002407e6f4000a08016d90554e8809c08690bb000060802608003d7023444804208d7f000342fd348002a2d2f4c00442a6f34001c080092b00776480060230b80096080115f18e76c8018083d7ef000534803611a840005a0801b6b01202480060800593707580800c080061701f338803e0802e930040cc808e0800d2b001f50809608006fd1f194c809208080db000c80800c084a56900044880d20802b55040d9c80c09312ec0010092c2ab00003c802a8656b0006c080155f1778e880122e58f4000c08000c1089b5c800c0f3b7c003e080078d45cbc880100df6380456b0e80c01920b51e8001a,
  0x8013f3000c348088c6ff0c010251c0f002b441f1680058072d9800500800463014c688054081cde70006b0808e082149f0005948036081b09d001a88801eb077ec012601f56002f008004e1035500805e080782500c00c8054085352d000144804207702800a40874a970000d0800c0828ae3000b78803c0572c0000a08083210001bc80301fcca4001a0801247006938805208036b90055148012081683d000510802039ffd0004e13b47c002202f3700098278c8000420800107040a24800a0801e2500700880260d1f440016080007f166110811601c51c00d8050f74021a080300d005e2084020802ccf08de4c81b2d0f71800d0080020b080037301b289001414d9d0002223f694004e08128a500045080240805beb00211880204516180066c75c44001c0800e2f1d25cc801408031c30319ac8076044f10002405677800560800e3505cddc801e,
  0xd49ae400300b6c0400320800095653f9080702c9490000808000b501f000803a40e00c00020a741f5000008800c03bb10003a959ff4007e283e000020080017f009c408142082332d00036c84e2080007105d0f8806698018c00222158980032080443b00406c80640fadc400aa11d32800240318200010744780005a0803c11001cd4805a1ff6f8006208083cb0005bc8084085eb850001cc8096080013d044a2080b80800257080048b010891017008038d5001af080160805da3017cf480120802fd103e28080328c60ec00e20801b2f002bf8800c0800139031ec0802a032bec016e08000e505e17081260800223247ac480629e0c0002800809ef9002d00804a0fb21c00b208003a1a009f8805c8d83f0007608010af0120cc80380e9134008e0801fb5079c98800808017a50063b8805a080045d04898c80720d2cb0001c0800f6704bac8801808053e90014b88032,
  0x834d4d0000b88058447df800800800907056428807c0802f81028260800808007db5b95d080160adcc4001808008cb065934801402f30c003408000e3080019927b515000e25457800180a1b5cf00000880ac02a6c000e408001e700c1088060322e780050080010f080026b0204e90018081325b000da8808404d120001c24b1d8001e0800b9b001d648048080036d0165e481ca084054300006880b89f68b8012e17135c0234055bec00dc15513c032c0803577002a94804e086df6d000178802ed99494006802728c0010253ca4002c087dc4d0000d48034080857b004e0c8036080006508001150756310006080726701bc24800c080249b03fbf480300672b4002c080c685008974803c082c1fb00019c804e031f00013802b2d001260800ffd00c0d480ae1070d8013c1e2430007a098e83d00001481480803cdd0445448018836f34001e080059503a6808060080002508000430b4fc10006,
  0x802db500094c800c551c8c001e09cca0010c0800f3100b29880a80802b3d00f88880e0081c3c90000b88066080ef1b000274807852db6c00100da034004a081510f000fe8811e08004c12a42fc802a0800a1f03ce5880e608002510097fc85200822b590000fc80360800427005580808408018b3001428800e06aed4004201bf58003010f4f80034080685d017d90802c0804a8702d868801c080fee9002e80806c0800e750010688014080902300208080040800977001f98801208040b7000c24801aaefe6000781beab000160804d8d0004ec8066080486d017fb880067b07a4007262bfc8000224ae2c02c2080164f01c5c080540b85a8001808003730472088036821f940002882968002402daf00012027bcc025e080024b0099d0842a08005fb4e159c8018080047f008fdc801e080051b075db0804e1b14ac00560804b85001768801e08140dd0015748036c18760000c,
  0x820fb1000e48804c08098b9005220800e020dbc000c08020b9001bac801c080406703243c80383d54ac002e0fbda80014353300000a97d6f4006249ca08001c080004308a930802a082d9a9000714803c08063d901b9248078cf4d04001e262bd8003c080025108003f5028f81006c0802b690235c88110a5168800760808e7900387c806e080a7150017c0801208008590056e48006080463d00d5b0801229b4e401141396ac02220af60004d80800b29008130811c136d78007002a82800300885639000048801808047bf004a5880320283540034080016774204480120801cf916a0e8800c03672000300801c1304a04080961965e40024080026b085dac802c089ffc00600806ee9004ce4801807e7f4002a080cea5004850809a08000bf03a6a480e608084410015b0800a080051111d444800e0800a31155500806a7a4264000c10000170800053ab81b5003608000a7094668801a,
  0x802a1d001da0805a08004d507bc8480020800883006428802ad73974002a08f6c4700004080120800b15176f44802408045bb00202c802258c4d000987ad160006c08f2e25000068819c08004cd00363080ba3df2fc008608011830034f0831e08054530008a480280800b4700177c8084089244001808013d50138b4800208302b3000398801e08b152300001480300adef4006409bdcc0108229a9400081dbb040126080f9fd00608881840800b9b800910800606759c002a08429a90000f08090080930b003510800e033c74027c080352d002914821008143230004fc808a08168e3000208803c1586500036055f7c004094d9f400240219cc000608055fd01d3d08054080027704dc2880c8090ed801f0080538f003c78800c080184301500080600801591014f40804808002ab0375f080908f33d00006083af2d00012c805c11f8ac015071296c03340809283002bec8266,
  0x2c45dc009016afc4007a1ecad8000408056330051c081100806c05001220877408000710aa198800c08004b1039260803447c298000208003e501c52c80060c4a18000aa84c740014214fe4007c08006f702a0b480360895f2300001880500b13e230000088004080161b0d19a08048080363100b7f0801408024a1005a98804e3620fc0024081384700059c804002ed6400140a813c0046088beeb00009080240800185010d28805a50ac9c002a09d44000082b7750005e06678c00240264fc01040805c6f01d97480520800e9b00e100819a6f863c0658080aaab0003cc801401df8400120881fe30000b0801c080030502f9b880081161080022358dac005ca7f1c400183744140016059010005028019000a80f3a40009a08042c504edd4803015183c000c08007c3148c2c802602d4d8003a080122901212c805a,
  0x75e0200060724d200022d6f53c001e0661e0000c0a1f58001408016090135e080d8080030100a3708136080022d08003cb02108500322a6520022801c1f003a8043780003c08018c70072e88004b0d300001203152400a44d7f94006a0800f53005640802a0234e401281be944003408dffd500003c808a0800b23380460807408000c51f6b88813615735c0116080247f00106080167862dc007e080254f000ac880080805deb000aa8803408028df000780800204a03c006a0800edb002a18801e2fd15c00ce08000d36429b0801cd9c4b800120804771034314800e074fd803000802831006ea8829a4d3ca400b406455c00b801c4f4008c13028c00060803e29002168809c08009eb11bcd08004902ef8005008004eb04e5a8802e02502c004208000350599e880488d05e800240830ff1000210800607bbdc0054,
  0x865b6c004208005c90047a0803808001df024ef080f4080016701f188807e75da6402e808006c577f5a481760800679002c908072092b540042080a2a90096b880f008046a9043b388036052b8c013608006bb002bb080324147dc00300801b31002fbc80ea08002410800551008a89004c08010c1006cc0802606017c000a0800097073860803c080078ddc31e880180800eb10047e88006687d8c00c0d8039c010e0800bcb00e790801e08005a70037148014081003f0000dc8096080069d0f5f00800c080e3ff0025288006080686b011944800a08252850001c880a2080005308000e90794dd051c5e7a3c001408001f708006df008ac5002a084273d000050800c0801073036d7880ee08001eb01910483f615a7d000181b0b400002080040f019ab4801e080160f04bc80805221765c002a080023b080026900cc190062d1828c00120800c9553e120800c021e78000c080066500f11080460805777000f6c80140836ec001808f09c0036,
  0xee9cc007c052d7c000c08235c00440808ecf00151c804206c5f0002408011ab003548802a166c6c001c1c148400260804625005710809006bdd00064080ad4500472880f602490c00382a2d64004208004930800685006839007202c56c00fa04041004c209413ef00000c803205024800461d6cdc016402bdec01420810345001d10805a0808785000ce4801e4642e0001e080002f080033b07c52500500801bd10041b4800c080dc39000284801e473270007e01a9bc004202a3d00030084131d000110801601f5840056080002f080004309675900a808003e500486880884c2ac80012069e1c00440801da700a1cc80360800b7b01bdc08058080008b01c230837808000591766a0801849af1000380800833004100801e02b534004e4dde980028086ae95000108800e08672890000a480120e486800220320c400140802ec30073948004,
  0x10229c00ac787cec0176204f58003a039b040038081b1f30000c4800a08092410009008090080017506fba0803e02c1ac007608023d5031f9880aa01e07c035208003976b1d80805008006d3064a608024080007108001378014a9004c08089b9003900800e26f0a4000408000c5bbb6b4803e08000e9157b20800a080349700987c803608039290024608056080132d007c54806008004cd9e6ac480ea094fb07000020811401e3e801de04a124000629c0d000860720d4003406848400fe080036d08003f100d9c1000a1afc64002c0c0c44006408005c9002b8c802408004cf0728dc809e08001510f9cc88006080096b00264480040b24dc0020a049e4001041517c003608028030512b8844a080015b080031306ef4d022e081d4490008e880800800943003a28805a08010f1009bec8054080069d00836c80c62a3cd0003a0828d170000cc814c080a829005bcc808201a7c000480809cf10002108002,
  0x1512d4013e07c150004608003a1076494814a0801387007ad0813e0800b290068948246080bd71002d78811a085cff500027c803e0801ad504e4488024022f10006486ac1801d4082836300006080245f63b8002c0800209618680800c83cae80030084a02300009880240800923c07e40801c120378002a080254b0008dc808c0986bc000a3bfd4800380800005d84148c02a080102b025c1c81e01a5474022e080290503252881da0802d4900095c8168080031d2e312c8018030d94001e080009dd837288006055de4004c24b4cc002008016ed0017748016080376104bc18805a0a48d6b00000c800608007610159788012080c88f005034809c0808351009d74801e080188f008790806010a13000cc080135700f138807e19698c01d60800e5712eb7081b00800b290d9f9081606af9b000781000011472ec080540800b7b2a8688800c6d650000080879e350000d08034af68d80026,
  0x8008ef0175a88006078a3c00524cf1e80002210284001c0afbfc000213ded80022080002b080006b14e4950002c7c9f0001c0bf41800380a53280006519fdc0036081b0dd001210805e080032b2e238480549e4f0c001a080011b819a288040080028300de188032237fa40010080aa71000abc80540f087c00240313a4001408004eb073c6481181ff23c0032080c39500023880040802e9d064bc0804208015110f64d4805a0d04b801580814f4d000c28851a080001d080050b10b715003e0839e5f0000c880ae0805c750015bc805a080844f0015f880220803a87002c94809008003378ad2e48042c46e3000020801867002d14801604890000081077500022080aec5002fdc808c0a93ac00240800859099a34806403fcb4006c080905301215c806e1e4a300066084ec6d00008c804608012cd002aa8803c080006708000f13633010096b96f7c003608007ed4f3c98809e,
  0x815749000474811a025458012008f0e8000808011832623a88016081456f000ec4806208006d30e543881060804fa9001e3c80500800cfb03652480229c49f8004a63035c00041346dc00620ff898005a080c64100170c803a08005170370b0800e0800649229984808e082eeef0008288012080055d00768c80140848d2b000044803a08008dd00ade8803c145140004e99b9c4000249e9e0002a6459ac012a08009d92080c88638083a0690002d8800608056f3001354806a1c80d80074080009d081c4080342536c800200804553000958803629dcc40064a3fbe4015008043cf005ea4800e0800d3d009e688006080143b2df9d4800408088ed00101480aa083f6f5000040800c08048e50021e88076216aa400380348ac00061c6c400012592b4c005e8662e000060800d130bfb748002217e100034080013d0735488138299bf802a6020c1c05a2,
  0x804c670041108020052d30003c4d28b800960751b400d608004ff01ea8081fa871f2400062532800048d43930008405733800068d133c001608004cd0835b0803208213fd0004b4802e08157c7001d70800e080335b00a1bc803a08410ed0001e08012080290507e9cc802c6693d4001e080040f051788801203677c008ab4a01006400d31700024089a4090000a8801a151d1400160898fa500004880120800ab55f73b48030a3a424002c082736b00005c801c0800b110c024c8002080121f0069b0806c10000179eedc8802a0802921000614801e02378800f6080068504d114802a09c51800040800de51c9980806e709f240028082c7b900009c8038080b755007bac80282cfcf4004e0204a800180803afd001c38802a080bd9500039c805a05a84001b8099a06300001083ac09bbc800540800fe90033308036b5ed74003208058b500068080b2,
  0x80014b080015d0245b90054080017b37c740800608b0ec000e08029ed0020c880600800805024d888052b284d4000608003290c9cd8801a08012af001354804008014bd002fc4802a080005308000ef03a021005a07cc2c006c08068b100141c801a0a2320000a0809041009534803010c6bc0044d9351400a00221640054c12f240012080008b02b0c880380817d4d001f588022080006b03f33c806009c4d4000e109a3804ba193af40098080170f14b35480d211678000060807dbd0012ac800a05bfe000180800aab038f108074080201b0034a880343c6ba0003201e544002e2ec92000180800c83001470801a08098f90016b4801e080064977828080be15a07400141911ec00a608000c705061080801095b0001c028488008a0806fd300077484bc746544001e080003b080013d0926d1002c5b6538000a0800bdd1074b48056080074f002cd8801c11b2c00018,
  0x8419d50002b4804208018df087df080100800241080033d0219310008a4a580000a083219b0001d4803808155f3001c94809608000df03d5b080040fefb800140ff6a00052083a0df00030c802a72ff18003e080074f55342c827408006bb00ef3480ce08004e13ec348826e0800025080017fba8fc502a86a2fac00dc080319f000a8c806213d6000022051b4c0002084c60900026880060801bbf016274800408186970013448014080220905e46c8094080d65500048c805008014210427b4801c08002dd0151bc805a08007d32e73b880540493200012080c1e1004cec803202bce800060809fc700e374801e0340f000280800cc7007500805059e5a0006a95645400780831ced0000fc80061ae5f000660800833045f8481fa080077909757084201699d000ae033f4c014a08002ab0a3d60805e0800443050c7c800c080dde70008c48024080177710a8ec800c05a11400780802a1d000f548006088681b0000308084,
  0x80183700cdf4821a080010d0190c88126080452b02b59c802408011d10c4fa480022b1e00001c08036f700124880180822f91000468800608952fd00003c8014080003d03d9b480180802cef00138480060801d09000fc8807c08001eb08003cb0158710276aa7474039211c6e0000608136f1000a848108080e0e300014c80364c3018001046dc58000c08005ab00bd6080f2080545500550c801c086e4f700003c804a398b7000120800b7b03617c803aa71048002c1b20c000c60801db30238c4805808050ef00128480fe081907b000568812065fb48000a08000df080043f01b3850024080015b08001cf046ac500060800be10055e08018080201d0380d0802002f990029408008bd5fd778851c0a2950004029e8f000248a433800020800151080064d00b3ed000a080067fdc32f080501d2db000ca644c64003c097134001211076000262a9b3c0040080018500942c801208009fd014190804808002574a34608056,
  0x81ce61000d34800a341f700050019e10001e0800557005924801c080a4270002f4809208091bb0006f8801c237de0000810000138176d0803408004bd00d848804202049c008c029cbc00ac08a592f0000b480121e8fd00282080033509ae0c83d80819201000ef4800e08003e5008bc0806439796800060800119011a3c80080803a1f0007dc80420802063128cd8808e022efc000e080079d795560801205337400fa0806857000588803e08001af05a23c80120916f0b000038804808004a304ff188010080041902c6288014080665b00055081ec08029d700ab88800607a3d40070b129ac0054aac76c00300802db503c4a480200800f0b002dd4809ad0c65000501db930004208035e7007edc800408f0d01000024809002a05403b623dc0801cc30b400005008000c70800295028ae100120806c9b0008fc804e083c600028128010005008018d9000c1080700c29700002,
  0x801c33000c90803601c56c000208000fb12ff20801c65dc7800180801733001c38806e0800f4707555c802a2f1158067801e93800b40804fbb000af080ac7504f8011608000b30af0648028080011924f57c80200810b83000584803408065ff0006e4800608001a506c9a880260764b400244a222c000a08003f500f0c0800808000c5019130801008047290005d0804208198f50003cc805416f80c00240800d13003b94800e107a80000a08001af1a2a6480662f3460001808003a91e0330804235cfdc004e08032cb001a70800624bc7c008a0802d3b000cf0807a0808b0d0016f4816203be7807a20f7dc400060af1e800240e14e00032080bb61000ca48010080009d02fae4800e080010708001d3017141003cd76128000a01f9a40006027498004e40413c003c047c4c0018080259704ecfc80aad8ff5000780801e710087e0802408084ef0001d8811a,
  0x8115eb002a2080400224a0011006770001a2080112d00ed84855a37422800040800c0b008d0080320808af10009f4804685cc50001a0807861001f4c802208000ef07e858801e02afcc0008a4eb4c000a08023630007088002605c2c002808003ad01aeec806c08008bd03933c8020080090503286c80342bf2fc005a0524d0003808002f900e240806608003fd00f91480940801a03085fd4806c77bf44002a0800ad9006ea0804448afe80046208f44024e2ab09000ea081d72f0002b484cc08698f50000b4800e374ed8000608006fd3d5734805a09007f300002880042a07e0000606e334001208096c100d3b080060817b31000bac8060080103d0c1b2480c856327c00fc22bebc010208e54c3000028800a1401cc0008080014b00e05480644807d4003c083140f0004bc80ba08008ef013d40801408009d9460598803a37a5440024080dc6f0012e48006,
  0x800dfd1cbd3880ae094eb400740c189400300804e5f003d34802a7b413000120806ef3000fd48012080062f0d2028802a02d10c009c10cd8400401cef54005a0800871b4856880080800373007418800a0eb62c0002080976f001d00805222137c013e0910e0035a082c4d1000474800e080022d046c10805e867174004a0469c0001213b6a4001c08030910074ac805c01eeec00301782ec002a0d8fb8008a1b7424004208002690707e080060801b5501cd5480180affcc00280805381002ba480368432b8013a080144509eb3c810c08023c506da4c814a08003a90165a8808c100e500048054760000c080172704c85880460567b4001e0809343000cc0802408006654c71d8804abf180c00420806dc1000820805408027b300e0f881e62323b4001c534aa4007808016cf005f7c803c080398300a59c800c0800745002f1c804a,
  0x5b9a802e20a76d4005e08002a10f4518801202f66400de05b18801081792c8000c0817a1f0000f0804a080037704b8b4803662c29000044fabf8000c31bc90007e080172300bcac80200800f4f005a2c80420996d0002a080db23006644802a090fbc50000388082081169f0002ac814c08002c502776c800a023bc80012080007f1c98cc8012080002908000e924225100088a69a00016080455503a9bc806c13469401d609ee100138080004321cdc0821008045490039e08066081bddf00008c80341c7ea4004208052a50357a88006084872d0002ac804408044a1033c8c803a9218a0002009e1e0004602e254003c067af4000c080a723000b348014080c8cf0066d4804c081eb2f00102c800e0804efb000868801e01ddec0040082f86300018c80060800f5962da20804e080063d008b8c82ea0800257050890818a08041bf000414848608000830d33b080020806a9300089c8052,
  0x9340000420800be1012584801841ed24004004cee400140800d2d0092448006035b58005408007bb5dfb3081f6213b1c002c552bec020208000a70301c880425adc440270080134500147c81c808006df03d65c813217e8f000020800f17648a7c801e06df300048080016708005db012381002408000e307d438801c06ff0000205e4d400076027bac008671a3c8000a32e644005a080010d03ea0080320800f530043ac800a0939b35000018803c08011270039f080501d32d000280803fe9000660816a08040a3000b8c807e080102b011f3080cc2db55801bc213c40018c2c2ca802400803aa500b1f8803a040c8c003c356a0c000e0801bbf003e6080768f3964003e08cdb80042080158f0019348070080040708004eb006fcd0012080264b0022508018039d8000120804f2d000b0480120795a8003c08068e101e0c0801e08008e900561c8086,
  0x80038f01392880240800dc90d1a7080d208097430006bc800c0c09f4010e4e84c800040738300038081ec4f0000a0801c07246800740800e95251b00802243446c01920800dd5695b688438080163301849880860c8d5890000048010083f7c008c03e9540028080011b4846bc800208001615b05b0801e13fcc4000c0810a4b0046c4802808075f501b1a4805ad1e9380008081193f002ae8800c0804253039470801c0800529066ca8805abb93bc002401b7d40014080ecc9001e7c8054077f8c006c0e09d40108160cdc0076080024101f63880084690d800be080016f083a5480ea026ad8003caedfe00150033cc0022a081c4330002d48082091067d000018804e0800b1b002d8482e20802ab90022388054085ebd30000608036be6c2c002c64948c000608006111a04b08054056858005a0741a4001008036bb0009cc80062fddc80104,
  0x8014d500692084a4d5df28001c129c60002a09ab0c002a08005ab002bf8801a065c840028a0d55c001e08348650004388266080266f00064c80d64107c001083ccb10002aa0449c003808085e100c634800406d944003c0800305080036d020065005a291d68001a0800bcf00a0648012389920001808029e900e890804c097d317000018802cd261c0004e08011e70574cc8016047418000816ded800220fa83c00180808cb10003b4800e08025b10090b8801c13db20003645d7dc00b40804ec100360c83d8080ee2100062481ce08011d71d2e00800201b6f40024080026b3ee274804c080011b1ab44c802c02875c004606d818006609d56c004a0800b993156688012080029308002dd0076f5009c85565c001805818c00120800e270607e88040af2e280042031a4c000e08449330001a880180859a130002c88042052cb4004e,
  0x221dc00501f2aac01900801c8d010a7c832c0bbe1400960816f9d00258881a2080020b403f4480180a9cbc001834e30c002008005fb00436c808e08434800ba0800e21003a7480020801f0f0944808030a81ee0004c0c1008001a057f1c003c044c8c009a02149800ea08000954a993480d4080015102ce34800408001b102b86c8012080001f25c80080500800bb7547c60802e0985d400020800551931700805408044ab017768815401b690006e0262340076080015d080067f01789901340ce18002e2081070b00187c82b6021c3000320a88bc000a035478001a08006fb004bec800408030bf000f24805c0937cc004208018f500faa0800a08000610862a4809008000bf05307c8024080380b05184c80120273c0002c08060bb007ca8805a0800c3142cd64806a067560002008425290000a0803003a3c00034132108008408004070158d08098,
  0x80020b0a9dd4817803032402ae088d1bd0000e8806c0804955033dd0806a0800ce5055c74801a05b3e8000ab38cbc00060edbe8001808018d703f258804e08043bd0007ec802a22d3e801a40eee60002401b6480014462cb00040041490008001e010002eaefa2c013808282d9000ec4801408004450692448030081023b0022348010086ea11000054800e0803bd100dba08034080146f0135d8803208008530d59bc803a08126710004e0806e17a5a400480800c0b002bac8370034a1c003e02cf1802280806085000dd8832e06d62c001a0665480046080016101d274807ea241d000320801fe7004d44805e0800d1f0014d0806e299e9400f02b4edc002e080152b13e408803c08023bf00b7c08020080098f00cc8080104b80a000060e5c44009201f630005208001f313cd1c805c0800f0d05bd14800a080332f0036c080300801ab90928e08012,
  0x80909d00577c80060853549000098800a084054f000054800e0806d0d0002d880060e971c004608006fb0048c080d80e4150030205dcd4004e30a3f00052080007108000d33237fd006208055510017a8800a0835b99000054802008063e9008ce4801008000531a50a4808c08011c500ca6c8040389d9c002601b8b0002410002c503f74880520e2e3c001808001858377d480720815d0006e080f1e7000fec805a0800d2b5f5b208174080892700cd7883ca0a977c0008a2df240006080539f0059c8803a080b53f0005ac8014080122b45005c803c08132d900331480280800b5101574480140277ac00062777500004080019907c3c8805a0858e400080800f0736829c81980808db5002c5c82b6080268300f408809202b9fc00100805cd10003b4801813cd34000c0c95f4001e05d8400072088a8690000e4801e025320006e29e89400188349dc00820801183027cf080fe,
  0x801d5d004264803008000b5080012506269d03e802f634002c100001d4c8fac81802d3f04002e2900a0004e0805d0b00c474804408037c9000bcc80040800517007e6c809e08011e7084d4880be4f97ac00260807d8f000230800a08140fb00021c803c080022300c684806217d8e000341fc9080018374c28013a0215cc02621dd0f00032080bb5b001c1c804206587800820801b59054b7c80546209f4003601fdd0004403a13800640837c0001e0800683253a648002c9ff80008a6c0a34018a39826802cc072ec0003008046270018a080ac0d9ff80050080963b0010b8813e01befc00220809fc70079f8801a08017a500bd94800402df54000215dbf80028080030508003f500b9b900120d6bfc002a0805f650004e08032084742f00005c8054b907c400d6282f4802d69649a400ea0804adb011e38808015bdc8002a,
  0x107afc002002c75c0034bc7fe400b408006d300884482c40e95a4009c070c5c005a08315d90000488068080df1f002528813c022320009608014b7014b44800cb390ac00260800c770e2850801808013af004ea08028080028d099f308042080178d02802c80020800cc700345880c00801b83005998804ed4aa6c0034080f01d0005ac800208160b100020080a60884cb90000b4826408ed4c006e080029535db5080240b5d35f000008800602a7f4001208237e50006c88084080152b01e31080960974a8100002c8046149c8802946b877000bc0333580226060dbc003c08000710800167373e3d002608001a508002b304f3a9003008010a3001e888084483140000c02a93800060815cb900064c802a080f8f90002a8808a1ea98400281033a400248e7e14004e063c00003c349f08000801b5a8004e0801597010f64802e0c4c80002408024af0008e8807a,
  0x41f4000aa637fac0016080ec0b0003c0802008000a7016880802a06dd8c000a3a45680030080a49b000678801a08000a3026e04801e082e68d00077880240800517a40e00802411f878008e0820a890002ac80c00702b4043e08005150b50e0800e08085ff0003dc804008000e302fb14800e02dfb8002a088464900013c801012c834001208004097d8d70802c0802665004828801208026f50b12ec8012025bb0005e08028510c9b7c807a08000c707a900806008021131133c08340080004982ac408038080127d015190807e02159c013c0b5fa4000208002c515e09880060488ec00480804faf003f34800a1c64e800126515ac00920800871041ba0804e02839c00bebb450800380805b97000658802a0800ac10431848018072604009c080807700b20c8046d0b6f0013405c528008e0811c710001a4803e0236f001c8080014b00ff808010953be000ba,
  0x2fbd5800060866f4d0000b480440237d4000a1eaa100110285410001239fcac00240fb86c009603b13800ee0801567004fbc801a515f78002208001a505b3bc80300800a7f0dd5a4800e26909800060801ea101e8d4803a0820b1f000e288258080082317836883ce31d8c400c6080040f03f430803a0800fb50102e480c208022030006f880160801db7005ea4800608002b308004cf006721003e08000e900f304804e0429c8001e08011d7045f74800a0803f65001428807808001510a76e88072136b0c00600802cef00128480a40da9b400360bc8f00052080ce8f00279c80020802b690033588058080073762482880b675fa9c00120800095305f98802a08161a500013c808201ee70002008001a3074f30806c080a427000c38802e025434000e06be600070080001d2f25c0801a08047a5007a6c800c08890bf00004c803420b86c00a814826c031808007c301ce548126,
  0x30ee0001e03dbd4001c07386c007a2445b8004c01c020000e98d2d4002e081ebf50017e880207442780034081c613000840802614683c00940800e2f028e9c811c08003352b10cc82b62559d802a00803bf502abe880320803d0d00760c80189db8140012044a5000340ce718024008007b539eec8818e23be7c0004029e5c00564306d800480278f8001608071870009fc8024080015d00f95480b008011ef02d70480640801a87031cd480120801a2d059328800818341800041a2bf0001a08069e5020c24804e0ec740007222b134001e0802287000b60800a05b95c00780800503004af480060803541000c9083ec0412e800be0652a400203e228c0006080149900ec90801e71366c001c0808dcb005cac8002096de8000ad8f144027e0801543002188804c045450003008058df000510800c,
  0x5529f000300802e070928b0804a0802231001c9c804cd488840050574ff400160f496800380801025002ae88004080004348b400806c09a128003e0615f40058080462701271480c6081acad000f9080b60fbbe400b208000a708000e309fa21025a02cf2401ae041190004a0800cbb096704811408056e7007d8c80900802eb10008a480c488728c00200f7c94003a05179800a80800199080035b017cb9001a0bd34c00c6080183b055a38803008583870000c881420374dc0032080438d0123a0807608005db003f0c801403eef4001608040f7000a20807e08000e5013e3c80ae08050a1037cc880fc08001370152d08032081e265000a7c80a0048e940168080122b03a2e4802c6e5a5403c4739c8c01ca047338009408000671ba680801401c528002a06f1940072082a1190001608082080124739552c805441cbbc00e01cd65c001206f3b00018,
  0x8055c900143c80040802287084894806e08115a9001c6080400362a0003e0804a57004b8c80120ab140003c08105bb002e48802a0801073091c948016080385f008568801e08008e900255c80300801e2b03143480540665f4001a120250006608167810009bc84cc0802975005244802c319fc40024080006736d2c480700cd14c000c54297c001e019d2800060b787c002a308b3800844aaed0001a01cb740034048b94017448c8f4000e080092f52b650801808007f71a6a2080821131e40074114ecc003c08058b5002c8480104129ec003208004a90107a880a005233800a40b2bd0002a04057400d60c7cb0002c081c6690005488202080051508005ab0045e50206080028d637108815c01ccd0020808000ad08004c70246c100d4080f50b0006b8800c080035b011f00806c080310901ecf88034080443f002040802a08004fd0760ec80186ecc7c0036,
  0xa85a34023a08012b30151308004083a48001ac56fd400347ec414002013dac401f808005930845d4804208000c593e2888030082a19100005880345506500012297e34003c08007ed00240c80420804f090337b0804209069eb000024809c08000fb5f3d54803e022ac8010607e1ec004e0802d4901209084c40802db5084f9880580801093216588806653d8ac0174306a4401763fef380034080033b005af0804a08028db000b84800a0805fb30078d8802611f7d40016bdced00014080061f1713288042080085f00d78c800404104c000e0757c0005208000350bb56c802c12c96400580866d570000cc807e080886700466880847701f00002092f3c0192080017504b6c8816860c6b80298081f4ef00163881801c378800ec080e60900035080ac080b26d0028c882ca0ab5ac0008a1a854002a080024b087f4080580800e59002f708026,
  0x80008908001af03ae81003c080e035000118800460ed00020c428a080298080026baf6ae881ec03ebe0000e03d00c00be5dedd800020f86240072083f6950001608042083fe590000dc80b808174a1000ccc80a80803d2d0019448014083b74d0000448006081836d0004e88004669de00044080315d0007a880480a80f8003c0801ca51a5b508192080253d00301480420800f0d0dd7e8822604bd5c0170080364d006e7480400d8b4c000215a258003a080f0ad00080480302229b4000e2eaca8006c080094f03f2b080f618b4d4002a028e10003408002e700cb88801e080363700768c800801a0cc00583ab4ec002408010910f084c811401f46400c618fcf000f026a0300014080017b02a0b8801e082464d0000f484c8080031300c0ac80760d2e100050084d63f0003708012ce0944000a19b1c8000c05d2a000320800c11023794803c,
  0x273e80040080306700d4b880660800329080048b0075b500960802fe700ea30804a04b214001e6bd040002459321802040801183003070836a95777401168751b0001208dcff900001480300806b2d0036f480040409ec0050027fdc001208000c1022ba0807608009710e07e4807e080644f000d688006038d2400660800c2f00ace080a21169dc002c01cb040186080039700ace880420db42400420800035480a308052085559500024c8048080031d080033b0084850080080624b00100c803a574d88004e6a43dc04980805e1300660c806208000c708003df02ba79008466f55000281765e001b80ba610012a080185500318c8014080025706e96c800a3a896000120800443461d9c803e1b8d80003001a4a000940811ff9000138803c0800095499980801a060d8400a60800047798600803608093d7000eac800e3fe39800ba08246970000c4802203d1400020,
  0x48d4bc003a0827cb5000d98800e0810ca3000254801e080038f1ad220807c090bb80006100001d56624480064c941000ea08079af0091bc801808022910127d480860856aa300004081fc01c81803e008043690005d8802a8fda6c001cd78704001a080bde300a418801e03814c004808028bd000604805e6ec7c001040311a8003a0801f4b118dc4801a178670005e08002d70200dc801a0801e2f0378a0802ec326dc018208003f51061c08076080954b000bac8038080094f007124802e08002a5009588805c0800d4f03257080640ab7f800a80801ab900877880440800d2d217090804808000ad0281e080460802329000744801e085db801d00ce5e8004208028d9003afc8226525eb8020635c344007008003e5035a848084080011b0110c480080543bc00820800017156c60802c080af4300140880f408004bd004b608054080038b00f5e8800c19e2a0001a08028f700350c8012,
  0x811cb900022c80a6080d3c90032888026080588d00074c802e0801bd905ee9081dc027328012c44ce4001d40807ebb0012b8805201d5d400920806b57004ab0814a0814413000244805e4d478000500f476000120801e250013ac803c0807fcd0015bc801c04c824005c0807a27000fac81d8080b76d00135c804208001a3018f60808c084968000a3d74e4003e0a04f4700000880460874c3300011480063c6960002408002f5d5544880080e0cc8001608017bf0029ac80300802c87071f4c806627219000720824fe30000cc8084087a04500003c820c090a9dd00002c80ae0803023001e1081b43128b80254045ec0003a08004b100342c8006084b40001a338434000c08297670006d480160804465027cd88074080039741a46081c008000bf0191a0801e0801bf7005e8c800e020ca8001e01ba9c001003231c006e3109900028080006b080015104938101ee0807ed3004e7c803c,
  0x36a87c0060080141b3013cc809c2b546c000c14d34c000c080010700dc7c819031685401c8080006106d77c80c202b6280004bced7001e608017f300768c827e08002a10137f881e63f6824000c20eb94000a0801159005550806c2dfb88000e080db1d00011c8082080017f07ccf8802a329184001a5089d00046080121f2f4324803608039fb04be5880540800dfd06baf0802a08002b30e004c80020809e47003fc8801e01b28c0006080035f03a970803c0807d9f016b088088080914f004818801aa6b1fc008a0800cfb0202a08040080006d1354e080f8080a6c9002e9082ec08000e5080013733c37902a2081da6d00047c80a0119a840062080186700721080760808edb0031bc820a14a0f0004401d068000408004cf003540800208034bb000494800a021558000808792a900006880460804771000edc80203af1b400c4080006154d4f4802c3de8bc0004470b740050,
  0x806343005944801c0800805005874802001d474005a0800c838b624080d0111120000c0906991000048815c01bf90003eca8134004c08000e5014dfc800e0c6b20003008005a700dcc08042080b46b00016c801e0800b294b7880806008170770001c0800616033c00ee0816b3b000198801808006a1012c18802008044f900f238802208072f50047ac803c08000f108006f7015d2d00ea4ecb88041a620b5c000628b618044408005d1012b10800e0800e8703fc0480428f903000540803653048178805408008050025a0801e0800b51150fc48024080064100854c8004be8abc004a0ecf00001c2c7c48000e0800e2f0026bc80460800089132d20807254cec4000608261b900009080080800ffb00eda08060094169d00002080700801391150180807a0800577003934803008003597cb0dc80300802383000904802a0801337003f98800412027000c80800c77001f6080ae047b2400460407280032,
  0x280afc00d20800655057d88800a77f99400da0ac490015608006792ff77c80108f9acc000c0805455000bf480480800d857d0ed4809c08291550000848018081c85b0001d4803012bf4c004408010870699dc82080804a8900b604819408000713842fc8016867678008608023c5081dc4811419862c00dc4127f40092081e4130004d880280cc768000c080049308005db006931000633c1bc002c0804021001654824a0804c6101ad1881820801a17003844801e08e3a80006080587300e70480ac03b25c000208004250286f080306aee50003a30c7bc00540800cc701883480ea0800c0b004020814a080279d00bdcc80d4080045507e02c804e06c3e800040800ef90573c0807897be70005a08031390260dc809608011470ff1b0801476f34801ba0802077045f6c807408001371b121480e4091285500001c80ca131730029c080010d08003590281d900240825033000110800602fb3400cc,
  0x85add300004081fe080514900d3ac80f648f53800b87b42a8006e080559700029c804806af5400040801039002c1c805406687c00180612cc005c08001cf0e7bb4801e087d14d000068803a08013f3037efc8096094c38005002b528006a0525fc0096080305502071880540802c9f0231c0818e454e1c01b6060e080004080085f14eef080120acbfc00bc08051f5010714800608011d7098188802e0803dc10003fc80180800fa1115f74802c080099b003ab4804601a0880060080059904f1b8817c0800f0d00ade08292056ea4006c08003fd005d84806c0c75840020a95524000a03847800a80b7858001808005bf0c5628809e08013af11149480d6080060d05f6708056095a759000014802a0809c97003e50801c0801e2f0aa4d8803608010c100621c804a1721a802ca0803eef00d59480760800c778dd2188014080009708001fd0282d1001603d014000808040b704b104800c,
  0x803d97001e948036085f7ef00003880120800a7b001e64805e01ac8801da080009d03c36c802a3e742000540802bf3041c2880e659ce9c00fa083a441000108802611e12c000608000fb00e86080060854b5300022480120800fb300413080840801997000c98800608ab3e5000064805208069970010f8804808006b900784880800608980052080032b0817bc80725162a0007e08df9c004403ecbc0102080a5d300020880fc080335f00f86080240ee37800be03ee8c007a08000bf080010104166900cc08012310067f0809a0801b05003b348066080074b0183308098ad0f60016608001cf19d4e480c80b99ec001c24e6dc00a4cc3d6c000a080153700d830800c08003a90050b880120800f6b3b4744804844057400120817185000240804220e76400680930ead000034843608009ad180d8080082daa9000a606855c0038080082101aedc80ca1d30a00092081574f00025c801e,
  0x80122303e0dc806c08002811fbcfc81aa0800a1300364881ec3e8c80004402706800060807fc900196c806a0801f4900f258804a22165c001c080f689005ea4819a080141b384d58802a0d6bac004008012df050d24802c024bcc003408054df00258c801e080152b006318809e1d98c400d008030a9081aec804e08009f50268b080e60803f5900289c81602724b4009608048a100f618801208000e508001cd0a5bc5003208050a1000c70800c26a4a800121698f40006058aa800400800da304a5c880020c8d3401a80801aa703fdec82900800107016184807608244e7000c18803e08042dd00f9c480b2080018d012d08802002cc1800480406a8003a44ae1c021233c5200064080076106b14880980b6bb8005a083f3c100011c804c0801a1104d6c4805c080006bb35b8c802a15d91000100804531005e5080aa02980400520a5438002a08024bb001b5481c2081c1ef0002a08056,
  0x8006230110cc8052080025f0800445019bc100380800185080047f01b0d10046080028303e454802a0801583006e10803010e870000e12c82c001205a8f0002e0801e1700162c8174080008304b744830c0eb1f4005a0801f1b185c408068059210000408000950338288020081b883000fc8803608023d500241c80420808233001928800c049be00006047abc001808d069f00001c809612e018001c081f18d00168080200805227000c408042080384700133c805e10800000080861d77000230803634640c0006058958001e0328fc022e0805d95004ee081ea5616cc008608003df03da00802a13768c00f4081f0670001148086080276b043298802e16a7fc000e08000e3058dc0804208077b9004b748060610acc006c04682c007e02a2c8000a0801ad700840c807a08399110006e08046080300100111c80202b42940052080011b2c4ff0807e080084103bfc4801405fc440004,
  0x24f6c005c080900d0071fc8012019c280004080052711c46080b404c3c8001e08064c10003e4803202cf78001c0800097080024115612100c0080006b035e20806608000bf03be74803008021d7000d148024087e7c00720800dc901d2c8800234e8b40006080019901d1c88034080045d04587080ec081199b0033f8800c08002f91889e080040800727004098805009e6a9300000883de0551fc007e080010d080042d03df4100a008003711f338080fe08001df03f484800a08006fb006990802c46cf4800100804613000a6880360800bfb0025d48036046860007a09899c002e080006d3cbc70801808000fb41016080300800251006b40801a0b150c012408002810ef04c832c0802c5901e46c800601b9a0005e16848c004406be7c00121ffd6800d20802911023194800a08002870453c080500802203014a20804c10dbf8006e2d013c02d408001f3013d3480d801adcc00180421ec00e0,
  0x6425404b2080856f000820803a0806811018414810e0a1970000e14fdf4005a080021d363880801c0822e5b000078800808002930629788004022890001208028750113dc80142b6ed40004080044900decc801a027f3800840c046000700860f010000c08032045c14004e146140022239215c007e0c3880004204de0400049973bc0284080284900059c83e806182400020800c6d0021e8801801d248000a080a39f009f6c801808007b50025ec80a20a4a600030081222f000300809808001cd337bb080ac08018fd000eb8803e6a712c00760807633014610803808001b70456208016303d74007808035bf0032648014521854003c08027b30030ac800c08028df06c7c4812c0804e4f001f6c801c0819b0b00111c802a08000c1d16448806008ba5804620468fc02240808acb00fcec800c091331d00001480dc1cc80c000e5098f000d6,
  0xae15400702884bc0002487b38008a0801cb5000c1c802a080959f003ef080309eeb70008e0800049048f9c80120197d0006e08020a10e610480580801d4b00a6ec800e0800ce5001d78800a2138ac00023ede900088081b67d000b40802c080cbd700153880422dce5400460801f0f0855488110081b2a70009f88256080b107000dd48224034154000c51b5e40016080c77f0001808398080035b02abf080d0027c9000180ae4800026924fec001608004e100da88801a080c6cb0004c4801cbc897400d83864fc000802576c0016080b4e5000f90805008030e50007908024080084100c00880160f3864004208004ff1a5ae880200803a0300282880ae0f229400240801b9d005654805408014d5338504803a975d6801561c791c0144020a0c000e0800b65004a98803c08012372c3c508006250fac00ba13e41000ae0800fa30644148118,
  0xa5ea9c002014948c006014cdd40070308a54001e080a7590001e080080800aa9007bd0803c083ea370004e88006173cb4010c0249540318062ea402760d3ea802040388b000a43599f80006080098f0447dc805a08014a1267d4880640810439001a4080021fed1c00a20805399000dd8804085d50800023afb74004e0802ee7001228803605f51c001c08007ed0026ac801e080aa59004b7880267e3ff4004008000434eacd48008080051b0df00c8028080fa510023dc8002058a68008408aaa7f000040804c5b37b800e608004431976d4808e19854000080801fd30effb080be2ae004004e6b15880212083f88700007c856e1f609800b00d7bd80040a8cbe8002a0231cc0008080197904a12c8024379cdc0028082ca95000864804408020b90006bc802804fa1c002a08028070023708006adbe0c0044,
  0x80c7390056b0800a043aac003e080128f0025008202080064725dd24819408000b3080015b3a454d008e0800b1b03cd38806c08002ab83bce0803008003e502328080480800277d87590805a08066b50036fc80501bde8c008a08029e301830883c008006d36ea1b88012080064d01145c80040dd97c00240f20340002c1d4500040080906d00057080a44940d8000a0e39c4000e080f269002018808a08005110cddd4800408001cd7c3c14802c22ba4c005eb77f98003808814ab000148805208001a5398b2c804808001c108c3f4803c0800617140b1480b60804f6d00086081d4080017b1094f8819c080011b0800125129601028e646854021e08137f5000208803a1e11f4005c080c119003b74800a0a6158006208055e70242cc8004126e7c003c028c8c00500398e40006081a1d100009880780604d8000c080031301211080349ac7b800440800761062980806608039250131d480161096c80006,
  0x80244d09b5b0802620032c0060092e64700001c8042408160001c08302db000138802408006170172e0807a4987fc00fa5b29a8002a080023b01dd9c85b20747c0002c6867e8007c01dc70002a08000e97ae6448020080be5b000184805a0802b9900af58808808020b90007c880180816ab900112880080801f51043cd880120801025056ac48064083cdf10003cc802c080ae05001114816808010af15de9481600800e2f01b654800e0808af1002758806a4af88c005429e6440032568fb800220802861002f648026080aa470022d8801808045c7000358804e6f4bac00420b6c7c700000880460803b9b00cda4800e0d588000a60f4e6c0048080179f01730480a40c269bb0000048330022ccc01b608087dd008c30808e081a42b00021c801208002f51ae8f0800c08068d7005208801261baa4001a0806d2b0005208054080146f0ea9688004078210003209cb41500001c8010081f7450007a4800e,
  0x640c200018080804b0026d08050080024b0e9590803408346e70002b880e0274ce806760802ea500071480240800053077e1480140e345c00160800269186960802008092bf000e20801c1304e8004a080148d0023e4804e0807393000508801c02904000143deb680004080055175a6b08008216d0000100800d8b04dd60804a080da9f007ebc803c7f7b6c001c08005ad023fdc8050a5e894006604f4500058080001f082c80801812a59000440801253003658809408002cf0ba72081ca085a12b0000d4801608001251dc5e08008da1770000a080194500303c808c09a7c4900001c80b8084e05900018c80b008001bb0edd2480240881ec008a280cd801060471cc025403037c027402f424009608022db069e70801a8e676c0046080059f00ae30801295934c004e080001d598cb080e608005cf0029cc81d80281ac001a37e2800084374b280004,
  0x101a0000020801e0b0038548022080a15300055880bc080119b02464080a22324e4023808005b315de24806c6c48b404a0080fcfb00410c80b808004bd003d74800c0e6f64005c081047b00316480300509ec007c62033400420801ec50050288002023ad40046a06e1800d804ee880020080134f2fd758801c08004cd16cf20801e080d565000f9c8006115c6800443614f0005203132c003c08003e503981c8006055a28003c035bb0003e44296c002a0800c9548c4a08006080024b0080fc801237aad001505bef70016e913ffc00ea0802d4304192082d6021c8c015c42ab2c010e0a02e0007c2cdf48002a9cbc340146080215b0b5bf8800408000b306b2808074037118000a080023300ba54805a57c510008c0837dbd0004d88064db9cf00002023894003a1333c80018149a480054,
  0x802e6f005a7880442828b000480800ce5341660801c028818007208171b90006e480421521c000660854dc30001a4800c08006b901cd1c80120801565099e588008082588001808016db07ec6880340a377000781939e00006080f2db0005dc801808005c908fb5c80120801f750014408038080023b00f610800c126d5800b208025cd02d20480d208002ef018d5080780a8e40007208008cb0499ec8204080bd7100153c808615c48800be03e0f4005001deb4000c080ae6b00028480f4075714008608038dd004360805808019b50f59108072cd2aec032608006473b4d40826a9ee16c00b8089b43700009c815e0868c000280807a9b001ad0807408004490935d8800a0928e6d00000c809808009eb0055dc801e08000ef407c9880040800b4727270080061ee13c00200804a8700a1d4802a0804ec10066e080a60819ee5000834802c02915c00103c8d5400260800c25009df08028,
  0x809f370045b8804208319e100008c80dc04bdd403320800bf5307658800408019db00390080060abad7f00000c80020800065080067f0552d100640804d290018d8806250849c01ba1c40d00030109d10001a08043270421c4809a08025bd017bf8802c06b150010c10312801c208f9cc500003c804e0801a2d051be8803807d4680036084b679000194800403ea3c004227c87000244075980008060c880052062484006e081784900051880060958f27000014801e08034d30025d0801c1bf2e8005a03234c008cb439ac00b8267e7c00141668ac00c0a47724008a080070903062080841ac1e802c4019e700468080032901a680801c0800be9002a18803c0801e6d02f6d08068197900001208000bf061b348004080db230036b480b0086614000a0802b6d000d208018054030001808001b133ff0080360800a8505bd64802401f1ac002a,
  0x229e8400420800b110b58c080080801d09065ab0800a6ccd74004473add4001207c13000b8080001743de80c0320800199184e04808e080018587c000801803f2d0002a0801aff02ebe4804808013370557f48026080002b080013308b4210016087670b00009c8056080d535001ac8805a08002cf006afc8022066090002408004930040c8810e08137d50000e480b6080017b016d0081420801cc9000cfc8264dbdb24017a0801d6900b4c08206026b24012a080089f0837608002080534b0245a4800c08112130001c4802e0e3d480032081d40500104c802217e8c0000c8236f80014040d00001007c9200020d78760001005f580007e080632f00069c800808036bb0005bc80242aca7c002a080042d0061a88078118e38011808001f70da68881a60800c6d05a02c804808001af00dc548204080ac9d00024480de01b938003414c6d0003c043398006c25d5e0005c,
  0x4d8440008124a5c00060801a87001558807c6120c0003808246550005308004400ab8000608002c57b8574800c50bbe4000801a69c001006c0cc0038080669b004984805a0800d0300b6308012080747b00056c801839c7dc001c0cd26c004808001fd8d1a4c844005e9fc012039aa84025208000a3026a1080a008000713b28308104846d28001610346400680805e8500faac80040802a13002eec80060801fe7004ba8805a1d5584002a08001b7b3a150800804676000c00800059300520801e0801183003034803604c17800280839563000738806c0e7c30001e3bced40020086bf5f00014c807e0801d751157d88054082303b0001d080880800061099a20801e08023350008348152799a80024a095124065c22a2ac004e055e880028a34058006608009072c47bc80200c27140030080127300149c804601ac100006,
  0x81dc21001a70801a3e49a400400800c8900222c801e08011f501a2e08024a46598000e106664000a0ca608001a0822d40046080010f0dffc880fe08166db0001fc80a208005cf0f291881c0bc344800d80801fb500eef8844622d624001e080169f08cfb0801817cec000a202a7dc0004085582900005480d8080042d9de7448012021ea0001e080006508000b302e26d009c596afc00b408359c30001ec804a0800bcb0025f0802a0800529004c4c8028080696500039c804201a1a80008080013303d318802886014800b0072ce8002e108dbc000e0805b19000cb08028559680009c3aaa48008010e5a8009c44617000783a2a60001c1b9ac8007411dd0000182e7fb000160810d270010d480540d650c01be059a800220080037317d24082f008005c91a46e08180b79ce0000a728994000e08004a3827ab0802e,
  0x1fa18000c0801525003380806c147c880028080024b01b828808c08002950440c08054080d5f500141882f408002b30086b080b80804e0b00984080c808ffe9500001080a608895930000b4801e082cf80044080049d071f60800410c7580092080074f00de04801606d128000e06d1a4002e080009502a7b080140800b3f00def880160ba6b4002605d250000cc88ee80010080184d022068805a74a36c000c08008ad41f424805a0803d9100070880d40800aedae6a90804204032400de080006b153f10843c08088f300c258806022e4f8000e143fa4003a08087770079088002080383500c26c805e0800c310119288098080009d0fbe7880a0080a475000168810408000531d06f0810e08017630b07ac806c080170900d8ac8028080969d0034a480060b9340001e01a31c009023708400663213d8006e1b13f400040822c550002dc804a490be0000a18aee4001e,
  0x804b490070b88012046bf4002a08074e7002420801c080121f064668803215025c006608001dfa24318801e0800cfb001abc80420808a5f001058807c080006502acc0c05c0821db700044882b8097b0800d00814a470007c880f60805e2d00b8d48024c6267c0026039cb8002a1dec3c00780805e5700161c801608002695935988182137354013815fff402d4059c4c008a5b441800500225b8001c080065b168f0080120804603046824801a0800c11017b288012111f44001608000a708001850aaaa9007208017cb0009cc81a064a77c00220827c4900033080c20282ac0064083857b0005f4813e0801cb50037c8804a63553c00300878aab00005c801e2d68c802280338480010080092b1c4238808c08019490f1f9080220806e750024248060080044f01217480669b60a001640800b9b0042e8806a081f3eb00024c80900c6f6c00cc12abfc004e08560470000f0808c,
  0x9ed4c00240801c4f002d6480340801ab100084c80060801c19062028802a0c768c002082e2bc002a08001df080035f02fb61003008008f505020080465113bc001e23c4a8007a0397b40040056ae400480e3364002a197460015c0800e9500e538820008132650018e8802401dda00016080637f000b7c806c13758c004a0801183215a0880280800e090442f8804e080293f069a8c805008009c7212a14809006799c00424b999800040800db70128d080420800f4f020f1c804e08008274b225080060f27b4001a0800125083ef0804608000a708000bf03080500aa032c30002a6be2940120190eec04380800fd100251c8208080ddab0022748012080413b0032e8803e91b7840018080dca90001c4801c030bac01680a70340012084e0710003c080900821d01000ba080720b45ac004a412c780024080032900506080700800a8b02fd0080a2031ee40032,
  0x8002a100d818801e080283f00fdd4803e077530005218fc9c000808006530a04b48148080136706e0dc83180801d89041f7c808c194d5c00e2539220002434aec80026c08344000a6eb69800560837c6900016c801e082d4bd000b30804603363c001e8681580068035e7800d808047cb00267880780cc3c8012c08078830047008034080329f00115880da10fc3c01ae5726e8002a08000e9061b0c802008631150000f48012080007f01f130800408169a50005e880381ea348003608a86a700007480b808022250522cc80901b062400500800fa1005f44810e080186704642083b808006f769b2b0810a17bf2400d201eb6800220b15ac001e01d6b8005608000712a7a9c801801ad340010080201102531480a20f5418005c08000b32c8400801c08001eb071fb8802051fda800a604340400d2081982b000168802a2a6b640020,
  0xdfae401ea5fc91000541e4968001a080094f0072a48024aa4c64000ac556c8003c0800aab195d80800805f8d0002a1e656c0046080055d0b895080e408003e546fa8880800800db7012d18805e08000fb055c8c800e080470500ab1080d808095ad00304080dc0cd60800fe08065ad0004ac801e14db30001608068ff0015548072081ec0700024080a40a0bc8011e08013eb0173ac8056080f40900041080180ed860003a13ae44007a2952f8005e03900c005403fb64006608005b305140880920800a7f00242c803008006c567667c81c80804511000af480d0063fcc004208000490ec7f0812c034ba8019429af70006096803001e6081e8bf00173c80600800071092d748064080010702010c80120800c6d08b66880329fb1bc007e080061f01212880580804f6d001998806c08085630002d080a406f148002202edac009008006650269c4804e,
  0x8563c002e080152b108f18802a0355d4002c10000593ca84480a01c5e4c001208018551858c8803841f8780294080022d025c70828e0801073001a24803435892c00060800089382020802a020d6c00200cb81d9000004805e2dbd30001e08007ed03c3cc80689b75a400a846a5dc003408021f10013a48006080abaf000300805a1696d400540e2c74001e0800f7f2b2588808c09b17001c80801349347e408006081ec590000ec802208308210009f080200800b6527f470805808004630c498080240820f8001e080353b004b6c8024080001d320c1cc032058930002208000a703ca5c804e0f969000260801393000dac80ca080015b04e4b081c402a1d8039c0800e95010d50802215adf4001e080013700fb70802a080089b6a64dc8102080955f0005b880020800463025fb4807208002bd005b70800408002f947ee18800c08005a7009cf08038081739b00028080b8080b3770008d08086,
  0x811a91001e60803809b7a8100001080105478300062620ef400120abba800c608210350009dc800a31d7780056035f5402b008a08af000024813408164110002e4832803576c01ee080103d00320880065abc9c00460812fc1000c90802c0800bc3001dc8800c08012290066a0802408004eb0a37788046276e4c007208012b921df3880420800049080008b8b7005005c0801aff000c2c8006080d711002960806a1bfcb40006080024b04308080c00800c0748630080300810a410050a080da0804c7900667480720213c800060800bfb00505480040802027015a8c803e0514b800241bb7500090080052f023bd0800a0800c110021b4817c08653270000d480d6079b7802fc0800943001be0824073ac20005408080ab002c98801c56b8000012080d4810030b4800e0801391096ec08016070fec0006080017b0cfeb880960807a5700d7dc803612ebb0003814488000640518880002,
  0x803a1f0003f081dc080ce93000118802a04226c00de086915b0000f880c408000ef0659a080a809f7500194081e8cb0001e882280807fcf0040b880c4110df00002080a0750005bc803401aae4001e080017f14fb98807e080417b0023dc80180801c3d000bdc800601fef0002c1b90c8000411acf000240452e800080b9e280100080275f01e88880560873b0100002c802804e0e40072080018d01555880cc0812547000180800208189d700016c809c08006112b4d8c804608d7ec7000078805008031ff01c2c880aca34c40011608002e3017c14801808009c72aa424806a08284870002d0801e43ce8400540476c40038080c8f9007a4483d208045af000358800c080071301018080280800dfd02067081020802e6f03d88480860fd42000280820fef00153080660803bb7005784800e080092b006cc8802e080368b00546c80cc6d7a2400b4080001d08001e714e26d000e080012504c3f08016086f14f0000248012,
  0x577d400180800035080016f19c6ed002a080058f0536d0804a07546c001608589310000f08044043798005a0d65a400100800281065cdc802c080146b00357480284083cc001a080166f003808801c0883ebd00006080267798f4002a080007f654a4080c6080065500b1bc80728b9e5000be0557dc02c6080004707df6882380803f5f01a358830205a484003a03cd20006c08006bbbee2e8801e08066b9000444801801a4e4000201f41800400a5a68000e11714c001203fae8007272a4bc0054030d9c001036b7fc001e0800c5f3be41080240800eef248e98803003412800c008a9ba70000788048082c5eb0000a880260800043080023b04eee5001e4fd35000300801849000ef0804808011590076c0801c0c2d78000e07b6f4008403bf2c00f41d8c1400a408004c72057cc8084087d90900007c80120d2e98002447e9c00088,
  0x8000890204d482386178bc0018be64ac002c1efd1c0078080059f00590c802499400400100695dc003c08000a31babfc808409aa34d00000c80a20800595006570801208001b708005d501376500120802fab08de28800808c0025000068811a0800cb301eba483a21ade2001da0327dc007c051954000205b81000405d4c50000e259dcc0004080055701db2c80480801a2100a4f4800601b5d0002604763c00240a4e3c001c080990d0002f48030019794007a08030d10082108024026d58003408003ad020ee0802012c3a00016211854001e080438b004068803c080179f00660080180938a9300003080325e2a24000a081f04b0000d8807e49c2fc017c0823ea3000074825c02f8440060350c0400f608001bb08005d1009601003c068ad80390090110b00001880dec18534000e032590003c20f108003604708c004c,
  0x124f1c01b64a8e28007008002690093a881b608a388f00009c80e0084cc9100010c80c408009f732c43c83ce08052b10187d8800c080016f080018d0f61a1002e080235909fa7480209a6b5c003a12dd1000a801aa00000c080001708000710a5529000e0fb1c4002805d0cc000e080048b4f2b20806a0803eb90299f4807408007db0090ec80720804c010025c080407d184001a61b69940160945054010e1c9278006008038e3003df8802a0845a43000294802c159754009c083fe6b00033480d6208a8801280800b11897f88807008026f504903881c4649d5000042bb378003e02121400124b00b801ae08001f3080021d06678d002c20835400760816171002b9880322fdba4002a0e97d0004864928002b0d05d20020008001d30519e080100be500005020bca0003a3031ec000620e560007203ec7c008602f8d00096,
  0x2877c40082174558001e08003fd1c19ac805a028de8008c080080532a0a0808e06a47c00120800043053ca080260800a6100f85480f4080e7530060fc80246ad36400362b489800b4080148d011bb080d24da4140038080b7d100019480420a9208009c0800e2f00e38082140800bb7264e58800c080008b047ac0801e6291cc00120801ddb0143a08042080240500d79480665bdd30002c08059e90026c8803605a404008809d854001a55e4e800a8081e2a10004b882982661d8030e0e6aac0004080009d0217ec800c28c29c001801e54c000e95108000060801aad131374809404b09c006c5712b40012080035901e1b0800e0db23c00280800c5f0103a48012310740006608031b10048248066081fdd1000768802601de7c0006080121d0efb70801608000950800281085f5d00300f171c006e4b80c8001828f3580012,
  0x800b1104bc8c803a080052f47e23080e408005ab0f4de8803608178af00024c809202df0803d00800fa30031c88008080169301adc8804c021f300036095a5400380801db300acb480360889921000068800c1b5f9000d80df1600046080043f006234807a08174370008e08030080097757ea40805e9c6f54003c32acb4007e11e770006e0800377008d2c8126af079800420800f1700d3548180080051b01dbf480d008f0c40024ac3efc0018081b0e50000e48066099a800018c795f0000e06ee94001601a898006c0800527086df0803c0a28b8000c08034130007208012081808b0002c4807a080cfc50017a8809a7dc8740084080029508004270059c5007a08005fb0403e881c224e0cc02647441ac003abd367800841821900038248f6000780800c9d03bbf0807611a7d4019a0800a850b7cd081600800eb924b67080204f9ab00012,
  0xc729690000048024084d4dd000104801e08ed00001608003f5007bb4805607df08005e08035bf00885c80140808f230007048034140cdc00180911ef900002480140805029001fdc80160802a83002d78802c0b2000000642feb400960800b6f0a8ea88012080468100554c8088080122909cb3480622414f000c41fafe80344037c4000e40b2d0800e408000d3129710800c12ee78008e0803277000684802c08017b9001a0c8018b96d64001ca9518c004408008e16809cc80480802033001dec81f264c9c000c00804eb30332c080280808f15008070803008070ab000f3080900800e17002b5080260535ac014408085f90001b4801c0d6b6c004e08000671b29e88084081e4310000c0800c080501b001008818008035090077e8805043c6b8002818ea780066062f340084091464038608093e5004208801208013571db7d4801208010c931745080300a0b4e30000108036,
  0x8089b90002588134080094328a9508060b0edf00028080153d100320807e08000df01f194806e2fbe0801209f8888001009a4871000018806c0d821000022b4e3400060800067030d408016083719300057c804806cccc000e08000ef0316488016080016701e744805408242cb00024c81325ba6d002ee08045d90083048018080385f00a32c807405ee340234086260500005c8136080017b01b58880120800949082a3480c808a2f9b00004c80780817ac002e0800647080085d003379008c488ed0001808001b7014660800601bd840004080188f000fcc8066080010108002dd03f541003605abdc001e8b20a80038080416b0134a880820a2dbc0042073aa0000e080197900a1fc800408013df02e80c801480d63400189a7c9c005a4249d0028613830c03ba45e73003840336d8002408050ef00bfa0805a08034e100addc802008000e3080011505300d0012bfb6880042,
  0x800a2102eadc803c08016750425ac8006067ed8003608020b900824480620800107570d288028062ef8002a0c70d401700800167009d6c81c00329040066080166f07a50880c20807489000b24801c48e48400080801b59000d348046069c30003c080003b0abc4881520810a330005e480347f0d64002a0801f4b000f1880127c5dbc000c0800b1b0188648026080263f001f90807666299400560801163004ca88006498acc0120153b44018008018550067c4803a08000c508001af01dbc9000e080046302a284838a0800f7f0da5e8804063b0b8006208118e5002734815a075630028401ee98000608006d903c4e48022080875b00ebf8803c082cc57000180804e14751c00267c0d68004c08001cd0dda008036080425500219c8054516dec0026085be950000a0804e2397ec016c2ec44c00660674a0005a6bf33400080336ec016e0802f83000d408034,
  0x42a7a0001a07bcc400d608000a771bc80804a080baaf000b5c801008005b3033e3480320ac168005a535bf40018084938500007c800c0800a610ec534802202194800660801c2b0087b4803e02e12000640800067119b9880984efe38002e18ecdc00320800f2942e2a8801e048bd4000c08017cb0117ac8030235d5c003c0808ecf0008fc802201a08801620808a5b00b4e480140800e8f0013dc80ac080037300ad34805001e76c00221705b00030085f0b100003080380800257191440800601e52c00fa0801ab90039c0833e0803f67000ae48018343e440096080101f00171881a40802cff012b208090080033d0ce48080d8040eb0007045d170000c0800dff004d28801a081442500022c8042080026b360820802e081fd6b000ce4805c0800611023554800a49afb8006008003fb4a5188803e10000293f3cd4803418f0e400785c34fc006608003c7154d2880c6,
  0x80d6c70007a0801e08006fb014dc4801204f400003ad0d5a4001408f601f000014805e0801367001308805a0800cb90039b480060c3bb8005c1d4130007008003b90062d0800608003b30170ac805475449400600286a4000e0423400030080002b08000b34b17e100de08024d9001cc480d808001a500bc0c822e0803aa5011d3880d20745b4003408034d301faf480960800b93a6b12081ac0322d8014408001f3080023304688100d008148c3000960805c01ce8800700800e7d1b9e5880780802b97000c488008080008b028d6880520a55fd100000c80fe0803edb01da08801e049604002804f194003808001b702a2bc800a0802593027fa880140cc890000411e638003e08002f552696c800427ad0400120800d3d037bc080a8080098f49f6b080685209a001320d85cc002208001d30084d8822e370aac04fe18e8e0006206109c0064092e64500000c8038146e1c0022,
  0x8531df0002b08046027774002acdbdb0002c024c0800cc080025938e40080700929a0000e080d16b00037c80c40800469314214819a0800751036d5880827f605c0026080c953000178809a80937c002a0800125038c108024080a463000bb8804a080078d01c4ec800a0803941005b80801e0800d6900b934812871834c03001f04cc002ed3c1e8003c08650830001208036046c74000e080229d0060c8822e908b0c015cdad5fc0010081b775000144804e083cb8006206a5f400220a6440003653cdcc002a0804603013b008002080048b03d85c801c0806917005d0c801e47dee8004e0346ec0006080582d029b2080c608000830800137034c2d002a0234000032960b14008222eb2800ec0812653000140803a076b3c0006080009708001152fa9c1000e141ba400f608767570000b8800a0c56dc024c080004f080017f15ba0d02940801c4b0009cc8002,
  0xdd16c001808036e30060b481c80800511469ac4801ec7d3a0001e68289c000202b460001c08058a300ab188026080040904ea9c8018492284001e082c0530000708012080102b3979fc804e01c090012c0828c800060800f1706212c800a08a505b00001880866abd7c000a0800139080022307ecd900fe08023ad0038d481ba971c28051e0800067080006d077595000429f814001a0812f83000a30806a0807655002bd4801401b7c4007808000ad0187f480163b95f8002408005e70c6210800e051a34002e7501f8001a1db52c00300801349016f0c80160b554800bc0773e0013c084318001408017c90836c0800c1b050800340804b77000fc080120801e2f000a8c800e1ca60000100821eab0014a080620801f3901665480520819495001608804e9e976c012e01bf8002dc063cf8011808009f549ef48807e03eacc00e091f75c0006,
  0x800b890030b882a60801c8b001f348006080036d0b5c608016035214007a0800ed100bb408070080003d0532e080960800977005a0c8024080125f001eb4800c08004690941ac8002bb439000b8080358d0043e0800c08004810034088158082390f00033880d6076194000c7d661c00300820c1b0007ec804a1a9de0000a37dbbc001a080af7f00195881321d61ec031e080224f001988819808015670011a88016080100f0052a4800cdadd8c003c08034910004448012190ff8027e0800e9b0016e48030081190500077c80d208043e700f478802a0faeec001eb84ea8005809220c9000018807805a8b800540b8350001408012df0a17c8802e4e02ac00180a7345d00000c808c087b9c004826201c00100800e950f9e34806e08129d3000b6880ca080049d003ef481dc0fdfcc000c080254f0036c4816c080279d02b6d482d8080052f0ba28c810608001f36eff4080e4085128004e,
  0x6297c00020080031d2bd18080b41eed58029e0804a7d005d0c8066069930014c0806ee9012268801202e8f4007008002bd792024807403ea1c005408005cb0026748102080283d0009e0800a080555b00105c806ec463100016989034001408050350042ec80300800985071bf480160825f3d00009080080805df100110080820b65a401160801b65002530826402d0e800881ef5b8000e89b9fc000608008f9004810800cd269c8001c08044450094808104080057742a5c881bc08003d1b6e000809c5c5e580232049df4008c39dec400280e9a84008a083fac70000a8802a080001748f68480124aa5d0002a4deb6c00e6a9cc7001800801b47107d50804e082e64b0000ac800621e1f800420c4d985000004807218f8c0000a19dcf4009002a0fc00060dad0000060231b40030080659300096c805ad3f3e000d4,
  0x800e3503c3e880d0946ae801e20c0134001608001df0373f88066080e4d30002c480140dce34001032b0a4001407167400162137e0005c0232b800c4a62de000fc2fb668003e08283e50001fc807e0d84f0010c1a94a80090080026b02a13881f208010210168b4819808000bf0319bc80180810e47001ecc808408010390076a48038080aae900035c800c08002653d0b64805a531550003c263458014aaa3fcc002408001eb02b154806a080af570001c880e4053b800026081790500017c8018080562301dcbc801243ad2000ba0801e070fecfc805a0802c690006f8811419ae3000366bead4004c086f73300017480240801a6b03fbc4800808010870383448034080088314ab04815c08008dd00ac74803e067868000c08006bb009c80800c650858005a0c73ac010005490c0014046a1400c6080319f008f00806a0828ced0004bc8036,
  0x607b0009e019cfc009402fb5c0026080074bdb4900816805ee50000a0802f11006a7480740808e910001ac804601f5480024080030500c120801209ba24001408000470ed6f480067647c8011891b7680080082ea71000508804c080440b0009c08024080079d010f0880620805e27018ee480480198ec01180e954400860801ee300549885aa080431f00cf3c805a080013d01a460802c9ba428002a0808fc0010266844001e055578005413acd000240280c800203a1048003408261a70009c0800808043eb00caf08076080031d042c8480322d7c60006c080164f0041d8800a0c0294000e0804111002188804ed2970400280800d2d020364812e08000a76b66308148603d80002610bb2400042c8a3400120e80f80084080273500270080783b9a90005c082fff5000188804208000f10331e480f00830289000974810e,
  0x8001c108723482ee0965cd9000018807408003fd08005a7007cc1002e3b79fc001e0216a800361f8ec4001a09f2fa9000008803aa7994c0006080553901d5f8801a3f392c0006080098f015b0880300483e800340802a1d000f0080680800821001cf0808a0800eb902350c804e0800493023c8080120800a674567348046080b393000bd0833e08038cf001264837e4a9fc8008a20b87c001e0800f4300a9d8802808007cf170ef8803c08011ef010a4081080ce07000721113fc00ea0294d8003808000e5022468802a080247f00c2248022080005908004e1064cb1004408003b9004648800612b96c000a10000610f61988036075d2c00020803db50003c880d0023dd8000c080006d02da20802c0802dc50009f8800a0800af34b2b8c803c03cb1c000605169000060801b91165d8c800208063ef0007a0800608064f10008cc8100b23974026a08020b101074082e20802ccf0982ec801409a90390000148112,
  0x81ef2500015080b40800151080035f0193690036097c95300000c810a0800e4b002c0880f67dec9c008a08249a10003588492a7b88c000a0800dd300acb0807a227f140004780edc00140a240c00041ceb640060085f76d0000548006080181d043e78808a0804f630009cc8008dac03c00280ae89400723ab90001f2080030108007450050f5005c083633b0006ac807e08000e30439b8805402b6c0003a080264b0bdb94808a08003d76379c8801e0800a6f0c9414809e080570b028e40804208001b700c074809a080015b6032e88054bdcc60006c090d08005c092110002a04ab0c0006086f7e70001908076025be40048086d87300003c80da4a4940012c25b66800460ffcfc004a765ff80106032d3c004208000a7046b18825a03d2dc000c080dcd500032c801201cf2800060801b310404a480c40803e23006eac8030997a1c009804c60c00d0,
  0x84ae4b00006480840756a40016080052700342080540807897000be88006020e740012124278000606a29c00144954b4004009e81eb00000c813208033790012308006085647900006c8074085f340130080068307b8948230986054011e08008ef0b9dc080c88ffa70002a71083c03fa0801079079d88805c0b3690006601fb640006043918001608000a7080020b0e1cfd00660802ff50008a080240801e4d035778801254bd24001a08001eb0182c0806c080026b0162e8803a08000e5080035b0632f500ae080060d6749e8812001d47800920821e2900011c832e080a1ab000ee880140863f0000c080071f0060f8801c08097eb0010208020064ae000428d5a7c003c08000c504aaec80d61e5fb8000608054df0006cc811c02e57400540803ea10013cc80183054f4021c0840f85000044801c8170a4000e41c8d000a608015bb00d584804e0804b4900fcd8803c,
  0x814263003770803c04bef8008e0800151093ce4808602bb500024073a68004608023c50ce1fc809e1a1880001c08004cf018c1880b47b64200066080159b04263c802608196ed0003988234080031d0bbca0823e0baa14018208019b101f8e080e408050e3014a98806a08001df01aeec81a608005cfda8ec88018080136d01a6388006080ee4900067c8016080110502c55080660800dbd0017f4805a9ff630006008056330008708054080b7a900193880920801795001ff4800a08df9000320800223006cd48036080078d0060a08036080009708000c110ed3d012c3fbc9c002e087275100018080080803c4f04d230803a080124119e9fc807a16e6e8002808006bb00b208803002a91800c80800ceb00d958813e39763403ea3dd6c801d4096c700010080247f000f308042110a6c008c080ea1900166c80de04f048004c0800377078840804201c47c00121adaf8003208002f50455e48030,
  0x4d421c003c08131e30003b4804208014cb00198080200800dab00e740800a0a48bc00022c3e8800a6080135d021d44801e2a14a0001e6601bc006e08091bd010d78800608003f108004a30041fd00462c8a100038080040f007580801608034af0656f484a408004096e9a24804e09a8f0005a0830bb10003248056080b1b30042b08036080092f0018dc802a0847d9100005080121aaa1c000a080010d06d008801e0ffa74004808000e5080010704365d00142a45a400120800095046d00804204c21400240c4edc000a01d2e00018cb127000620fefd4001051a9d40002028e880036082ae8f0004b4802208014bd0601c880a203a58400e008018c100d9c4834c0e403c00d2096d68d00001882280800277035d188008070bc8006a080477d001efc800e0800eb90cb198800417c0400020026680000a32145c0044b3647c003018310c002a,
  0x80285d000be080160254c400022fe250005a0830c3100004c801c0c5cdc00666ecb38002c074c6000408271600012080014b010914800201a8480046080013307131c842009271d500000c80c0315dbc0050511e2c000408001a312a53c803002594400060f1c08005408011fb3a3d7080d8080017f04e600832c0800a6f0175e88016a912d400c60802e1f099cf08002048e84002a08002a501094880040800fd32df1b080380bb82000040800be116d0b880420803c2901251c80920610d0002a0806ac100560c806008015bb0049dc80460808105001d70801408005c91f01388060080033500e428800a14f37c00bc080275f0267bc80e87cdfac01e6080258d006cc083180805623001e3083320f008c001208544af00035880cc0803d97000a30801e1471640016080b4e3001458801a020e54005a083d84f0000a080180809a55000310803008006ad6efc50800a,
  0x8000c707053080260814099002b4c80ba39a150003c0805d95005218803a34a2d4003008214b500111c80024040000094080006d695208808a0813997000e94802a08005954469708002026f54000a1b2238004201df9400321995d0001e68aaf40064032cdc0042080007110fcf8802660cc94001e080a98500bc608288682e50020807cec000180823a650003f080260800c2f196814801c088d51b00003c8054080040922be04801822362c000e0800d2100428880700800ae7003198801208001d300e1848042080007f030e108084b04348004e72cd5c011c078284005808016d9009f24811c02c8c4005e5838300146081dd77001924800608131b3001f188022c79b0c009035b3a400e62d4828046e080b6a50003bc80100800f95035dfc800c080d2e3000744805a08005030159008078020850005c0e4bc800f65ac8fc0066,
  0x8008216353c48026acdb90000408007cf2cf47880184c5f48000c08000170ff3c080020b6ce40046080116f0263708020081f5c1000bf08154097ee250000188036080082731155c8072090e353000048805c0803ca703af40801c0803feb000c7881aa2d299403fe1a727800b205196c0018337fa4004e1ba3c8004408005cb01f2808006a52924007e088f90b0000c88018080465d0112a88042c8102c01120800abd00396080060857f4f00003c8032080430702977080be0803c6501e294800804f654003c088bd0b000034804608030a30049e080180d4910000808252b90000a0808221e454001e08004cd019aa0801e08002f900c68480201e26e400349f173400060800329019b90803e0800d0100c13c801e500a8800640585f000560e1ac40048081417d003994804603a9f8003e0688dc00060801c8d000c2080de519244010e080026b0e657882bc,
  0x8006a3025a44803a080079f002568802a24ba6c00e40805cbf00033c802c05024c001c08000b3037f14807ac68b48001c0802e0100447080d2033b9401d60806ee300eec0807609bfd5100000c803808016eb033334807808006cd292154800a080015b0307208012cf4044001408055fd020dd4800a0805d19003d808032088664000652e0d0003c01deb8003604c8ac00a808007130033f480660803a670170508010080a561000510800e08263ff00013c8016080035f0050b8830206805c00220daee00096080062b006294801ecf75180050034a68002e08003370142ec80240805c0900fbf4804e080430f003b5881321b4fbc0062080003d080013703bb310292082f89d00021c80d46074240016073c98003c080007f080025f0e3e810036080094d4a0a548038085fb6100002c8042080080f161a20808abc030c006a080100f00e958801a3daeb4000c08010a5080744810e08837e50000d080fa,
  0x80682d00163880c605cae400900824e5100033c801a08047ed003368805e95e3d4001408040db030d4c80360924e67000038805e08004638f298c80622b6088001c1799d0002a03db6c0062082ca49000b388004af6350002608006230146a4806609086801360801837007e6c818808b747f0000a4801808003fb007f04801e026e900010080006108000a30299d104a608302e300013c825e05f758002a08083350001c4804c08277f30001d4803204c4f80016080c7750004ec802c022e8c000a4b6a20000805ddd00028038340001a02bc7c0052080025f163cf880182cd8e800740801073023f5080ac0800df30249d8801e080474d00c12c800c08041bd0159fc800e0800abd003538801e0a05ec0084084d0390000dc803a06ab9000e6084a84f00011c8016080067f01c8188030080055d00fc48807a26e15c000c6ed62c007008bd2c900005481260800049080081504fbc104b2,
  0xbd434003c0809bf900143c826401f0dc00880804c7f038094800c0803703024edc80440802d6108794480280817ca100044480020868f030000a08016154824003203d61000240b48485000008802e0802ae3034ac48038081474f0001f4813e0802fb30009808010080582b00222081ca0800827001eec813c08030bf01e4d4812e01b788000c0802cad0024a0800a08005152c07fc800608007b5013d408048694830000c2fe8180006080730300045c800208081b300020880040a3e00000605094c00260801ff302fed88010346668005408042cb001ce080480249f0000c080033d0070388066048ce4008c082093f0013fc821675996801921802cc000c080a0bd000efc80280b7d5c0014065794003a088e00004e0a1604009609a8d8005a0800a310018b481920800059080010f04c0e1008007aaa0002a0800f7f0390bc812a08051710004688014080de4f001010816c,
  0x23700001803a8f000546406f800aa080a49b00034c804839273400100800fa10121748072511a4000620801b250748b480be08005ad02f700826c09f4180114083a76500040080640800ac10021788018082ae8001208000a312bb8c8048293364009e01a108001c08001010eec2082c608009c700fc5c82042888bc00767de4a0007e09a0b2700000c802008008e9371f54801609081df00001880140815fa1000df0802a0960ec004c06b2ec00b6051818002e080ab010018fc805a08015170285a880068c523c002416c7040020362b9c021c0822d510000ec804e08000a7841c008022080161501a7b4804e0842d3700006080080faa500084019f1800e89a00c80126082f1cb0007ec832c0804bdd017674814e080025700c40880080b0bcbf000008804208002333b3dd48046080058102254880066ae81c00187d682c00420804963000588801a,
  0xb68b10005203758400f608056b10012c08152086e4c7000044812401ae8c03560809881000178806a08001c100918c802c0cfc04005835697c00d40806cf50078ac807e0800c950a96788030081089d00014880460860aff00009c80020b55b80064080033b4931d0801219a3c40014050ad400823475e0000e08148fd00181c824a02a150011a080189d02f904833c08001330e3244808601bc680012080010d049714808e0ebc68001e1ad474001a080013701a9a8811245c83401be08011832ab7b8801608007b502ab3480500803c35007364811a73e3b800160cd85400a408187d90000a4800c17aa84002808001e700d1c48066084c3db0000c0806c080189b2143c8803208008c306aedc804e080157d000ef8803408000132adc8080026d646c000c760c6c02040819f33000f1482a603b7b00018080011902e520801c0801bc5030318802a0800ef9003f54802a,
  0xf4e280058026ef8003202b714001c4e1af4001417dcbc00668ad97800e408004c105d14080f0b45ae0007e0800239023a1c80ee175e180038076a68000a11154c004808000b3a0673480300800469003d8c80d808eca40008080c31100046c8052080439301ce90800e080013d104fcc8072080138700ba508006036044002808875890000e48048c18edc01100360a40282552f20040008002d708003ad0068a1002a043134002c03c5fc00120800dc70089b0803c08033f10030c8800a0e111400d88b25ac0036b20d2800ba08000c11878fc807a0e86c000220804d9500b01c8038362dc400360819769001f6080241481d800545acc70002408005770210e8802808000e902956880ae0803b45055b0c8042080037300c91880e4747e7000200a1bd000480987a0003c0a06213000008807008001b703a60880bc,
  0x8a00270000888018019958000a0803ebd00ae848062089f761000050801208011d7004c2480c408001cd406b6c80b023954c00340292440008080026904d7ec810808a449100005c803a081bda9000978801a13ff6c0004080024b1c3b2481e008032d10564e480240803b5f003144803e0802fd1008408804e08025f7027514813c0800f67026424803803a53400ae0806c97006ad8800a0801499006bf4813a080098f00f200814a036aac022882b52c00cc0806d61020504809608000e908002ef045bf9003c0800dfd0010a0801808015370298d0801e080082701daf4802808042190110f48032be1140000a0801ca3122694800c0800fb50015cc804e082771b000108803e02867c00160800d2b0032108024080002f080011508edb9001a0a249c001008000e908001670463d500e402ab04000c0800a6100d14c800c080044f580be4839012be440254080a31f00dd2c8034080341b00096c8038081f2d700007c80ac080463d043b0c80080807ea700037c8036,
  0x4e9aa80016080092504a904801e2426a000663d8bc4006808003550c1754808e080004310321882600c9d2800d63a68fc00800809f7300364c800c080064d2d568c820a0779f0016e09e9e401860845a8008a02a824009c086888100014c80060812f49000410803a081605500045c80065358f0000808000f10d8380801608035bf0741cc800e0802acd001898805208c293500003c805a0b6b20007208013ed2476148030080bf5f00168c804e08005290618008002082fa3700021481507a108c0010080b69b007074804e442ce0001e0800b8d6917948066080169f0573488012080015b10cb54812c0800bc3001a64827c080491f003aec84a001de6c0058609ec400a4080d315000d1c8004080082300a77c801801db5c00481af42400140866cc0012a01cf80046080030514a6fc800839e66c00840cafc400060809a0f010378807208008e101dd148006,
  0x800eb702316480be5ae0e8000602b26c0002080283d04cb5880720821ae5000224801209929001ae0800655004d7c801a080060700fe00810608001b11820f4808a0801d1b0476a080d808703e500003081fe080d6a500141c82c60800095050a3880940800049080016705dd81001257d08c002a07c6f800442ad2800018403ff00010081f0390013b0801e04a484001e7d03e8004e08032f900af2c80560800c7720b01080121a0e1c001e09b3f0003c0806d5d01e388803a061d64001407e644002808000970265d480b60844c89000040806c02b8680012080e16d0003bc80b812a95c008a08097390092408200b59e4000d80800d13004ed080ea08092030026cc805216f15800788b621801580810d630006e88234144e90004e0dab240082080006108002d702f2b100ae080ab0700051c802408017c901395c80120815aed00046880b00819d050001288010080161b0044e88050,
  0x822f8b0008d081020900e4005608017b9000b0080b8283350003e081307f00010c804e08000f10443c8801ea760e4001c080259d07b78c802aa92390003c0827e69000108800608003ad00dbfc800c01979400900801af31e46a4803c8f58b400564cf450003408020fb00a42880440208a00046080006d0800083020ea500d2080003d080041b0a54b1009610000350ec61c802608042550110d880408ffe380044064eb0000c0de2980196080112d002694802401ebac000621eb9800844c2870001a08001c101c94c804208001392e41f8801c6cd26002060801a7d006824801e101468005a2cbfb40018041c8404320839ec90000b080043542e800d208016e101058480020804ed7002860804215cc8c008a08009f500965880221a18340074080599f0004cc80c408001eb00b2bc8018104fac000c080086910217480a808444d100024c801e293640000e,
  0x4662c00660800b6f020d4880080803481016a08801e0804e9b004984803a9bfda80036082ee6700027c805c45bf6c0022021ea0005c08000a7078c58802a0850cf500002c812036e264021460a41c014c080002f05ef1c800a08000a3080010764fe0100e00801147060c40800a080081503b4b480200481ac0058080061f09585c807a120548000a69bb4400300808699000a5c80843c837c0002945788000606a30403d608076c3006f9080147f767800d62b44b4000e080ca4b000b208084059b78003a080b579003c5480720806371002c40806208003d70053d480d6bb02900146080042d03bd94800a082a08b0000f0802c08002570800985006e1900221321a400367a66280002086a72300013c801e080fd510012888006088703500006480283e8c4400140800ce5228d3c827002ba6c0042080078d040d80807c08000f142be9880c2080393d00452c8414080037108005d10083e50016,
  0x1daf000ec0413780028080013701183880b60715fc01680a8ee4031808505150000bc8024072fbc004c084b71b0002ac800608009e3032af08020497b3000d00894e430000f0803e080b82d004f0c82da85c4a0002a1ce8ac000e090cef7000010802e080059905036480ae080041b0081a8802c08006df053260800a08003b900f32480ce694630007e1782bc000408018d10287648072080085f079a8880380803d7500a888802a04b49c006c1b248c012c05e83400ae08035d50055e880106c51180066080201b00461480c014703c0254080306700194c80a6080478700c8588006083ca3300003c803201d1c800b41e3340005204a42400e403960c000c0800c9d01b23480ce08071fb001d20807008007cf00d5c0803e02bc2402a00804aed00fd248076080358f007cc8800689d5040002222ba800640300c00032b09ce40064,
  0x8003050334c0807008003010735608006155b44000c03ecac002a0b11380056080075100bdec80d008004450800641004e9d017c086c71b00005c8174308cd40030036e8c00660803d0d0023508048302200005808017e1000e10804808015290018c080420800185198fcc804a0801ca508ddb8801c088c39f0000f0800e19c924000a548340018e0c01233000004801c0b4ce400125cdfa800060812a85000684802405d3cc001e9004980080080be8b0002688082080fc610017dc80e03558bc045452b4bc000c100004955f344803208011a709daf08010023310001808003f1091e008030080df130010e08036080010f27abcc806c06a9a4007a37c92801a808013ed0a9f08801e3c30b400982a22f40138082148700016c800a080059f2879588012bef26c00544a66ac00c2172018000c450ec000341096f8005c080217d0606a08058,
  0x80027703a7a0808c08002b337fa788072080028305707480a6ce2368000c08001d31158c0801e02a00c00200800c5b36d5ac80100b007c0048b94b94000808278bf0002bc80ae0801b23024968809a0801a51041f7c808608000a308001eb019019001208030fb01f964801e08118130011a880540802513012e2080280802cef000db08044080116f001238803c3fdf3000a0084245b000210801a162c140040093dec01ca04125801a2080427d02898c82be08029230044e88018080a60d00490880180855b2f00010883600810525001c08810408000ad036220802443f2e8002408013373067f0804e080198101459480060801c13039b6880040858600008080073700e6f0805a89586400127803c8002e08003ad015e948024080003b040074801802355c00ae01d20801a0080a8e5000778802808004092c18288038080120d0fb158805e080383500bd0c808654bc00004c1259880122080d2fd00142481f2,
  0x7fa1c0002080af13007c408042080997d0005fc8066080009548d870802808003770b67608002080013902d1fc802e0802da909a2c080981cf4300106080008bc89a54803208009e3a82b60806608003a9008aa4801808028130014fc80468e69c8002a080b06900030c81220800301d2c580806c080139d3148a886c625609c00660803ec3011330801c08003470390d880020807db7003244801c0808b0d000bac80480800c83001854800e0828ed10000b0804c08001e701f1888030968d78001e0800f4f00152480560a6e66d000010803c080b48000408002597297b080fc08002a5008148801e08002f5007464802c05f0fc00220800dab002700806c04b9d8006c0807d6300021080a4029c08006014c9a800482319c8001e08000fb11e8748034080ab7300015c807809983c100000c81320802cb300c9c08248241450002e08002b3421c8c844408003a108003f5003e95004808045af002154802462aedc001408003d702ef348016,
  0x80091d002ac080cc1102c800140800c9d0143808058926670005008002ef007210800a0800737012cb48098108cbc00300bd5ec011a6d2808022208071ad0002cc805208002a102a030818e0406ac00e8080018d6d149c8332058ba001863b01ac00285456c4001e080009503118880683befd8005208072b3002d54801e08001990967388018053088002c041090000a0801a8700270c800c024ec4005a080051100dbf0802660f22c00c408006d3013a04802a08002e35fcf588002081744f00244480241ec1b400480801c2d000adc805a0801bd1009218800a0800035080026b05c97d006c0800cfb6b6d0c800e8abb9000dc030eb8008c080365901ee20812413cb48034e0592a4020a080177b016848813e080055d0800607002cc500120800277007ea880ce665e1c009401d49c0002cc0c80000408003fd011e38805c27a9c0007261243c004c,
  0x403af000180800ed10011608052081c87100012c86720805ba30226c882e22a021c002008001750eb834801804ff0c0046c572e80044021950001c080399b001ba8803008040f90175f8801a08004fd0e701c8064020d0c0026080303b0008908012106fe4001e08037f1005690803a080023901412480180806f17000ef48042082c11f000108803233338c000c01c8f400180d7a04000a91c15800080800755160438800c08508db00010080240801ec1009da8801208010fd00349c800c1a048c004008e13530000248540b3fd8404e80809d9700338c801801a474001608007d30d1010807803a3e00018080013904c2f0802c0868093000058801e01d324002a3bae98000a0e90ac002c08025cf00092c804c05e68c00020239c0000c080121f0169a8801c6f4590004e080a6c100be1480024b20f000060b593400340fcc9c004e,
  0x6ff1b00002021a0c03960800469039680807c08044090037f880300807957001e78801401d600002a0c107c003443e00c0012080a021000360806008005cb40abe0800c0800337230d4880780229980066080529d00048c803008102830017348116028400008e02556c000808038e10339c480040800067080066505afe5000c0808245001d04800e320218002e08026d506b0f4801258c5d8004e0738fc008008001992ddd8c807c08001070800185010c150044080002f08006ad050add01b05a4fdc02b002ce5c011c080011501b8fc80461bdf08019a080300d0006bc80d809ef17b00001481b60800c0b3f1ac8800c0ce950007008000a308001b10203d1002a01e204004437114c0024080013701e134807cb27f1c006035277c003c0932ac00180803b9b0054848002040eb8001008002332950688032080004f076fac8082083363b0005a0802c7faf4800300fa918000c,
  0x762a38004408132f700113080fc0cca1800d247558c024c080101f01048c8084c26ca400c6080044f06d358801c08002d70814b080600801efd0c735080120800239006804803c08525400020804c670029f0804208a4e40070080059f014394806e023770031e084766b00008c807c0545640008080358d00f52c808208001199260e88030080184902b9f88036046674001e0802f2900aec0805403d5d8007a080867d00850c81c6081a219001488801a0800859002c2480940216e400200800c83031754801c08003ad3630cc802a080020b00e5b0804a08012530b419c80229022c800060800463018e94801e08f6dc10000308086082c61d000acc800651d928009a095eecf00000c8060080014b08003e5026ed500aa0800be1050510816e0803bad001f0482ca08001393eae00800402f92800143751d0000a080d14100168c802004b9c400720800fbb03fb78805e0801ad701c914802c01ee2c006a,
  0x8057d1026f34823a080293f002760844a082e0c008608003cb025d8080ca0865c53000084809610fd40006208073ab01386480240b07dc001e1a2f18002208006bb0ccc6c805c0800cfb030ac4807e673180000c08005c900fad88070080337902a61880063f47c4004404d054000c0800617139f348022080125f0031f88056080246b015d4c8040080031d0047dc801a080166f0166e8806406b0d0001208b4829000024803e0db5b00046071cdc000235d14000520800757005b44802c0801a7b0073548084080006d12d43c82580802a6b006d9c81360800355019320818e080011908001bb014f850126080069d0050d8800a0cb6dc0014080420500a484802e0800059432960800c08003d141eb788002046304002e08033cb060be88006100016103038480623f2c980006093bcc0016080056516a3a0803c08037a901bdc8802c01fd30008a08016e504d9748034082c28700033c80366a64880018,
  0x80025100a974813a79a9e006ee08043b501aa8480780834063000594800608032f900ae18804203a14c001e080421f00b74880803cf14800160801cc9004d1c801408111290006a480224042b00014082ea8f000098800a01c08c0026080a47500c628803a32355c006242e5d0001644db940032080398b04e7a080120455cc005e0800b65990cc080141ab52801c8100000d0800071955fe9023e080661d0100448014080276d0018dc80160d53d80056082328d000104805e08022391203f080560800191090c04802808024cd000d5c80d4080006b2821b480c41950cc018002886c027e28c378000a08000e505dffc809e0806fe9002728804204aabc0004080156506756c807a4ddde800180233d8000a084dbc30000e4800e5bf9e800a25ebe9c003c080015b1d782480040802d890083ac800608024410ea94880140800599905b0080160deec40048080008909b64c80d8,
  0xb76e0003008001cf03340083ae0dd59404ceaf26f8015001e268000a1a3724002a080001f080003b106801000e0800b9b6a78948022080078b0eeaa080060808d2900267c800e080169f001318802e251c7c000e080120d15dd00800408003f100cb58800c02e92000cea62aac003a080179b012690801805b1a00062023e4c0016080314b02ceb08006080561502fdcc803e2f1818003408005a7002f40803008001c9034da08018596f70003808005cb008fc080ea08631fd00004480760800269099300800626301c051008012c100374481980db7bc01f4080202d00374c80c4086bab3000084800208003a1013510803408013873befc880560800407009d0c80160801d8901ee10801e080043f063894806208173b1002810800604daf40046081598f000198802c0800c25019300803408003ad36337880206ff0f8002408002e7a0ae3080100800685576db0801a2834bc009a32470800ba,
  0x666f4800140474a00028082f09b000690803008000b3016ef0802408001071d596880500804555001718802208004ff01a94c8020080048102644482201a4b34026028dbfc002a13a210002403dc48003a08000470c6b1c801a08002591bc7008024a81f88003a08000e308003f1054ec500140800b7b05bdb48042080177b010438801c08020290e39a0801218063c001219b078002c08013ff14f4408028080118d031a70805c948508001c69eb80000608001df009834800664027800ce080045502114c80f492fc4c0302a578e002c208559d50000b4800808003050233bc801606c660000c0f2f880014081f4ef000b2080960804d05035744802e09787800020818d1500017c8022080045d08004eb0033f100ba0816d8d000834803031c014009808015cd00170c801c14aedc006e080817f000638805406aaf0003402e5a8001a080a70f00cea4800408001d3080025105424d0026,
  0x800269420af4800a08024af04164080782782b0000808000c7015bc0804cb8fab800062b8fcc0278078f74017a03266801f61f21440012a969380044163420013205f0ec005468a71c005e08036af000978800c09dec0016235694c001e08034c9000cc0809c0265f80014041de0001807ef10006a945d740072ae71e8007215b004006e01abb8007e08019490025dc805e24fd80000c0ae1380042080042d00558c81f4185eac026a0809fc1008798809c0452f0004c2c19d80072376fbc001208002cf5757f080787cf2600032080008301c2d480281fa484004201d148004203549c00180807a9f000504803819c3940022080ddab000840803608009eb001e54805029990c026408168c10000ac833a0383880026080244100089c801676d400003c,
  0x8005fb0072008008be14d0006002f090001608005d5012e94806801d7d401e42583cc00240801ead00179480081d5d74001c0800f5b27720c80660a06b0029cda5a48004808fd88002e0b77a4004a08047bf002b58802e0d167c0036080201101a25080c8411200036c0800b9b0083f88010080093500739880ba084074d00003c80480827b21000954800c193c2c0024b43bc400660970f800300849af5000078801408006653ae85080460805563010c5c800208000a30c2cc0801206fb44001c0801c13000804809201f1c003ba367cc4002e0807c69017910803808000110df700807230597400181a68940028080032926115c80021a529800460800dab0191f480124c7b98001803d66800020846d87000074801c02f82c002608ac5af000050801c080a18d000a3880240800b3f3ca0b080ba0dfaac00860804f3f015970816e,
  0x510e4004e654168005a1e24cc001829532c001a1120600058080015d7b3c9081080800d2d03e9a0847a089e07d00006c80f0080a9eb0015e4800c0e2fa400260a96b8000611d524001201f708001208000a70ec32480787c987c01ea0800047080019911337100140800aab01088880dc080133700d6b080447e99c800102284380050088d48003608008dd0579ec800408001a548b58c801a080037134c780801607f134005c0800649004f84800c58fbac00540800e09050bb4802a86e9a8009420172002a89afd5002d0d4e010002e08068bd000534812005667c000c07901400082652440058ca470c002c6495ac001217fa8000b2090dbc001208001a520ca48802a10c50c003007e03c00380801d1b00864480be2c5c0800b00800f470056688046085ef1b0001a4802c0801517274c0c800a,
  0xc90164005a4e07400048056930001c08001d36aa23880206eefe8006a01c2b4006205a56000889c3930010a0ec7d401f80652dc001008fa45900003c804e08024170039f0803e0ff80c03360312980124084f9e100006080120bac3c001208a69cf000078801e080a8e500a10480200911f0500004c80120800683701f488076099c2f700000c801802e7f400da04ae48003a01a4e4001e02bd8800500803d970011c88018080002f15b61880240802605004fa080100805029000300803608002bd08007370058ed0084080458f00f744812608003ad73644083500804165001420801e08075a7007aa480480805293012e84801e0808bd500035880467e150c003809282400220800053080009518b8c9006e080e7e9004b7480cc0e8b14009c0932d400d00800f1724957c80ce08003b90c2c5080d603bf64020008103a3003224801c080648d0080c4801408008bd00290c8028,
  0x8cf8c00760804625000480805008004e1005da0804c9701e8001801ae08003612a92c0012353ec8006e59cd740096080103908278081200800829007840826808004692017b0811c08014b7005638803c2e2640004c0800061080016f035fb900a80b19a8008a080041906453c800c1ff2cc00ce081064300179080640807bb30076c8800e0216bc00345698ec0008080138b13418c805a34600000c4a050a8021847c498004208002cf78d4bc8054080501d001c4c800608035c304c1308004080d069000d0880420802dd30376a4807873baa400bc01ae1c001008672070000248038054b14011203bb380234080004f03ff00804808008db00fc308026061874012401d4fc019808013492d017480b6080001f08000b36dc041018a0800bb70424a481c8025ecc00080808cdd0010dc800c0593bc003a0800025080024b114001000208121cd00026c802a073948005a,
  0x801b83045b00802808013ff07f3508008180b600024168ba8008a9502ac000a080457f000cf080c806d2a000f0a1e340002e081989500053480548dd3ec01c4472544011e0804fa50232f880020ea7ac0046080148d000f18808c03ce5000b40ba03801480801357079158800c020f40000c080aa570001f8803801ed4800042ac4b000146441380438083beab0000f8801c0dc4a00048098d30000e9d1ccc0060080468d0146d4801e0a7bd800b80804d05003018807e2e6c1400b022162c01f878459400cc0868c5300005c801e7089c8000a08008bf4007c4800c18c84c0018040b5400060800d6907a940801241892c004208000ad080059f019729001e04274400ae036c000048080004f080007125b391001208790b700011480427cd65800800800ddb011d0881c00804e910016f880301c4688003e,
  0x417ee801b0199308000e0801da701188480b808043a5000aa4803e,
]

theorem S0 : RSFrame.seg 52065150000000 52065150997816 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100410514510510544554055114145054414515514415504555155510110454415004505445505555515554515555515555155155554515555554554555555555511555154555155155554545545554515555555555545155555555145115555555555555554155545555555555555555155555514155555555555555555155545555155554555555555555555555555555555555555555555515555155555555555555555555555555555555545555555555555555555555555545555555555555555555555555155555555555555555555555555555555554555555155555545555555555555555545555555555555555555554555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065149991808 0x0 D0 7600 = true := by decide +kernel

theorem F : RSFrame.finOK 52065150000000 52065151000000 52065150997816 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100410514510510544554055114145054414515514415504555155510110454415004505445505555515554515555515555155155554515555554554555555555511555154555155155554545545554515555555555545155555555145115555555555555554155545555555555555555155555514155555555555555555155545555155554555555555555555555555555555555555555555515555155555555555555555555555555555555545555555555555555555555555545555555555555555555555555155555555555555555555555555555555554555555155555545555555555555555545555555555555555555554555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065150 * 1000000 ≤ n → n < 52065151 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065150000000 52065149991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065150 <= b) (hhi : b < 52065151) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065150 52065151 RSData.cov b hb hlo hhi
