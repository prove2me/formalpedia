-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999936
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:17:58.58558+00:00
-- url     : https://prove2.me/submissions/bbe09fa2-fe31-43c9-a46d-f2b2f3d60c75

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999936. Every even n in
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
  0x821a8d0001a4802a080f787003288801208000c5964efc804809cee4100000c804e025878002008006552be06880160801e95000da480900807be9003864810a09e296f000008826a08d52400460802e970009488044221aa0004608030a9001dc4803c08148df0007bc8020c4acbc000a0803eb9007098803208092a10037ac8028080570701ef84801e08016bd002d48801e08013bb0022a4801e8ea82000300a3d4000f0080043f09a1a0804e034bb40024085503900005480ec080020b06d0248004080310303236480080302d4000a0800737313e78803c08016a90f1c80809c509b98005a0800d690133d48068437f6c001c0800175d93cbc80660800e35014ac08138080276d00675080080700c0004e082124d00053c80668792c8006a09931cf00000c80fe0800b9b3cb2d880060800bb700e4c480820814a350001c8802c0803209041f20800a0271bc000208004ff04b08880780c93680054080560b00115095fc,
  0x801da700415480420833a7f00030880065d4f94001c08001bb08001fd00cfcd01b8080685d00a214808e080197900b838808c7c11e0001c032aa80014055c40000a08024af088c44832c08aa50100008c803a0834717000420807e86d0cc01140f6144000e0820ee70007a08028938df0002c7a35a8000c08000b50280a0802269e1cc001a08041f900543880a80851d2d00003880840800e95019a5081c008000e30aeed0811002765000a81bce60001e0800409008b3c80340800655012e94807208684a100004880680215a8009a40b5ac026010430c016c1a7dbc00300803e6500582c802608098510005f08048080003d08000591d66c1004c0857745000138803283512c00340800427003e9480722b0788002c0800089029f20807008018070c9cc0801e080bfe30051cc802a0800a7b0061508020084202b0001708330083ecf9000190802a339124001608004fd041d3080260dd8f4001c,
  0x1b88f800260800d2d003a3480ae118a2000240608d800ae0f052c001e23eac0004008035d50078c0800e39d82c00d80805585018c6480ae08002bd00b1b8802a080089bb297b4802208069d3002b80807a080244d02fbfc8082389a78003008001b70d4538801e03eeec006e080a1290018708066080098f03163c80d2186be00070080040700f6c0801a0207f400060899841000080800a05f37c00500800b99025c048018067e14005402081c004c8907fc014408009eb023364806e0219b8009c08000a308000e5020ec105c808041ab004230818cb17f68001e03f0b4000e37bd400046080085f0053c4806e838478000c08005a7b165c0801601a03400b4024744004817ed94001a090795f000028809a06186c000e03b8b8000c1b8780005808009352f28f080f2033c34000403783c0026080069d00a6488006,
  0x611a1c001e0acd38002e04c944006208018ad0355788016104124003c0854c73000144802c749df4005447753c00640810e1f000ffc80743bdf2c01aa08a9700424080099b0088c8801a072c7c0216028f4800d80801db719d368802a201f040076081a5af000258804808e8153000018804808002810c07c8801202e404002608001373dc22880480353f80016080469d0321b48008080abdd0051c4807608002570159f080200804937000770801c082410f000348800c190800003001c3e00078083eb210000f0801e08002ef593a6c80c0097d37700000c807a080042d291400831c080033b008ef880de16656c00420800a3d04f2a880c808004815fd388800c4106e0003604cc4c01b43a569c000c1bff54020a081b0370008a080725331b4005a08045490004f8807408057af016420803c08366350001788006037604003c13de7c008e,
  0x80eeab00057080300800455241cb080020800ae701dd8c802a07f38800221184dc00062463a800303b5c980012080048b12f8f4806c0bfd8401760802a6b0481a0864810cbb0010208f7ec002a4a0678000c08074e70084208030450100003628b41c00d005ca9c001e0801d3500382880025636d4000a081823500066080903a158000cc0800071080008ba33189000208093730006348004050cc400060803db50073b0801e080058f004bcc802c03a154004626ea1000ba09ccb400540800b99003144802a080014b0800445033cc1003618957c006203ae5000302cffb0014202111401740801ae300228c83b408003a99e7ef4822407c574003ca542f400461630500008057b80000a0854ac003c139d4c000c080156700b70c805c159524005a1de7b0000c080179b1436c880183948e8005a,
  0x476e2c0084080010f0c6054801208407b10001e0802a3a449c003890f3dc0018080263f008a44800c102b0c0012042250005208006235d1d04804eca8b1001385486400008080346d019cf0801e449f9c00c41f1f64005a01b8b8006e09982400ba0802c69001538809008001e7012878801626fafc002c69587c002e08145c9003048800c08008dd1607708026789f74002a080959b000250807659397c027e08013ff215ab8854c0801241002b308024074068001c0809b630002108018080001708000f1542a010026640fdc001801f6fc004c01bf6c0036080128f00198080060819eb30000b48002083a9bb0000d080a608021e5003fcc805608034af000b78806008205090001b88040080a2b3000a688018080a939005598800602a8ac001282dd4800383691e80034029400008401d32800560802acd000cac8130085f7a1000234801e,
  0x1a3c4401f201d8d000ae0b4d6c002e080274d0044e8811c01c1800022080013908001df0566f500d20800cf18093b88092055cac0004083670300009c8036075f00000812d8b0003c0800373111c28804607d85c0008231514005a6a5c38000c08007f78590d0803402f1a800840848ff7000060808608010a300165480ba07f420028002c16002e820a6f0000e2d08bc00780804207001b8c800adb14d00024080011513b3d8803c082f4e30001508072028fbc002a0800c6d005e68801203fe64002609ada80036091243300001c8012150c58005a08174bb001dcc804808008bf019624801e0dcc280006de29fc013e15139000241a142800760800a6304c344800808054fd0005b480400806ae100bfdc8050080003bbae4ac865e0816ed9001230810a36f5ec000a0800ae71fb0a88072041ebc006c08014cb07ddb48030,
  0x8094e10028ec8168081bc37000ad4825a080c3b5000460805e080017f0306e48008080035f1000fc801c080c7630014dc805c0802807000f2c803013a114004808001a300a24c802aa7fa2000ae080076d144b0c80240f5cd4000608006490546508016080a88f000774801208012fd2f59e0801208008e90055a4800209530800400801ead004c9881467ad6f4000408202210005c48026080b4e50010d8801e08005ad004c94808e08001b1d5a8c080080ea67001a2081133900012c848238f1e800e20801a230d230c8030a2a59c00d408002bd00a244817e027ae0001e0800751011e14803e106e28005a01a4d400120819507001210804e081a9570002bc805e020ce800a40811cf90009d0800c08013af003548801e08000a308004e1035ee50036080881900e21080280801e2b133560801203468c0014080135d02a1e4804c080058f02d8648104b8462c0028c194ac028a7f29d001062abfac0098,
  0x6b6e740026081a7d10001b880fc08081a700af10803a080172700300c808a151f98007a080771d001f0481a80801697081c24807450c29c00582412cc00aa080336b002ab88022080344500045c808a080003b080004f2af121001e3102cc000203a220002808013ed0c62708020242f50001c08001910800449024289002008001010800175167789007808aec19000038800a080265300c0848008c76c5400101b54e4001a020e100076080082126e11c80c070bb7c009e080017f1593688334062d600006101ba4014a08003f10620408302136bc4007e0801c3300dcc0805a0802735011bf4801e0270700010080018d08002f501d1f1002c081e07f000298801811e208004003f108002454b520000608278db00006c80ba02a120004a080303700b53c807e081d7bf000230800402db28001a0802975051a048070189ce402a004fd7c01d6315d7800e208005ab01d8448030,
  0x807255000978809008020690020b880085d6808009608088eb004e3480840802d6100685480240ef7140048080023b02df14801807519c008a0800df3003208800abe494c00a84cb954006c0394ec000e0800be1095800804e39691c00dc0801e6d001cd4803e02ffb000520800dfd6ac0a48096085acd900006080060800c9105337c80440cf5d40046093b40001e08010af1bd1ac8048080007109f09c806801fce401320800481280dc080dc0804903040998800e1674a400d00801c270032948078072f84004208008e102074880660803d6f01dfc482280805c0b009804801201ed98002008010f118d598800a0801ce10dc0ec8008080092f1a3524801c31e654001e08001cf6e664080aa08002ab21964c80280813ee5000cb4808603a330001205722400ac0801619020a0c80020806839000790861c08078d3000f48801408000610420b08024a8f088001e082be65000134801c,
  0x803b810323fc801c08038d5011b1480420801d6300210080ae080358f00042c83540800dd30013ec82c60828dab00073080ca02181c000c080092b0027cc806253db000006081e9bb0000ac800c8edf8c0036080050b0679f0804c08001bb080044f023b6900080be658003c3538f000460801951105834802a0800bb705d75080f00800d7903a2f0801408002bd06eed8803a775fbc00901ebdfc00f02bacc400565d21880078080122b055228802208029e902b5b48008026cb4003a08aef7f000030809c140f8800560800269006464805a08133790009888090080035b00d2f8814e2e78d400e0098e9c000c0c92083000004801208075eb000f40807e08032b7000c04800a47cd300024087668700010880120800e7d005b14805c57242c00880800a7f002274848208633af000248805e0800281006654816a08017630f255880b8184c08002408001150b5770802a08000ef063f548014444c04002e,
  0xa0283000160800943167ff480060832b03000078801e0808d290039e483380385c4001e08011c31f15f08018039a400066037b2c010617bc38002a6b4c54011c0eba5400361c8670000c12b828002e081391500380480720801d1b00283880ec080011500f6408142175e9c02b4071a1400120806a37002fb0803c080038f03ffb8801008049b50019f8803c080055100be208020080049d005320823a08fb4c01fc20cd0c001a09017cb000040802442fe78002211ecbc003289f89000300802011001250800c5c9dc80012080065b5f528c8052080153d086eb0802c903088010602844c007a0801693008b78800a089c87700006c801e04957800240b136000320800c95006ebc80240f08cc005e080095f1555c8802c100005935062081c0080394d001c20803e1617c401a21d5ce0000c022bd800120800773008fac8014,
  0x80f7430001fc80280800e3b46cca4802a08000836734a0802a11cb5c0026080008b01e8c0800a8f1114004e0800b1509e670803e080823300706c8058025e6c000608013eb000b88801a8e31a4006c05ba0c001e080004f08000e30a615100240800ae70d10988018080e01d0053d8809601e9640006341560000a08025ab00063c80e64a4c80018c1ade4800d608023ad000d74803c19fb3c001e080022d080023904270900f628026c00a40855d9b00014c83dc01ca4c001a0806e33001288800a08198e90001d48074080016709f3c48058028a9401dc0502fc004644b608001a024bd4001005cf1c002608062530141088052080041b02817c802018e7ec00640801b05000b1c807e08000891eef708188080139100c26080de21f59c007e22b5f8000a080007f080017f02784d000e0801b7301acf880665724640022080303701f848812c0932b6f00003080cc080b8210020e88014,
  0x80014b0134d4855e082b8710000688004668f100042080788b0007748012081406f001488801208000ef0fdc8c803c0812b3500209481d606b4e0002808002651fc11080080800301015280804008004ff2f970080ba082a3b500045c8024080043f0187ec80120800ec32930a0817c06ff3800c40800e7d016920801801aa3000080800ad90ec4a0801c1c7e08006e080027703421c804808841400302e0684001e0800355411be0807209ff64020a01cec805640c7c60001e050fd400040849dab000084803608005110570f0804812d320001a08046330040c4800c08178e700180480280800af1002e448012098ee000320801a87052ef4801608774b3000090801227fe34001208000171db15880140d8760002a080076100968c8028076fd4005008000c7080046905a3350034080083f001f14803006a2840050128324034c0800059080018d30a59d042c08008ef776754815c2683740044,
  0x80284900849881c6a2252c00140ccf7c004208888d10000208012492cdc003c08007096e0b64803a0801387027e70802aa5132c004e085e8610001e082a804f1f001ce0c98035000004806408003e508004c1008a550014080068300682c804608043ed0065e8800c880da000260b78afd000004800c0bf654005e080007120130080540802c81008bc8805ade2ba40020080502900b21c808208046d30181e080300800aed200a008060080568d0006c080688b331000e40800095080015d09ab29006c0800f1700b690816c028428011a7ab74c0024080074f05efec80bc12e5ac00f408037a900e3c4804802901c001801a67c00b005113400100803edb0014dc841a08002a5010ba8805404e600002c080116900f7d8802a0802501000c94802a2c4500001208002e7009d6c803408004810783cc803019b8c400442dfa24008e0800125de2b50800e0808fc900137c80227ee6d0003e,
  0x806c5900052c804e08f76b700001081c2080beb10024d4801025458c005a01bb88000c0800a49aff6e0c00c0800fad05c5c8804208127d3003f6c801e1d5428002a4fb12c005a0804625000b40804ab0950c03e8038ab4003626f31000427b351c001e08001b100f150805402ac18002402f340001a080703300139c801e711a1000180808d0b0128608024081a4ad0000c8801c080157d23f2e0804820481000300801a890032d08098080015b00fa00800a24ee74004ab95958029205c2bc02240850ac008404f28c0016c0dd28008609009400160800f2508a4808068084825d000350805a96784400e20482880096082ffab000294801e0786900002080763f0017ec803408004b100500480600800047431124803e0842d8b000058806a0c264c00d404469c0016080041b2fce80801e0c1614001a081b2050000b0809c,
  0x9331e7000030801a063244030c0bcea8b000004802402cd94001c072d74000e0c512800602b7c180004080191b009900802408049e70011b88056387f1c002408002810089e4801c080485b002994802a0253c800301394e80036032ebc00300828ca90000b4806e0800c4134ae9081260800b7b2fbe348286080349d0007f8812008001af07b558804213bd1400140801f75057df4803a08101f500010880142e0d30015a2186dc003e08b7e000280811365003750821e08013bb002e9c81d407b0ac002208020ff007d888024080ef1b0009608066c7a01c00aa0800e570140c0808a087c4210000dc80fc080131911570c800a1c5d2000742a7c28008e1ba38c00d20802fa5053b38800c080245f0323a0804208000ad080013709c03d00020802fab001fb8800408008f900e0d08024b97378000c03cdb0004201d7e400b608010c101748080a00812c710030c0804a,
  0x80087102b3f480283ee20c003e0800ae702e490801e08001c901e05c80b4080017b2ff3d4801e0814c9b000250806a08033fd0004d4803808062d7007e94801e080094d0c6fb080060811e15001a2c8028080625100092481bc0e108401020800bfb216f48831e5913fc010801f47c0096080e68f00054080384420f0000c0803191002f68806401d9d00012080045d00693c800828f27c002a08001b108001f70b08d9000c0a2c091000010802a08001cd0d8664806c08008830095d4817a02f21000b4b158280078080002f08000956bc6790054227b9000580800683005700815c080001f487b78806c080062f0118b080200804efb01e7d08012688e34004875dc9400360800869027f508088080002f08002831419010066080002b12f0e48060064b3c005c080089fae732481ec082bad700028c83220802b7b0082e0808008013d5001ba0807008021f5001ec0801a03a37c0078292cdc004009c4c9f00000c80180657e4001e,
  0x9394bc0050330cc402829910c0055e0800e71014c5c810e16ccd80036080275f0007c4803c0cc784900000480160d477800440800239143990801c080033b3c7ff880120681e4000c3b5ca4003608351d700075080060272f4001208005fb06534080b60800a7f02ca7480825b5db00018080006113ffe080080822b8300007080340ceef80014141b0000280a5c9000600822327000870800e08009717b88f480108751cc00d204065001f801a6a001262542ec04100800ed1032b1c80e207ce9000742c98b8002a01e224000ac22020002408001c908d8b88038093dc63000038801c080c2e3000bd0801a09eca4004008001fd00d824801409f89c006601dfc8003a4af34c005a080747b0019e0801401ea48000c5a3ce0007625a3ac0008080fe630030ac8036085047d0000f8803a08011f5056cf48044,
  0x2a2b802a8083adc50001a882fe0a7d1e700000c800cd9407c0014031b64001c08008c3001b0c807e3fa1e8003c080089b1506908176080dd15007ffc819c082398f000b04814c1145fc002808008f519b0b480081da074002a08008dd1774a0802815f6f0004405b888000a08026c9074f7c801408023530046dc80400817bcf000354802675d10000707eeca000ae0a6433d00000c8098080564b00498480ea08010731de24082700800af132332080d80801b7f009890819604dea400a81884e4012211df1000520f83f400122330280048080040f077448800e7dd45400360de7d0004608000b305e22481b0080033500585c8002513460000a156b4c00483867e4001a080052f079568801c080041b004d7080380b2e2000301010c000126291340022080c9df000318800e655064006a07b1f800aeb5b0540054,
  0x8011c50013f080ae0d751c00822228d002a60803e0f002544810e080028d007788804a0804aef00066480ea0dc4e000ac0800db703d24880de0310d4033c9b580c00320804bb5001c70803c4b1fb8002a08ea3c002802f16c00380c94827000004800c08bc17100008c801232e91800060803e1d000bfc80220d9398002a59adbc00120836d43000360804a63632c0010dab4040092862b68006c0800599006430801e1fedf400481a6464004008033ad003a8c805c08122d50000dc802a06fb980030080092f974d98804e6170cc000a082b1d70003d8800ed9bc7c0082080469d02e668802609047b300001480780800641006acc80841b6dac01ce08003b9244e58802408005097f4cc0800a0800be1005b2c80320802ee70014c88028575aa80086b5f42c004e0800a6f00c7f0802808002c57290008032080177b2383348006082313d0007908004,
  0x80083300507c807e038c580074234ec0000c32c5d80012761ac4001c0800f5b07a28c80560e01e0003608036590169e4802805202c000208000c708001b1040061000a4e6e34004808e0e8700005480385ce9e400349a7ff401f2080202d10cc808038097d90006a08a13b300003c80080800d1304fe94800a08038a7049f08800e0c0373500000480f0080092500275c800603a67000820fea54003c37c71c006008077b300917480265805280058080002928fcf881ec3000003b17400c236816b4400480802395001cac812a080096b005df080b00800cf10018d080060a92040004080110523eee4803c95b11c006808009f5001f3c80361ff3b801180800905055458818e1ec6ac00300226340022d38c78000808026ef007148800c2cad1000341177380008029bd80042087c040088080033b006ec4802403c30c0026,
  0x8c40f300007480240351dc00048a71c4003824e584000a08013490041b8804a2bf0e400480801eef000784807205f7400070080010f022ce080ae0790bc00680c77ec00660802da100200880945ae940002c961ee80010080080f0095288014340de0000a6b2764003e020b7000e86cfcc0061a0801a51002bdc80720873b8003408011f5002940800e3bcf8c000608000a703d108801e08001370560a4809608001f7025a3080040800a6702a7c88024080015d00c4e0802a0800065080021d0518f50096234c6000300801039046c80802008047dd0167c0806a0fd89c001a085138f000068804e01c45c0046350550003c9a939801380800e7509a18880c80800347720d18816e0752ec01e413a67c001807e3cc0068746fd4001c05ac6c000c08001df00a854857e080031d00bc3880240801cf90395e0805867afd00006,
  0x805fb30017708030080094d3fe610800c78778800180807dfb0031c8800e08002090800397007c7d00908996b40042089fde500006880fa0800af100333c801a02f480008a479d8c012c4bb864019208fa5001a812d26000a27ad5dc0048080006d165324802608001070d8b80801c72d188008408004d50378c080481f7d3001380800d7907d34080fe026c2c0136023a4800600809bb100fc48805a12e3ac00080820363000a1c80a00800e71005d24801a08000830249e0802423f1c80018db3848002a044f5c000a080074f543300800c1a16a80150080010f101b38807a0800bf50093bc801856823407181f83e400021210f00010149490007e08282a1000174805a889fe0002408019ab1b4f68800c081619b000240806c08002d70aa6b88098080071f0024c8803c08022670079c08010b1fd20009208004fd4aaae4801035190c0020,
  0x8001150349248022242b500024080251300163880c21d3ce4001029b524001a08006a1003730801e08034a50076dc82040919fff0000148046536c400018080098f015a5080740fa0780048ab8ca8021c0800281613ba08088024c3001b208003c705377c8010080010f00d56c801a0805227000da8802e08005db02c22c803c08012310bd18c80200800305080037100fe15003a0467d00048080017b03498080060806bff0013a48024615054002646e0e000520800eb701c614808a919ab80032032e7c001c08000a308002ef037f150032080715d0005c88076065b5c00241aaef4001402b24c005a083eca50000e880ba11db5402f80807e4300021c802c08001a300e2ac80581a1d4402240803d3f06645481f601cd2801dcbc9d40000aa0c02c00147b0d84001005ac9c004a07a510003408008050116e880440801855004ea08024ccafb800c4,
  0x805afd01d1f8804608019970ab5c4800c080058163ea5480a827eacc0002127b80005e080247d1025dc809c01d58c001e0a2b10001a08005c9d837f480180c18440072080035904d0c8807e0800b8d03ec14812608007d332774082a0083258100028081440800aab003ec8834e01db64005a080144d011f0880760804d6503810c801808001259ee7f4800608329ef000180807e08001c901a58c807e082de6b0008e8805a0818e59001284802a104b80001207a4cc002c027f34003a0800f5b0100b0801a031244002820def4004a0801741011408802808b6aef0000188030d33998002a6f1d4c000821b9d4000a410910000e080092b001f9c847a05a6400342082ae470001fc80120bdde800160235ec0030080110b00abe48012080bdb3005f2880260801e130016cc80ae080121d00ecc080160806da500036c804208001cf058110803e089d7c00e8089798500009c8068,
  0x9fedf9000018800c0dfd40002008000471f9480802a081f64f000c74800a091b43b000048805005eb88008203d31400905a4a94011c0800a755e0244804803f7ac00d2605b88002e080001f08002812a8c95017405031c01b81bfc1400480823e430005e481fe08001eb0605c8818c08018e5192170801e0800445009754802a0803e1100100080c610de0c001e08017a5003f98801610cac4002a08008e1019248800608047c30006cc80360804219002340801a830cfc00340800aab0103bc800c0ad7fc0024a0afdc0062054980013008009a304b4e08030080033b007440806c05e9c8004802a37800865d337c0006080b98d000140802a0804a4102c94480e80800161c5fc04809c0800cc70487ec8210036a2c04584b5a8c003a1bee20003e0801b7f07015c801e080005307d8e880663e40bc005801cfd400180878aed000084803208067c1000b488030,
  0x417440001201ed7c002a43f9180028d8259800020a7c840010080103f0312b4805a7f3920001e03df44003e0803d1f006fb880300aeacbf00000881180813705000df8800cda3f400068509d10003a0804e9100105c80081375040040172f2c007e080010f04989081ac9b2a98007e08006fb049eac80540800b7b3143b4850e080035b128b98806e080051100df6c801e0800107080014b015d410028080019104f4d0800808005d500f4608070080062b003d80803c355f0800120800095112efc802a022230000608000ad53db04806810a774000c08017b9000994813208296a7000118806c08046430042a080ae086931f00002c8046972a3800423b9ba40074089b64003a08077050004f880080908a8006408000530800161132cc1016808004bd0188d0801e030e1c022433600400d67a57400272108df40028074d84001a08009490782488040,
  0x80f7d3002fcc8084080b729007d0c81540800dc707730482240276d40006080af8b000a18802222e42c0030080010104bd5c802c080030507569480a6080bb9d0032a0812230785c016c0800d210020dc8006080004f039468802a080036d0aa84480500835e4b000364802a1d0990001c028a5800500dfb08003051cc280034022950000201f42c01da0efa28016e080d82500021480c40ec8ec001408e774005208012292431088014b1088000166c122400062e53d80048080112d001e48809c08000b30ee38081aa0800101016074832a08018b3000fd881800be2d800507f12a8002a08d97ad00001480ca080215b0014d0804e09009c00621ffd3000960c64f3b000004801808522cb00022c80120482b0009008041ef0092508030493b1000c608002f900ab2c8018080206912f254802e0800287006c488014054d30006c01ecc8000c,
  0x8029d502efc880322dce3c0004080004f08001a315d2e500240808b21005364805608080a5002d0880180a3618004802fbe8007608007370e1d8c80320801f0f0009f881240807079003a20809e16dbb4021408009230b02d481340a271c038806e1b400260836c670002a8803a16cbe4000c04b56400c808050710279d480760654900060080108701e3908024080125f131e38802c062bd0003c4b1768003a03c27c006024d9740042080a2310012608038080444b003f708018080028100d9c08082080029307a5ec804408003b3004b2c822208003df3828708064043a28004a08021e90ab51480481fc10c0088d6f704007a0c3d0000060817821000ea4800a080013700d4a080481b2b50000c1370580066167a0c02ee0800241080043f00975100140800617050588804e04237c00120801fd316d938803a08001f308005cf00f4a500360597a800020800397004a2c806c,
  0x809e8f000bf480140295cc02080802d4d0596dc8050022cf40046037aa0000e3edbb400460805c6f019a588008080e4530005d8840c08008e1015d5080ae11580c0078080f8ff00036c8042080116f44a000800609461c700000c80140808c7b0136c4803606616000666d2be40040b35104007e08000493e89388002080019100b564801c1a438400080a4b3400064b6ac0007e080a76f000154801e0812e9f0013d886601deb5800101ef588001e325e0c002008016db005adc8030a5899c00240800b990056748078092adc02940244940036080011b41d100807020000072f21a0802a1e7884001208002411c8d38805c0806c8f005ab08010927b7000aa080205104094c800a0801ce103ffa8802a08000b576e954803c6ac5fc00c0085833700015c803c08002092e14e4802a080065b0d05908060035bb0009808005c9005ea080940802dc70007f88030,
  0x800713002aa081381bef30003602da040168080100300496480880803277003f24804208118510001e0802a6044f4000608039bb000c008036097cec00320808bdb0002b0801008017c907629080060801dc5000d4480141f0264011e08116590014a08084b6a7f800d4085312b00011080e27835ac00b608000a308001f302794102220b8a5c0246155ef0002202c814006e08007c90030d0805e0801d5d0a6ca48036034158002a0800713281a24803008040f7001974800292b9d0002e08000bf08002ef079a7d0012080015d08001a5074911000e08008e100572c801c73b8c400025b88c800122824cc0012079b70009608141b90009dc80402a8e1403cc080226311d0e480780800a8101448480440802965003dac801c068cf40032320a280058083305f000198803e080007f0800167181dd5004e080033d004f90802401b8d8009a7a6a6c0050080006708d58c80d8080038f558d1c81f0,
  0x1baf8002c0806bff0071f0801eb01764001e1382780004083b89f0001b0802c5fb088009c080136908b660809c0800e17264538807e08000df05cfbc802a080e37700059880340800d1303a65081b201fe940390084313300008c838480a0d4002a05fb10003a080067f0058d48012173c58004a0801c73017c84801e13c41800160810bbb0045fc8026ab533000600813700046036ce40056080030116cd98801208300c009483d36c002a1f33c8001a025e8c005208000fb00ec408018080058100aad0809e080215f10466c8028023d6c0014260b64005202e758002601df0c001c0800b510024cc808c05e09c03460800b7b4260908068080011907d5c0810008008593b16c0800c080253d009b28803008006a102df48803e06679c007008006651b3f24806c2b53cc00200707cc00ee080002b0800097626bc901e8080007102a6c88144,
  0x827d5c005451d48c00e208004935c2fe0814008011f508fae0803c08095270110488028110568001e023c640032067198002a155144008408368bf00005c800615a0d0002201bce4002403bcc4000203368000220895f210000e4803690e550000c1bbef80020d5a9e8003c0bf800002a2d497c000608010f100956080404463a00062081f9510007b4801c2e532400f208049690171408034080ebab000a98816208001c103855c80205cc34400162838a801f210000138ab31c853a0801a05000930801e080064103e49c801a1d0e600028031170007408001af079658806417142000080804eb5003a10806008004c7009bb080120800241006b14807e1f49500060080864d000430808a08038530006ec8078083adf5000074802a073958002201e174001408021a102390c80400b20a40008cf7a9c000a,
  0x8152d70000b0801c0243d8002a273d4400023338c0006c0ac36cb000008806c0419b0005806cea001041413e8016008002ef0903a880144ed4f0002208006530054cc80c6080010f00d9208186080062b27f234801a592c60001e08009a305d2bc801608013f3007d288086080046307e95c80580805a7f01589480e4080b69b0004ec800e01ba88030c1a83c000f00398200022051084003eaaee20005803eeb0006602c4840194080102100e03c80d6080ccd1000ed080180804b49000a20802603dd24003c08015d701f5f4803c0a2006900001480900800cc720a40c803a08024a10751b080804b5b900058059ca001fa3c871c00824ad138010e0800b930665ac80063c7080001408b2667000028801299cf7c0016081fa0300070880080814b39001b288088080db250001f8809c2c6730011c080006d080019903abc905800400680056,
  0x80098f0093b4801476e794009ac49608005c084861d000280809a046c14007e01cc5002940809e51008688807a544d6c023808003371a7f8483b40800e57529df480143b578c00240801efd0117ac8012d5c6f800fc094eb000225c95d4001408144ad001cdc80281d7e7c002a42c0c000140800313048c88804008030a907d8c8805a08bfa400380c69bc006c6066bc00240875d7b00005c800a080abfd000e4080b49831a800e0c1a378000c04768000180802f51000f10800404ad48006e0a124c00060800bcf1c5ee0807e08007eb0039948076083f8dd0000488068024db8019c084dfb3000030802c08018eb003428806ac72654001a0824a7300019082bc080188f0056b8807a080014b07b424809608071d1000aa88034080267b0e22308024080015100fca880200803b21012428806a2daa0400d80418a400380800c25002e5480a2,
  0x8001e715b6fc8058797274001808056f30127a4801a08010bb002528802e080634101b83480600825631000ec48012081c39d000d3880b40800af1002eb080720814add0011c48014080187103197c800a080011b080024b0a58d100a208000d301d19c800e0800e7d006c10809c08002ef00611881200801ea1000a5880880c319800183d1688000c12bbe0001208007eb00219c804e9d2f600284080143b000ba88414314e1000fc088798004011a4f8003c08008a50d80008030080044300b160801e0800fe900255c80447ca164003408005d100c81c80b6080183706c02880900988a80016c9318c007a04244800280800c0b05b54880f03e7d68002a080006108000710651550042080047f0ae24080120801517029334806e09304000520808341010734801408012b342151c8028080141b104f64802a9668d00048080039702bbc08036033bdc002a080004708000651be401000c48fc48000ca6ef90001e,
  0x4cf878000225dee400120800a1f00c1f0802a080119b1b995c8060085696b0000dc805e08000d30800161011ac1010a0806fe30027c4800c080555100029c805a08000a308004c7054221001602e80c002408045ad0012fc808008010f102ab6c834c080018d02dccc8020080b5ed002c1480360fb91800480800dcd1489a880a001e168006207e064019201d6f0013e0c578c007e0801a050bd6f8801c10854000123ccabc006e0b5040004608042d301953c808c08091bb0024a4801806a1fc0040080076db425748056080136d0088c08102414544001004893c000e0802ab9028400801c03b448001808de88f000048803c0802479005160800605166c002a09dec000b4080094d0294a880fc5bf92000180592b000b608003ad2ebbfc800409777c039808037ab000674807208114a70012c8800a081eaf7000624800601ebe800420823cf900120c8062080024100efc0802a,
  0x6c0c4003a08069a3000420802405a7c8002c08011ef00914080580800a61015f90800e80ff9c00be080132d007908801404453001d402937802b8bb32680156dc7c74004008041650039fc8030610e24003202c1980024080040766bb00800ad2d02c003c080036d31c4c4804808005db0627b4806c026c9400840a413c003208009852aa12080280800c2f30b010804e080028d3d17fc801e0800a6f001968800c0801ca50d99e0802a0805411000324802422593c020a029310006203bdd4002e08002a50378f080140802bf301d7c88006080cfb5001ff4804601e870001e080174102718c8018080046367c6148036be3a5800140800c77001790806a08000df080015d076e25014608010850d72d081480801efd01d76084702950000076037e6c002a0800107080019101fec10030080376100a6208002879c4c001e0805dc70006208178080787700177080de08025010011f4801e,
  0x805ddd001124801608394a3000078805408002a1012630803c2d1d5800180b86f8000e03e9ec002e0800649006a50809c08028670021a880b4080233501053083121188fc00260801999022ea0800c080031d10f5b8809008004b100d6288028080392f0012188044050450004206760c00ae08021c707595082b00809e6f000690813a1f36940060080316100058c80303f7724007808249c1000ff4807835c734000408005ad0386dc80480a514400180480b40002080021d03d270800a984144002c01ed6400060806bbf015c9880120800ffd001dbc800a10a6a002d60a3f7401020800e5705f250836c08007b57ea57880240800ae501857080c8041ec0007e09e1c4001e080049300d22880360801645003b84803608360e5000070801808007c9080c80804808000c523fa10808a08000e302212c801c5e5c54003c04671c001e08019a30031b0800202177c000c,
  0x24df800ba0810be500216c801a0895e4500005080340800757530418800c080191b004ef08014080201d08be68803a091d5b300002480ced30f7800280800b110e98c880e634363c001003bf64000e0802a1d003f808202080917b00081c80b60800293886ff08012080c857001424803008000a3080025103c26d00a81c079c008498df1405260801b41021ee8805c0808e630111708064080099b01d71880208201c8006a0a0ecc001ad7882000101ffe00001e094355100003c802c10391c0024268d9c00761861f80006a0a75400120a63c800bc0848b7100005080400801c4b0f45f080e0080027700b0508096080353300072480d2083fd0d000080826208005fb0025a483ce0800bc31ddfe08030080004908000d30501410040b667c000c85d085000040804adb0380e880062de7fc0008082a8d1000454800c1000035d018ac800a022f200012080ebed00315c809c0800503291dbc8050,
  0x813d050015e8824a08009ef034c4480b4039ec401fe4af7f00086091ea4001c04eb4c001e0933f000726ed6540026b4d10000a216df24002202872800020426940046080001f0c6b88c03c08083e900267080b42f4018006eaaaa64000a0bea28000e24cdfc001c0806a9101332c8092060760002401cd3802ca8392c40040090f3c0014082134d00016480581dcb4400440b69d400e20800065080009704e4210074080430f00e948801c219c0000783bd93000380816b1d0015a0802e4ca5a402a201cd0000b807fdd000500801a51001c10805e080010f089694803c08709b100006c80aa2af7e800280803d7b0195a8801e0a8a8c0396080062f01e4b0810408001bb080023308eb99005a0801d7100404c80780e879c001608044ad00cd688020057548006a081a7af0008ac80864aad880040,
  0x2519a0001a223f64000c080130d002b0c806408029230a8e1c802608eec57000040800a080016700a4348050083416500004c80a22a4f1800945d7620001e080894d002034803e08019cf1191f8801e0803a3100931c801c080232f0472448018096066f000024802057958c000a1652d000080815ae10001608042083d14005e08005090047a080da0803631002e048264027c740330080094d00b17c81e63f551800d80800dd500c5a8801c0800655008010804a088b5d700007c800a0808a770041e8801a0378bc001e0b2028002e019f44009c0853bbb00003c8048080075108a92480060458e800360800641096e64804408002f914134c80284545840002080096b001e80802808007f702abd080020a50f400040a668c00180811821001d6480a831b7bc00621537a00004081190b003b5880b41820d0004e08013ed0a19dc816a080119b01b400800a01e81c0122,
  0x803551000a10800a0816d750001ec8066639750000c0809b8d00af088006080050924960c807845a82400cc08001d304529480240800d2b03518480180801aab004bfc80320ad8a80042080f37300040c800a0800251022e30803208006b900707c80166b1480006647097c004208002950078908108082d63d0000608014239638000c0c8c20006c11a08802aa080019108348480c80800283046864830c08005cb1cabfc818c0802875000794801c08001338acd44801e01f9800086026dd4000c08016d3296234800a0800f950d456880ae0802ea5000da4802008166bd0009c48016c6af80005008000290800035136ae1000c8ba9c80040080f6eb0001c880060800c9503e574801208004c1005388802408230a7000090803208760a300012480287c7424000e0809c7f0008008016080139f0156fc8176083f3cb0001a8801609045c0026080694f0040f08010c68af0015c0802bcd014ce8860c0801b83038b8081b0,
  0x4fd30007208050e301467480d0b8f4f401d608007bb7bda00810c4e6b28002606c98c007c055e8400560800281c280d880ac08008413abba0806c0800517043728801a6c85940010080e6c5000564806220d47000103f3c90005603b45c0070083a8490000848188bef4cc008a26852002aa070c5c003c7ee69400ae0808261002f8880b620830c01026444f801ae0801979002a8480721f9458003c080364f000990811608001070253dc806c08016f9001c3c80b4037b740016080e8e100601880360a1ebd300000c8024096fb4000e2a869800a80800d695c9de8800a1d358c00c806d7fc002ab1b5a0001ea4dadc00d8096938500001481ec475a0c00fc0800f5300d30c809408001670b7c548060082e1db0000cc804808010250a0104800c73dfdc007e0effe800e6055d24006014e274037e,
  0xd6718000a08008e93a82ac8032082730005a01a284005808016cf002eec80180802d610005c48006080050b0032d0809c023d7800f0104ad8000608001af08003fb0191050048080096b0023c480060803e650053d0802008086f500073080583eeda00066299244000208048e5003130804e082c5cf00008c83e20801073017df0813447efe80060080035b88a1b880220806c65000bdc8026082f9ff00011880225ad95c006c0d6f5c0024b943fc002a0809cd90012c0801401d12802585a0cf8001c08004c1003870800608025f9000c84800e08007570630f8802e10671c008608006f7010de08022020394009c1e23c400fc080dbf70003fc80029bf288000c081f26d000790808a0771040034145134000802fe64000607a888004c0800095080055702406100a808004c7041490806e6bb15402b00800833001d4c81a40820407000a1480440803b59001b2c802a,
  0x3f04d8010c0804511000f3081b81b1a80001075ee2000660800581013bb4803247a590004608002f9064794803e0800eb900627880be05079c001e0800b23004d7080260830e5100006480840800fd90023e480120801093002fa880dc080086904434080440801ead00ad088018083af80012d0ae94000a08267250000f080260efe6c000608003ad015e18811e080006d080017b041f65002a4c5f78008a080181d0e60dc82a0080015b0557ac81be0801b5509f66880481367a8005805f0b8002001d5d800303aeed8002a080c4d3001edc800c65878c00060915d35000040802a05bff402ca2f46e8024a080118d42ad4c801804686c00060802e01002058806e04f45c000c080265900106c801608034450004c880e434e66000200807d1b000d6080362012ec002e080035f011fb880060802a83000f3c802a05dee8005c0801915000b8081d40813a810009988198,
  0x8008f90d728c80f6087168005409267001580835285000620801808007d3865670834008001b101bc3080260bef483000004803001de3400280800493004c2c8032283d90007608016c300225c82780803a51008c3c80344f22c4003c08fb7b50000248032080003d21b59080062676dc002a08009f7005690800c02e448004e080285103eabc8004235aac0026048548004c083c373000510803808c90000c608072f50026b4808a08016bd08c1e0811204bd7400060258f000124d2f2c003608006cd002a6082fa46e954039808001990114bc80f60800061080006b1ba031004608517d30001a4800c08000df150bc48012080377506a158800c1b9150008c08004d50800581002e2900480801349007748801008003cb017ef8800808049df013fb8803c0801223005c608028083792d000150804a62e924002a0802327001408804623f22c001a08000fb063a88812a64163401a4129a8c0362,
  0x84a90b00008c803a0df0c8014c032b4001240808b0d0002b880ba22596c0002080004f1e6e00800c0803cc700096880128d8a740046080819d00ba18800e01c5ec000601ed7000541c55c802d031f568006408008bd1aee00802c0c90f80066080253100f334807608009f50041108020083250100091080ca6a314c002465b3a4005408025d9051ffc81b0080088305f69480560802dd30384a080a207502c02ce1000013244140815e08030d702f954800a0816ebf0013b080680945a0001c0800cb31c8ac88008080022306f1588018086faa50001788088080969d0038b8802a080230b0899c481020800167042540805c080e6750001e880120a585c00460800293a8d608804e0f8db400066aef3000260805ae500626c800a08002a507e7b0801208009fd01089c807a080047f0093b880b405c11000340800071094008805a038ea40056080cb17000f28805e08002bd035ea480b4,
  0x66b60001c02d1680008080861700677880280800d4f1763b8800c032af00026080041b005c848054080153d207cbc8016080692900111080380800469006d608004033eb80030b6deb8011003b188010e035d7404c0227a5400980c04bf90000048060100013d59eb6480100817ee100015c806008002770bf07c802a0691f800261297c4000a08001e700c0a8813e0d743c00966dbcf000b609e944007208005ad0047c08006080144d0033a4801203527000661b39ec00340804ce100228c803008045c70034bc800c0a3cbc00300800fad06c87c808c080114500571c803625a500007c285f1800c20c70e4003c07b71c007602616001580209b003de090c2e500001c80ba63d1c0003408006bb003528801e08209750000cc800c080c51b0099e4803683ce3800a20800a5700657c809e08682570000b8805e9b0a9c0008,
  0x800313006318808002ed18001608009f50066cc800e080c9df0001d080400800137102c30806cb1e47800c8082ac6b000208809a2a000c006c08027e301341c8048080618b0030cc829a066918019a080010f08627c80280801b05000bf480200c54c4001208f2f0009408014e700f228813a05b66400421ecef000100807faf003c3080080bede0001e435c2c018c06f77c01c608016eb0010808056366f04002a095380001c05248800060802329000b948036080083f5e9470800e08005c900764c80a6080146f273948801a53e9e40030080edd9003a94804208009d903dfd0835208127b700320480aa03e5d800100800d8b020b08800608009c700b34c80a81cb66c01be0916e55000020803010c000000602cec40004562284005005db2c00343eb644004408010a5062c848070081005d0022a4810408291c006a0800e3b0054608200,
  0x92f6c000a0898047000018803c0803c970026d0807823eda00024a05e88001e01a8ec003617547000b02a00d000546f4a18019008004c773888882ea080041905936c8028086522100003c806e0800dbd001298808a08118a90013b4811e776508006008000c708001af1f1149002005f188004c08035410034208098177190000a01a34c00b6565eb0001207c27c000a080049d020e68804a0800853004f0480541f4b3c007208016b51f25d880ca330804001a0800eb13121d08016080266f00162c805c0605b4003a0818f05000138808422ca100060080b1e5001b308018080aac5000180815848a310007008010a547e7d0834a081c7d100020c812008006ad00602c810607e0f000120800b7b74924480268886e0002e0800c7334881c803208024f5033520812c08003590926188076080758900f68481be080026900922080060800d8d0d2f4c80b208006df002130800c,
  0x800b290877e0800c71650800720800aa9002d6c800608001e754ba188006086497300003c801e0800db700d11080c0d5afb0003008435cd0000f081b209e414000a08049630196c884980415c8023c19b9b0000a01a6dc005a08e84470000488114c8c0a000842ccce800260801855015de4802e05e5900032080cf55000344807c0801e01156c8480240781ec001a0c3b1800120d444c004204a990004e0311e4009648a408000612483400160800119080038f00e1f1004402777800603318380096054784007e030e8002d0089712f0000a080de080050924a214843e02f038009c5fafd00022746b1400980800119017c3c803408d864300008480562e26e8003404218000126378cc007a0d26b800a034ee28003252e02c0012080065567bb60800a09a1f4100002480063343800032,
  0x802ab90ae474801e092778012c07b960002a0b6fc40012098bf8007e0801343006a44805a0801b4f00706880540800c1107533080200402100022024a8c003601eba000260801ead0010548036b35ec800100fd098008608233830009bc8022084b349000228800c188b20005a086cfc10000b4803288e208001c08000ad080037705a9f1001a08db86900007c80a6b6571000ea07251c001809fbe6500000c808408070390013748126cd4748014009e1acb00000883ba0c56cc00cc0800a7f4e2f5c800608b2a0005208008234d21dc809608031b107797080c8080022300a3c0807803c410006c138718006073e3e800100800301d3f608806c3d38c000021b95a4001e08000a30800133081101002a171d4c00280808f5900156c808001a1440034080009d35dbc4803e021b4800100805261002328800c0c834000aa8260dc0046,
  0x801ec7032144801e0403b8000a0801a35006cb4802602ceb8001608001c9008c048122301b08009c246670005a02b28c00640801a3f0014dc8002080521900a4f0807e0838dcb0002848004044364004e0804091000c30800c08009850035b880480800239007db88182512944014a0ae970007208001b7080020900915502c410be5c00580fb1e400660800abd00b8c8800c080cfb5001d70801a1000043545ca480280800d1307038c802a03d45800380800d8b00b46880060fddec00420c1408002a0807dd5002a8c82a408003b30094bc801e184c80002a8a2dfc002a0800509013098805c0c71e0006001eaa000220805f99002a848044080097100719c80820f2730006008025f9007410801408156050008a88022227214009e0807dcb000488862a349594003408004a9080055700837d006e0800f0b4a60508012080af0900cd84803608455ff000100803c0800a9f0b47d8800a,
  0x800509011878800402f5e0001a080090500bb948036089855b000040807233e7a4007c080025911cd84810a22f8b00046063ffc00840800d8700648c80082f8e5c001603930000180800ec304b210807e05c2740012080010f0270f0803c0800d01009c7884ac9eb7200004038208003885bcf800a00806f17002dd8806039db18027e0802d8900130c80060801087018da0802e0811aa1000834802a01e45000260803aeb037e4c803c4274bc003c080362304d38c8034080075500492c808008c6a4000c157f6c00520803bd700051080240c064800300806a6700103880c808021c70d0b088028080064101741880663490a4000e08322c30002e0801c088d4b5000048830805c188002a05116c000410007f70093fc800e1f6a20002e5fc61c03000448d401d6080009501aa98c00619798400240801147002254802e080001d364818804a,
  0x810a41000274817e0800989023f5880ba08001b10738fc803617fd480006c7a6dc00ae080080f007830806806b560000a0800773003b7c80366a60e0000602280c00362194380066080056501920c806c080064d24a614818e036e98019c0801297080c70801a0807ded009ebc80900800ae700794c80de206ae0001c067758005608000d32ff84c80c008003c7014ec481920806a2b0003c8805acc58b4017a0804a1d0318d080300805a95006830804c080013d1b43c8803c1000029057480801208208e500009c806208001a508001c9008cc9000a080011929a32480660800955003ac880564711e400ac1581b40294080d1ff001194800c09a50c00240800419bf775c80180800dc923e914800603e250009683436c005c08068ef00867481bc080a5a3005ccc80a00a40c8500000c800e03989800061789ac028e94b5f0018c0804c4b006e3880240805ea5003a70812408002ab006a988080,
  0x92141800340803bc30062d0803c612318004216d73c0068083bfdb0000a4800a080128f09a230804408020ff0078288004080048101bde0802608010c90ece4c8024060dfc004c08021c70a3d1c8044140404001e0c6910003a080181301af7c86420435180336080261500123c80560800acf37bd608070135780000c07435800080861f800120800821003a84801208003c7004af0806a023c04002414da5c0032057170000a0800e8f00bf0480020a21261000008802a0804e1900d66480222e0aa0002a080022d1ca5d4808008009a362c894803c0805a13003a7c8006105d18005408012310021e0800403bfe8000c05c4c0000814599001d4080026504df0880a805f978014208003e508005d5009a75005a080025f88a400802006a34000d2c8a0340138081012f00043c827c082341d0008d480040de7d40072080327b05e848801a26bffc0030,
  0xa3f6880016080305b0084cc800608279a100027080500e111000480800053080015103e261016858b0b00094110658003208005ad22addc802e083c9370002b88008080f7bb0001d8803a080374f000b7c8054c8ad8c0126080007108003b309b1f10098777680001c080c937000198801e080003534c88480542f26bc00aa08092830084708118530e200044071228002a080dbb90056bc802a0800287017290800a4bb8d400500802309001984804208006dfa02aa8822e09f80c0352166428001809f279d000018800c080529300051080080801c55006a608010292e00010820d9f0014602846c01420803e870005a080b40802ce900313880200a34545000008807808002f903bcd8803c1448f000480920c0000ab4e88c0012777bb80038aab4f8004608017a50303b48042080004f0340c8800e76772c001808023590131a4808405303c006c080018500e7dc8012,
  0xa551400ac080cf370051e4801208013190315d880bc01f4b0004808048cd008480802808024cd00177080c208009490bb924809012f704008e0ba270000c08006c50080b8809608cd3c001a08083b10023d8800408003973106b080260dce4c005843a91c0158080c829000904801208000712620a0805a097004001c080102b02e2e4815e0801da50013288252699764004e47d4480210080055700779881f68fc42400140807b3b005654800a08106550002d08048ac5720003008000431c2f008014080098f1c07c88052080038b080071f004735000608083570011888018065d48001e124104002601bc10000c080034702fe58801c080028100b9a0805c09bf18000c098f7eb000010824c0a797800280808eaf00157880240a0b600018080001f202b9080660814b330003e4804e1fb25802d20801bc5000a7c824a0800083524e5080bc080ac61000458802a2b7924001e,
  0xc98ce400180369a400240800b1500173c8016080ae050004b080020804ecd01a764807001a4fc00560800b9b8387e0801c1f93f800780ee5a8000e08046cf008924803c0949b4003a08000b56add3080200c8db0004e055e4c000c86fbfc00820801d4b0275b8826a20943c00fc08008f90029dc806c08002f9016a9482be080010737a388814a6d11fc01c8080083300582c800208010bb016f30802228a6ac004411081c004e0809ac70015b8805494d6200010066e4000ae080013700df8c800e081e3470000b8801e28b55c00060800199080038f0215810012081e0c5000824801608c3a7f00003080380834fe1000640808ecb60f401e80813c39000e9c809613274800d2080006d06c0ac81444f9ec4002808c84070000548030082bf6900017480840800511080061700306d0134080095501e31483340801d1b11acfc8032271610004c0800251080026b0074e9005a020e8c0020,
  0x2cdeb400060808a5b000bc0806a084a3c500006c803005b2e400262b4e400096259b1c00300800829022f0c80c008145cf000ab48052080fd1900105081aa7be2a400020fe4e8000a058b24002a080003d843030800210b7e4001c1fc2e40074d181b4009008010a30147a485b60801391006d20800e080335f00064480360800a1f096c98800c08a4f11000080802808051a30025508042082c28700047480e0080036d00c8e4813e82d5f00024080008b08000df260129001008005272979488024080193105dfc080125a92c4004208007571d47988032082b90f000364803a02a0c0001e03e5a401e8080a24d0028b4801c0803fdd03360c800c86865c002a2e8c3000620800ab5016bac802a03dc18003c080da7b000200804e08030290018ec8414080067f007d8482765547d000becb4c3c00749d5cec002802d7bc000c080036d270b04801208005990050a08026,
  0x237210002a0d284c002a08005ab9842b8808008002e708003d7011e79004608000ef08001f30c243d01f272f678022a0800397037f0484780800517218d3c811040a90c003a08027530155a08054020538003e0804261002d44802e08001cd5735a0802c0aca6cb00000880126829e4002408330430000c480280687fc001a05f498003a5c96dc00380849bc000408030b9003a4480420800af100ec2880141dad00002208034570016d480089b855c00300336c4002e08002cf02f7f080a801b660001e04343400e40861b401160805aef0010f0806a0811be70001d48086080147501a830807008053e9029c70802a080015b2f2c7480a20806d9900607881aa080ff710003fc838c0df30c007808015bb17ea848004080069d0021e48060368cac001a080202d0029c08010052da0002c652568007e04eee4000a08001c920f5f8808408000b3080014b31e811001a2c94a40018,
  0x77a0c006e0251e000600e3c600076080018d07be64802a0862c330001e0801401e2f8005248b424003c080222b00135c8012100001125df2880da08035770030dc8006080326f008b4880600ce6a8001c030540009c080047f68b458802c08fcb0b000010807e02c3ec003c080c28f00272c8072080205f001198805a1d80dc0022ab8760004ed74dbc0014303eb4005a080074f0276c887aa08044a1007a5c800a080006d0afe00800c25d958003608001fd02b4dc80ce080003b03c6a0802811673000420801459001554801e08014710753f0803c6647e8000c0a34400050cf5f20003a08007576c195c8002a9e60800160800119031c14804e0800935513d2080780801231001b90806c08002d7007788801408004a9109cd0800c0802ce3000ce8802a0807d8f004cac8022080022dbbbe40807e0fdbb40026080052782c5c8800c0800d691d98a080181631500070,
  0x80571300cf78800608006fd00d5548014541c3c003424327c000208003fb32ae48800c0800d2115c0b080280803e0f00144080380802441003610801c04e9180078029f880048086ad800a208000b50ed024803c085df8b00011482820838c8012008011fb00cca882fa080555100093c81da07bc90002a2175b400801038ac007c080040f00915c802004b3bc00ae080187d04c088805a06c424000c178c34005401a92400300809a1300a36c802e08b6cad000018805c08047fb000320801e08002d7066b84808408005095a12748030a597f40030080188507bdb4801e082748b00016080100802149097ec0801408041f900f128804601a7e400a4080068304f8f4807c080a0b70011648030081fe7900021c8030080fe4d0001bc801408018c1000b8c8022278fa0004208002ab00932481762258f004d80803857006c00802408027ef014f8880380800ab5020f488018080017b080023904f6b9002e,
  0x80001108000359c54c100481ab65000083a38e0003408016b50cd69880600801e17009498817602e1140186080052f2f708080540804d1b00033880460802287001a1c84ee7a37d0003008012d1005ad0806abd6804008c01d74c000402f67c008402010c0012080025102013080ce03026c00228d8730006e7132cc000a0c6f60003e082571b00105480407966a4001402b6ac00a80802063102064801c05e524000808048ef000f2c8010080d77b0032c48024060a2c002a01ed38003c0800c61230c1080e4115e180188806e58065a087536b0000a4800c08254350003d4803008041bf00375480360802333084f40802a080166f00a664800a08a62770000a880180857e650000d880fc2c8170006608006ad013374800c0e9d24001ecd227000122148e400780809d1500a1ac801e08018f50078c080120800649002e2c800e029080001c,
  0x81a17d0000a48054264064002a5e87100022a0fddc00124f453801dc08000b302a4d08202acb51c004201dc2801743a6560039008003f508cf40801a0921ac00d8081e38f000ac48024080021d02248480300879a3300004c801808001d300bfec801603fc18000608004c700bc34800e0809d01001a5080240809535000a78803c08007cd369c5080040801b6b0a1d48801a09d86400a81133440016080a41d00bec8803e544acc006a5bf968007e032cac00e40800c89004884808a1a8bf0000e9e732c00be08009c700253880440806193000830821a219c9c017a08003ad0b92c881f4080062f100c6080c009e02001540800dab05110881760eb81c00364fa62000182214d0000ab3550c00380800e1d006574812608076b50017e0807683d5c40030080276d00db3c80420801a8922a9d0801e088117b00009c8038287fbc0052,
  0x1eeb3000060800b29001d54804e0eba1800b40802d3b00a24080063a79b400220800c5b01dd90805c08a43bf000058809a4580ac0042080090501ff80816208a867d000024814623ed9000f40581b8027201cab401320e7e000130ac3920004e08001f303c0cc80020edb000082080023b008b14800804bebc001e0801ac90e5f90809408000e903adb8800c303390005c2f29d80030c19b08003a08b59c01162b74680010080006d0e902880066b99dc006601f740005a4d6f6400d408018770017cc801823346400720cb330007e08003fd00fc6485d6bc9bb8005808d76d5000078808008040f70379b8813c04548000722b620c000e08000ef12da80804608010790a9554800c58ac1c005a080834100028880080815c650001588048081082f000ea880d62bfe0c000c08002770c78e4802a081e4f3000c908002,
  0x11e9880010080026b2ae9e8801e1a945400120805fb3005c28821e02339c00282409fc001e08001d39cf390806c958d5800741f1f5004ce020e840054027e3c000c0800a1f0e28d4800a0800281026a6080380de0d0001615fe4c001e4e6a980062080cad900328c803c080060d008534802a0825097000e98809481a29000fc748f0800b412cf300044081ed3f0002f8801e0801e950031248066080083f056ba0801e080144d294af48052080020b10938080240804e8500124880320801ebb001b1c819eba08f80190080108700d6088114080877f0112b08054077dd800ea6324fc00861bb768004c08619000ba65345400d241b9f80042080177b026994804a0800c9103c700803c0800dc9029038802409e0c0000c7ea6480012306c7c004008072670037d480c6c91a8801c808001f379b438800c0310b00080,
  0xa1732c00c08008340066293a4002e80802e790368908004080017502a948801208023830007448012382e6000686a66f0004e080f7b10048bc800a0800d13137220812c0800337006e288078080008b08001d304945900a208004191934f4820408001b701314c8038146ec4014e080010d5c3e80810824b1f00020027a70001838b700001e03d79c000667e868000a0802a9d002c94801e34ebb80086080123700400c802e839d0000aa080160f0019e482e0080035b005244815818d81c0046080658d010a10801208002b31e48cc805c080438d0003f4806c0f95e400ba4c6fe8001848120800420b31d4001e080076d433628802201c8e4007a0800df300c32080c408011d702032880a80800503097b78802a08016c3018b6480a42124bc002e4e5d90000c03aa2800240801d4100a8f0807e02b074003808bb6bd00001480581470b4015e,
  0x9228c00029672d0000a0f55d400060801ce110eff0800e0800d3f00217c805e0800c1128d56880c0348ac800080800e7d38bad880720b8eb89000004805a08007eb0144708094592338001808000fb0c0c48801a2d0e24002a0800905002450802a0803e09008ef4800408004bd01155c800c0800a8148bdcc8012375af8006e08106c700391480340800de54c908c813408000df0800427022fad01f0080b6ef000144801a069c5800363198bc0012769408012a99bc04014a23eb00021002052001140805e49002c28800e607f640048a6fe8c00780944bad0000148036080279d007c3081ae080cfb3001164801a0802c0900ef60800408043eb045cd88012ba176400322e447000303ef990010608014451ea0d4814c7d14540022083addd0006a880180f6df8001403cc50000c0806c83000368803a08000835819f48008080160703f32c801e12e8280186,
  0x24c840002083dfab000068803c080969d003e008052366204000e08008710cb5408018080110b005530806c08005170098f8800a08039e502e7ac8020082ec0300013c809416a79c00120801ec70039d880420800e9500d83c804a080011b0cb1808040080d9f7001b0080140330c8008a50e7a4000a08001f71707f0811a086c2270000fc808408060401f202a15000440804a4501db288046020544004a086027d000158812a0b1474001a08091bb00e7a081b008046a90005008270038f200058080184d04d31080060b8e3c001a081fca3000590807c08002dd0226f8801a080059f8c9f5c803c3a595c0072084d5e700012880547cb800000a08006830026c4802008030d7000e5c801208029a70054988010085d05b0000488036081032b0001d4800608125470023d0801e2e3ecc002a622aa000a80410700068082395d0002c0836458e198008408058d50076b084ca080119b0090948004,
  0x8003b324b10480060801505000c1080820802443002394803c0803e87000f6c802a080309103be2080021cbf1c000a5f55d800489dd9e8001a100fcc00645ee804005a02bea8003c0800683c3bc7080863a6c6c00cc13385c0070080092307829480120828c4b0006a8802a0800065080023303267d00f20804e9500047081e60c05fc02c80800d8b07a1fc801e08001b769b9288078b0f4780012064c1400380a331c008a080567100040080280804c8d008850800816ac6000de071344000a1288500074021a18000c0800167011170802210350c0092de0e6800e841c208003c080d945000120801e08001a308001cd050905006003d524001e080f47f000f48801401e2c0001636ef34003e04c198001e0345a4006a0350880368433a7804ba080040f006144802c7526e4001008fa8400fc080015b02577c806c,
  0x117950022c321af8035c3f8b60003c4817d800340800e4b01cd40802c080637f00a28880a60921e5b00003c80e40801b650bb5848038179194002e08000710b65f8807a081fa0300018480780361c400dc59d2f400440819bb5000c44801c0956c400de19c530002602d5240010080061f18e0948074038aa4005e04b4e0000e231d6c002a0c431000280646e0001205340c000c28d124005408001b11956b485601cb3bc008a0b4353b00000880480803565002a088112278c04012c12296400ec0801181209a7c8094080003b080018539e84500380883c3f00002c805e85f2300068026c200006dc9f840046080028700c2b8800c21f570005c03e81800060803b5f0005d480045e050c001a0290300036080538f0023848154080020900df2c810a2a7ec8048008016b50022d8805e0ef7e40008,
  0x9abea00002082c67100015480660407b0004811c680005a084d7950002548090080007f04dfa4802a080a7b1006388802a431cbc0060420a64003624a46800a80de87800ac623f700066080612d002dcc808c08005c900914c80a6100001369f000805c080153d1bb78883c0080023b023908800c2bba9000360bcdec000c01e58c002808c1c0100003c80ae080009d0ffa8080aa79476400940d754402dc08184fd0000e4804a0a251800062fca8c000408024cb024f0c8042081d5db0004e0804e080240b024e7c8066100001f0c94f88102443154000cc847d4001a247048001210e044000c08418e500008c8018c81634005e08023950f93c080c802eb7001c203bef40082080086936ca9881d00271e8000a0fd0bc000208001f701d6b080243bec28004008008ef1b013880180cddb8002c1e94600078,
  0x803fe9000a80802a08011d107d3348066080084104476080060851ae10001d480061f294800420808dad00021c80309bc1e4000c08bd1c0002c1935800781a4568006a0800dc90030cc802a0a63b00014128c98001c520fb0009008001eb08006c500b25100080800823004060801814ecf0001208121eb0039048010046194002a0becf8005408013d9009930801e088ee4001a5198c0007008538df00012080e464b2e804b0683238003008017f3002a7882d66f297c00b00802b7b00b98c802a04a0a8006a0805a290274a48014082982d000c34800a080215b01714880144a8b40006a23198400740802d71010324804601e1680032080082700f44c80180800af300e5cc802e2b2bb8000808009595940588024af9eb00004160f68000e080241902a84480ba16c7a80006127dbc003c02e8d400966fba280004,
  0x80387102382082de09b83c0058080b3cb00039c8236bb5e38000408052bb0009c0802601c19c0058080020b4bc384800e0d8bc8000a08002652addc48042a975500024080019900ed78800808002e70080c88016095f7c0014037e140060081251d0000dc8016080050b005bc880a80800ec300afc880020803d8500193484ae081460f0002588012bb9efc007e080125300ba48804e080119b00e4cc801a5ed84800280807b5f00439880360804eb500093c80d2080047f02eff8802004acd800580800611003018807408015b50589a0803c08000c7914578800c080e053001f90805a08084f70163dc80401135ec000e08062dd00124080100518a00018024510003808004a902428080c60f0a0c02460ca088000a0802ac5004674862c067b1c004208004c1161188804008021af02443880180312d800420aa72400b00800b3f07cc54808a08006f10623308010080042d008a308018,
  0x802e9d002988800e08133bd00020c800a2f029800388c30180040080e53f000c78804291a574005608002f9006a488004db9e70001a8f3a8c00ee08000650ddd0080f22c5fe401f864e73c0112140aa8006e587d64003411d9fc0042a9ac400020083f625000100804208005fb109bec80ba35a5a8001c054db0001a08082b1001c3c801614e29001ac839f48016c536ac0019a416d64001e6395f0003a08004094a838c806237d948008e0e1924000c55b804007e08024cd0f3ac8800c0555f000720800cf1001404801808026f50464948002080129706fdd8803a08007094e516c80aa0803c1f02d4d080040800223a0fd8880bc10000fb059a10805808164a70000c0803608000e508001010bbfed00800801615000ab4822003c264001208022670126f0803008010f32ba250802008005d503ac308012080071302266480160813adb0001808030,
  0x5e3108009c08001376d2340810608000e5080049d023eed011022f0dc0166172c08004e0fe10c000e08006d30060d08016100006b05afe48050aebb4c00240800a39ba370480220b0328010e0217d4005608f89000be0807a65009c5480320811827004d3080946e008800140230c00006080201d004c34806a08001070800293081ba1007a080077900832480600803f0d000454806abf28a802a808001b10091e880b808000670390188276b2c7ac002c080519700e17c81de07609800080800455833d28803681d94c0028089c2c90000cc80d2080254f000b5880a84f06c800840802bbd0188108002369104007294fdf80022788b44000634e528001a55151c00120804e2b000340803419ced800180816a1b0006a88014198c800006080195b001fc4804c0802af102c40c800802c20c0040086247f0001448026080051503f70084ba08004c1c795848012,
  0x8007130efad8804e02ee9c009608000a7080035b057721006603cd5c00501000005080022dce4f8d006408006f1068844808a083c8800020387ac027a08000892ae3a081f23b8efc005008845c003c08a5df10000c4802e080059905c4a880560c417c900000481000521ac00620b147800780d5b7800f4080026b01ea80804208046c70006fc814c700454007c08004eb3b832c805608164ad000140800a029e8c000e0802a250bcad0805a0818239001094804008006d322c53c8024086536b00015c805a0899035000060802c080245f001bc8800669b0bc00240510a4000a61c1a00008bc2bb0006a087592900009c80623e157800c40909363000030814a043c140020080085300b914803a0415f8007e1fac940012b36628000c7ea6b0003802cd8000900800035105ce081300c240002721cfc2400060804a410142d08004093e280008,
  0x100008b027980800a080061112e55c800ed38b90000a0800295008bd480b0148b14015a0800de5026478816208006c50061748068020cb4002e07c5a800180803607000978800c16ae50007202a2ac005c080135d0a1a2c80288cb19402e408013eb004984801216b158003c0802033003da0808e14c79c00360fcbb80006026d5400084b363400780b83e79000004802a0800b03001798800c088df1f000020806c938bb8005808001af03e5c8802c0800d8706ddc082dc303da8036c08004cd262a508004cbdaf800060809d9f002f1c800c077d54000c0502d40038080236b00256c8040088ba23000024801208005c9b402888014080033d90a9908016d458cc006c08043270004d480060800d690025e0801a08532a300021480c6080041b0070608034081a66b00163880300802149004ea88056080a24300ebe480888fd12c026c083342700004c80040800b11164c94802a,
  0x800c83054da4800848059c0028080b6ed0072cc804808357400a810473c007a080e6090012d0801c08031c30168488012080079f00a3d4808c0abb44002205a1080026080002b080033b0b9c9d01200b647c001c08007f7080085f00231d001e0875e53000048802cc37b40003a080481d0482c48008081e751000214801808165b5000574802e0801d7d103230801e79d064000e08006f75e358881780800481041418804202a7a40144040f14014a080644f01207884500302b80152081cd1b000cbc803c7394fc000a080028d17af48804408273b900029080400801f67002d3080142c4608001e27e3b40088080a3b7000804807a08003470275d8808a9c779c005e08025cf02692880205b1278000402fd30003e0a88cc00a208b0fcb000070800690ece4002208010e700c1e080b601f604004e08014590027f880161e2e5c00420800407018ee8805a080059908082c82ba,
  0xfcc34003a3dbcf000a80802e1907602080086aac3000240853f090000e8801c08021fb0bae10811408c97f900004881221f6cb400f6080028102867880be080161904c44c80ec1ce4f40004080c1ff004c44800808040f70003ec80700821dc000608005cf00ea6080aa08001851bb5ac80700809cd9001cbc802605f6e0001c02350800960990540504080357b05ba34803e08111fd0000f880400803023019f38800c0800ad90cb1608002080c3650006dc8060100006d03632c80363116f0008e37d244011408028d501ac34816a080071300d3a88048080096b03d35880180800dc70040288018081ca3b000148801608002e700752480261fddb0006a080016f07383c8032b4abe800700800aed396e58800c03fcc0007408006d30057b88096040f84001620aa8000b608eec7500002c800608001752da288803c081669f0004d085884254800078028f10002e5a2d3c0018,
  0x1fb798005408017e90714f080120801a4d0e22fc80b4080015b53a87c80e008123cb003e848024080042d003df4801e48b7a0005e0800665418884805602ca88002a08058b5001b2c803c0285bc00660807d7700022080300802309057ac080ac08007f700b6e88036571a64001e08028f70d29c0800c021d6800140804ce70109008018082d4130000b080e2080010108003fb00fdd5000e08487cf0000d0805e059c340020066cc4004821004c004e0809de70007a8802ac70fe4005a080824300aac0807608001e77688c4801408013f907e20c800a0800a810423d8805a080023308008a5007ecd0018080f3c100080480ba17ebc001bc0801549002838802c13ccf001d808003a90ede40806e080060d46b5cc8036080a6ab000638844a0d0f540046080663b005598803c08000d3067fe0800c19d5f800260800b2d2933cc8028086f73300002480f0318cfc006c2990dc004ec81498001408003e54cdc508006,
  0x803aa50090c080b01bcaa000ea0bb8fe500000480f608003a10048e0812608011a700271480a21e031000a608023a701638c805a08205550004b0806e08004ff50e9fc800a0827e950001e0802cab65d8000408001a3196d4080600800aab114f00805a08001f70800335021edd009208004eb0ec608803c080386f00109083844020b80154080f6dd004b008012082089700039c803c080018501824c8060591324001e080683f000d3880540803e1d0009c08140caff40004007014000200800329579f8080c6056c74000a080065b0337e08002064c4c0006081f90d0003708040080040901f6b080361d486400060800a8b009a9880420802ba9002f94803c0abaa400140eb8d4006c9f2a1c05e61dceb001e20770ec002a0800ffb001fd88030c50288000a0811e6f000bf4805acf7470005a0800f9503456c801e08036610587a0802c080173300168880423152a400580de144001e,
  0x305ee0003c2b11a800ec085b25f00005085763f3d34017408008ad1f7bc4800a568128001e66db540012080669b0003a8808608000c7014e94802e02ee60000e081351d00019c806c08005bf1a0f54803a0268c8001e080009d022c5c815808389bf000044801e082f6090004d0801c08002f901baf8804a01a3cc00a0071484008c0809af700511c8010080849100029480120802c2f00d488806608029e302fa6c802a0800397005a18803208a954100001c82d0c7f694002a01e070004008093550035d0809c249798005001c8e8006417e2f00012080068503054c811a202278001a155c0c017240cfe00242080184d00393480420800101031d68805a2d65fc0060080038f01dc5480040806ca100582c803608013df12d530806008057d300165081083242a0002a08005ada12a3480662d1f800026149a4c011a92890000880805551001d708018,
  0x8209c300013480c4080060704b9cc801430ceb4004608386c30006308014081224700035880120c1e7c003a0800b6f003cf0804e17a75c000c080722f0067d480141773ac000a080005908002cf03354100080802ff90042d080400800f470f7d10807408047ed01cb08801e08001c9033e2c80220800bdd5ca3488012082aee3000924800208062090199a08046698ea4000c080290505f07c807408013c3000d84807c0807b3700192c805408001a31f70dc8246080871f01420880da080004f080011505931500400802f4b00059480e415a20c002a08105190009788438080d3b10010388102080002917891480682463f400420800239024c708018080a3f10041e080060ec50400180806409026ce4802e053c28000208006ad00799c804208059b1006200801008043af001b60817a0800647daa8dc80240a45bc00020800d81004ba0801c08005bf02d8888056081bd51000b0c8036080160711209080b40800f7f00159880062186a4007235bbb8004c,
  0x805b1f010dec805e080015b0b6e388056b41414005e080244100baf0803028b7b000d20800833243ad48024081f09d00062480140800a210ca73c80468ad0b0000c08012b30248888018080084110d9b8808a080049d034b6c80421ca8b0003e381544002a0809f770002c0801e080314b011f54807602d438005c08017630acfa08106045f54022423548406a6081467b0000c08006080093500d23c800885faa40034080c9eb00623480083ae974000a0c55c8001808101bf000b588060080016f080041b021199400203ee0400121e0e00007c0803979000e588006080012502b02c803e0800d8501d380801e1e9d1c000c1703840034080038f00509480a80802b3f00ab0c8008080044500a0dc804e0830af3000428807c080079f004f508012087c38b0000b48012081f3e5000b8880cc09243000e609ced4029e0809929000d0881ca0800cbb0019b4835409e7f400163eb080022a,
  0x23f900580021cf0003606cbdc0012080002b080038b053041000208138eb0006ec804e234aa00006455e5400040802159003b048012065928004a0800503006e24804206a13000846a39880034088e59d000060802cbc4e98002858a3e8000c0800989663d20803cadde28002a080010703d61480b60610e802f2393e04002002dcbc000408844c000e080af330007a0801608009d900290481b008036af05ef1481a60596680064c2700000a4080d3c9005ae88052022a4c00080801ec100122c800a207570002008000c502693081060c4bb4003c08a6591000024802a08003770830588018021c180002a40434000402ebfc004208000df0e5f388188080021d451bc880b4080044500b8a082dc075fe803d2031e74001008150e300093c8050091dafd00001c806073a5c400c608000a7655fd8801008013930cd3088002,
  0x82c8f7000078806c08000ef116a90803e080029300b4dc802802eb6c00180802e2d00270c80180800fbb06ed9c8020080025100d91c805e0804e1d0323b880d8080432500052880320800f17001504808e03490800143413300088080019908005810191a10002080326300323c802808005c9390e7c800e09b8f000d80800011213400800a081357f0008ac806608353710000608050080c019008a8080fa0800a1f452364817a08417b3000348832057735803820eafe400180366840084080078d346e5480080801d39000a9c80069e6f00002e0802a65019d4c803885fa84001608011a50477a88032080121d0ff8cc8012080ddab007580800c080279d022468801c0390300054080020900d2a880684ee678003609b4640028061d4c00aa0d64f800a2080049d008e64801c8d087c00600547bc0050028694005a0803a5100c2188298080428502e458800c078f30003c0822ecd0004088044,
  0xaa4ef4000c08190210005ac807e08009850156a8803008403190003d8803608005fb006864804e0803b450269d080781feb40006e269f44002808012d1154bcc800e0802203095f788096086bffb0001c48046080289707584080a8080143b00603080c0d0599004a60800c5b0014248030490a5400a2080c937009200803601f21401f81557ec004e834208002a080353300313c801c08001cd0a9614802c03ee94002e0804a7d009588806c08003a1005010803c0800d2b143478800618d8840012061bd8001a1026bc005a2d66e001a4100003b61cca8804808003370051b8801c0804601001a1080240c31c8001e080013d0800293012aa500361fcc20002a080002908000710a14b502c00801bf7000a7c84a4036c6400580b4a140030080076d0065c4801a01a0000058284af0002a0804c7901f314803c01bcfc00420800377bd7e00800e08b7f1d00001c8022119fa0000c,
  0x80152936473481ec0feed4013e08120d7001650802004a150000c083b79d000238813608018d124e72480560800b650205c0804c0801b590d48688068439e88004c08006ad41724080bc0800209020d6881ba08001f366f63c82160816e0500229881740824f290003c080320800a630454848066ae6cb0006c08008e944c1b88054d4aaf000640802f410a5978803828809800960804e950004c4801e08003b3080042700811100640c95b8003225ed4c00180817ae900280c8036071af80052080e837003f0c8002082e96d00008080640809d0100ded8802408196f700261080740801ca3176398807c0816439000c9080a2087d5e500003c804e0405f000840800335080043f004e49002685f87402ac0809b630066dc84860800e570f3b38806c0808ec70005208010080015b3cab008044080440b04d2e8801e0800fa1001c3c80a02040840050ce16740058becf44007204b7c8001a08000970590ec802a085d1870002c0800a,
  0x801c73000938800c08055ed0006b0802808009fdc3e58080ec081ad770002d880842503a0009a080009d043d4c8384080d70b000aec836e080082700720881000813ceb001b188074080039701156080100804859000780800c08000d32ca9d8804204a1e4002a04ecf00008205d80000c08058f90002a8803c080008b18f650805a375cbc004e0775a000340800b2d160e18800e08001990732f4800a84739800240d32c000441685a8004208544df00032c801c08ae64034438f47c00180800a8105202482a61800011a6dc1882b208d5a630000648034086afe1000024801e080526101c230802a08000591f989c806e0804efb001e40801e858c1c004c3747cc00360b49000036080016188dc4c804842adc40036080755f000c18801a08077d50033f480180801633002c448112080020916d850803606936c005c08381d7000484801c08030370006248012a67250008408003b31e15788042,
  0x8eb6d50000148022080139d0104d08012081056b00552c801202ff58003c200000596bf708012025b24005c0806da50024f480b403929c007002b38c00300802947002db480960800d4f00b220855e072c8400e408001cd01aa0c8006080020b08002e7046531006808004cd006380802e29c664015e08052190271a880fa080245f125964805c0807a230074cc814e03a260005001ee80000a080b1e500153c80180803103000ffc801a08017a500959880247466c0000c0801f9112b8b8803408005cf0213c08008a7f8d00024c5d148000a0812e470000e480200801cb701007c803a08007b5251b2080200b7ca0004e08043f904c91c80fa08054fd02df90843e3a3614014a080029314fac081f808006fb19fa70806808003f1043780803c1142d8002a090bf470000448058083112f000054803c084f07b000084810215a06800080819d65001ad8802a038fcc000a0807d03000690800e08e4bcf00001c8006,
  0x2d3520000c082ceab00050880820bd4bc0080080075100709481900800a6f00506480c607405800380802029001fd8812a24c21c006007bf6c04be08006a301df48803a08049d30062ac800e1bebe8006a080096b0cbafc8002080014ba466b0801e0800cb906da44802a08193bd0000e08022080008b22131c80a434be24000a0803217015c00801a0a33e400ac0814e670032dc808a080051ba0fce0801e0800397414da48038080021d23a70480544425a40018080041b08e2f4801e0808b09000520810c08001e7038ce880d21f377c01ca08017f3000c10814208020a11228d4805045f7f403787210340060081ea430009d4800a080030525b5b8801a08005c9031d4480360804ed701749880420802fc3038dec804008035710005c48038098538d000014802808022bd05fa3c801828c4ac0018081aed3000da480680bf6fc0012080016f21d4f0804e0800c89066884801007ffa400180804ab10013a48098,
  0x800065080027702e20d00020809a8b001418803c50ebd0001c057eb8005c4d354000ac67132801320800c770050dc807808003a90048e48734123ac4001e0800469003a9080280801f970083a0801a03b18c0052080238f01ad7880ba03de0c004808008e101c0d4800808005ab007244802208000b508005150219910048080042d009960812c97963800720800a21019d1c800201a360002a08016eb022dd480480f2c14005408010e7002b7c801e0983f8000c0c1840009608006c50379c4802a08420d70001c0806622765402ee0e0d2803b2080db310003fc80660337f80020080721700d1c8804c080011b0ef790801205d45c00480807c3100029480120adad8006e01dcfc000a5b5f4800140807f1500e6e0800c0800595a69f2880464b65f40026080230b006710800408003a90050b88014049180000608066c000408002831cfd4c807e08057890003908188,
  0x45c94001c080493d006cfc800207dab0000c080033d005a6880041005300006116d3c003808003f51f95dc80940809c49000234801a080bef30045e8800a026fc4001e0f0498004a0813d8d00073480280a2391b00000c805603b01800120800aa909071c80060803373002018803408001a304614080860801c09009d3c804e08014e70409288012c06d54003a0800e9b0180008086080004f069524815c08004cf108d6c8540080655f00a7a481f208001b70135b880ba080105100c13c805e0bbd88001a0805aa10007b480160805a11003c788072080e22d000594805a0f411000060803e2900d2b480a208040eb0008a08006080582d0233c4800208030ef01a1d08028080001138b800802c0f59680036ab34e4000406f9cc003c1f3c8c004e01e5a0006c0afa58005010b668000c080058f0093d0803a467bbc00d20957f63000018802a08006f115552c802a0243900012,
  0x83167500066c80320807a150038c88004080013908f2e0801e3ad13c003c080b8b70013a4810409587c00040802077000c24802a0800ac1029e08803c01f890003832f6e00018038e7000826293f4004402d5bc004208293c50003e0802a043724001e08004a32d361080121632c40070080ded100030c85ccc6d94c02c20800e5d00ab90800e08699ad0000448040080110b0076148042b8ec90002c08098a70064b88048024518003a0826407000354803c086a5bf000024800e080a82b00d1e0801209a2f400580302ac003e865330001c67ee28002401b5700060080645d002a3080620800dff18773c813c0807807012a8c801e099a38001408027b90037d0802408000c50448188030035c0800180801a7b0328b88052080009d03f66c801ab4fa00001e57310400761bc40802be0800e1d0165e48186080055100e1f082fa08098bf002f6481b8,
  0x3c5940014080179b029c448070080020b02d21c801813aa540056080006d55b4a0800a08007bb00ec7c80020805e1b002188801c08001e700d4d080900bead0003208000b50ea1ac806a080009708000e51cdb090180080955d00046882c008005fb01fd7883d008003a90193f8801e31b20400aa4a2d78001803080800040813e37000e70805a09c347b00000c801a08022f700bb18800a021144003608004a36caba8802a08046d30011ac8056027da8006607639c001c07d58c008a0804bbb000ed08038080224f009b20800a16587c001a080127d00633880a273ca8c00840804d51002b64803a0270a80038197218003c4aeb5000160813dcf00030c80800809f950043f4800c081041b0024f4801c0801ef7000804805c07009400401663ec010a26e198003c080aa3500041081440803a87000c88852c0759f00138080093509a1a0802a08001cf07e7bc807a072c380046,
  0x45da00006106c1c002208007c9026910800c01a178000e1995bc002a08b0c990000c8802a08017f3005ccc82c40f562c01a40807f6d0128cc853a09cb83900001080109e22900026080181d004384800c2fd23c001c0801ec5108294806c1688ac0008080a3e5001364800c080157f0039bc800a07ab200012b3166c0018080edbb0015e480d20806929000558802001bdb80028080483d032148802ca5fa4000721aad3c00a60848ba1000090802c0801079000f68804808363d3000058800a08000b508000f101e81d003c080c71b0004bc801a080005308fcc880160636e400020800e1702f588801c08005ad157380800c0851a1b0002b88024306060008482b288003e08016e500589488082feeb4005c5ee7340006025d3800280801a87001998801e078144001e0c4800002c08080d7013798806c0800a6f09fdd0810c0802c81000918803808fe880022,
  0xcb9774004e0800b23042e48875a08df40b00003c802a08037df000990801e0270fc0032221770004e8051240046125e080020081ceb90009288006080092f44189c800a0804f81000768801808000c10800359020e09006e087f94001e0800db700152080ba05194c000cac0c2400340800a810021248006082e20d000060800cd0d0b8002c0200b000367db29400060800841001e8880040800ae5017b5080140801c27002548800c02c470000a080463d0032dc8090034bb400083bb7ec0238080bcff00792c827008136e500135c80a8080adf500039c8042081573d00010883600850093000138800c1f113000d80800abd57ef40804a080749b0057d4806c08021410bf6b480120752b000220f0e1c004e7dcf70008a0b28cc000e0c79a00006080b49d001054802a0819f2100124080060803a6d00400480ba041bc00010080281302e0e080080d49500018,
  0x25e658001e4efd54016c0806241004014806817d4cc009a9e56e000248064d80084351c90002648ba040028082607d000204822a080063d0048e080ba0801afb000acc8036080c07f003640801e0800e7d01af5c80de79509800f00a400800420802fd1000c1c80160ce628001208001eb0265d48002080ba79005450800627980c00be08dd680066037b540050118d0c008e0d2a8000fcc28b7802e21e564c02000cf64c00ae40f01800040821a0001204c374003608000712c40f080080819bb90004c080e8080089b10b0f0801e0a1bd400360520680018bcb9c800020840faf00050c805e042fd800aa08003cb004504807c08001bb0a1ae48008080b005000ab480180800af313c2c4807c03db54002c034cdc002401fd8c008405846c004009c18c005402dd140188,
  0x77ee540036090ec7d0000308012118014007a0a6c5800700ea738006e081076500083c80ba08005e7056e2880828e911c01580a6094009408030df005bbc80b6080b1790004008028080966500123080300801a21001e90804e080931f0013ec802c080023b08003550302bd007816483c01720800d2b04eac8811c08014cb003a90809608032350008cc806a080da0f000930800e169114008224afb00002094db110000148018081cc75000854805e772740000c080d40f000bb8802a0802f41014c04815e0894853000098806c08000c706b6c080760f843c04a02cb55c008408006fd01033c8028180000d287874803042588c0048a52f7c000608017630012c083de1af1e4007a039c50002808001010a314080380819f7b0007708022489cb4003e2734d0000608001f308003b90086250036092df80010080e18900340880a40804a7d000310801208001b10139dc802408c95a500004c8066,
  0x803dbb003770831c094efdf000018806610665c0018b2dea400c80a0f040004063b7c000c0e793c0026080026b13ef80801008015b5019c2080180800d2d0de510802c080083300ae98804803501800100800d8707dc5880802dbd28005a0800aab014e8480e208028750021f080080801003002a20806c0ac148005208583c100024c8080105d4c013801a20400fa080006d080042d091d41001a04468c00460808e91010b00804a0287540016080080501014081640800329372f58855803efd80060310f18006c08019b500ddb080240801a51062b48800a36f504000602413800140814a47002960804c080084101b558801e0bce44004403b554000a09f3900090080bedb002c70801e0801931000a5c80060806ee90007988098bc50e8009a3a9074006c0805383007be481140c1254004a080021d08005bf0073310028038580000c0800175080018d06c5890036,
  0x56f8b4005208002f50136f88008080094f001868801c01eb4000544bc7c8005ac6d434005a08026f501e7b0818608cbbb7000084824e0800bfb0e4cf8833a03afd4008a082a3dd000d808032230e04002a08000c5080026902000901980ae297d00000881c8145ef80022080429100084c800e08018550418a880120431d400120b16a0006a0804ea1002d9c801808a2ee300002480143862840112080025f08002bd00cab1003c18000118ca1388060d87f68002402d51000440803a67000aa8800a70a5ec01c208002a10aba50804e08000e5113fdc802a16f98000021b580400400800869040fbc80367a8ad0004808003b3007200803c05c7a800a8ddf088001284aa94000c08bd91700006c80121081c80044080015b0996d0802e0cf8c4000e080364f002318803418d7100018080044900dbc080e60819afb00009480100800107080051502f3dd00720809ef50005d08260,
  0x2af9c012c0803c6b00273c8044080199917893c84540807885000324800e080d2b300178080d0b423a0001e08002ab06c35480480833a2b000084801a17abe000cc08032cf00ce38802a0467b400220803dab0518d0800608199550021b480060803b59001ab8800809f163f000008806a70acac00300800e8f0aa2ec81921000043bd897080bc0804e5f0048b88024080b4770001d0816808011390393e080660801feb142d1480760800c9579acb880480800139080019901cea90044080071302f230802897a580002c06b978016001f9f80030080c6cb0099a8801208001af04059c807a3ffdf000fa08019a300299482360935d45000010827c0801931001048813607905c0272080015d07bef8803440dbe0000208007b52434648012084398001c3dd880003c080024b076368803008003fb335988800608003f500744c8008081da2300065c80300b6cec001808220030000c4804c08001b10140dc800e08001d3080029500c089004e,
  0x1d71c0046032088003208014b70b455c803a301560001e080031d13b834801e2250d8007202e5fc00360817daf000d0880540800679075750800c080012579d058808c0804a4503ad8080049ca48800148cb510010008000e909acb08062c5c834014240f0c801641a20c000220830c070005c4802469df5c003608010390338588086127894009a0802ac5001ea880aa080233302626c801e08003054fe578800a0805b79000aec8048082f543000054801a080008301c8e084d257d2cc00601353e4004808158930002f4801e0e65b0006e0acdfc0042080005923dad0803471a9a800da08001d3017cbc80ea0a6b20002a03881c021a3c6f78006e0800acf001ebc803c08020ed014df480340800a99001a9480186303b400201ade0c000a02578800080acca800060834c550001e48040082660500084c806e080006b12ffa0805e,
  0xa2bd0005adcbc54006008614570001a480807d5e940078a6cd9c003c0802ab90005cc80fa099540007e080009543f8e480440b8c9c00100b514c006603507000180cc66000b445dbd8007e1a19cc003e081a885000d4082880ed2b0000aa07814003c0d20b400b4080357b017a0c8062080535d021448800aa1d8ac005011c3540304080089b02ce5c8030665d84001e080476f004b6080b406c438005a07a484002a080fbc30000f08030080586f0204f080020800f0b0277048022080137b10f1b8806c0802ecd00345080060a26b4002c080015d0f0824802e0804997000ed08038037700003a080015b08001a3026f95006008fd9c001808004c701cc5c8014080cf19002d7c804e080263b0a0b68806651f81402fe142a10005608005950111ec8024080045d00691482fa8012f8002408017cb04ee2080485816500066,
  0x801645000e1c80140c60a1b00000480360827737000d1880180b71b8004c080006102cee0803808086390003d0814e08003e51e6e948032058a300022af09a402120373d803fc11b4f0002a0801a110b17b48064adebcc006c05565c001eba726000260800fd301b2ec818a67068000240803d0d03eaa8800c08007e10215a080020801c3300d364804c7319dc008c2b21cc003a08177df0001f8803808002dd1cabb8801c2d9d50006c03d608005a26d23400326c26e0001c088452900004880320f7bf400d886602404384075b400ba56207000120a516c005e021510000c0800b0302caa8801208943df000024800608089800aa08439b7000274804010a6f4005c097cc1d00001c846e08001911771a0800c08031430087c88004080602f00a0808012082532b0000848006080033500fb10802c080470f01edb8800a27a104002a,
  0x80078d148a08800a99f90c0018081fc4f00009c802408001d31f82c480086b6384000608065b9003b908018023920003a44d84c00d40940cc0078092bf4008e08e851d000048829c080c047001a0081f008041bd0481e080aa082ca950002ec803c08056c00040dc07400aa16eea80028081a0f30000a8817c1000025c9feb08046080038b18348c80b002ac4401d808098a7008a0c8026100002b591b48801e0830e270005e4807c082c225000264800c0841b7f000054801e0820bc100084080241a4708000e08078790147ac8030ce906c00e4080122b000dfc800a139f20005c07ec28001c0801bc5015630804e0cb79c002408006d9072e648062080a4230009b882380800095531b2882526e519400e69c6f28000a08001cfc1ef9c801a382520004608d194100003c802a171900018ec89e3401a206546000fe08007c3006a6480160800829025f68801e,
  0x8089fb00a8308006080386500050480060820d5900154880ae0a2fc1f00000c80cc08000d308000f1014fc5021208006d377d160804202eb7401ba08011a70b0b08801825f30800b01a9618001e094b2b9000014802aa8555800160800833145554800e062d80000a1f4ea4002a0801af3098e6880b6081f463000be480ac204c54004e0443580050085bd3f0000b880e4183df000de2d209c0502080595d001cb08032081641b00016c805e9b65b00078085c989000180800e083f28f0005748030076dcc0016034a88001e05ca0c00a2081e4550011b881285c3a280166406df40006020370002c05196800f60803d37003a24802e08005bf003390800208000e5080011b0174d500a808017a50015a4801c08005b3d7226c801e0827ed700067881464be6ec0058080249b0016a4806215b55800ac08004a901155080385000002bfda3ac2e0080aa470006c080ba064794004a,
  0x804a0300451c801e081061f0003a0803a66678c006e0800d2d7c7450802823b680004808086a5005c10803201a00c004632fd0000060801f99005034816a1d7c2002ce080125f07091480ea08065ff00b430800602b0ec003608004b10035288002080aa3b00064c8082080032b029490800803f620002ab0ae2c0042080247911e6a880640807121000780800c08007bb0cb5c880026c7f7c004e08010f30038d8800a08d773b000024810406884c000a080fb47000d3881b00805dc700175880440a28e1100001080d00800ec300cb7082fa89cff4014c08050b70003f480f6080319100c8c8803a0801d2303c2dc803e0804c61002288800c01c4b0004e0800a314f4e94803a019f800020c317c0000a08026c906804c803e0deeb0002408007db002048802a080013308001370346ad00a2069670006c08089c3000398800408024d707b03080380800aab006b8080764372bc0002241a300340,
  0x1cdfcc0028084443d0004ec8090083eec00300238ec01204109c4002c379bc4000a0801cf9000c00802c08005090082e8804ca602f0002608066010058cc801c0802fed0095c480180801ef70f6684803808000f106d9fc806608001c905fae084681265b0000a0801b65078f3c80201de3c400422c6ab80070080374900ead8810420d7d002fa02140c00665f8df0007e0800425008c8c801808098dd0001c4800a7e4a10004e0800257038d3c8044080563f00193c802208003a139d12880080800115080038f04a42900c408018850062d080660f846c0008054c740088023664005ad33cb000080a24a0001604595400ae08002ef068298800c031740012c08043c70004388096121b3c004e084f9690002a0805406a5a8000608e2b4003c0ec034004a08007c9227a2080ac04885803f808000bf11c21880b40255d0002a,
  0x80b56900032080040801f4b005478805025dd580076080135d001794808007ee8c00361c856000640882fc10000a8801e08002dd00ecac80540ba7740042080018d04c47081ac04e4280264080010700fdf080c60803c5b000454804e08002dd1075e880160c54b4002408000617f95e480723e547000802918f0001808006df155da08132083bf7d000104803608077ad0074b080223da6dc00200eea84002208080db014958803c2ff1f000800800305022d5082b0360e7000860800067c358548022a2f66000782f0f70009608012af000dec801e0771a8000c082c6350000f080180800de500d68080624405cc002874ffac041a080032b012e28815c0800a4900168080544a2188004408061c70015708006080045d144b9c802a08029c30721f080540f04580024080096b3ee400805a17771c001c08008e90045cc8086080091d2fabd8806c02f3f0005a,
  0x90317400ea06a0f800020a7ecc00c00802159003fbc801c7439ac00660800883081870809c082904d000d38805c0806f2f000280809a0f74940012265f68002a0801c8b00a85480260801a35019588809c2f4550002e0384cc008a08001750865e08030418980004e080033785b3b480680800c07006704800c0806ac9001294809608001c900cd3080b208670e10001ec82a6080023b08004a9010c2103900801525001b008008080341b001db0802a07412c003008001c1032c4480400321fc017a1000013080003575931900440828ead00064080180517d00078025ae0000608011f519b4dc802a0804d29001b40802a0c2c0d30000048018040f0400640800b99001d0480020800823004e7080123e0884008808009fd4b66fc804a08006d300e068800603d72400c625bbf00028086308900024080120802fdd036b648026080d0690017f0802a09766c005e08fc4000620803ba501d0a4804e,
  0x767b70001008000c74d3910803c0802867003a988008040b58002808013c300a638805408006df0094b080060d215c0032095d133000020804c08020330943c881d008010bb005c68873619da54000608130af000a50801208067e5000d7480183fb73c000608042f10038108086026e0c003a118b9000120800bb926d264803807a4dc007c08006533f6f3c8014084f1bf0000ec80180800cf7001bf4802e0800067050d30801a080134904dc84804208000c508001e704b89900540487d0004c08036e90028c88014380590003a1f6614004a579968001c0ec13000480800595038be0802a080065500237c800803602c00580801eef00927c823c4cdfe4000c166e140046031f500080080370101bd108276088601d0000ec84540cb4e4003003d16400180800dff04659c801a0805fbd00087880162cef5c000e0801b6502165080240800557003a48803402ee60002a,
  0x8005bf01f0d8806a086e7bb0000248042080ff5b003000803c08027350075488006081077d00012c801e14c940003608006cd0eb77c805408023950113ac800e055b7000603dd1b000220808405002dcc8042089b4a7000018801a2fb4ec00280878ca70000248038082536d0000648016080035901a178801408005770cdc4080160801949009aa480240834c07000834800c37aff40038080023b0d2f1c807c08092a100117c80300880dcb0000b4800e081b1cd0000d080460800301126c84809001a1fc0006082d580074180b50000a080060d01cc8c812e08752a500004082a00809319001a80825845ab70006408009e30035b880420800869063eac8036411828009002f028001828c0680038068008003c080b951001a60811e03435c00320916c000221000053717a2c804208025310014b8802408045bb00e5b0803c091a28002a08026dd020c94805008151630007548006080b5d50001e88024,
  0x8175f900057c8002046c3000161d5ee40002070540002e081833d0026ac8036076758000e08010f1003fec803c080c43700106480060802cb300180880be08034810035dc803805e8bc000c081684d00154480160800b3f041718800e2e0ffc0024856fdc006c0b92f4003c04284400ba0825eeb000100800408020ab000b288044ceeaf00082080051b8e9eb483aa0804b49002998800a40d28c00380800833001f1c82620800c41001e9081f20800425b4d044802001ca3c01788697b400024c43f80010080ba55000d0880060ddafc00320800b6f6af228804e0806e1501c16c8034417f240018054f3c007a0801c8b0bdb008036080042d06940c800a0806fe9003d80804e0800905015dbc8044024734000c08000f10c7384806cce71c400300800d6903b38c807c080008b080009d01e54d024208005e719eb5083480800dfd00280082ec0800829061ba880246a49a00044,
  0x1a3aec00300802e2d000d2480460624d8007806d9c80002080026901cf34800a099fc0002008014990e5e80806c6cfc28009a140b5c0150080d59100378c80a80e337c00925eaa20001208004a308006df0053a5001608000a70d72b0800e08008a591e9a480700800ae50032dc80140842f9d0001cc8030080b2b7000c348054080338300d09c808e0803899042138807e080172726477480620801393025e28823a068a5c00dc080055100ba84800c080a3db00021c801841be8401340f2344001c08002ab00d3a4816a29e2e000ba08d36401bc256f6c01c8085399500004c80220800aed2e45e080080800757003a7080460de06c0012081a8e1000420801403dd9800482dd688002225692c00324d3440005a08000c1150814809408003f56e466c804e081343500043880660c7e6c00600820947000ccc803c05d4ec03360818ded001d888576080007102becc803c,
  0x3d9630041a0800b6f00a004800a1bbfb800120d389c002c0cc3340058080142129091c803002f01c003208032b3000a7880040805aef002cd080061dcd9c000c0805ae5000f6c80380801b5900104c807e08011a500134080b8080867d002010805002ca50037e08109d5000f4480100800b5d007e6c807e0809cd9003fd880240811b2d000e10801808000fb080014b026821002c1dcb8800162317d400360800fa33719d080180818e590003008038949f7000300800e1701f1f081fc080b3cb0054d8806217e9c4011a072ec00052035f04004208baa0f0000188002080064929ccb4805808176f300291c80fc106b84005c08036310004e4801008017b3010d6480062041c80036042aec0032080640301a398809c73838000a0080029501e6c0806e08035bf00275c8018652634007e338a5801960803ebf00290482520800d791f8a0881a00802063002d2880d0cbe578016a,
  0x8222c1000ccc806009c1f2d00000c80560800335004fa080120800907001f1c800a08056b10028088062141f04001e08003730088188054080059900d28082b202ec7c013e08008f900632080e81ebf70002611b24400880800841514044800e13502800160a4a540080084614003a080101f10024880a408064c9000a70815018821000c008018e50081d081ae08186cb0000e48026080033714ee9880364f1da4002208001b1a9b0d8803c080160705a48080b40837847000048809c054ae0004e034b9c001a18569000840801e8f01c68880280800137015b5882241054300130080016f8121f0806c0813eef0007f880802bf2e8018a1ff9bc016e06325800aa069f5c00240802c87031c0c803a04618800060362c4004a08d868001e8db3bc007e6e362001180812cd90001b080920804a89000c2c804e0808f990004708010080674500405080e0,
  0x801a6903788482520206280198081cd801680fac38007e08b303900009c839e0800cb9873400800a0800d2100e214803836ab14001e08006fb008fc0800c08ce4cb0000388034910ec0000e01dc74007287a9c0002808004450cb1908048bcb26000080801c9900d150802a634ab4007c0fee14006801c10c0046080058f525ee8802027b12800d8080059504067880120802f290035cc801e08008e100d0d8804c08001a300b1c080ce08000ad080051b04d47d000c0800fd900638c8030a236040022965fe80012444ec4003008081a70007448050857f8c02aa08bf27300003080de094e9c01f808007d30ed50482fc080d5350060d480340800427007dac807208000c718e280801e052ee4000e081b7ed000098800605474c00180a511c003001c9e400400800191010134c030080645d0009cc8002b0c888004204f6dc00a804c2a40004,
  0xe8ae4001608008bf130e9080200f8c3000220800115080014b01323d00180801639025464806e08cbc000d203aa1400161ea530001e08001e705910c80180491040002080016102af8080840800409005f3880101b71b80024080020908002ab02d3310054cef8f800d80800af30ad718803c0fe04000560801fa500436c808a1000029d2ae808042af9fdc01ea0804a6b001e48834442022001924b857c0102083398b0002a88064080027712b790800e2c72b4006a022740003008012b5003ae0800c035c28005c01cc70002e0803cdf01ca94800c775ca40048080ba650005ac800208c408005e08123eb0000fc80480801ab901836c8044a02b440052080bb4b00393080120800a1300f4bc803c080012506ed3c80b00800d850c4c94803643a42800540824f85000400802e086d24000e0800abd001c88805818fee8008668da0c0042cba4a80136,
  0x1f4b80080278368001e080079d013744801e036520003c0803c430038f8801c0800bb900c7b0800e07dd2c004008019331268f4802c5285cc01245dabcc005a3684c0001808009430f837080380cfca0002808011830021f0807215a3a4003c1fd19c03a208516e300009083ea96119400f20801a2108baf8800c080630d022fa0801c01fed80008099598000c081ede1000800803a081e229000fb48086080689f00ea80801e13640c000a080f223001fb080060803ca701854c802c0f5af4000620864000940800aed03ad8880d85da1b8000e080517100095c800c080286100b39c8012080448f02cc30805408006bb002a38800663629c005234fc3800c20800e9b4bbee4803c05fd7c037e03a940029408001330fe63880040807d77000210803c111b28000c042d8000122ccdb4009608008db10b690807808090fd0009c08062,
  0x8010930012e8801201b07400400800883112644805a118350006e08d703f00001c81e00345d402e013f3740006162cd800e605a40400460800e75452eb0801208008411597ec803e3bb450005408020e701053880540800a39014d4083f0080003508001f705df2100220800653008a3c801e080061f08e920802c08001eb02c9f8801e3c6344000a0ab7c8001e5212ec00380800eb10527b4803a0800b7b0809888024417e10002a888c54003e140d80019c08320b300004880ba08233a10001a4800c06585c0062cc60c8000c0c0be0005806b0d0001403a4a80022080366b00180c8006080066507bc788018c913980056080558501b18484ec080074f01e104828e37a3c800300880cdd0000b8808408039af04f180800a0e02740030a07b74001e19137000120accec001808444130000fc803095d36c0096080064d0026d0800c,
  0x223588002a0a5f5c005a303320001008001e70800595016f810066080443f014d6c80260f2be8007c080138703fe10803c03097801e80800e4b001a7885ca19054c001c02f43c003e0246e0000ad161840018244d1c00240811da70007d4802460e3ac00120801f6700c1f8803ca9b0300018045cc0000c4d383800305ed8380042080058f19695c800c082bcc0002082e12f00074880c001ff28000608052ab0077ec804e0803d73011c0080400804a7d000480801a0214240088080026507904480302f265c003c0800a81001a4c8026056608037e26dc4401a20800683008c58818c0800679621cc083f604986c000606ab48001a080022d0449b48036691a78000a100009725df94805c0801a4d0013c480400e7474001e08019150017a08042520044000e081f6ff000100803c08aad3d000038803008000430524f88030,
  0xe9b48001808005fb00de3880160813c79002ae480200805b6700119c80ac0a6b15300000c801e080085300349880420801c4b0b69048152080840500116081ec0801835299ed8809004031800d208014bd285e3c83480801ebb025804824029e0dc00400805713004fa48018080375d00bcdc80204be9fc000a080011b08001eb0c09910048080103d0013e0806008000e9108ea0803207805c005e07c8000012081aa29000b04801e1159e00014045f380064251f7000a4080dc9300029880c603e89c00761851f0002638a0940022080060d0397e0800608001e702f22c8042d95630001e080006d028ddc80606cc65400020ae590003a0800617002db480d20800259311f2882a21865e4010849f334013c07872c005a02ec3800ae037bb40090080017f0a0c2c80140febc4012001e62c00e41f36cc00160807a930005a080301b1500002c,
  0x8003fb01538c8088676d94003208000e503ef808022130044001208006cd0147d8800808e4cf7000028804008014e303df08800826ad78002eccfe640048080280700ddf481ac1d3a6400060800fe905de188024a11760009a5568b40014080618b00296c8010080089b00cc24804e0801f0f003bb880500801d89003428804c08000973bd2d080446c467806b80800acf002598806601ee1c001a08001d308002dd01a979003c08137cf00082080d008004ff231d80819208039bb00102c805a08008dd0333d8802c37f2b000240800fd3000e388034532920001e08006b90d896c803811bea4000c0800ae5030fd4803a08079b70003a8800203de64004608003d705e218801e2a0b34001e08178250009608050080006d48044080760800ae7003654801a7efb6000602e50e00012080fbc300137c803612ac700030080098f253eb08012332aa401080e4eb40048141b14005a,
  0x800f950032c0807e518e0c0030080024b080043f009ff500a208002a503b560808a081cbd900019c80b40bd8b1b000004801004989c000608005fb257628801e200e2c0116080b70d0002f082d603332c036cb3428c000a01eac8004e08850c000e133040006c02e4c8000a0800241006c0c803002d32401fa080040908004a3008501009c08003f10231b88064b30100000c0800137080029303592900608b79e800560802113004414804218a7180084080dea10068f080160804dfb02040c800608109c900016880262389b400c4080017b01d19c805a08221ef0000908006080010705d174801e8577a800d20805f270025bc8062060e80004c080396b00397880742f990000ea080007105fb34805e0590d000027464f4001c080224f0b68bc802c1d3d1c00c40801d53002bbc82b208014a101503082fa080c8dd005b2c821604c2900008080094966fd4080600224000006,
  0x1d880005a1df664006608003d1438c0080240819ba3000be880a4036a900076080019908001fd0b79e5005c306a7c002e080da050026d080e6080029504d10480542bc6c401aa0451b8001808008bd0c789880a2c378bc011e080010d7a73a881e8058ec8032e0804f070279b48092023198000a08002bd00d2fc809c065a9c0024080051b116d5480180887dc00260806c91000358803a0804a230008ac800c08516400320805b3d00f9f880660802f09003b2c8058080025100c69c801a08008290276f8805e18b5a4003c0a23b3700000c805c080554f00767c82022d0f18001a04374400300802b6f00410c80583260f4001208016a900eca08024148788004408008e90ef690822c0aeb58021c080002f3b9dc080c208fc23b00002c801608072ef0037b0811c3394e8000408002a102c8b08042080029301c55480c0080c27b00012c803208072f50088b880480806cfd00cb78800c,
  0x80312d000610804208030ef003f4c8022c369a800982883b8000a25ce8400a22341e000121311cc003e100580015008a1a0006008000bf272c6081aa0800011a12bc480d24eb588001808005f30188d880180846a65000358800408012d1001740801e1614cc003208004e1005ae08064080259f009108806001b678002408962c30000908024080021d08003370109c9005408007ed6ce2e081b2020dc402be4deb80002a0923cc002a080716301ade880040800e950061b08018080018508002ef028fe10012031f74000c2ce55400240801a8702892c80060d29f000240d6038003608017b3011ebc801808115cf004be4800c0801ecb00b1e4806c1b2c94034e080004f080007f02e9e10272080153d000f14801241ac280070080006508002830d19e900300802ccb001788800c0800a1f0738c0800e62a574001e08011c50332f8808a79c984004210463000ca01ad24001e,
  0x1f016400240eb8fc00120508e0000e0559b400060801ab11b70288090047e18000a07ccbc000c0ab4bc00080360040060288ac40024056e4c00a809f97400d00bc19c00c0a03374010e081b27100082882180800d2b00a9a880880800ce3030348807408014bd005d20802a55366c001c08001c92bd2d480320ab4f00022966654001a08000711acc78839c0814243002d4081180800101022e308008106880002409c5c8000602374c0040147d74005a08063b30012d880020ad764002241dbd0004a0801c4b03192480ca0800e5d00115881f4029ae0001c08096fb000468800c08012370211b08048089f94f0000c0809208004c7039a64809a08000e908001c90ba8590192ab518400f8080036d1ef61c849008a0d810000b4800c0226ec002ad42bd8000e0241640004084c1c500006c80020801d870035e08018,
  0x80047f006b38804e08001df00c4cc803a045318002c01c030001e080e94b0001e4801c01cc14006c08001bb030954803808070510035b48072255a900018019f40002408047890121a8803408019ed01923080b40fcdc802060831b0b000674807c082a60500011481f2080010f1ae8c08026081ecbf000724807e080af2b000158803a0802f4d0022d4803e087dd950000b882e233484c017e092fe8002408002e320fd00804e0800d01001524801eb76f48005001f3780010a17ac800560822c85000a6480280800595005c948014080091d02a88c80540800139015cec807e6ef5a0005201f86c01b08cf82c019408002e30352e481240807eeb0024cc824c077ba400860c39580010080763300ad58800c080017b809fd0800e0800469003cf4800629e16800720fc9dc0090087ab6700004c82c8080d01f007e54802c03437c00badb14d8000c3f3df00052,
  0x1c6840090024f4c009c12ad5c004008065710002c480140e2d8c00240801591002074800a0801421001d40802a08008f500300c800e08048a100b29080040be278005a088ed4700008480200801139408d3c8016080b4770070988024485a6001b8096b3a300001083ea08324cb00033481bc66f9740060080106956622480220801b05000f608006802bcc002a0802aeb079ec0805a286b0c002a23cfb800540c58b0005003c950001008001af019830801469d6b8004008004a3007818802a1cadcc010e0ff16800140811c2300037080300800ffd001750802e7456a4006804bfac004c08247a90002048032081040b0001d8801c05df90007e080015b08002ab0613bd01329a923001760801499003adc81ae08007136a7ce883740298c0001e08000a701e2a4802e08007c91ee748801e0800b470080dc802a05179800300801feb018438803608034f10011f480aa,
  0x80f31900518080ae3674cc00600c27d400600c4f51500000480100770c4004a08085fd0040f0801c080016702cdd88048d9480801fe020d840120044bd4000808020c500143c800c08006df009dc480100502a40020080070900bfcc804ebc5f2803e208002c5014c7c800c0800e9b001b24800eb8f21000180804b590123a0803408119a70000d8801a08009fd00e86c801e2b3b08001c0800f59006990801836fd2000240800a93007ed8806608003fd145bcc80080800067066ebc802a02b598001e0805d6d004dbc80be87f0f0001404cdd8005a0835ebd00006480640800329080055d00ede502780a7c5c00c008002cf01415c813c0800a7f0657fc82f0082e5cd00045480be02a3d80014080010708002390153a1015495fec8004209d53bd00000c808c08ff28300003480700da37c0032831b98001c220020001e080042d2f34fc808c091ffc006a0803b5f001ff8800e,
  0x7c3d8c001c08e39ed0000248002084b55d0001b8805a0800f590268048040035664001208006ad6583b080660f67bc000e2d97d8002208006cd33120c807a080340102a91080282f08e0001808001cd03c570800208026cb0015a4803a080141b00202880020801b050141a48028080062f06048c812c080139d0135248032080081518bbb881842cdf60009212542c00600805c290002bc80120816d7b000158805e06c6cc001e662520002a0daba4001a0800175010e28806c0f3a4000880871ef10000308030080191b037a108138080006b08000bf02c5210086080016101829c825c080a5e300090c80120800f31001f6882c608bc1df00001481de080004908001330321f101387e4140001808116b3004050801417e618002408139150015e0800a0d3af4003c0806fbf004344805a5aa6e000260806f65011b1c80780804dd700557c8048cbc12c002a0b74c0000c315ec800100800a7b006f188044,
  0x36788008a7b04e4002207faa000060865bb500003c800c03102c021c0803701000f84801408032e909778c803a4403b800082df5f8006a080016f0800355026935003c080153d000bc48006080035b13a8808012070dac00020e5bc80054025e70003c15f5f800425ceb440004081ea57000114805a080760f0195a880440804b43000650817e0806d0f00101480e008000fb305f8c815a08000472d0c0080c608000e908001a5035f65000c34ebac01340727fc00a805c0e4035e0801cb7009228808a08294670000b4803601b318003c08015f7006e1080380800511048080800c666088001c080007f355e30804a034e9400b208008e9001b18811445bf70003808000c7080062f0277a1001e08a309900001c8030080612d0019348246039928001c08000fb0804c080b41221480062098e04005a0800409036ce0800a3c9b64004404ac0c02d03ef23402a0,
  0x8008531d1974800c09a028d00001c804808006df0130dc80545d755c00420800be9003f80807806a1b0002408007c96d2ec8803404752000028bc86401b6080d4ab0031d081b00842bd70000708006080092b0d869480366cc3f80504300010002887d4400024080253d000918806007a4180078082c08001e133b84009808011d1016b2c807008006fb0199a480080822951000b2480761cd4000008090c81f000010805eddcde4004e2f3118001208018131f28648056080496900074880d008011ef095aa880120803037033144803e01df68005a084f3430000ac801e080332b06e2188034b13150007208324c50000e481040463dc003c080f38b0004b480340597cc001e034d2800540800e6b0b6e8080440861a0f00005880661396f4009c0808fad00051481240ec304014c080031d005edc8348219f2c026a4644d0003a056d9c0002,
  0x9c0634008208000efaaddb0817a057abc00de1b2b800074059f78004808ec880030080006d08000f13a08290040080092f0213d880deb92aac03de0800233026670804408e9f330000588096b6a60400de082d6f7000340806a68e8cc0072080283f00256880544997a0002a0802dd3078474800c0805701000edc805608017d502804880040800295a3b540805c080b9a7000418800608001a31d9174804e080118d0fbc60805208009ebd66adc805a69a6680044080011500ce8080183634d00012083d15700008c82da08200390000788096080017500bd24801447a914004617d018033c0ae960018c0827b7b0004c8807208000fb08002e7022945000e11dd18000c034810003c0800c7766ab08800469f270009608000b30867848038080e1bf00349c80640800e4b009504804a08004931ae19880220323c4001a080033d222d0080a2084f1c00464476900026085ce1f0000c48048,
  0x81a25b0014d8844a0c9081100000480c608049ab0273f8801c0800e5909414080480813d570013b080020a64e4000c1f95c40004080006b0800779022f45000c08029230891fc800e08017b300438880121931a4004c06792c002a082920300016880667d4ad4004808049630265bc808a01d7480012aa3a8400120cfff00024095a1800540800065076e608002080ac6300ccc48022080018d13b31880060636b4000e4606f000101c8db00054080077302fa48806cd92f900044080012503d97881d40902a970000208034b63d4800620800c0b2da1bc807c080010700e214802a08024c5023ce8803008149050001088008497d9805340801bef01e6b080e408153a7000668802804af88001808071c3008e6880060800647004efc80120800c25024d08802a080024101550480125b0620002008000c7691d60804008023ad0011a0804a14c3fc00ba4c4b580006ade184000c,
  0x8001cf00d91c807c8c57f4023408000593c3384823c08003130368448004080092b013e3c803608001fd154038801a191a1c001e08003f500423880460600e4002c0802f750221fc801608011390064c88002082deef00036480280834b9700006c80200805d0501838c801e978788003008114c5000f58803c1e7de0000a080b1dd00033c814608000c108000c7029c81037c08df2c5000078810408018df150b80810c080370300433881640811ae5001a20809c1ebb5800120800d55098704800c0a18c87000014824608190970004a0801c0800a67af7d78805c049f10000a08000d308006df01b6b5002a0e6f5800060239c40014190294000c0742b4004e08063770006e0803a92a2c4000c426864000c08004bda344b4806e0867f7b0000e080fa197a9c001408008bd3dcd9c803008016d300260c807875c13c000a080569b0027608030081e5cb0003008060027cc00024080074b4d5f08801e6b8b540392,
  0x8012bf001308801807af880042888dec00502829bc00540815f3500221c806c032fb4006642393801e028bc880138088662f0000b8803c080119b0ab020801c2a3a68002a08697c0068740d1c0028080062f0044dc800c09b85c01a40803e4100495c80a876632c00662d895800145596f000040800f0700373880360bfafc005419cd7c000c08000fb08005cf02de350024080191b024c84804e08014993642d8800602a8f40018080188504be9480c011e6bc003c08165b9001194808a2d7dd001080622e0009e08198e90002e480b2cf1b000092477ed400060cd19000300473f000a608004a304911c806208005a700746080645a33a8039e13d444005202e42800083dbc98000a726da4006002fa84001e1351f800780804b49000dc88068395588009608070cf000fec800c,
  0x1274b0000c232018000608033830009d480101b9b04009205d9f8014a08028510279ac80f408007bb0c788480a4080329f001864802a0804d41011e90806cd1ebb80034080036d19fb90808a4307ac007e07cc8000f604d5bc0242036d9002580800ddb0149e080460800515010a1c802a4ce780008c0801a2d0bbeb8801222c6f40028270e940036031968003e081ca0b000934802e080d9ff0002d0801857b58000b00813633000460800c3a2d18001e2274c4003a12f318009006e778004408007f704c2b080b4252c5801600802d610ba8e8839c08001e700993080aa080586f000d248016734790000c02b338001208005ab004524803281c7700078080006105f3c08022d15dac0104089f539000044806c06a58c02b2578a98001cdbc180000c080153d084f18800807e0b8001e3b32c4003a,
  0x6ae3c004408020ff08a42480520800755004740802608002cf38411c8028080070906e3dc804a080064d314210801c080a13500ef8882be0800727018864801a08044f9001e6880840800af1001720802208005cb0026948086b410f0000a049a1c04e209fa9e7000008809a08d54c000808d2f7900008c803c11399c002801be04005c082494300098c8012db49d00004080052f0173588036226ddc007408002e304b38c806067f994004604873800aa08019ed0f9a4c8004080afb7007eb4804a0626c800360801c8d0080ec80063f08000010080b98d0064e0805008001cd7148c08072883bac005e08002bd0325e080846ce6b801c819cd28005a169cd40032202790006c107ca80004a638900026048364004e0801f750820e8807e08210df000cac80221b94f800322f4e440010080bfad002cdc804402c21c00c008007cf002eb48006,
  0x85985b0001a8801e080d65d001024802a080024b008c78808208210c70005dc80020806ff10049308010a329300086080042d016a24803a15bdf003060801369006c6c80320800445009f4080721ac56400243b0ddc023e93a458004a08001670e9b6c801e0800acf0018f8801c02f0d0000e24a9f40042a997f00030080d463000c70802a03f764005a08139eb0000c880120800305006db48054637744002acdc25800ee693384002607954000340800a310172f880ba05e104001e080cbe9000a688234080267b0027c0801e080283d012924804e191748007808000ad080010739fdc9031408455002da0d4ff4002a1244b800320810b5b002954800a0803a030278d0805c0e381800580309a8002c0a28ea1000010805408000df05f0988036083d39900032c80301ab2ec0070094f74003807c414002441f53400067f73f80046,
  0x8026ad00417c8056080098900c23081500800713106190801c04e888006608002e3005bd480320f225800061c1204002208001859d4fe880120ef16c00c008002cf1c56e4801a08006bb027a60800a2efa7c00480801f7516c644813487dd5401e0143d7c016608002b300dd8881f408081af007e2080161686cc003608002a1080051b005cb900440800ae502aa0080127d04c4001c0851079000054800c080161904fb3c800208000650602088106080018d040b6c803202f2a8009408003a123fc10823c668e5800220bb074000c080049328440c80200b93b40042080010d01be78801803abc8002e080089f91e6cc803602fa600030080063d00a5008050080d2610087a081fc78cbb80186083fe8d0000e482700800cb900159c80122ed8f8004808013eb09cc18800c080214f135570802c080074b0c5078801e0800593006764800c08000b508000e30c4a55002808000df01bfe4801409229d70000148012,
  0xa4538004a9eed6c00545ebe3c003c1d0b2400f608002e3038548809a08023bf000e34820a0259e00012081bfe30005c4801403295400060870f690001d88028080386f0009788062045b5400240807beb000314802208008a5005f58809c0201f000480805315003a208170080004905450082b809756e500001080600a393001720800ad903a764819e0800d8b002cd0801808007c300dc808006080316d03dcec800e6b1a780042080f17b000994806408003a96b2494803802146c005e08002416b78a0801a081692b00062c805808019a90075b4800e08014e7000ca080101e84c0003e0805387014f8c817a252d1000b8216660008a4ff07402c0269c5400fa080275f00e1d8805608006ad00373c802a0809ea10018b8801c0800a2173eba08026117acc006606c59800d005275802ea219c8c0060080020b5c6c8c800402af84002c02af7c007c,
  0x68de4c00060801ac901b198804aa5b764001e080177b00b078806a21f3540096080009501f4288162080159b2056748032dbe3b0002410e2a8001e309b0c001e06bcb000660800ec3034a54808a0d97b000e8080061f061fe08296080d873000274816e080112d01367880305f73880004086b37b00015081640848180066080156b003b74802a08803510000588066daba6c001246ad2800e208022870e67b480200800eb70018c4800a7092c000265592ec000a0f9120001e080854f011c7c8074080af5d000af480280359dc0096080024b0072c08024080024100b838803003f918005a08032c9025bcc84b20269800004482d180030080001708004430f2269003c080b7d1000f60808c0f43e8008220765403b623139800421bc5b4003c0507c4000a0405a8001808040a900064880120848f050001a480660837f3d0003a88030,
  0x8007cd05d9d8801803fbe8000608009d90c8a9c8030080625f00252c8060080024bafd43c8048080c2cf00486c801408022bd04f8bc8030023bfc01ce0800935016eb880400801c45000a68817c146da000d8046eb0029e08002771b321c8050080bf5f00832c8070028cec000c080c437000f84807212067800660800425053afc80aa48b5e800840808e9100d4f0808808000e39aef0080180807439000330800c0800a13988e18803c1b6cc000360804eb300e454800e08010a5019238800c08100e10000e080220ac27b900000c80d803a5cc01860c3c6000680800dcd00335080240800251108f5880d80803b11051748824c08455770000408060080022d14008082a608be50b00005c800c2b5734001c08018c703c36c80ec6265ac001608100030001e080180b8170003008003c71f5570801e08001e70341c4801e08000e5069f4884021679dc001420db6c00100809d97000e1c80260813f610018408016,
  0x1e5300064080708d000eb8800c0feb50004a3aac840040088185f000114809001fc2c0024080011b3f324c81ce0800b03007c3880080800b7b004058814a080022d3e1e2c8304080018d01ac3481ec715cd4006008001c1d4b01480c0080127d0145148020139d140088080201d0014c480f00c1164001408018f501620480160801c27001d108008080025101c360802408002a1047f48801e08f92c001e08017a50027e0800647642c000a168b4000c806e8700018080002508000295f64810022082ef970000cc80240802197010cec801a0d46c0006c0801fd30125c8800c080006d0ba6d08036112d9c013e0802947000bd88142080348b0010748266080269f0040b88262029d3c002c294eb4001e0800551ae0640808808b0e81000030802c030b68003416659000560873d400040c18fc00560803bad0052d08078ce5d60001e303f2c00342d24b4002a,
  0x8353ff0001f480280d69d400020834b23000058802406ad0000423188e4004c08efc2900003c803008002ef00dc44800cabb10c000c2703cc000c0800c2f0031d48006080d0ff000ff08048081643f001020800610b564000208431a50002308022d38534001808031db006f6c80a20805f77005118801498e270001c0801c8106a2788042548844000e4db468004c9bea4001260e4984002a038d6000840800871979a5884161a391403880802c0901fcec8042080900d007cc8801e35b6d40006080065b08006a30034b10038080029500c260800a080b62f000834803001c4f401c406c6c400a07f14e40020080195b0127e480060825c7b0010e8802246248c000208025f9000fd080940801085004638800633ce64003e0806727000320800c659408000aa06d7c00bc08003ad0b534c803608001fd385d50802e0801b5903b2a4802c1509c40036,
  0x802c3901dcfc80601c60c4002208222190000c080780ee530001e083718700078c801e0800241011fe882d6080011b030b4c81b8086a8430001cc803608014bd04bc7080b21df1540006085b0eb0000608018084d719000030800c05cd18000e08001af00b88480ba0d889800360efce4004608003010209d0801a080015b1c41f48042076d1800580800a75003bb8802008039af0003e8805e08051a7021fb4805a080e8ed001188806c08023c900ace08038b7da3000a6a757ac00260811299001e88804c080849500d800801a0800757004d5481da518ab80048080139100a988846e08002091ac404808204c188008abfe76400560800eb7016958803403e580000205f1ac00580817c9500182480e0080022d02dfa4805e0801aab005df0801808c45110000608066080010708001fd00fbdd001e1e490800149747500064080020b01df28801e0811f330000fc8036086b80002a18d31400c8,
  0x80410b00a4b8801e08006bb0043d4802401b54c001e2351e8003806fb78007e080263b00da5c8036080017f08001d300c2c1001208004a9010b348070c2d204004a4c6e58014ea6668c00320c8ae800a25c55c401840804bbb001b3c801a3465b800106960780006080019100dee4801401cb4c00120a71b00016080064d7e5694802608031ff0186b880400804c4b01255881160805fe7004664800408083d5003bf480aa04b7900042080332f000fdc810e0800cc7077330805e0814f810002f481020803161000b70807a0800511265fdc8358054a74008a0f9258002a06a6bc004408021d7005a748036080026bc855d0801012da10000c01e528000831e838004c410a30002c372ce800d20c9e2c00100805243020a5480500bd200d00000480460808c1d006348803008fcb801b808051a3006f0881f2979654000a29c8e0000e,
  0x80023900c4f880060800593003e4c81143f023400120b1240001208190d30003fc802a082a9470004f88012080098f3e996480620800e95108fe0810e01bb14004c1064c4003201f52800f40800335164520804a32062401483524c4012e2511e000480864a330000b0803a0803f0b0376ec8062086078b000118805e068fdc0254141c5c036a3720600090080cc1d000540800c0801e9509df088012080abaf001f1480740800af300ec74803ca6bfac001001fb6c00ae42250800141d75800042084d6f300026c80300cdef4006408dda4006e0cfa18002856d16801e04bd338001401b7c0000466e5c8005c510b00003608779d500019c8078080c0b300045480064df7e800040815197000990803e0800cf101cafc801e1b03c800540eb3d0001e10004c0196080004f080022d0433c90492080b855002f1c8066,
  0x8028db002dcc8276080034701a6e881680944b8000e164624004208029ed00194880600441c8000608399070000dc801803fc2c001e3aaf5000540809f3b002f788010085839d00010880a404aaa0007e0850f450000d480460845c35000228801e080022d01206c800608003131bc150803c077da8005c0ab2e001062e00bc01980800dc92e302c806c0800d7906c26480120832a8900079880480800175b19f1880680807dbf00086880100f94980008080f1b70019b8800603786400c608003c7013e808096d0fa8c00c60806bbd011698804e02c30c034e0800503040bb081b60800d3d0cff348088080017f02313c803e0647f8000a3432e4004a080030500b0b0806a080040901e5dc81b808b25cd000014800a0800011187e78800c081135900018080140fcec800a0,
]

theorem S0 : RSFrame.seg 52999936000000 52999936997446 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410114510100414414004500404504010014510504510404114100004414400100500104110414114100400114410110414504504415115511144515555154554545514545145545545555545155555545155555155545545155555155155555555555155545145555555555555545545555145555545555555155555555155555155555545555555145555555155555555555555555555555555555555555545555555555555545555555555555555155555555555555555555555555545555555155555555555555555555555555555555555555555555555555545555455555555555155555555555555555545555555555555545155555555555555555555555515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999935991808 0x0 D0 7589 = true := by decide +kernel

theorem F : RSFrame.finOK 52999936000000 52999937000000 52999936997446 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410114510100414414004500404504010014510504510404114100004414400100500104110414114100400114410110414504504415115511144515555154554545514545145545545555545155555545155555155545545155555155155555555555155545145555555555555545545555145555545555555155555555155555155555545555555145555555155555555555555555555555555555555555545555555555555545555555555555555155555555555555555555555555545555555155555555555555555555555555555555555555555555555555545555455555555555155555555555555555545555555555555545155555555555555555555555515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999936 * 1000000 ≤ n → n < 52999937 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999936000000 52999935991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999936 <= b) (hhi : b < 52999937) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999936 52999937 RSData.cov b hb hlo hhi
