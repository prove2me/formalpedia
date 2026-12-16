-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999919
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:15:17.197517+00:00
-- url     : https://prove2.me/submissions/3da5c8eb-ddd1-4aeb-b6a7-956a0176809d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999919. Every even n in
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
  0x2bc7ac0056080cf0700011880180801b4701c7d8801c08002a508002e700cd21002a08012b50be14c80428d385800081d6df8000a08032e90007d480b056e3f4007c08009490fba9c800c4b003c001e08048f7019758803c0800925142bc0804a9e65e400dc044fdc000e076148008209519c0066080eac5001d8880e608065570008d48184085ae4b0001ec811a08000d3066a8084d61164a4000a0805197001740804a15c484006487e28c002008006d917dbfc804e80576800ca08bbbeb00008480181f0494002c0802f410007c4800c08055c9008284801208000a708001b709eef10094b28b58007a82312c00a0080026b00c894801e04a868000208189d7001a84805e08013bb0a41d8806608002e700ae9c804a0807d1b0001e8809a080102b076f14808608b3ac100003880061f39cc002a0800a39469c18809a08011e70013148012307980000208002938db2f4805425351c162e,
  0x542ce800140804c7300a4b0804008008f94905908030080110b00a110800c4bbb9800901952e8001e156ccc007e1f46a001ee82faa4047808ddd40024352ee4002c089a4c0016043f38003c080065b0ba4b0801a080066502047c8028087b09b00003c800ed4f93000100264300084171a08001403eb60010008002c502dc608036292344004408001b721f2b48096082626d00014080180843e8500017080940c9bb800b0897ba800700f34f8004469242000ea082076100025c809408003a1017a8480081f0fac031603bc88000e08001e7011614800c080824f00667480220e04f0000608008c33a8444802423dda4002a98608800080800cfb068d588022080025f0800305009175012c0e7b4c01040801ead08527482ee0d2b7801860800f2902cda4807e01f130001c71daf8003216accc0010,
  0x5634400fc08004270a42f48028081c06f0000b4802a094fb00042745ac4000608034e10009c08024c5776800360803481007adc801408013d511686480900802c2f0c774480045c5f7402724158f8013c231960000e105afc00ae080013708001f70100a9008a08002ef008c14833425e1440036d47a800024081ed03000078801808183970005e8803c56bc5000320401440024c6acdc00340801f1b0093848050080049d00df6c816008002d700bdfc8030cb3ea400081230a4012609a9a0002e02cb14006804d1740082289ef0000e16be2400820801b650a0a108036027e4c01ac08009550d215484e00802abb000cf4804086f43c004e08000c504899080a40f2998014a238e2c00424ea7f000540832bb5000428800a0800c25001a6480380800b9b02899c801601d2f8000c080162500cae0800e080010f080015102cc5d0016,
  0x5638380006080187d02a7bc80060800b11014280802026704000600801147258880801e085314900032c802808001af832eb4800cc5e2fc0020080021d0ad29480ac0800b03151c4480180800175090c3c8068029594006a080085900fd50801808008a5122ac08020080013d17d80080180a4350027009de6d5000010801615a8b400bc1fba3c000a04ca88001e080120d001f74806002cd9c002c080556f01011480100800c89407a84801e080029300b9588024080045502e440803c11adf8009c08069430002d080c02218b000c80800067086980822c08041930017b881c808e01a7000048801445f8f0001808009ad2bd9c08036cd439c00120800251514e108034636948002003f268003661093c00ac080002b05de1c8032080067900262080640801da502f32881a608413fb00016c824008013eb003284806a0811cc50004f8801408000b505e67080100800295080041b00c991001e080058f0144248044,
  0x8009f5002ef880e60804fcf00280480162d1c200078080023902cb5080200800e212cdd90800c08132830001d88018dd6608002206126c000c2e3b6c0038501a7c00120800c91001fd8802a080c7a5001c34805a09b410004e080483101243c804c023454000e080addb0003e0804602cc1c002c0801de10c7e0481a208013d51aefc8812c05352000260807d9f0004b480340802287001194800e044a5000240806db7002e18801e5ec41400120805449001af881d8080b443001f68800e080ce7d00061c81025d1408002808001fd0184f880f0099e0250000188020211ec80018604ee80022029ebc001e2d0e58005a080743f00bcdc800287584000880c7a1000301732b00098293ce000b20a8774005a0801a0506a218802c0cf790005a096beab00002c80fc035d4c01680801475000e2c841417fc6c00decb0ed0001c,
  0x800cb91becf4805a8acb2803200802627010778823401f2b0005a082265d00040480a60800035335b50806008005d50293108030214a70007e083145f00006c801a082e66f0000a08046080157d01e21c80080803c650003c4806608000b30b9bb8805a04e91c009414e374009802e87401025b4f08000a08000fb03147c800c168ce4003e080048b00c040805246782c0032080a943000518804632529c001e080050308006790065d1003008003fb05e3b0806c0800823005f288018080007108000e9208549003008016130329588002080c9530001b4805a0803127011dd0809408001150a6c388060ae865800380801079006da880240802c930124d08058195ba0002c058b28003a0802429001194801e04cf6800360819bbf0004bc81500803b9f000dd48192030ee8041009009800300dfef8001655365c001a0e75a8000a0a229e300000c8048080004f0800107b8e8f500de0800ffb07a6b881c8,
  0x800223040654801208085eb000460802808002cf1a35b080e608007ed003cdc811843308c02d2045bb0001007a4f0008c081657900026883e408042e30039b0809c2f17780016080af9f000f5480a2087085b00004880c89adea80006080015103749c8018080151703dcf4802e0802c0f00f5a080120855e670001ec808408003f5370a648008080125f2959cc80288bd7fc000c04bb7c001208048590098b880066a905c001e08000ad0ab87080a4080038f0b67f8856a080233500157480307822dc000a053280001e0817eff0008dc805a0404d000300802719023730805c08243f500009881b00aa15bf000008814e05aa74003c080664d005184802a0806c73012cf08008080016711c8a0800a01f86c00240801da700084c802608018c10a86c8801c211ec0009e0829e21000acc801008000e50a6d648044080023300aad480605c9bfc00400801867003b7c8008080015d053b24800c082600500007c8034,
  0x1c234400a6438fa8001e59c274009219f91800400858931000048800e080026513010c802464ca14024408006f70bd0b48228083fd9300003c8014080138706a2ac801c03d674003208001d3028aa880480ffa2800160801edd000f6c811401e1d400840800b89584cc4802c42d0e40078d9fbbc002e08001df1c6c68800e8788c400360807d590058608088080210d00bfd08018746be0007402bec8006a08faddd00003c805003eb8400b4dab6dc00760800709a3cad0803e0fcd64003c0802197000a6480ae0801cb500092082a60820a5b00007480e46177f4003a8b54c8039838fed8016c10bff0000205d244003a038d78000601b6cc002c08017950490948052256710007e080037735ffac80ae09366ff00001880180801c33001278803c0804c670010508048025f80000808001b708003a100c8b100245f8e680012,
  0x800fa70b97c480164f60c800c2080b27b00073c803608001a308001fd032f69003c3800002cdbe68c0100803f3b00216080240262c8005008049df002788805a29b01c004e0800aab111f588036082cf2f0000ec806a04ba080036081dc21000354803c08005ab006e94817ccd8be40288090840100001480b4080017b0bc78c85b2175fd00028080296506d7a080240507d8000808003970121b8802e3f6e1c00143655cc000c8012cc00541ba24400041fb534000c06633c004e04a988002c0803703069ad080300808ce9000eb0800a0800089226bcc802009744400340800bcb2568fc80060800137080037302bf99003c080007f03f39080120d6fbc002a0802bcd0009d880e40804c2d00435080241578a800da05db2c0316080438d000f488020180b98004008322070000488156420edc00b40800cf767398c803016863c003c08018c115123c802a1c53180002,
  0x55ade4009608003fd3f45d88006080041b005a24801a0800ffb001628804201fe8c003018793400ca080001f268fe0811c8c0738000a08011a10034ec80120804f7500bbb08048064020018608004eb07923c81d050cb3c04000801543001a34800808024b501219c8040080526d000eac809eb8b2d8003a40985400bc8e7c5c009603eb3000aeb38ec4004c384eac0006080037705f9d080fe0800b89039d7c8004c00dbc0020046bec0022080b015002ad880200803b59016cd8803408266a5001020800808060bb000f50801c08227dd000888801e08078bf008e2c80ba41f9280014080c7d5000e8080e426fe2800f0080044501afc8804c292bc00020080004308000fb40f10105f8080023912717080c0098c10000208c83a500001c8076050be000660800f4d005a54805608d638007c080a72300075080126860dc000c051f3c007e0800f670014b88032,
  0xb33ea8000602284c00d20e63d80022080300d003aec808a08003d7082d7080360b94fc003608029110764e8804283bcbc00bc0809c67001534829e080553900036081500800059080010103d801023696c94c016c0802e7f02456480200801da701381c803c158b64003008614890001c4801608072fd015c48803e0817dfd001fb4801c080b9ef00047480c808054fd00a5dc8012384bf00082259ecc0074080018d0ad42c801008044ad02d7bc80b4080020900fc6c80020800823007e288016080c9df0044948056080b3e300014080400dfec0001e08b415100009c80620ba5c0004608178f1002c3480bc080019901519484c8b78fd4034203d228000605121400120802ddf00a13880280e0988005a0800509007be4801a0ab4c0001608001b100cabc804e0f8388001a0ba41d300000480404d694c009c0980f2b00000c801a0800053080009d396fe9009a080033b0112d480120816d77000a80801e,
  0x8009c77428e0801822d930001008001b10c6cf0800208066eb00104c802e08003018907f0801a09550ff00002c80282703cc00e04613cc001e25cf3001860a0b4c012408406a300003c82121641f80412080ebb10003b4808c08024f70d6acc802e12ae60003601e2340042080d40f0030908050593c50000608033470064c4800a08097250005108032080072755bcec804c08009eb36fa7480080811ef3002f0c82040c90319000004801008010a500119480120800373996cd88024080003508001af1173f100540800a13108e8880323942940028080020903141c80f20801517001c70801e08000612ed254806408005ab065e148068080049d0637e4838e0bbfe00014080e275007048803a1d83a400ec080013708003a100d54d00ac16b0fc022a01f480001c0812ae70005e8801210e7bc001e65bf08000e02360c0024080008301e85c800c51850400122a7948003a08176270006fc800e,
  0x80794b0015dc80e80843fdb0004a480ea0801999015498816a080010d08001e7010b1d002a2f548000ba04229c03d8085512300004c83cc08008a532b03c801012249c000c69f6fc001e53dc90001207623c00321f6af8002a080013300ee648028083afc10001d4802408001d300d86c8036149cd000080802dc7001720802a7279cc001212d888003a573bac002c525c2c00060233b0001631ef8400020800515010ee0801236bc6c006408000ef04b4ec804e0805e210013f8804208007c93683ac80f6069708001808ad49d000018801a1064cc00480835d350000f480e87fb9fc00e0093830100001c808e082cf801740802c3503b220852e03156c00ea096630000c0800239865188801a2fb91c003c080094f008b4c8028046a640014080c28f00017c80540a513c005a0752c8007202f924000a080052f003ba08020,
  0x801c4b00f2c4823008004cf00a4e480dc07395c0150080029314616c80860ec92001c2081538b000e3c801e080011900dd6080d60800773009a148048080085d01a43c8050082577d00017c803c0800883001a2c803c08296a10002e4806c3dc76c00c0099b7400160801127001a108032094201900002c800a08296ed0001f88038080010d0c4dc881240479a0000208086f500d8ac801009e99c100000c80f64eccf00092146af400fa080003b08000f1583f69009e35e8f4011465932401a445136c001c0276fc00420d73d0002a0800cb3019cbc802a0800e75015c1880120800a7b0aed4480660888b6500004880322da4140316068958023a246c54001a0801b550fb500800608eca2500004c804208009430979f0809613dcec0004080361100584480300814b330009b480060571b000240806857004db88060080739f0035e880020ddcec000a080010f01e810801a08029050066ec8018,
  0x302d2000a01942e000bc03e588007295de3c00840823c2d000b3c80362def500006080357103e63c81de08193b50002e8824c7556700188080014b08002a104e56100282e31d0002a08031a900306c805a112548002c08007794a3630801608ae1c006e4636d8004001d568006c080906d0003f080027854bc00422eac4800640800067ca350082f608025bd077e3c80be053058000203d05400d223b810000c0800511008878802a3e1f8c0006080089f04ad588028080007102adc8802008169570015c880060800d55006244805e08036070077a081dc01fcd8010041ad08018e060c64001c080006d080022d0338c50002081003f002270804608057af002e8c8002080f6df000580800a73d07c007208009f700d4e8806e0801625243d3c80180faabc011e226bc00002336ea400340d12d40012080003d08005b304a1f100da0800e5900a694804c,
  0x36a35801bc080ab11000e208148330b700006080396b0026c48068080267b0505ac8034c960fc01220659380028080d4e70057488030046548003872c2f802822205740192080010104910080880505b0012e4e43b40046080037108006d30080e9001e08003f5006b9480cc60c474002ccd5524002423b1b40004080157d06ecdc801e0800059080009d14c911000c74c0e80066cee3740026080008b02fda0805e033fb4009c08000e5043044814402f8ec000e08149e90038a8800608021b3011bb48058076fa4005608001eb0ef1e080be0800593039204811c08010c919ff34831e08000675f8b10801c082ba8004216aab400300817f9f002a3c80020801ec714e2b0801e03a21c0054026024007c46b30c00620800407011e9080c6409154014208018370010e08008993a3000e80800935006180803608000ad016fec8018083265300009c8002,
  0x800425b1a71c806e08005d1a1e8e081d408077050070888078019f1800103b00e8002c080013701cc70846803638001e0134fc0005208028f7002934811acc8c28000613635c00300b65a4003807a6bc003a7dfe080012337c140096080258d025f088050053c78001608029470e40cc803e08000e5080010f064c010022026964001e0800dfd38ef8080560800f2501358c804c0800b8d5d7c448084084637b00032480ec5d02540010451fec00620803229001c28806405c43000447b2398023e0800e8f00165c8072465858006e080089f00235c8186083797b000160803c080027700fad88174080876b00e3808126bbcbac008202bbf000266ec27c0010080ddcb000234804802448c001e08007e109a5d8803c0800425c6c780804e1c9b9c01320800949062280809008000e503d62080a2080001723d1748050668f8c0048034ed4008a,
  0x80d7210018148166083207b0002708074082e4450004588022844614004219e1e0000c080144d03a278800e0800101080030505b28d00300802b1300921480a85006cc00960819ec5000730801c081d1fb00031880546797d0001223e8e4005c0809f9100220c80580802ed3000b7c801e27b7a800182437c800925d118c019801f54c0004080803f00054c852e080e68f0003008006080540d011b8c80060a2558002a7b342c001e03b1d8006629f574003c08024c507c374801a080006d0975e080640800059080009507e1f90062080beb1001c1c8028080092f59268c801442dff400400807f150005f4803c08005770cb57480623143e00040b39d60007e0ba93c005c0802be70005a4805a7f13780010095208000603ebec00363254a00054080402b00a8d8801a07db84008808005110b748c8008080c8ed003cac8024090684f00004c8004094279b00000c800c,
  0x1b03a80006080018d00c414802c08026cb000b9c801614cd78005a08062e9000bf4803c08098e3006504803e3d885000c40992e57000018809c0b3a900030080022d03579080200823f1b000070805810000430610e0805c100003b080006d16164900060803d0303406c80649dbb4c007808024d703c30c81eca273140120080380b00e934812c1c8f54020008554401de081858013801e6a8001a08017e901950480de02a878001208004c12ebfc4801808b1569000074804808045a300481480225ee09000c2080095f0514fc800608000c50158e08064213588001408026290d11108010c9c210006c0805c4d010a288042080211300273c801a08002cf17734080420801393097324806c0800cbb0024c48034080011504e44480687087cc003608002dd01cf4080e2041fc4005667ce100432278b1c007e29491000360802149001da480223bebc0002a080046309cc0c8068,
  0x830c3b000420812e02792c00300f554c00460800059098c2880060807ba900c93c802c080123100ae048042080cc430029b0802a03bbb4003405546400300800293080041900756d006209c19000700649b00014080ea190003e880340800e8f010e6080d23221f40066080050b021270827608023dd0159cc84b603991800660263c40062162d58001c0800e9b00d590808601d60c0186085be8002808003974b28988038087173b00003880280800853004c98802020d2a800180800a3919d998804002eb48001808000fb09e358801208010791668548044080819d0040fc8042027e18005e5e4ab4001e080cb05004320800c080109d009b288062081a02f00103480220800f0b02a3c0800c080038b0233b8808c080003b0800049048291028e01a1f404aa081cfdb0000e0822808003d1014db08004080d3930002e88048b707c80044080ddf5001990802e0800283a0cd94801a2fbca0001c,
  0x3c968006a0800959a0821c800e775f28001208016330b0c8480526d21b00020080a60300503080060967d9d000014808a08017f51182b080d808002e735b18081ea1a2b8400540804cf300e73c80ba0800af3a22250819e0815d930006e481100801b4f000cbc821c180000bbb367cc01c0d5e0401140271a4000e0800eef0053808042072f1c001c08005d50171fc803c2bfe0c00660ab480002c054aa8004808139910016a88034080793f0192f0801a06d2740022080279d000c4880300802501045a38803e0829fe9000cd4801c301fec00080801e0104a92480180851c7d00003480ac02ac3c0012244bd8009608854ef00002480321f139800b20800119b41dc48002080170f001010870e05509c0024080041b00383c801e08101f90001708012080340f000b848010080d50b000234800205949800cac1ba5c00de08027370028f880300802755041f888026083c4930000dc8016,
  0x80011516f824801e081b7c10015a880068b68b4000e0800595011920800c0805cf90015e88030080260f0189b880242f13200028150c90000e21c0c400b2080147517ab10805a080254f03ddc4800208004c101739880062b4ccc002808002f908004c700d8b5005c08002d706fbe4802808001a308003e500b9dd002c0802c170b7d248010080ab070021fc807a080501b009b9880a6080015108002810330b5004a08006830101c8802a02be5c0054069644001e080062f004270809a5fde04001402758c0028081b2db000174801e724ab8001a0331540004080153d001164811003c07c01fc080061f0089f48156080e3c5000828803603a62c002a080147101c18880268b520c007201dfa802b0080155f13cd88800c7147e0009808469910002b0802e0d1484013e02ad380188080128f008c7880301599f8001e41e154000c2a8dd4000ab2a70000485ecd700014,
  0x1cde78003001ff480022d94dcc007408a90e50000a4806603d90000340801dc506cac88050029a280016084f9210000cc80262a6380001208009a900dffc8022080510b00bfe880d84e199800684c6958018c374d800058366b7002700813333000570817009029000de080139d01c01c80d8080402b004a84825e08015bb001258804e027644001c080071f6c14ac80804f6c240016080397d00e8f8802a1aa954002a20cac0003c081e5830012a8800e08117ef00010c801008002e7025fec8006b5c980001e0800af1020ea48080c0337402caadc0b0002e9d2174013a080055709b1208016080085f526c5c806208004cf29b270800a0985c5d000024802a080028305416880d2072e1c00720804e17000600802c6a589800280800f1700d84880068c130c002a0812a730016088018080fd550010088012095c69100002480d20800335a33500801e,
  0x8000c1080011b437499009a080e8690001d48044080055d0138c48100080b76d00b814801a03ef98004617b08c001e080004f05a900805a08111710002ac80500c17bc006a283818044c080019957ddc081a20811f7500011480c008001e716bad48020bf97ac00d0080011b18d56c803e1b88a00042080152900154c804208179ed00051880720802573004184805e08000e901a9888006041ea400241f4b74003257d9c000060800f43176e0c80dc8a8c34002006c574001608d9f55000030804220ce5c001208040a30005b8803808003710215788022080118d4f2bac802a0800e87013ce0811006d04001841e62e800cc0813c7500072081764cd47400640800aa90057548522951ee8006c08003a1015f90803208753c006603cd600010080010d054900800e0803e1d00199480105242bc0038080035f080095f004a45003c080131906f22c802808008f5005d24800e0804f81000c10800c,
  0x8052e5000a1c80b808016f7061d9480fe05fba801204e78e8012415ee8000da17eae40126080027777bd80807c22ee28000c02af300008c795a000700800fbb0b298080080808f4b001eb081908a2670004a0207940016080002905df90800808678fb000080804208029d7005bfc80280f2ed4002a080037302b3688066080cb3b0005f4807402bc0c007c0ad49a900000c83c8ba0e3c001c6652140090080046300629480320904ff3000020800c06320800040854c970000c0805c080017b08001e7036129001209db7400be080db3b003af8802a080006b03cbf4832c0800a8b002854815408011fb034bb4800202659000400805c89000570800c08001b100c0a88014156fd000483bce4000b440b058001e0800b11003dc4802808a866b00006c804e1a24d000320800f2500b374807c080148d02ffac803238ad700012d5a9ac003c080132d003d1c804e,
  0x8107e7000204803c062c34005a0b16a8003608006b902b404805a876e88001408006233c652080280801229001ad0802a09ae24007e17ac00010208009770942848002080326301353880720b86b4f00000480760255180030080031db870b88030080804100de1880200803a15065c98807c633690000ec0580c002a01aa40008e08009ad03d56c803e08020ab0082b8813c032730006e2d6e1400cc0207ac00301041ac002a080016f02336883d8269b18018a1b2ae400083ea4cc003a081720300054080600801b6b028380803c137b980018080069d546378806e080c70700149c8018082582900050c802a0bd638006a08003f507d9c480300801dd70217ec811c083152f00007c801c0803a1f021ffc801216347000546a9cc80048d70ef802401116d8005008064f7001928800addccdc0014080152b2ae3ec801e1359200036,
  0x80677902154c805008001bb36f5e4801c11a4a4003c080051700c8dc804e0801675039888802408003b37b0f6080a808013d900219080eca8ef6800402d01f8002008146cf000448802411305000402be9300056032564004e080629b00416883760a223401a008009e3001e14807c86b5fc00545fc82c002a1f2318000808a7773000068801608204fb000b7c801e92adb0008a6c0c9c027c4e4c8c007802d62400440ee81c001c08051a7022efc8012901cb00074116558001202b52c008e0f3a380032a6060c002408005ad04513c80de08f241900002080d208476400ee12dc2000de080417b00204c807408016d300112c81146a06f400100805c1d00657c8032153dd0001c089626b00010880060803a4b03810c809c08041ab000b7c80023711b001500802149002f5083e41b986801320d9ea40058,
  0x81f4710001c8804a0fb294003408007db00300c8062055e5800d8162c9801445b6d20022c5eaef8047c08105190001108028080040f12b400803010ed20005a086a0d500003c80320800df301425880340809f6d0004208044081d951000118800c080157f0c9380801202632c004e0801dc5065ec0801808003a1010d50806ab4669c0020081964900053c805e080575f00e1c080421f4eec004e08000f1027660802451a308005408004635e3410800e080dc270005a480160c6d38006c080035f2655f08026080358f0058ac801e0801319000e3880121445d400f401ba2c00aa08011270055a88012080c2d500062c80c0080af5d000f74804c08672a7000174806e1ee390019209952fb00001480840800779365e7c86820800097129a208006082313d000114800e0802f05006ef88048080118301dd58804e2d941c00220687d8000c08043a9009630803845cf400004042e580012,
  0x805beb00086880ae08084f1005abc800c08987230000a4801e0804333005858809a0800df329fb2c80020d1290002205abdc000604920000181a56500030022110002408000891047d8800c0807169003ed080088ee7000042698744001823e72400540709e4002424137c00b42cf2ac00e20b679001f232badc069216b39800180803c4f0013b880060800f070322c480060828687000be0800410a1180038081921300011880040802807018660806008000530385e080207560e000b208032cb0057e4801202b788000e08114eb000d54804c081c23b0002648084080019101acac804e021a8000920844ebb0000d4801808099e50017bc80223d86480030106698000201ff1c002a3525d0009608069c5002b24801860358c0042038ab00046034f140024c739a4001208086ef002028805a0803daf000aa48006,
  0x80782b0009c4822e0921085000040802e080049d02148c800e08432d90000388046080002508001cd1408ed00560800257085490800a2d6834001208003359f9c48801264f08c0066a46da800060800c910414b480200450c4000a08921bf00007880121de9a403cc080257300111c81da0808ec700046881980800bcf0b5ae8802008003a1009e08801e080020b03a6dc801c2b4d6c005c07864c003c6ea82c00ee0800125080032902467900f02827c8002656c35400ae0800a21009aa08046083041300069c800e080060704128880706afd880014080187d014870801225237c000c0805c0b00a49c801c0f96540048080004f08001eb17271d00020800aa90080c8801e0effe4003c01e6dc00e2080047f0080d0801a027214000608000ad043d50802a08019cf000d9c80600800cfb00119c80ae0442c00012080751f0091b4803408003fb01044c80602727cc00fc02fd3c0408080048b003d5c801a,
  0xa820e000060800805004474802e08238210009d8807a080006703f17c80580328d4003e080079f11da188052081756d000324812c080413f00d914808643a390018a080092f08dc3c803e1f3b40003637426400b80805045000c0c8024080183b0037ec85cc080b5ab007ab4800a0386700078080319f000900805a115be40032a73158002408004430455e0803608057d1005d04801206dab0001808012970171e0808808005d102fdf08048080006d08001b70212410026091c88d000014809676e8c8000a18bc1c00e408248d100015c801808bc5c700009c80da08952010000c88012082c567000364804608028bb00535880fc080acbd000d208102054fb4001a4a8838001c04ce300008701b60001e296fbc0096061dc8003c080026508e300803c08027e300255883ba0807a9f004f6c80240801b4102722c8012042578012c1754f00016a6f91400720803b7b003b408092,
  0x8001e7b2a07c80300b54ac001a0800a6f0198d08088081cc33000fc0801a08047990051a4803c08083b90011bc806c0b519c001e29350000060b9100d000004802e080fc61000258801e080130d08262c8020080e00500014c802406d44401000800cb300e94c83980800e87001b4c815a07ef900018171840008001e740000a080d943000444801208000df08005db015d39002a03adac0030080079f004a4c804a08001a5081640805a02ae0c0024d1ab3c009002134c0010080004f5b773c80a4085506300022480585e928400080800f470a312480040800d01001d1c80080800dfd0015d480060809e2d0072c88156473b3c025010000473b573483a20818fb90001088026bee86c004e08054530021e08024080089f02042881141d51500028080035904e2a0801408000e51b02388016080064701f92c801a055a4800100806efb00f588807e08001cf037f1480300800a8b03a9ec812e0802f75021d408030,
  0x1660f4001208052930043b880280cdc98005056177800d2081f4210011b480600855c390001fc82a0af5eec008e080b8c100076880321abebc006a08420010005408048081503d001b30801808008c313aa00804a7e77cc000c55957400840f1a5c00e8105bdc00ec08012c1001fcc8126059ed8014408002c500803080d824b1a000360802dd3040a4480400bff34000855dcb400040c97ec005408000e54971fc801803c354004208174370002408036c200ac005a078060004e0ac5e4003e20cff800ac080059f00657083441005680076c1d814000e08000b508006070186e10012092dd2300001480640801115000dd4805a08000d308002ab087f0100800800b1114fe0082460800b4780d25c800a08570d70001e0803c057468000c080241907aeb0808a08000bf08005cb036bdd00721c480801aa0801b6b03762c800e0f4a780010080416b03c3488072,
  0x1c38800040cdbc0004808002cf03e67080800800c9d0756108016b196e4004a080193300179080120800e71053464811802d264001a080025934a1c880520800925024f5480f03edbf400c208070ed005b6080040802c3500e958802008001e72104588012080176300476c802a0271a0003c0803d1905e718806c0800059a15e10804c09c498004e0800aa903132c82040803be30140c4852208004b10bce508008084a4dd000140802a080ae49004604801c0e2284003e081f3eb0000b8801002fe08003808029030046d8806a08014b7080ebc8138081aaf70001d4800808005a70a981c80960800cb500ca58805823b8a8004829fdd800200d6b58003c0845629000070800608d2ac9000034806a080006508000c52a18f1004205418c000e08051a700a4308042081641b002fe480e418343c003c02ef4c00460a5de0005608013ed0367948012080ae13002ef0802e08011d70345cc8014d772bc0060,
  0x1e26802b00819b0b000408808c08002a5018ca0801206d36c00b8038c64022208038d5016b488102082fc9300006c805c0835a530006a4807608000df08007bb0107a1002c03a7d8004208004a9014af4805e1009680048080023b0501a8800e8843bc0070080076d04dd3c805a06df3800a208142c9001a948074080055d7096f4802408004490b13a48006169b58000cbffff000880800bfb0149a080020800565ad2d8480360801a210404f0804608021b5009f0c80b0080b477000ab480400800af301f5b4800e0801d9501d8b8800402d06000080205d000a80808b9300130081aa022b34050e071910004808020e3000f00804e026a54007a08053e90048d0800a08286510006cc80780800b29004704802608b4e0005e081a5610001bc801a082a5a100013080060877aaf00005c803a20ff70005602473c0060080006d2247f4814e3f8c580038080ff49005788806c0800ddb0086e0800c,
  0x4396000825a28a400e61cde10002e080c3d30096cc80c822da7c00180801931004954800a22faa0004208bc5c001abb488801f801ba8800e4566ab0010201ca0c001608008e90042008006037fec00140803edb04297c802e080a2af00cbd0813e0802bfd00314481b0080014b0b2a4c81b66e7f78016e91a9ac0020080134337e39480ac029724006e24fe98003a045024003609ddb8001a080fdb700017c801e080233300dfe880120800511080dc480340801319002bd480b615bb90003c0800a7508166880a20800da30010e480ae3dbb180106080286100387c80c2042aa8021a0802047006d8c810e080033d2dc9a8800608c4d77000084802c081596b0001348012c8b6d00036022d5c003a08149b10001b0806e08004eb1f3bf48094080276b08aad480260800fbb023f20800a0800ddb008f4c802c080040915f3ac81203be21400ae,
  0x32fc0c005e1abae8004a0813ceb0005cc803008002b3090c7c8022080003d08004c709cc01005644d1940048080098981becc800a08055a900ec10800c175c9800142c947000548e7c78001e080973700098c800c0800ed5040e3480047ee4e40012081b8a7002088809e080013721dc848018115dbc0198082905d0002a4829a3fbc78016c08075d10008a081348d902800b46968b000840801615000ba880761e81240144ce53d400180813c43002a5480980907ab3000014803a04398000420d182c004e08006fd06d620819808004250393f08008080244d004fa0800408005a7008508800207537c00280800cb9007554808628d93800040801115000f3080320d718c003c0801a350118fc80b402b8ac00d00802a970310ec80e408002410800409027b9502a0041eec03842d9f24005c11f624002e0555d8000208258d90000dc80a808001a508002bd00b12d005a,
  0x801b2f00d0e4805a172d90011e08048ef00113481f8080289f000a5c80ce080161b0059a88004496200004408000530b3948801c08083cb00594080680802e3f003c70804608007cd0b01cc806e08051c100b7b881360800cb30a605c8236080349d0020b080700805a01007170801eb93e44008c0802ab906278c80580284ac001a0818c1700128880640800eb10e0a30800805ad4000ba17a8d40064080028d08003fd01db2d434a0800dbd0018b080be0815b290001a4804a092560001808000c101745080900a3ff000102ec230005c080d50b001298800a39e34c005c08004cd00ceec807e0816ed70000b0802467c3d8000608089810001f480166b6af00006080035501dba4806808cc2c008e05d8880006033234001e0800a9f27849080b403a9f803f008066b5009dc884380805437001878800cbb58a0007202b71c006207a308000a05f16c001a5a62f0007e,
  0xd7cf940030088b11700002480e00403540012202420002a2584e400160e8ce000060800d2b6734dc804e080232f009e28804a0217ac006a0802e3903267081fe632ed401bc08383ef000054808c08000c107974480480800295a5086cc0127c7b7000ba3e5304000a085510300022880386f8dc8009023b7a8022603e52c00ae08004a9158c108008025300003c080c92f000ed8800a5e3a1c003e0800dc9022e88802a0800c7352c01c8036080134f131c18802808241a90000d8817408002f517520080f008002a1b8db20800e158abc0004092a5f1000024801a08103990001888042a13d4400d28486e00048680d1000c6296c74000c08184e70001c48012082603b000208803a046854009808b309500006480b41000049598184808a50427800040ab5a0001202943c0018080438b011fac80441c60940046080d09f0005e8819a,
  0x8281f5000648804a08001c908001cf00ec25002e19f7e800a408007f7002ae0805e080006716055480122be300001e090f9c003608002dd1f0fc8800e3dfce40042441488001208008270068e4801c5ec3ec005004bc940066080017f34c9f08150c5a7f0018608016af20660c82081f27bc00de080576d00e4488098080025f18941880660821e6f00016c8010116e44000c1c77fc0020254adc007c08027a7014a9c81da080074b01dfb880d4080044901a0b08028080268100eee080380801b55102430802208024bb0052ec8038084f1e9000064800a20c718001e0b11d400860b01e002bc0868ae90000d8801aa787e400300800685033a3480048584d400500826ebd000164801202d118007c0830d00008080047f9217008058080025f14f9108126089ab1d000084800e11601800c02a0aa8008402762001600804ee900066081944534e800ca,
  0x816af90005e4814a081c45100033881d2080045d004b24801a08003294264a0801008001c93e2380801e08037f3008994802c9ead3c00643a349400ae2a8d78000c08017b30c2f1080200817627001490808404e2480090080026900e788800408002bd0078c08030080002b080011b130ce1005008006a34e0340857a08008693344dc801a08007bb00341880640801349209010803203304c0060d0c0fc0072064f4800f6080148d00969480ae0800493006a00802e05edac001a080296f09083080520800b7b3e6394800c0801645000e9480120802e850588308030080637f000e1080c08c2c50013408039af049c7880122483d4001647407800200801de10091488076082a65300029480e408002b38d56ac8054b0306400bc08007451613cc846c2b09d401e8615634000c080c623000364801c0801ee300cd14802a08716b10000a8800608002870a3a4c80840b96f40008080813b00737c80060800371099ad88028,
  0x801237051cac81c0080102503219c805608002231f6b8880363ada4c013608dbdd30000608114602ce8003811172800841e134000c6638a4400d608001d3012b588006be0c440066117db00044217f78001c080011b24c09080680809b350018e0804e13e5d4003a4e591003bc03c9e8004c08113dd000f00805411ec0800263261a401b05cf34400e483948c000a3f68700006708d440114080030108004bd0067a5008a054a68003001dda8004a7c114400420804bbb000cd080041bd2d8006008116a1000e8882063ee3cc002a080047f052058802202d27c0018080151f01e66c803c985bb40050080fcc50001b480ac08003f126daa4801232c46000060800a7f0f64d48024d0d3c4020603b48002c833e370000c0800b990193f88014c71710000a080062b0779048012080033d98a73880b6,
  0x8039eb0027608072080ed07000d2c8008080ba2b00038c800a9db34800320802351000de4886e08024af000ca8809e0803f9100791c801674d150001e1000013498c0c8018080071f00813c8068106f8400a053afe400147dadcc000a08179b9000138803602819400060ac2c0007404b4b8000650efc4001e0800e5d00c2b080220811a25000b1c804e0803be10392d080441498a8000408007d350b1a081281b94f0011a0801df50502cc807608006f7202290815c055d28003e07addc006640cf10012a080112700b78482c0080047f08006fd00659d000608a41fb000050806c230eb801147433f000360341b4003c0801069004cac805e56ee9000024f22240058080033701a154810408000c101b934801c08436f100003c809e0800455040c00801006cea0008a038d3c002a43bac80012080009504f71c8038040d8c000c081409900058c80b4,
  0xbb2fe8004c080009508000e9092221000208141670002ec807e08001a3527320803408000df022a8880445c6f90002a0801645006a7c8012080d82f0013a8801808006a33a92b8807e291a9c004608009d9012f00801a0a354400180894ac002239c2e8001a085f3dd0000748034092296900003c8030081393f0000e4805608af283000070802208001eb00849c80428bad78001e080594d0078548036082e1db0000c0808c080648d000388801e1ed05400c40800409053184822403c6ac041205eb1800e04757f800ba02638c017a08051b90089f0800a0db24c000608002bd1b4c50807a080030106629c807c0803b9b00b4e48008080035b005c1480300804f0700305c80280838b1900012c804a02a4d000187838c000480805e850018b08046080ae6700146480300ddebc003608006cd015078803c0796e000440807a2d0010188046730dac006e0806f9b00c350801e080098f003304800a,
  0x1fa84007c08009491b41048002080011b16f918816c0816fc70007e0803c080658d000b58808c0806f0d00ca7080d008008a50034b0805c0800f5b0f8cf88072080634f0167d4808242f5d00032098b64002a080050b002dc880220827c830001bc8062082f405000350800a08004cd00483c80780801b6b03621c80b001a68406a004ae440008086d6cf000034800a090dc8008408004d5091740802408003b9014118804e08002dd1604dc801808016e108d83482960801e2f00a48080ba0803c0101048c804e7f417000240814765001fa880400808fb90040f88014082e2d30006808018080bd17002e1080460200ac003c1378a400380392540016080175d0013b0800c03424800020800b3f001c1c8046080312700049880560800a8b372fbc8018080066501284480365a1c40003c9fa5b800820b547c00240800a67002acc802c080007108b5648106080771d000e88807201b78c0564186da4019a,
  0x113bbc0002087d2cd000038801c0803af3001b90804808f9400018599e50001e02e92c00680847dc001608002ab17533880620325fc008415da4400585bc74c010e01fd40008a08007452dbd9c802a0820d110001c8804408178e7000910802209f51c900000c80c2034a68001808001d3124868817e08022090988ec825e08000c70785a0800c0802777001fc88038298c78000a0800fb30018fc802c080045d7507ac81fe0f1030001605bd0401a009f23cd000014801208523570000e080f05c39c0005e08002837ce11480560851e9f0002d8802a08008f901d7f48034080568f00cd44806c1a4654006832a68c004e605d0800ac082bad7000900809caff2a8000c0830d49000810802409930db0000188024088620001408008e9003cf8801008002f50073c8803202c77c002808002b346f79480f008002bd08a87c810e08003d100ebc8818608003730053348194,
  0x800233020fa880481c3b68007608007bb01cc8c8246738b7003fc080a0990003a8821808004ff080067f003d7900480800301006ec8802a0dd10400469f80280044080241711a0d0802a09876400120907b800485dc7b8007042ea480018029ef8000c08000490800053117ba1008c0801bd901542880121c864c0028080230b04d4fc8020063bb40046080ec21000168809011bba800140812ec90004408028776c10001a0833dd50000648142357108004e0802309006cfc81ac0800e1d00297480fc175afc00840805e8b0061dc82880803d9d031f4c80a80801b4702143c803c080444b02995480b8080033d44e554800c08005fb002ba4801e08065a5016368806e0dd92c001008005f3005f6480de0800a9300309080968daf8c00bc08b93401c2dca848001649f4ac000c31c8cc0042080002908000c1d36081004e0803109089d548060051e0402360a23c80016,
  0x9e24c0000c08002bd02ebb88054080015b84b00080280828ead0003f080380800337cc19c0802e080b17900a4c4802a36a4d0000c0207480054028a70001e08776c5000024805604aea80102080179b01be9c81744174ac00faab4bd8015e0800b5d002b64804e080203302cf908592080efc50012cc801e07029000060a370400260447b8000c080340101be60801c080011943c96880320a732c003008038570167748004110acc009c0801ca500a9ec800c0807a9300366c802a080011508002a50409390008356ed8000a695afc008a08002813d5900801e6442a4002608006bb013988809c3076c0004c08d8e290000788284080025f03fe2080180800727179d1080340802807069f7880082f1ba800480801c9909c478804809f908007608046b10005dc802a01a628000c0fee8000a8a43430001a02e304002e080009708001250b08e100360864a5d00006c803e,
  0xadae34003c0809b8d006f3c800c0873db300003c80a8285b94001a08004c1394378800a0902a8b0000248018225e9400321398b00084033748001608024430006b4803010046400d40aa144034077424c046a080022d08004a9019701000a3e5d340026654f20000c08028ed0753f8804004ef18001a08811c100005c802e080013701a478805a080370100d0d4804a08016f700afd0802e0801e1304e8f48008106c0c000a741cf000020ac6340048069d3c0010086af7300020480860805cdd00059080065005ac0052184d40006c08419f500004880380ea518007208326a50000ec807c09cd140062558ae80016abc39c003e0800943005e30804c0800b7b0143e886de0803d1b00930c816e0801bd70b26808078080156b009d50804a08079670076b4804c5089ec003808001c1010ff480783f27bc007240d1a0000610e064002a,
  0x8007e100d8f080080800b9943f3c0801e06893c004208031ff000d008016080373f04068c801847a774008621dfe801304cb4980236a06fb40072081a53f0005d8808803f738001806205802b208004b135cc64816a080881900e6b080e208006070177b48018c48b7c0006080074b00b4f080021893c4002408034630006dc803c0803419001eac800a08193df0002e8803c1e19e0001e75da7c00ce026c98005e0579e400060805147001980801a0809a75001acc80460807f390120c08002080031d12bb04800c080015102afdc80223b45a000f24c6c2402920609a8046a045cc4009001cfe4001e156f28006a04aafc001a0800eef028520805a03a094003008000a79abcec806422362c011a080003d08004450415b1006008629050000f0800e080463d00f544801e0800eb1042628800a87848400240800dcd0024cc805c080cd1f0003a4804c,
  0x43d6ac00c608adcf3000078804e05cfac00140808d0100eee480485fc0e4000c02c11c018c080052f280da48004092f5c900002480240f9e64000e08933d300006880d2313574002a08002dd00b300819e0806179011894840c0a31640212032f380076602cf4002a08000610dad78806eb03f0c0012714658001e080062b086f5c8046080cdd3000180808a08003b3007ddc8030080619100276c80687fd2cc00480cb960700000480220801813004a58802c206a50000631c2c4000a08003d10067b0802a08000d301f11c801448b1c4007605e1e8007417a5e0013663d44c033c080d74d003684812c080009508e05c812e08012df0201b8807c0806ff701b8d0800e08031f701169c801e0ae5d3100000880340800bcb0029108050081fb31000170825c0801d750011b880922228bc00120543700012081b08b00008c8022080026500c9a880080800d8d02cf788034,
  0x68db000a20800779a0580c81748a99bc03ae17a00800f00800db7005738801c08000a308000bf192ed100260842f010003d4803003994c00461168080020a1493800300821c4700015880100df308007e08064ab01af0480300800287013be480d2080103f02d858806608000250a21d48066080b1110092a080600262e0000c0778f8003026344800500801f9903ce08806408001f7044dc08050080002f080009d1a6e610028080202d021c9080de0d6f74002a845040002a0802b990034748006080006b04ea2080440810efb0036e88090083f1a5000178801c022b000018080007f0b55f0801ed9c2e400a49e989400b40806719000e4480040800b4700695480740dc15c008808016d301f3148060080253d004fec825802a2c402e80bbfd40056067048004803c8c8002808000f10de588800203c3bc000410bedc004aa92a58002a08070c3000aac8058,
  0x80092f3d3100807808024b5005a50801608fcca3000054801208020fb01d4c080860dc10c004c08000bf08000df02d745004e025980039e080007f080033d0f1385014408035d500809c80362a5470004208022e500395c8070080e2870006548030099f43900000c804a0800943016b6880060800b990c799c802a0802a970005c8800c0800ab51839808030080274d0109a0807008024a102c040806008000b302e98080665b2804006c0801a3f035b5c801e0fefa000d41285b8026e0800eb7004b8483e40813b0b0000cc80480daebc00e008028510009bc80065b0a680028196ba800080a2f06d0000088186080529300e374804605ac00003e79eb54000423483400320804165000d58803608f8640072080398b0110c88030080605f028708804e080005308006cd04c805001002d4a4004208002390078788084081f26700036080324d96cc0006049af000342000007393348c0b408003771d1d2081045f417800e4,
  0x80085d006ad8802a087c440012156c50004c0782e8001208183cd00069c81dc0bb4c6b000004851a080393d00067880140800251006100803a03fc24006232534800ee080008b08000df3773ad002a080010f00d5488002142c54001c08004cd00a10480360805fd50091b0810e01ac7c001a029ea0000c0e60080058d28958001408003df08004b10052d1001c783a38005ccdc1c0001e084146d0005148012586a20007074ec80003209a09c01f2838d4800543c5ef0017a0800757003d7c807008c95b100006c8386080121f003350801040f650004e0853e87000054809c080142f2b4d5480320801085039208802e08009a920448c804808006172a04bc802608026c9003160803008158b1000bc0800c0f6748007c08003712c42d080264431140030030e44000a0805b190002d080200800e952412d080d008000c5080025703def1012608011ef22e29483060804b13002268805c,
  0x40e040040080032b02b44c80900801391001974843a08001e7080024b007749000408000b508001eb047eb1000208003d7025864800c2afd4c003408247c004236e3b8000e0803cb5063dfc8046ad8620001208199d5001f44807a898e680060082cb33000578805e0815a4300228c80960842f25000120806e080684b01081480060800c4144c168803c03f700000c02769800c6080016701dc54805e07c6e0000808018b91d73d080464a9d3c00da080066508d6d080401279500068080611300590080160815e3b00198c800e01c238007808009071697f8806c080446501177080be0351b405fc088f56d00002c803a08000470561d8818e080445300f88480ea082558001008000714d5698804e0223d4002c08029e3000e14809429a6e4003e1be1200010d485c000020f4394004008006650073bc801ea288800038080696b01de70809a0802813000edc80445898f40006,
  0x80ef7100271c800a0812b5700190880500ab2a4f00000880a2033f2c000417826c00082c5e94000605228000780eec9000c4080c1cd00460880aa0acc0c008802781c00aa06c110005209ac44001e08092410098108038508900001e70e0d4004c6278f4007e01f3b000fc08006bb226ff8818e08001cd0141f4803601dc50001c080066501b6d881043daad00238080006503cf00824808021b3005390802227f87c0066080762100582080da02f2ac0060080738d00255480280801471039084802c1c76b4002a0a1ef0007c024a0800508e869800040802b13043590802008000df09f790800c0d439800460800329080035f005fad007a080049308005db004e09001e03ac4c0022086f8b10000d880782c1c1800aa0803173002a4c834c084478f00006c802a1693c800242adc80002601c97c000a08069890073e0801a,
  0xc0ef78004e0481240052080022d48b5c88014080862f000400804223350c00580aad240254132404053a03f350022803ffe0000603262c00be971508001e09abb4001808001bb01fb24805404f1c4001817211c0026024388000c0800dff0011f0803008011d7035930801c0bc148005c1b5c60001e03e38c0046080e401000ca880a20682d400320800649006050801631b7d4001215fc6000120831edf00021c805408002dd0e8a04800809332c0046761a180030080184d0c6408803618950400500801b05018464800408000fb080010d02eee50018080011b01e00c802608000590a5b1880700800b1518a27886f20a09963000014823e08021f1000fa88006080015b824e5c806e08001a30211608030080010d30a040800c080e453001e2880223789cc001e167f280006bc7e4c001e080035b00492080121fbd740050,
  0xf7c14019808001b1080048101ffa50392080303b0022f080dc7ace380074307cd0014a08017bf013ed480300800fb30285c4802e08269f90000608018084a8d9000090800c18373800c008003e50190f8806213edcc003008030590123c48028c7de5c0068085e76f000274802a638cc0004c0800e8705854880500800511d6035880040804ec10010808072080166f0107f480a408033cb005b1c8114081c6a30006148046080022328f920806608005ad13ab1480c20adff00082aa9d2405a60806b11000f0080662328fc00c6083d529000168802c606fb0005405c8b8000660c25400420840a3500039880521b8094003e08002573049488006080410b00800c801c08059170055ec803c08071630005ac80667c3e900012080df870005c4801e0ba57000240801b7f000a08803808001cf02244880c008001b113082880a808001911ec5f880480b4c68001001b8e800180806ca90086b88020,
  0x80038f00d428803c080016f303c608002080062300f3a481aa04cf1801902d92b8006e90e1740052080009d035b08804203702c0066d67fb8002060af28000c0801f49005d4080dc19ecd800620800e8703614c80e22143800014d69858002207f9d40030030d2c00360802f0b005778801a080bc33002044800c061a5c010008169330003e480740d417c03300800dd50018c484301a7bdc0044080044f0800829003995000a08019fd044778802c0800709006820805e073d1c001408000490831d48042adb688002e625a3400320811f390016588082123edc005a0800a7f00f78080b408005ab0117d8800208052970006d4800c08013c320e54c80240802b99032fb4805267b870003208000670267a481500800cf104099c804c080f547000e7c80120800083313bf08002080803f000784803c08ad41f0000a4802801b2dc00866bf258009c04b5c000ee,
  0x80008b08000e908fa3100200284900078080010d016a00803a0807151009b348002080d45f000298806068bd480022080446500152480420800011080003b19c80101080803161012f30817c158428003c02fc8000880806c2b01653080020808d710023a48034080015d08002f900df7500442536b400701589c4016e080040714d0c08012082ac1900048c8002089b10d0000288508080c1190003a880146769a0000c0802d71001f188058081abcd0000a8809c19c560000808e05030000108046214bcc009e082e88f0001188004080134f054780800e08002d7108c8c80060802e3f000e4880720809faf0013b4800c0c57ec001608008db0588f0805c0b367f7000008802408003d7082ff080845a3f380048975e080058080195100c8b8819808006d9006f188018060b88000e080a6ab00b674802e01a61000080801c7300ee008006080099b4b13fc80b4085454004c03de0c00f8914e6402c8501ffc004e,
  0x80d96d002fe4803a085324f000030805a9ac7f4002a080020908002b3062e09001443c4c000540800b5d0145588004080675b0052b0805008264070010d0802a08020ff0130c480340a6b8d100000c80240712ec004a336d5800300805cd1002d28805821ba48014c04ef70005829e08000480800b65001d10866208001751e0cf4800408124450011f48042a94b20008a254154004803390c00320f5ee8003c17e960000608000bf0efd1c802808001a3575b5c80de080089b344088801e0801db70de5dc801a24dd380016b556e4000e561e50008a141b5c000606ebf000c01deb1001ba080491f000a2c803c4f1d240024081545100054c80060807f4b003690802c0802a5500ed98802e08028030033e4803c08075250164ac8108081529500014485b408007095060fc801007c9ec00080800f470164448024118934005e11d5e800780800cf7019458803c,
  0x801bd90662648042d38d800026c9a0ac0036080346300083882bc5c6130005c2a6178002809dc6800180802b990a38d880540326d0000c08000f12066e8805408001a30105f080a4080025f018598800608057c50208ac804608005fb54a890800608016a9006474803c06b4b4004a080015d142cb8800a08438400741ed3fc00d833877c000c9cb1c40012082eb05000af080221a9bd400180803b9f005cc4819a080e8bd004598853206cdbc00600800a615046fc801e08064090049088030080079d010818801a1bff5c000a080094f00a7a080240801525000dc880440808cdd0003d081d40803b89000668802208035d500183c801408032ad01d584804e080b9ad0030e08030080013302b0c08028080033b29e9b0807a1220cc00ac06699c006008066b5000fb4803c1d58e400022edbd8001e0800841004e64804c080545502580c804a080149f0530008016080006d08001cd1d57950038,
  0x8002a1009600803003b9a0003c7159380014081d839000100802808001610a1c1080cc089aa0f00001880420800ae7094d34806606b9b8001e080222b00704480a803d35c002a604cf8003c034cb00030080015b03e9d080f6080041959d0fc8008019f94002a08002575013408018080d711003950802a0800269129314801e080160f21d40080c60222dc008e1bb598009e5b29d401ae080f70f002c408122182444014e0800c950056a0838c8672480058080410b038088801a0800727b324d4806406ac44001a080135718413880460800709002904804a0800acf943f88803a08007b50352a48032a88ff00088ab792000240b81580092094cdc0004080004309507c80560802d61068240808e07b93c0002080033b230de08058040f50004e08027b9054024806e080b53f000cf881084bfef804a21ba56c004808194990007ec801aaa5a20002e,
  0x3fdea0000408017a503f0a8803c0bbaa000260213ac002e30cb8800540800281dc8270800208017090331dc80062a2740001608000ef016f7480060801f4902b87880ba080465d005184801201b4b000500504700154089aee500004880420805afb0039248056083422300045880a6080006d08000b302385d01f2081500d001d58818c2c89b0017a01e5f401ca0615f8002a08021b30065b4804e08007d3138d78805abd20a4000440b0cc000e0800f2501d96080100804e9b01b540800808012790027508066080003b1716f4813e0800ac12b0b688016037a1c00c20fc778001608004eb0502bc803e0800b11001f708060069850005e0800e09033b7c801e09d458009c080e3690002a080b608015430b368c82b2080e80f005f5082c4080045d05dd28802808041e70007c8800609200cd000024804276f09800023bb6940048080d8bf00037c801c0811333000f24800c0fb91c0042,
  0x800445077cb4820a09076170000388010081c97500043880360800ad90014ac801e030420001208002cf0809dc800605c130001e0840ca5000054804a080836f0053e0803437e978002c08003df0049608018080285b017710801c0805975000708804e0528cc007a6f2f4800ac02b950007e125694003c0801ebb008f0480023ef0f8007c08024b5031da0812858bdd00022081023d000eac8054044cac007e08017cb04d0288024080acd900b9a0804a19be8400241cc3fc007002115c0042110e20000c021f4800b605e24c006c080008901b83c803a02f5b0004a080151f19793c81489f7734004a0806f1f0005f8865a1a8b1400401007f4008c08007cf7f5c34806a0214f800086401d800fa37dfdc003608a7baf0000188014073760000c081758003008004a9038788802e05f5bc0042033a080074,
  0x80022d00b9dc80141ba60c0064080473904c2848002080007f221e7080420e76dc00884596fc0014c77da4004001edbc003e08000ad0bce58804e9b2b040066080be930004108186080040f9a4494823e12fcd80090082f141000678802c9af4f0004e080022300d4bc8012080051504da5080ca08020c500cc9c803e0279e0013c0d4268003c08002a1148dd0801e148af400ba08001e701668082a808014a10019d0805483e91800362e5584004608eeadd000030805c45197800420803a130247ac80040e69340018173c04001e0883345000060808c0800d4f002d6880844b8d400360080045d055300802e080b7ef002454801e08000d308002810ec839002a0800823005784800c08133730019bc801e0804bbb0228c08006080009707c68cc00c29199c002008002a54de51480d0080e83d00045c8014080024101b11c8046080146b0010088056210404041a2abcf80036,
  0x2bd190026608007ed0024dc803a080143b0dda9080c84225c00028d2645000260819b0b00013480ac0800301004b3c81040813ddb0006f4815c085f1f500019c8006080004f05a08080402ded0000740817821001378800a0354fc0018080089b01ba8c807e3fd3c800960800a99019e0c802401e294000807054c005a0a75a0007e0800cbb01f82c803a0800d03635190815ca27a880014091af0005e0705b4015802223401aa0800623058490801c58021802460a91f400381d2dec000c11908c00280800e5901e6e480320800481003770807060c6f0001208002ef00f3cc80ba28d71800143cac70000458e0d8038608035e7000484800401ab74005c134584009408121c1000abc80382255e400281b9d1400aa08010250017608060080016153f2a080e808afeb90000308030081ea9d0000f081d608003f109130c80a0,
  0x2ef2c007a1c12d0024006b39003a808004cd0089608010080030506f540802a18bc6400480800fb302c79c801a1088a8003a08005ab15cf6c802a08008bf044520801408068ef0005c8800408006a302997080d2080ddab003abc8036080267b01b060801e985f2c000c0800053052a94806e080397d002cb0806c180c080006034e8c0010080368b02952c8036080041908004c100db0100560801a4d0033f4802a0807f1500b60080a6024744000c080cb05001824811c7983ac0042080676f000be0828e080524500482c829a08025f702cfb0800408003d70bb99880060337d400125d4d88002034e0b80028080024100a2a88032d5d8c4001c08005950071c4801e0873aef00003080540800ad90020b881fa080010f05654c810008039a100401480141226fc0196080000d1860008008080015b08001c903f471402a34781c000a080009d76ba388018080021d0d0c68805408016a9000d50819aad8f840136,
  0x80246b06bc2c80b2085533d000078818e08125b900055480160800101de003082241900d80004080010d028c20800c08184e7000a38803608033eb00621c81500941640056080017508001b70309d1004e08100f10002d48048762e740012081e00001025c7a0003606519c006e69f998009c06d0a000282305b0001e03c024000e0801633005c78808e082068f001284807808009f500297c804a09ea8800f008001371ebbd881e421acb00020b729b0001e0800d8100d444803408099af004884800c04bf9c001e0800e8f008fb8803848dbb800046672c0001a09db3150000148036080002b34d4e0811e0800a210f452480080800053080017503c14d000a0806bef0054c0801e09bc7c00140802fc300e2ac800c0824e5100062c80282cca540014080011901ba948058080013d0f9a8c801808004430c6d7480da054f880162080033d0059848216625118001608082cf001f2c803c,
  0xf65f80048030dd8001c0800dfd234fc08044080008308001d304e86900402881c800060800161032eec809e0801583001490802208000e95d3c9c808a0fb568017c0461e0001c080013d0262988068080004704752883760803b5f000bac82f419eb1c008a0800065283b30805a08032630020648032080a475009568800c080139f0113808030037760001c55219800680798f8000604e32c0004ce8b84002608017090051588024080052f0031d08024054b08000a4da234006c3e600400e40800029080017b14d2650090080b3e100543c817c01edc40060036c7c02280803af3001e2c802e08000ad1b207080182e38c0000211e44400a8083f5d10000ac806416409400020801105419960807e14b52c00127deb8000340809fa3001ab880263f7a0c004608007cd0504c0803e0ed6ac00f4053c94003c08008833713dc81445cf2d400e0,
  0x801b91068b4c81060808eab0017b8804a15931c00603a469c0058080040f049734801e080696b0019688042235bfc00c80801f9700ff4484c859ebdc0066082f28b0003b88030022ca800521a81340024080023905a12c80663ee1a0007e08351ad00006c802406f47400180802a6d001884814c08008270ae22c8028100000b08000351e47f50062080420501f64080660808ab30010cc80960800bb901010880340810b2f0031208002025414001c2353bc009e04d46800184c8428000408013df323cd0807e0800773d86bc480600eed04000c08016c30025ec80561b7550008808010790076e086e0080332f0021a08012080015100f764801e683e0000a804411000840813faf0000b8802804bb5800240c9d50002c080981500a0b880460807039000c9c809e07855000c60bf45c00160822577000bb88030624bb8001808002a500e118804208b23c000e,
  0x8006490072fc808c08017ff000ae480100e1a1400e008603c0064059994024008044bf00792c8456080259d00a3208008a738f0002208323150001bc80440801079016db4801e0815df7001018800c08093ef000e90801e434884002409b5fc003c1ae37c01f0054edc00380759f4002a2b6450001e0e67c400109c47f4002a080230b00aaa080680814f470000d080d068ba10005a0818e830002dc808c01dedc001008018fd01641c805c2a290c004e3557b000362437dc00a60464b8000602e7940108080684b0014ac838415b31c00380824e3300074c807e034378001e5f6f2c00168a0f0000265fb70c0072378bf00004080285b0c259880960834ed700026480326e19e8000c1382600016878e8c002a0241200080080006b08000c70216a101d4080adf5000208808a08c909700002c8018,
  0x80080f0414cc8018083a81900018c803e08004ff00b680805808074410008d0800e0803f910031648066365968007c080417b0048f0800c08017c9221a78805c08001f7214d6080820803ca701d4e480aa0263c8002a08034c903075480fa9f828000ea080030108628c80c80813b890000c4805e02406000ce04d9fc002208007510028808012080668900102c804a087ff8004e0821d15000134801c125c640090030f2401fa080031d08dfe081f6080771d00165c8030080052f541f8c803ed3307800280805da9014388800c0af2f0002408001eb080042d029bf900080801eef001f488070080305500ade8802a04869c003eb2373800367632a400400389c4004e79d2e0005a088b4b300003c81260800c5f002820806e08113ad002b1c800a5de370003804d6c0000c01f6b8004c021870000e0807e2b00268c808e3723a8005a0313a4000e080452b0003c8811e,
  0xe8aa80028aad1380072080045d02ebb4819eb69a480084a126b000120800a672bac7c800e02a0b0000a0800eed3f60b480080800443287954803008034550079fc8090080387101d11c803c031274000a080939700c7e080240815f350000a880360801b0500117c800c0805e2700e1cc800611c8f80050080546d006c98846e080bc8300045480ba083308f00020883486e5208004e062204004010155c00242a990c0002080035f43dd2080120801a3500122c8034080039704fac4801808029210005f480080800b510016cc805a08000ad798c20800a08007ed004134805003ea14000a03ea78009c0801df506fba08018385410001208006df0a637480362f36a00078317670000e01aabc000a023e800066172f14002008193090008ec82803f1f8c00da08218ed0008c084da080550d003ecc802e1b8c10000c1e4f3800080800a490022a8802e,
  0x24d3400820819fab0001c8802a08069df00021c804ea45338002408125c90003008008080009508001370295f1003a2556fc0008080041b019abc802e08001070385b0803c08030fb007068800808001c900c368800c090430001003efd0013802082000380828cc3000890819e04213c004e080005908000e91e1a6901c00823f090006788048082762b00016885720800ef9004504800608009a30201e8805e325944001201a118002413ac1000420806cfd00333c8026080148d00a5208084080f0e30023488022076d1c0018029db40014082914d000a248012080ae490002a8803002d238008e0492b40008131ddc00e81d8d6400d208003130174a880b68f996c005208054eb000eb88044a6ec400106067d34010a080010d20332081120800ddb1755e482a80801ead0216f480900800eef14ba5c8190080033d006c6c806e08023450012b080220805fe3001fec800203c6980060,
  0x805a1f0007b4801008030b904dcc4801803ad640006a915c80008080b467004e888004195180000c0807c1b000918804e080010102322c801e08009f7015a5080663c4cd400180800eb102c634800e099c5800160bf994001a0800d8d001dd8807c056a60003c0802335097ed8801208057c5021f3c8006080059903d5a8801a0802dd30316ac805e0801981001fc885d20815fd30000ac8040082c8510002dc801e0804e4f000e58800211878c0036080ff800160801d1b000a148066080035f00c840806608000651d48ac800e121b88000c080026503cdc08078080099b1694508022080affd005acc8078081c7350002c4804e08001250abf00807e0801931008634823627cae80024081e007000230803c080030123147880760800e9501d07c802c08023ef00668c800c8c6ca400403b1d440002dc8bd800180804445000ec880240800107037780805a772504050808020690024e481287e6d940018,
  0x408344004608002770fafb080205458300004080061155f038804a0805e9f000fa48046080045d0f3438803e082357500097480461919a0001299cb94003c99c96c003808128e100032c8028358854005a01ed5000260804a40096024f0800c4080ece900687080c80803eb900de408192081b9dd0000dc804806ced40094080009ddc18ecc05c0801bd703f9f48346080067f0709e0822a221bfc0006084440001601e78c00240800b5d997764807e080001f080005926de1100ec080345700e2b8801608031ed0034a48038080078b080a64800608008271e85d0804c32bd88006e20bcb4003a0764280014084159f00044080b808238c300021080600805171001a7080422b16ac000e080020b03bc5080f408014d5006738808c0958b8b0000108300085f8e100005082be897ff40064aa8fec000201c02800120805a7700769480d00800137080023900f745009826d7c402a0,
  0xcf98c002e23e0e0002c080205f0a8a58802a08005810035d480120a101c100001080960800977003b5c81422a5b200098080011b3284f081960802527038d3c800c0800ac133ad4c80020810a6f0049b8803c02f810004e4956740180045f7c011208b095d000030823c082012b0004888012c6c07c00361141b8004e08294c000a080217d000ca880de084725b00005480300802c170c5184811605c4b0000a080259300246c80180801a3f015f9c801e05031000780803f37035880802606331c007c08000c54bb2bc8030097fec01a0775e7c007c01b6b4001a413650002808002f52302e0807a93b674007606894001260800e2102fba4800208365f90000708006084d677000104800a2e851000a424e548028821a52801981800011369ae88208080413f002238808abf1f84003e0808215001658800a08022ed0038f4803cb77f8c0260,
  0xb16674008a080159b1aa2a8804c08021c70021f0822a082166b00013480960802fdd006650802a2baa34001c080114713f02c802001f57c00041b69fc00cc0801915078f8480200c34c4002a08002e700f710802e87b1fc0114080033b0083dc801a080548f0088b88028371bf800b40edc6000660778a4006c42d254003c080fcfb0001a484a608000ef106918803cba1940001c1b85380036080138724c12c802025636400a0161bbc002408004fd08005ab003bc5003c080263f00218481ca029e580006999e3c001e080004f09f40080120faff4004213839800540803e63011410804803d12000a866fe500058080009707a760808c080074b010c4880520805b6700108c807a0b02d000220802359112464805a198f18003803c62802ce50711401ac0b0e3c010608011c3002ec880de1446e4006008002870a5bf48008,
  0x800b1505b7c4801e08be180024080786d0003c0812e03295c01740501bc01c20806b870018b88018044a88019609c30c00620811ce3004cd880841da61000400801a1711fcd0804a66242c00fa08001fd206448800608001b109249c803608fb5000020229940036054fa0002a080036d191edc80ac080132741f00481e602e848007a0800371008ffc804eaf9c4800220801e710049748048080dd53003d5c83980590cc00e2080826f00e790802c0801a3510b8488046080005334eb4c801a0804c930021988054084d2630001f080ae0800fef46ec1480240800905001c9c821601b20000041310b8002611a5bc00580801b3101676480480801fbb0f576c803c02493c007208000470b9f1080a80801fe7005f40802a568584000e0800239080026b0379f100de0801979001c84802ac729400006a6397c008e0ef9e800300800737198d08801e1e01740020,
  0x80358d003eb0805a2cd4e4000c08039af0547c480360800fe900975880d27e586c014e08022750008b8815008014cb0aa268800e5ff50c0024852b3c002a46ad200130080001d08538080503aa5600010182040000c0803c430079f8803e0800e9b00fc748024082604005a569050001208013072bff7c813c08004b108006fd004f150044080025108003f500a27500b452ab0400880807a1b000804801a0849b7700016080762b49ac003c0800a1301bf3c803808010b1005684800608003730e3680801c081631b0006a880f808039ef04f448805214010c0368081824d0000ac82f218ed00010e04880400200800eb1111d7c8004080395b049c44802c08017e1017aa4802e08002dd05cdd880080335d8005808000e308000e5053fe9005c4cb6b0003a103bb4000e08000bf012c20806c080636700e618816608008c300f8ac8152026cf8000608089f500693480104aae34004a08013d901aff8800a,
  0x8000e9026f30806408f23b7000048803808001a50b08a8804c0801231073e6080a80803b7100ea308032a8fb8400be08d062700009080020867d1500008c801e03e030004847cba0007008009efab7bc080d20800c6d019c8c805a06afc800382074e8001e05e1b40016080606b017af080622d08fc00a878c44c014e0800251010620847c080090502ca888016080158f05b41c8012081e99b00016881ce59be6c006008051170041f4800e0690e0000c081a75b001648801c08002cf0bd09080020801ac90009f4801c085d445000054801a08000b303496080d608013af09bf1c817a08002d7dc7940806c0efb6800020f01cc001805156c00100a242c013864c2cc00260da278001e08050fb01fd24804608004c102be30810201e60c000e11df70004217cdbc000c08b7b8100008c803408059e9000bc4803c055554001a081546d000bc0803c096a4800cc,
  0x80007f035640800e08007e12388bc805208002a1019980801a241724019008005cf006504806211e6d800d2080279b002f14802e080154911d91880148d3d400040081eafd000240827c0902e8031408046cf001520801607c8b400060800b11009d08802a08003730099248008641d4c00dc6cdbe4000e0805c890062508006080510d0026fc80660821b75000c28800c08262c1000bc0807204157c000608289990006d0800401e37800600807cf7000c78806c0800449003a50801e02573400200805afd00133c8010080036d05d534805a080074f720060805a0e5ac400ea633f18003829367800de08084950003bc801c0fe484003c08002dd065d24825863f54c04a06b3bc4001c10a9ac000c0801993000b348014227bcc0004841cd400141095f4007e08000bf0800509046679004208016931ce2ec8058023ff4005c03661400ac0360b4001a,
  0x483b800036080b7f50005fc8082cc7650004e0800329009204800e08000a329a5a880601097f80160080008308001df079b19025a1cad94003008054c502203c804208029c30ae7c08016080824f00021c804a081d50f00038080360800b150026b480fc08097a500035c82700db79c00e4080259300ec1480c608306800163c126c000c08011d704ff2c802c73460c00160801ec70113a080144651b800040809c2f001c508012026fc4000c251ba400900800a39003b7c800208004a308004c70037f100b801eea0006c08000a7080035f03ae49001e05b0bc00243a4eec005a0882e5300009081260801945003bdc8186081c52900079881be03c92c001834211c006a08099170004c88042083463d00063c804a43cd200006028a2400220802a5f01a0d080363f16a40006138ca800860801d950092e4805201aef8005a08019db12f57c80b00810b7d004024800c946ec4011e,
  0xcfe400004865d9f00114080004704bd68804208010f30036548026087308000c2abc600018460150009c08008150129c8805408007370bb130800c0800869002cd8812a02151c011a0803599000c30818608002d701cc14803206f7c0007c0365e804100800eef008df880b41e0c40006440b1c8000e080860f007604801e080011507106080044e1818001a08001a30b620c802208e4a9700006080200867a0007204fe8c007814b60c0040082e5e90006248044080340100c74c80364a1aa8004c0803d6f045600803637e24c009c01a16c018e0449c00180ca57c0013c38e158001408000a3080031d02dce1005e0864a59000054806c080501d0059c48072081675d0008b8826a0800a57003abc807e591558007208001e7160f74802017ce54006008092ab00053c80180800b51001b0480a60801025007f0880540800eb70026d0803608000a30c1e0c8032,
  0xc677a000180387f0051e64825c00060b7c6800280dfe180068083e69500051880040801fb5088800800629457c00200801a35002a94805828899c002aa0e8d00012028524002c2cd9bc00a62d2c58011a08132eb001a04805c4d86dc0028080ae0500015c807806e664000c0a146c00380800b5700611c803a028a40002408002691ee47880180800b9b002ec88014092d21d000020800c3b8738008a05329c002a080027708005950074e1002a0634cc007628000059ce3a0801808022b709b9d08036061aac00062dec58000e091b7b1000034800a08002cf008fb8812c94da30016a0e261c0246396d3001c0080dbad000e108044080319f004fe882460875853000064805a0800d3f01b5f8801c4788f0002a73f6a400260806427025010807008004936a2cf0808a08001fd01c2248072236c28001a0800a490397cc8052,
  0x8047c300128c80400807d33009f3c80720a72f800060806b5f004dac80060327000068080348b00caf0800a0f08c4000e08010e7003e0081d40220d8001c040aa0003e0c36a40004083385f0006e4803c0800223069bc4808a1fcd1000200205700040a32f90000c0800617002b9880660758ac00380800d2b03af9c8162ce0f98036c08010a300cbe080de0a526c001c080123100327c803608001993f5a00806606c6cc00182754e40042080055700e280804e082e5790000fc81be080f68900044880720c90d4006c081405d000244808e0801d8901b09080b60802f8304ad4c8006060bf8001c0801843000c6080d80801ead00c33080180486000006080fc650002dc8024080006557c6b4804a08087b3000218804008014b1007a28802a03ff840018082aedd0000fc805408000b5066e34809074da8c0042b17638000c05325000da0800833018ebc802e,
  0x86f39500018080ae0806bff0139bc80a4083ed4700007c802808a145300009c8012155dd8000e0351f40004b74f14001a0801f7b0023908028dc704000500810f7300152080103fb1000030080bd9d000360800e0bbe7402440805209008184834814eddc010e0543f0015c08005fb0047b88008081a80d0003f880600533980024080016f01f1808036080b465000644801008024c5004e84802004e3ec003c85f01c008a937628001e0802485007b348012c0dd180064080003d08001cd337e010002cb843c000408001190fea0c801808024fb00a31480023e9a40002808023b1026f70800c04fea8009c080b3930007e080387f38d00130029070003205f4dc005a08568e5000238811e0748a403bc080ec510055b4832408001bb08003b3010c6d001c1c6a640002600000276f9c4c0c608001d308007b500ba65001608015c50093d8804e080a98700471c806008df7a70000248038,
  0x800577360c30800603f3b40018058134005c08003010067048046080087108af9080a80455a001640c78b800ac08000a325ddc082100b8da000203376600004080016102f178802408003b9254c7080207348900052cac13404d4081a533000384803e1bf8f8000c100d30003a08020e31615bc800c08005a700327c801808001cf53a1a48038088b8c000a0b43f0006208000a30931948024055e1c0018029ccc0084080399b043144800608009f500bae080160810f750049ec8062080091d00aa5080ca01b8f4003208104ad000238809c0800761005240800a085daab00015c800e0880cad0001708024080224b0044f8802411b280026a080019108006f100fe1503ae08000f1080061f0256d101800800a630022708004084cf6f0000a880420aece4000e02d5f8000aa34b14000824e744005208341f30000608030080001d106f8080680477d0000a02a4bc010e,
  0x8e147500007c80420800581004160800408017e10138188066080006505b5cc80f8020f2c01ec3d7084054008005b30073f4803a0805189001b908014081646b000d78800a071d9c000208004eb0c15d0801c080f44b001f08800204fc24002449a58400180800083092f8c80042db73c00740800425055fe48010d0148400b608071210139a08100081733300042080242af67800060392c4001eae28b00090084c7d50000308074080368b028a78808a02a11c0022032c1000204936f000120dec040064080007f10ead480245ed1b4020ad17888002a20b74c060e088d00b00003880c60800b2d00959c80120801915002908803402c2e0004e080013d0ae654803208025310014e08040080004f08001010a4521008408f8819000018802c0806305011600800c08562cd0000c8805a229ebc002a0793a0005a0805b010077cc808a0803fad0167d880220815ea7000b348012,
  0x8052c3000dc8800c0800065035e2080243a86a8000836dd48011e0800b2300141c8134080472900199c810208aa9950000a083240210c80060080329f0022d880342ac9f00012080366b001284806c08033cb000c0c801e080141b0054a8800c1c21e0000c08057470287e8802a0f60b4001408002f908003c7008c6d00368ad76000423200d400e427e014002a6975400004080235104eac880840800779053d9080840812af90001388026bf28a40094080067f044c94801808001191bf054803c0805f270007d4814c08032c903bb94806007ee8c002208006410805b0820608019cf010d1483fc77fa7c004e955330004e08291470004cc804c08191d70002dc804e080080f002280800610002ef00cc54803208085ff00f8508088080006d19200080ba0813a3f00012c8054081bc610011ac80d8080071f0b87f48002100003b4ae810800c08030d7000638803a0822fb1000f6c80561799c801361de11c0014,
  0x802bf3028158801808001e707b6a8802c0a363000340817b850015d88062080acf100a4fc801208000bf08001c10704e1002857bf700012080134f06dcd4802c4636fc00940bb224000c08006c502d054801a082411b0003a0800609d84400129515b000d20800685049d748030081a083000e9c802a079d080052080025701a154813e08296805ee080127908109c800e2ba50000467b099c009c1cd52c011a01efa801b608028c002a0808c0b006e88802008000e52754b880180800a130125f8800ccc52400048080144500a9d0802a15dcac000a08015bb13e2b8800808001eb09fbd8804608000c708005c9026bbd00260800e7d001360803c043b9800120832353000674806408014d5005e1480fe5d748001cc1810f80074080122308ad00802408017410350f880300812943000388800c2cee40006c5b359800483676d80024080b119009a1080720802141001384803a,
  0x6bce30001208068ef00055c803408023bf020a54805a080ad530012f080080469c00058081c4a5000690801e208d34000c08000c108001b10206c5001e08002ab005b8080480ad1f0001aa2ce5c002808005770b115c80aa5256e80052317a9c075802bc9c004e0aa66800040838641000060801a0fbcd4007615cf000014080135d000db8802a152a5c0016080076d0d60c8805a02460c000c01d01c001e0802383045bd080240345a8007a082865d0003dc808e14cce80030080018500e2388002a4dc44007604e678001408011c30b9680802a19b9440010098904000208043bd00fd188096125f8c001c08000590912e4800202e2a000280aa9d0001e0813c0d003954800c08051f500093c816e05d660019a080370100085c81fc3086c4012e0808e7f001b58817e06e43c0206080430704b7d0812608206350008bc8046,
  0x800d87007628803c080fff100175080040800049bf749880d408006fd883880802a100fe4001e1b6d70007e080125f00151c80420810e8f0040d0800408415d90000a8826c0807b9b000250801e081a33b00031c806a3b838000aa23c5ac00240807eb9000d0c801e068f3800720802fed06e8b4803c0802a2f00536c801c09ab24001404796c00060800c9d005720802e08002ab011064802408000fb080037107182d005a0800fef00205880149683e0001261945c00181f3e8c004608338170001808006080006b082ecc830e0800cb501b2d880042dc390071a06b04c00424258680020081b647001f1880302688c800461f245c000e04fbb0001e0803c530080ec801e0243e8003008026d501731880160800eef00b8bc801a09e70800480800bfb054268800a59856c001862df0c0024080001d1031dc8002080103f13aa08806003d898006603742400ae,
  0x8013ff0322088090084ca801ca08007f7006b9c80120800049080028d0b79810028080016108001c115da11009808002dd074000800c0225b8000440a4600038ae61f000280800959025b60809e04795c0058058674002a0bfb2000020823b2d00014c809408001f30255cc8012080005308002650a8ed102fa03bae40186080002508000c53163510020080f88d000110804208a052b00008c80b408007b5024b6c80e8080047f4755e480de081219300040881d40800a4900b7308012026dcc000209386800424f5fbc007205bee000060812a63000afc803614f408001608003e501dab480c202dff8002a080206301025c80840d7f74003c083c12100046480163e5608002608005ab003454801c080b11f001a04801e10000430800097036769008603cc8c006c067754022608094b500118881926d140c0056081afa7000f28805406fad0005a0f60640012080d17d006bd8800a12fcfc003e,
  0x8009c7003a90803432edb80036966ccc0020048814006c080707500230c8082080a475009cc08146204fbc003003bbcc003a1ed020000e07954c003606c71800480800823ae37d880300e5688006a08001cd06630c8056186e3800c64e0ddc001016817402ae21e4e00378292c7000e208007db03c114800e0800581177bb0806008018eb0010d080400821dbb000570800e0801b050030a4803c06e284000a9d120800120b070c003e0b3b48002e080110b00161480600817c5d0000e48026080017500b6e080280808ad100c4b0801e0801051039714803e91fa18003c08004430b08a081020800e8f198c2c80483547fc005e08000590e44b080fc080009508b3f881b00801a4d00097883624d363c0006080076d11df0880c4080035f36a560806e07f2ec00220800101080016f171481001a080063d0b8c7c801608059f50043e0804e080cae50006548096,
  0x2bb40000780a62c9d0000108016084e26500003c800808155b90000ec80340800b1b00693c803c5fcae4002a5b82a000084c80b000460f387c00502a3424003c080108500de948030080cef50036ac807886134c00060302300514084a549000108809c080014bd6713083e0081077d005990806a080010711181c8006083910005001b6d000281fef600006080044f00407480020804adb028e50807608024f5002f1c800e081878d001ef880064d425c00163d62f00080086650002a08099cb00127c80340802ce1003024804a08000f1074600802808018c1000990803c08001eb01414880240d3cb00014575b18004008002f901b798802419740000c20b7b2c0028289df4010e0800269434190858e0fec0400cc080517100171c80360800a396d54b0800e08000e303086c80065ff7c80010d17708001468bb80003608001f300f8ec8072,
  0xab32405180800595014fe4818010a5b4003411de4c001808029d700225c804e09090030000488044bc9440005a0802e9d003d7c80301898b4000a080cb090012d8807e080d3150001d4801e080055d0080a08060421da00014080035f007aa88016080157d0d37648060080dee300093c804a08149530002d8804c0800b6f087c6080603bb920005a080056500324c807204ff9800c8600cc8002aba6ddc000a10d9700032080644f0100cc80280803e2f000b04800808be27900007480a008001f30764ac807a0815601000578803c02f620001cd03b78000c08000c50b71b081040802e0705c0f880162b8c54004208000658800088084080804b001ef08012186e94007a081799b001dd8801808037c90135e8804617f0dc00ec0479b401603f666c0708dde854003e080575f001448800a08286eb0001ec80366c5748002a0800e270142bc803001d6c40032,
  0x807c31000f9080320800281041b94802403c52c019c08093a70013748294079c5c02825a70e0004412b6c8000a080138b096834801205a7e0002c0366b8001c97ee1000087f0600003604fd1400660865693000038807e0800b7b0024a4801e08004b1068470802a041efc001c0c7524009e0fd918000601e164007c094504500000c801408024cd0010ac80040803c35005dcc825e0800617093bb8810a08002b30224ec81120be920012202c2ac00dc080060d0c64ec808c3b21cc02163a5460011a0800161011c0c80060800eb102e220800a0796bc0018080396b0045cc80c808074e101733c804224cae8005a0f5c6c00160e8b18000802726800220f1a1c002466f24c000c080cb3500183c8084843624001e0800047080048105fd310024080016102c26880ae0538ec0036c328200104b569280016,
  0x1839f80204108010049e01e25400663745e800120802867000e5480826dbba000f6080079d08b5e480de0800e5d1a1dc8800e2214dc0054513604003c0800d79001cc4803408036f70007bc80120802ccb001b90807221981c00020a67c0700000880543d792000849d2c68000a0312cc000e080786d00068880121d88ec002a08e7afd000010806409fdaa9000018802c080041b421bd080102cfaf00036080004f08001fd04203d016e0801d41005e0880e40800eb9071d608260080394d001ae0816c0800af32b8d988012be3bb4001a0800dd3001ab0801e0807183001cb480182431c403cc0806713014594807c0756b400540801b4107ae5c80263f6b00000c1d76e800120800ed15cc2f4802808000970b8f7480300fefdc003608008e9002fb8804e08148af001464802a0800c77008f88800212bfa4005408028d50026e4801e0800287023cb08018080136700a2208118,
  0x2a8d00032aa3fb401181157f4017c74984c00360800209112208804c0800029080004313d82100cc0eaf180008020af8003a0805df100066c8020080683b00896c8012100002fcd0a6080280800be91408b0802408010c103d2d8801a032a8c00b8d0cecc00ea5de8b0002a080092f31db5c80180897b4009e08145bd000f70800c080016f010178806008003970309588084080136d0010f0864608000a735897480380806c1900197c801016605c00320800e4b001f9080707715d000840f4788006e0800ed500147480420801c190012e8800a09755400320814bb100023080de08016bd00412c801c188274001e080008b78960080120802051009a4480920800cfb50f97880420807f3900814c8034080134908502c8078081eaf70004d48026171b50000a0cffe4003608009778d657080740800f6b065ab8805e175eb40006082deff0005a0805c0804b49009028800608019ed0021bc8042,
  0x9c19bc0066185b0800060dc014000c080035b5320a4806c0800035233dcc801e080055701a6d0800e0801c27079b7c81187f2c84001e080da80008080468b01c6b880b40a1e10000a46836c0038420e8402988994fc041a0baa0800321dd794002a096420f000010806c080af57003c88804e1dd88c00582cdd5c000e08001390800191042f710076080009508008c30205bd002004355c003c08000c102a08c80100fbc4c001a080fcc5000818802e082216b000294806e033fe000c008004930800551006321001e124c6c001c0a73dc001e06d4700072080019100c00c80380824d070001cc80c001fa14008a569ca8003c080298700479080400800833378b708072082f357000174805c08296bd00017c801608003050259c8813804b49800502a1a78002e0802335000924800206c3e800520a2225100000c800e032af804fc72b9a00018,
  0x267ee4008e08059e9005c588044104bf0002a08000b30284ec80482643ec003408000d3080025f13a3dd006e0800d79293fa881500805e57008db8817a1918ac006404541400980808e910120ac801c06107400540e109c001208003591b7a88801e08005650ab4148036033c9000080408a0006c5dcfc800de080368b000b8481905116a4012e0819b2f000170808a35550400dc08011e7050004804408063ef000a3c80162ebed0006208001c1015cd4809419eb04004805355c00a20800bb9002af080a2093f4a100000c83a2084498300004880245b89c0000e08005bf11ddc480060807663000938801808053450042e8804c03b1f000020800e3b0068e480120801345013948800a02081400021c8230003408099ad000c4880320804ac5001834802e08004a34887a882a20800a6703341c80b40bdf613000004812008033eb00102480f63927d0010e0a5f1c0040,
  0x81a0ad00018c8096072a68000e0bef117000004807608003a9082aa0815ea1e74401c208006a3012f2080660801d4b0c8be482380800ac102e284801e0522d800623cc62c00280808495016074800e1f5e08004c13d46000141f53b8002e08018d10121a48018085b5ad0002dc80b40661bc0110085afc0028080280d0788ac82820800065110e5080020800d010035248046067680002c0802fcf00113880d83929d80054dbdf100022033aec00060800e71019080808633e1c4002a06abe000400800d21029760801a081340500355481800800bcf533fbc82501af52c01ac1193cc000c2340ec001c08021730038ac8024085737900006c801ad37a980064221fa0003651c81c00502084a4009c2dc22402920939fe700001881082164f80048085927b0001c8801a080016f3519ac8052043500003208abed50000748114,
  0x3e1a80042082c5a50001a4805a0837fdf0003c0801205043c002a023c580048202d880326080377f03186482fe6fbaf001f20b3acc000808011c5007d8c801608626ed00003080060800acf003c54802c08c1f1f00002c807008002510091a480060803a8700870080140800b5d001a68801e2d0fdc005e8f77e0005408009770131e88024a9cb9000320da6b4000a080008308001b7281ef900560800dfd037294800401a5bc00120804109002520806208000a7080037107b9bd01740800407007bc482e0080006d0c68dc800608070ab001a88801a082e273000154800c6cc61c0096080019904a5f080e201d69400b6083140f000280804608003d10041dc800208bdb11000070800cddbfe8000603c154007608015830380a080660800511284de480262bce280054086c6000a80818abb000b9081680800fe91c8e00804008002330cd680803c080b0e1007908805012ed8801480465180042,
  0x952cd4000e7ac75000040808ce30003188042037b840012032ac0004201ff8c000208044bd000cf8803408025cf0e81d080120800233015e64803226027800168186dc000637ce300078080080f280920800e701d140070080036d00d0bc8018080279d095a5480ec0801807012364803a144f78005608ffdf100003480460873d7b000030840a0803ebf01c4b484021759780046080033500fd8c8042080006b1bb41880060832b69000384802609afb790000108010085c3a10000908014084e63500009880040802303001ce0802c084de19000058803c64aed000062a154c0024080cbdd000e6c80060800869366910806408005ad07168880147a378000400802e93017a00801e0ad20db00000c8018080161300359480240800dc73070bc806008001e700765c800e08051a3002ff0809c080a129000208804e08000110d809480880800dc90581ac800608868000781cd8b0007a01d21c0052,
  0x8017f5000a4c801806dcac00481eb794004e01a3a8004c080cb5900228080320800fb500401c801008005bfa46184800e02546000162bcbcc003e1e6bd8000c081ed15001160803c08007bb071ed880a0089bf8024c080238f0008d085461639a4000c080b13100575480321d5d18003002fde8005a0c92731000004800a082b87100012080202d67a0004e080dc3100419c801c6e89bc00080813e650016848034080008978fd5c805a080258d0097e080140801d9f01065880360425d4002405f5b4004e0396280100188b3800427578e4001e0800053080007f0df549002a08000f1016fd4800c08077030019bc8014032aec0076899e6800080800a3d102d188022080070909e874804a080025920dc4080420800295016c34831e08000ef726e0080c60803ee7000ba4823408174eb00037483665f98c00060081e107000280808a08021a100311c8034026994003c,
  0x71228005290462c076206d3b000020802363031364802810f3bc000e027d400016b5cd04003c08307f1000294800808121b100121c80160808a4f006360800808002a1b56550806001c8d000288f3dc000ce08013eb0c32e48138080029579996c8096085e680058057dc80012050ea4003808026c3002c5c802808b46400320807d530003b0807c7d1168000608023c500465c800e053830003c0783f800ca049b24000c03cbc4001e0804091001890803c089cb23000018801e1c641c004208004c718e8c88014080009d0af610802206d854004e02eb3001800800617002bb0824e08002090379fc801008028970abb9480fc080023b01e06c821c5326bc02400821d7900147c803c080c99700159c80180a191c000208421f10000388036086b6c0006384740004c4bcdc8002603718400540ba6340060,
  0x45bf4000064359cc0032080006d029b30805808de9df0000608002c51df40126065a7000d2590a8c0102c2dad80322080138102d7a4801272bac0006c0800779007e18817609cd54004c13bc6c0026080454901b6288088080394d06ecb88024080006502ae408048112530000808003f1088720800c0a1b8bb000008802a084af4100007480a6080060d024108807806763800147bbab000ac08000fb080052f0283c900485cfdd801280811aef000a7880eab90cd4012a037a7001a0ce7dd000720815623002a148184080013d3cb52cc05a080474d038c7080840c41b80026036b3c00ac080dc9f0002ac81344b19b400047eca74004433f4e40016080026b02acc0800e0c334c000c0814db30008d480188c9a1c001e08395d70004a0811812ef70003c0802485007998801a0f9704002201cb0000061a28cc006e,
  0x4291440002080315d0008c08022080006b080010f03be8d00081b960400582800003653114c01806d3ec00142701940024080023900ba7c80189cb674001c080022d00cdec803e35a8a8036c08000df04a56080c0080b1f500052080940802c39009a388014080247d002e90800cd4d748004c8885a0000e080005903038c807008069e300255c8018035e8c000e08131290001a8800a08006df1d9cf480080804423039b0c8226080044905f5c8800224c83c00b20802b27012fc08020033d000046080f74f00321c804e080332b000f7880140800a81001e50801c17c38804560801df500ff0c8264025cec00620801bc5147740801e18d32400d808269d10003a48006072bc8000a10efb4002074132c000c088683900001c800438bb9c001e9d1238002408000a3363270804a02ef6c004805cfe4008a04c26800720cdf6c00fa0800209015b4080c0,
  0x8000c1259860800e2b1fb400060805b01000a788058080f6cb0001f8801e832824007408004633b85dc802202a660000c56a108005aa50f3c00263bb298007886c70800b40b0b10001008027b301cad08068080e0e30041c080d215f434006402b89c006e38d2780180ce6bb800e2058c44001a1c328000d0344460003c08fff290000188042209cdc00420e232003b60802e9700167c802e0804955012408802a08368ed000054801a01e7f0003c0bca08006607e964008202f41800200806f7d002b88807008007cd010c6880560801c81000ba481240800a8155b21c806e21da78006408000a717db1080c828fd80002808002773e9f1080080808d3700122080940800373962e088086080025f00e0e4802404734400cc08001e7025124802e6174f0005a081a1970000cc829425dd6c02fa0800955007da0804e,
  0x801525005c70803c01d7a8003802ac38001c05e59000ba08004550c7e3c80920800a617b270880701ddbb800b0483a4801da09173c00de907dc8020e78e40c0018027b94001e08001f73042c0801e0ae324006c08029a7000f6c80560804a23019a8080163ca62c0020080013908001c1042fc5001cd41f0c002c080008905440480dc0801931011c1c81d62859e0003c080664d0169a881026bddb400640802ea300138c81140800b7b3a28048036083df690002b8802408001fd04e60080e0080177b1415c0801608002dd00b4248102080327500b0d080328303bc001008002ef0178bc802c08451ed0004dc821401af4c01b20833cef000458802208002f90ffdbc80425bd220003c03cdf800024fdc9c004613ec78000c531b400020197180003a27a2fc002408580090000cc8074080121d42266c841a0815d1b000428828008032c9005da88024,
  0x80040700909c8062604358004801d3080028b4ee98002a0800e4b036ef480620800449745c70808ac841fc004c080419302070c8038123e3c001608001eb08003c700f649005a080353b0232d4800808013f300be3c801208000c1b067a08036080adf5001d54800c32117c000a0802ea50b0a4880360875a3900002481500e10cc005608b6f00322073fd400ce8025b00024080147102b928809a0800de50016a48056236278025c080024b46911081e208070bb00085c806408481a500003c800c1a8fd400080801d8900d12480460800a13075d50803e29774c00425a16700042080bdeb00192480362b006000100830289000180806e31a6cc00060809f95001018800a0c95f4002a08000830800133038551002008001cd05641080364f9c94009a98a8d0003805c72001f60454d4003c430fbc003e05360000a805e3d000041000029bd5e68803c,
  0x95263b00000c81644846640054080064d05b09480f6438a5800100800dbd00b1a8801863eb0800260478dc064808036350021d480e408005f342b2348010489bdc003c06716400080801d9f00190c803cac054c00460800e5d0053288006ae111c004808011f5001194801408007e1009d94803408000178a2f7c8012080463300b298808408007cf01107080380814f450006a0800a08052eb0162cc8006080018d0bb140801a082604b000d348016100009d142f20802a07a33400a8567864000c0ec55c003c080161b042c6c806e36dcd0001c0284b801dcb565e004620803cb501219c800408048130013bc80380722cc0022080ee0001e0800a3948feac80380800da30af8d4809a0800251125400803808001334a0150800a080006b099e94802a0a4988001201a61c00f8080035f016e4c808807332c002408005e70369fc802a08aa6800260d81e40028,
  0x8d8c8005e080052f005a0c800629c970002408015830560588050426248001e08023c90b61f4801849d614003656ab90001e0800a7f16c94c806608002391eb5588060080095f034c8880363fc30400061dc95000540800a670275f880761395cc00d20c8058020a0807151012414820611cbd800c0869d98004e01f4840042080cd150020c8802a4d06840018080c5d7000224809c03963400300804609004d2c802a08012af2636f88028108fd802300801a2f01d6c88028080004f075a0880320800db703adcc804608027c5001248801e080219700d1c480023201e8004671007c010a0802d9d093ea880460803a0301356c8098099b74b000014808e04c9e00014141c08000a0a9f7df00000c8008081b77500015480901fb0ac002e51d3080014080002509bc3080342524f8002a7d53a400b4098840d00000c80140800cc70ce69c8040,
  0x4d24dc000e082d5990001c0800a07e7ec001408005cb04c00c802a06ca70005208000a7080017501563d00bc2ebdb4004002f5a4005008002f5080049301799d0012083cadf000070803aa9608c006c84a3ec0090309d5c00020800827008560800a03d76400140801d63002854802e4b7f080090b56638060eb8b7ac001008039830267b4803003225c002c08246550007348028473874008ab4483000cc08005151391e8805a91032c0008494d0400a802a184003a080009d13e0f0801e10cb6c002a080014b7fd0a080200801a890054208046124a34002a080011908001cd01dd01002604bdf4001c01d6dc002c36b5e400d203bf80001e01d99c003a0800dc9021870801a74effc001e089155b000020800cb232e80070080002f08003370b92c9015c08060d900195086cc08008db00ccd8803c0800cfb2927a0812008435730001208014,
  0x800029202e48805045d9b80030b567480016080493d00189c8020080178d002b3c806408005ab886be4801a08529f70000d0804098fcd000660800fad022374826a8ae190016a08437ed0004dc840e0800b1100bc808060028fc00024080094f87f008800608010253622ac809a080042d003ca880180814a1d0015d88032531be400042bc3ec0030080a29b00d76480660801459005070802a3f2acc00442c438c0042080001d1905708088104d000006080038f0d3eb4800c0803daf00039c80b64197b0007608019a300354c8212a37f600048022c3000180332e00018c932500030305e30000a08005b3008b74802c482be4007c08006533e0a3c809008000b3048bc480f608005990060608024081381f0005888008887078009c925f100016088a7c00e60593a800484cfb880210bb78a8050408015650012a0803a17e7f40048,
  0x800517051ae080020ff5840016022d70019a0808d0d011474808a0800b7b029fc8804c095e5000140f7bc80048d3f838019c0235200260080ce0b000820835a08001af030fdc80fc0243c400e80ae23400120800035080003b3fad4100120546fc001808000676b39f48006080076d00246080660805c3301b7ec8030080050b0129b4806e01bcb8001e082f443000094800c07d10400de0800b6504d51880ac0806b9f015a50802629b56400105f28fc002a0800e71007cb0803c081014b0001688014080ed11000730802a2371e400b2080087103c708822a08005d52a0e8c820208002e7051f00807a08c2ea500001480cc080d4270007fc8394b4f1a400847dc55c0056080099b0038a8807e1d341c000408016d313ded48032080358f058af0801e080d9eb001cc48034080326b00198c80a208097d30007c880080813fdb000208801608008ef478f5c802008162a3002af480544710d40016,
  0x8201ad00012c80180800a57013aac800e0801a690011f0801e1b5b7c0078146d94030c08035bf0018f480f60a8ee000060b494c0076080534701bf18801e5cafb400067ab1a000383ae8f0001619a4cc007e080dc99002178804a081f9070000d4801c0340bc001e08008691bef4080360656c4009234229000780801b4f001cc080b41bbae800400804723001ff880cc08000e9158ac0800c080030505c508803607fb3c007e07e54000200800c9103ab80800630308c00b801d6ac00bc08007610068248096080051101a86081060807f8d000504803c080efad00024c80260801f010047908054429c8802b808001cd02a698819008000491cedc8801206fd5c000e08049030420f8814808005290224e88086081f4c90001fc818a0800907003af880360800dd300105c805605411000cc0810f690013e8801c081080500348080980803c2902dc50802e08048e5000cfc802a,
  0x801223066270821c0800a1f1276c8816e08b156b00009c80440807d7700c694808a108c40005277cae40062080b4f70070a8809a080006124a0d4824c101c3401980802f8100e8bc804a652c880012046d6c003a5c0490000e0bbdbf3000004801223a47000420fab5c00844f782400342531dc00840351540050086b5f70000a4805ead4d38002c0b114000d008106000081172b000244705d8001e080013302c8c480241376bc025c0802239014acc80cc0807baf0011dc80cc08000b50546e4803e0800a81002360824401def80164080040f029770810608118fd000e1c8042080038bcf2400800208670c30000dc8012727c88001608004b100558c80b608400bb00044080460800517003fe48062be2490004e0800419006404802a7be8000016040f8c001a083365b0002e080240779a8007233b4c40466035a180006,
  0x80833f002970801e080c24b00063c804827bdb4007402e0f4004608001612f4270803640533c013e0fd6f8014c0800773b910b085c808007f70044a080142fcb48003c04c0c0002e080122b02f5448008086c3d30000c4800a080d20d00024080027776bc0046080003b4b87f0803608010c1020c1c8042080107b0030c0806208003f100860c80b4080281f0490f4800c08011d7002a44801c96fb64001e148f08004208075d100063c805617351800de4a3a7c012a08004a90075a8808408020c5004bc0808c0a6aa800240e82e000f4084ad2f0000d880f202500c00d20800c835fa8308366080159102cad4810e07dcc8004e0970fdb00001c803a041a7800360d58c4003008002e307c55480148522fc001c01d31c001208005b316b6788024080046900b6a080325262f400a8bcec940030080016fb6ffbc8064080027704d274802005c8c4006a,
  0x800bb90015cc82a6080014b08005bf01f48900425b9ee40014085374f0002d4805a031e6800781e2ea80022080059300609c801402c60c006a0802309024678803c08115f900015080183045c0001e0800ec35d3a14800e02ca68004e08030fd0019dc80344db404000208000c7039860803a197eec00620802dc7008c78804008000830fffa8806808204cb0005d880604450b8029a0800e090ae39486c00807027012ac48006080030101df78801008019491135c880440802ce1001850802e0804ed1035ff4808a080004908001151824c10002042dcc003c0805aef0047ec80362dfdb8002808018f5080aa8801e2878a4003808002ab07b89c800a080009d1909f880060802b3d0006cc80084e806c00220800e2f08023880b40800d3f008a00800c08035710127f88006080a9eb0027248018085bae700006c801204bbe8003c080b5bb0009f08030028410001e9bae4c000e0800397128ea880720802db300160c8022,
  0x1d112c000808002a1019f24816c07e3fc035a0802beb002df0807a01bb5401d40806c590002448198333b9c0052080060d0096008002043c0c00282a134400240a8c0c000e08015c10df508801e3cbc3c009c08031030281b480220800c950ac1d08084451b7800fe08016130183f480c4080006b446eec809216e86002440859bf3000078800e0807b0100065c802e08070910023a0807208002230424bc80243000003830b1c804808001f30080f4800603b56800201aa0b80046cf266401260aa40000ea08065a1005694820c0806bff001c948058d7805c00320801dd701db0080727862e40058080179f0026c4805608e7ad30000408016c123fc01203450cc000e080265300ed8880b408011d1008990804e06b4f4007008478c01c401af9c02b8028dfc000405f10c009c08003cb0205bc80de0841b01000060802646e0ec0028,
  0xb8ebb4001244291000660451040196aa6c28003808017f5005d68800a082c10b0000cc80060767280020908bd8002e080ebb10001d480181f59240008080038b0d39b480460f6ea000540804289001848806c6880200026084a72f0003ac80a208004c1225e9080b2b9a5dc00020802a2f00c608806a0800971035a9c807808003f10b337c805a01f650002a08c2b6f00003c819e08000133eeda080a4b05bb80006086b1b3000044833a0be5780026080e615001564802a0800943001a688012081f97b0001948046083febf000048803263d78c009c7ca74c01f8889e1c01500803e6300281c80041cbb34001e081a07b0004c880600ad6e800a4039a70002208018550039b4807a080107b16080880066e774c0028203d0c006c0a41fc00ce59c27800d656d42c000c084df5100029480120b2e600002080075586dfbc8028,
  0x2ef1a0000e58972c00160802947012c7880446aa5700042122624001c0b7324000c080207d129804801201a3e800240da370002a4e701400300800ed1014934803208010fd001c78806a18600c00308460240012080011b05cb20810e080219503f9e4848201c7c0003ac731f40056026c60000608058df000d9c814e0c880801aa080017500c78c8146b644780046a3e6fc00140800af3174d6480520860b1d0000c0806e17795c002408d494005410fe34001e080fc9b000fb8803a0ae024003c086af7f00003c8018072dd4001ed44f60002c0ae0cc1000008803605ee44003c0a66b4001c08006fd002f1c80180800607d9caf480360592b00092706cf4004c0801223002ea4805405a8f400148693e401b40801bf702f9048026080743f0003d0814a08004ff485bb48334082fc9b0005f481d0,
  0x82b72f00021c801e0aa0a0003208000f10c22cc80dc089a6c004e080968f000798807a19e394003008517c9000034801608049df00c828846e01e894006208003df006a8881a401da40011a080159b001c9480a6050640017616deac005a08018b900f6a080180815eb7000d108010080052f5871f0806c0813d83000be8801208002d757687c80660868e130000d8802608b484002803d89c003c05a294002a6e60a0002a04f67400120800071080008302c689003c085b30d00003080309406b0003212f37c0030080033db00a7480421a3168001e033ba404a455a57c029a0804a45000790806a080136734d64c80066b6610004a7b503c0024080b52d00085c82700289f40028a551b400b0b368fc002807a454003208035a10022108034080075104ccc88006080019902262c801e19dee0002a08007b54adf6c801e08000a703f7508018,
  0x800ddb005e8c846203d308015090571801a4bbebd0001439a0a8001c08f46e700003080145c2f4800040477000012080080fdaf034802608002690272b080360ba77c005a078c10001008014b703c15080320828c690003a48016598440002c086f0e90000f880540800a6107edc080040801a7b001f088012081b7c100201c802c8f2954006a080181d227658803e40c5ac0198203bcc00ea26a208054002b32801a40593e00040080078b024660801e080070941151c800cd2c8ac00c6082740003c080802300955880020343940004083e46b000084805612d6f00010080003508000e921c871001806c3c000382981f000040802ba5000fd8802408006552b45808018080042d0080d0806c0800f67001b4880080809881008f488034080028300c90080060818fb900204c806e0899d5500003880ca080062b23625c805408097c3005b1480140801d09072a6c804c,
  0x8008db115a2480180800b03017a648024084630d0000a4804208021dd000e60801609e5a4006c0b09dc0078080d9a50001a4802608002330095e0804c08017bf0dacb880cc0d1e5000060809feb00593480120801b25002b80801a05ec1c000a08000c502a1f8803608053f5000d4480081290bc0094bc7684001408018d900092c802e14f490003c080f0cb002e98803808009ad01542883f4080024b0426c081ce9a1934027208025d90008c0803a0a6c55700000c80320471e80016081878d0003fc80020805dc7000608807e08014b1002d7c80a04b32ac00b005919401024cf028002a7b707c002e0800d014088288048080644301a058800209598c004e08001a3084a18801e2a75d40052080048b013cf8801a06a70c0004093230d00000c8044080086900fd6c803c08016090011ec80100801f51001b0c8042c7f518007e080006108d234c07a08373c10004188190a8c6a80096,
  0x8050770004a480f61f4aa801ee1f951c00de4e2ba00024083e78006c08080210004c08016dd93ac00200802ec103d79c80821b9030004808007cd43e8408008080045500475080700801633001e3080540801c4b00b718802a6b1f0c002a0800985cffd8080960800eef1662e48002080413b0078b0801c08151ed00013880060800907c9c0e4806e0801ad5005290801e08060df0009d48028080085301a40c8036080122305116880c0080908b001968816457ab7001b6080013d264344800408018b3022eb480027ca81800460baeac002c080562f00032c8042080667d00035080400894e11000030811a0803b9b0103ec806c04029c00560539980064080010108002dd041d3100060800511023ba4803c0800565011ae480a208041930011e882a80e015800c67d521c048006e47c0010085505100006c807202bc38005a09a26b700000c80420800dff002010802a080166901665c80de7b28e00002,
  0x7809d800620632d401ea080006102aed081800e2e90003e080350900072480be08004630800779003439003004c218007a186b8c003601d1e80016083712d0000b480180803445001c2c8038034364001e0829c53000190850e02d9fc0086080175d0052288078080668b01ff78803c4d0ce0000a02cd0c003e0801163001630801c08027b300301880060800101082df4803cc06294003c09ce04005008033d3053d4480c60802717006710806c0801ec50f953881e008000650e6398800a084588d00003c802a08223c300009080b44bb9b80012080002f0800313240c85003c2364b4006e089d60900005080520815bbd001e8480023be17800360808ed30037e4805408016e50f173c800a0f5e80007a0805219000a7c80bec76c5005ae1994cc0016083421d00007880180d8288004a083dc99000074800a098f1000b0cdff3000100800d1f016710800e0800b5d7fd8f48058,
  0x80019104d6148016080024b080034700a5790014080b0870004108016095244003001fb6c008a08004a3071310802a08002ef004fec8098092c9c003408006fb0025d4802c0800d0f01177c803c080a4d100091c802e0801f0f04c9988030080080506d5188014085a781000110808e01d07c003c0805d6d00035480060808f15001b3080200809ce9003a90801c048af800a2080013300bdfc817a0800c0b00276081860803d430196a4808a080025180bc80857c0a91b8004808001390331c880320801d87025a24802408cb503000064801c0803607003b94802cac784c007808007db006724808a0800095043288809a0353c400320800ac100caa080240528280028042e28003e42bd4400420805fc500e818800c08001510a2350800408000ef03b1d8806c795ff000600bd450003208011a1001b7c8036080258d01df0080c40804813000b88808c1125a000540ab2d8001208029f30135c4803407d3040012,
  0x9cff5400c2080340f0042808186080251901526c800408015670031bc802410cecc00121b66000044086c8890000c8803c837700004808f50fb00001080340801b0500bc5880180803577003eb8804808013bb007d28804a5a2cd4001c08a05c700009c809608c6ebf0000908056080c71900851c83de0800e5d04f3d880ae8f307401500903d4100002c8082080327700127880d808037ab00d488803c0803feb01b9c0800e0811da700041c80343cd0d400bc08001b79ae04c80340801b31000b7c801e0800373c298e0800e081523b001ad4801008003fb00567c80146e3d04003a08006d9005058803208010f1229fcc802a08006fb0034d0800a1ef384004e080253d00b3a0807808000e547b9b0802c2ce148003c0802ee706c5e080b2765f8406f205988800ba03135401140810123000104802202ecf8006008007db15970880320cc3bc000c08008ef016d7480341844c400240437c40044,
  0x8003a121b1888064080191507fc808080035a8001602304c001dc3633c8044e08004a92305d4803208098050059f8806c0800e3b083b30802808000470529e08078081fee30000f0802c08001613e903880b80805c510011e88038058d78000a0d1e8c00780800869004d6480120871ca7000030802a18f50400563ab3d0000c03f33800100803a51004518800208045f50026d4801208008ad728590819208026b30030ac809006ff4400e2031f3800320803b89015b4480de083f4930001588016c43fbc00140809f53000644800408032a700840c801a08016390389688012080012509a99c801603eda8000608002d717118c802c124c64000408007b50bba64801804992c00c80801acf000df4801c080fb2d0003fc8162be110000ce01f52c0336081731b000178827c085d8a7000200801608000a7a0332c800cbc804400600fa7f4001e08004630267c080a208c9c4003c,
  0x80d32b0049ac801c08019ab0019bc80240800e3b0051b4808a0801145000fd8801e080017b080035900a7ad0030080065500adac8012080e4cd000e58800e202654002e0800d3f078810802a08006f70407f480141d82c4014819545c0294080195b1933ec8002110be8003a0c5de4002487e7e40044a1c104000a08814000080800b6500b9f0802a086c86b00016c802e081aff5000180802a0d59e400a80800949003bdc803208001a38fd418805a081619f000afc8310541d94000c08058c700042c8026080bd950002c0801e1251ac000c33446c017a081be5d000b4880764c4154016a055748000c058360003a04728c002408002590141248002076ca000360814f4d0002b4806a080164f03a7a0803e69b03c00ba0801fd3000a1080de08018c7001f0480e81a9f0400320800bfb6e1ec0807065d4e0001455db28000408002d766c450806607326c000e,
  0x29166c002c03a24c002a08069d3009368804c1e5910000c0803c010060a88042080576103030c80660800b470226c88020041eb800280866f4d0001988006080294700801c8014074a5c006614b658016609003bd000054804a0800fd901d57880ee08220450000b482460800923038d30803e03267400be08465b5000198843e08003d7075ef4800c0fc5ac001e085ba75000048803001bbe8000c0800a1fb0643080ce9c7334003c05be7c004006081c0032082a7c10000688060080305b003b78802a080085909284c8018b745ec000a080008b080009d127f21014008001850a6a208276026234003a086671900024080420ae24c004a0b6308001009fac5d00001880b65915b4005a3af3b8000a078dd40030080020b0a82948006080187f005e9880380803e41007148806c08028bd014120800c087dee5000028803c059e7001f8099e6b5000020820408066c500057881fe,
  0x824fdc003018faec004e02ed28005c1ecbc0003a080017f009c6c80c00800e3503b0c4800ca884cc006619a718000e08003ad004d54807208021e50064e880107f1a78003205e5340022080038f08007c3005ee1001a04a44401c80802d7102fa6482701b8c84004c0e64cc0042081b1cd0001e0800c01da48005608041ef000c7c804216d1c80046086b6ef0000cc804a0803bd700a198802a0802cb7002ddc811808059ff000e4c803208000d30e7310825c01c248011c0800c5f008ae08096040744002a0800305154460800a039b34003e08006b90152f0800a08003c7006954803c080ba55000bc48006080ecc30022688078045e580018020088008c0802cb305df4080840b76d8900000880ba0805e4500152c82be0a5418001008125650001f880ea08059f301c34480aa0805aa3006100800c619ac800220800c11001f5c80360803191000dc8801408004ff0031d0802e,
  0x677cd8000a4fb84c007808001cf08005bf00bae5006c3c2454001e08000fb08004c7015ea10030080157f12978080aa080429700447483180803ebd013a24828803730400ae0263f000940800b1b0019c8808608007f70fe35c801e080c24b0018e0805e081396f000144801e0827ad5000be8804808001eb0a29188084dce4b0005a08002ef38bd94801e0250200066080335f000cfc800608046c70138a8804e17196c004a08005992039488048080025985e2a8800419da00000c0801511034788805a08001912b9a1c80a20801a5104da908042ac8b34003c0800ffd00a41c800c083e60f00012c80120821029000918803c08020ed007740801ea02354003802aa4c0024b0faa4004e0809f3b0004d080340801ddb03013880da0ce163300000481060800e17239e9880bc0800f43001cd0818008333bb000950826a08006c50033f480960f8ed003420800fbb002d3480a00806367000dbc804208182cf000168800c122670001e,
  0x80134f29fd0c8014080e1610002d4800c0806839003fd4809a42c00000540810f7b00037880ce2fb9f4054a022ff802002652c800281289280050080051b004f88802208038c5002b2c802408016a901c41c801e0800b03189570803c62cb68004808f85eb00004880089baf2800524d06dc00f0080006708d3cc801a1caae0004c084ed3d000048801a080a5e9004ccc80462a037800020804aed0018a4800608000670411c880181d3d38004c10b75000481d95200012098424005c08247550007e4805465d8a401540800e270e925c80182ff994015e034e0802320800e5700189c80660c865800140800a8b01cf1080121eca1c001c0b265c01fa08001af0239e08018080033d0134b08072087fdd100001c80d008001851f3c2c808403f18c008a05d930008003d4b00228081ec5f001400804808229c90000d0801208003fd0038cc802a,
  0x73590001e080013991e57c808014083400289e1894006e0805c0b002698805808002f90842b880242fce50007e080022d1214ac807a080ebfd0017608094080015bcf7308805a0800d2d5d0e9481100735d4005a0518f0000c08003f500c958800a090834001427676400d20820dc5000128803002282800f608245390000ac8042b863d8001c08003b9c4af70833c47ecf800620800335043bf48334080616f0004bc805602d620003c09fbf8000a0801e6d0009e48030080006b021ef480240801f0f01326c807e08004cf08a45080543770e8003c29b5f000560c0df4002208002810091e0810e0801ebb000c24800ed9ba2800661494c4001e0802135005260807c080b79100040880601228c8000e08003590078c4802813a91c005a25b43800200cce48005a4eb434005408eb8c00241486c4003a0801f01001530801e,
  0x8003ad01b2c4801e039af80086080279b04f92480c417a2dc000e257db8001c56f580003e321394009c117ca4025208cbd6100006885b2051974001008002abb3cc648054080065b0040a480060800eef0227d08054080085d0baa3880080367b80034342b7000120b97e400360801a7b05fc40806001ba8000301f3fe000200800ffb130f60812071d2600004080a2f7003498808c02e8800034080025701d3e8808a08004b100827480300801391011b5c804e4c606800140800ddb0063e08024080db6b000148809a08082bd002a9c802c0800337629fcc8042080698900cf88800408002e7033d8080300800aab04cfe0805008008dd098a8080121f7fa400be0806c830007e0802a080035f01ea8c801e080002b080003d165b71003c088c3b900007880900802fab00172884e8032de8005204cd04007a0806ae1013a9080a00ed09000080f3400001e2f611c000a,
  0x248538001e08082b100675c801e30a98000080803dcf002930801808002c543f540801208023830051f4804e035780000a5cffc400840806629002e2c80e6027bc800720801f0101be2480580ac349b00000c800c0fc8ac00420802267005028801e12d914003e0801c19007130806a0347ac01fec35ca0009208540b900010c802408016b5010b1c800a4e3360003c085d8ab0002588012076cbc00200800d0300445c80d2080038f080045d004a6102280818af70000b0801c02a468032a082aa6f000384802c08003b3004bac801c0805f65014784803e08110bd000ef8802e088fb4b0000b48036a98b1000063be41c000e07b668004e0a18dc0028085104001a0b6d12d0000088078080106901d4f8800a083947500005480900800727c85a7c807e01aad800320819fd300121c80061f368800180801efd0d8b688004b9a1200038035510008e08001373d52ac8078,
  0x8007b5002ec880b6080273506f4b480400813153000f548026080112d08f0f0804e01d68c00184c0a0c0012053b00000608618c500007c8042080385706529080f66429f400a85ee2bc06d2080060709d9d0801e080029303a1b4800a080008903c0c0807e080199900dd7c800228cfc00060080009508002f903058100a60aa4cc00065df318000e09b1c4005e08008c30081f080020517fc001608071ef000f60801e0b0bd400d40800209033a1c800603859000764e6c3c00060800dd30b27888092aea8bc001e080050b02a6e88016080028703513c80083e62640022080035900d9c88030080026913cbd8801401c0f00016da09f4000608d4a73000078803607a37c00560805f5d000c80803416a4a800420802c1700a89c80240db66c000617d54007ac068af800b2080bce10009e4801e08000e90278888008c08f780016d8684c008a,
  0x8004bd05e100801843c37000e20805579003b4c80360205e000b01fc840000c08002dd1adc08802a087182d0000448004080263b00b55c80180d0e840074088f221000094824a08005e7091c20845c928a8800020960c400c60cc8080018081a8f70010d8809c083c7d90001908004080076d009a08804e08048ef01baa4807a0801e4d0010888064080008b080010d030e71003208db84004c0f0c6c000c0a2641700000c80380fdd0c004032da8c00a808b4ac007808086b7000f3c803004f01400569a5bc00012080a6c90062b480240879f5d000044803622cf28000c7c9a90006008004c102b430801646c5fc0092080010f0800407014d41002e5b1afc054ebd9128005203801c00e01da41c004808004930082dc803404cb3c00060b75a000788634f0007e12db3c008a08001a3080023b008be100120d113c002a1600980060,
  0x1be63c0088875d9c00ea0203b80162080040901790481c431066c002408001c908fe1c801c03adac0074ad062c01125655f002cc08010e700666880640803259000e708102080059f0a731c806e38c9f0005209fc71d00000c80540802c2f008eec806e0801d39005a58806002bf78001224e9bc003c08121cd001ae4806a08084050015a88074080253d0020f080420800cb900e2f4800a08065a5001ba880d227045c00201620a4014808009550033cc80966312a8007208004491a90c48030087ff0f00009c80d4b65cf40198494f8c008e04c140001a289dbc00340800071060e7c8026080d9790002a8806c080673f001a8081f614247c00260802d8900063880042562c00048061e30007808000970264c0809c105d380162084353d0001ec80ec080004907bb248072122558016c0800fa1003ab0802c080035f080062f006869001008002ab011808805c,
  0x126d5c033e801e78001e08133330017cc8042471838003438e500006c08008f52931d88060085e25f00004881aa03843c00081f277c000c080f5b10018c4805e0824a33000090801e052ca400720801f6711397081863f005401e698a1080008080015b59c2b8800a0a212c008a0800f17036600801208024bb001704807a0800fef0244788012af0bd4002402261c00180751f4002e080317f07ee1080803a1a5000d81e28400498028210005a178e4c00100800599008dcc800821b64400900804ea100d2bc802e08008271542f0802c08006a104c558800a080035f01b81c801420a3bc000c080089f0033d48046a0933801b644e80c00060243000056080187f00facc80580d533c005a13917000127900a4003e2d3650004c0909c6f000048800e01aa1400823a4388001e0956f7d00000c8038,
  0x8dec1000d2c7e98400566b51000006228ebc00040815a55001cbc801e78a650003801c6c0004208007bb00bb9480a00862e2500003c801421a354002a5f920000120814863000154803c0802d4900259480b208004690f24008038080018d08001eb0e617100243100d800160800fa302805c80a8080074b63b424802c0809589004abc800601b2d80030151498000a08005d100b22c80b4034efc032c379c04003a0c09c000500800d3d44ae20801819ff70001c08040f70045d88012027f3c0024414d7400e0080042510a96c809a0801345050808801a2241f4000a062370008436b4d8008a0800a9715933c811c91867c01ea02692801a0082fd9700005880780821e830004588004080073703c21080380326c0002a0800c2f0a783c803a0800209051648800e6aae94003c08002b3053f6c8016080006508001333c71b900181891080072,
  0x800ab5c20b38802a08000fb12237c806808008e10019c4804251daf0008a0ffe1400700805d4f00132c800e080c70d004120801e31b4cc00520800ec300ff0081c48579f8003a22815c008a087dd1d00003080361392240030045aec002a0e9f10000c95e038001a08034690369d4818a2286f0000e08051170209e4804032f364001e080017b065d78802a080026900a074805408046e501409480aa0aaa351000008811408f4e002860800959350ebc803e091a18000a080368b0059ac807808013bb026784802a0aa7c000185a873000322b261c002e04b33000560a5ba400341d4eac00604e11c400928a63c80054080bf890028d0802e080047f11cfdc80083909dc007e0220180048080958f000208806c0624e001600800191009f6081bc037008001a080083f01deac83e2080074f01b450801a081183d001f7c8016,
  0x815b0b0002e0804c08af48006608001a36186e48044080004906b7ec8048904b04010e0800175a2da38820449784001420215ac006801ebd4002e01d1f000020803ed7001b2c805202c6b80006588414001414eaec001c0c9b7c00ae0800e090c8d60812c0f2dd8024e1419ec001227e548000aad118c000c01da8400562bd6b0003608004fd00e00c80a0080038b11b98c80200b9fec00ea08b41370000b080b8080cd57000480809c080047f008058806008fbb2d000048803219e9640004b3aa5c005077022400280514d4003c080028d08b1ac800e1fb1a80028789378008408312c50000c080d808029f308a1b081260b2d1c000e0845bbd0000e8800608002e367e41c809a084fe79000108807e0faa1c008614272002dc08001a508001b70091790264081a3cb0006a08012080011b09dbd480463bce50000c,
  0x9352c0142049f80053c02f5480028a361e800240800e210c9270800c14d49800081d102800962503b4003c080008b10aeb4803408016eb02b74c806208003d102285880304355780330d395b8006a080099b017034804408000b52b792c801005007c0008080026b24e24c8046b7786000300807019008ac0804e317db4002a0e5650002008007c300fe50801e7b84d400ee080004909e598800c15a3e000b4080067f034de8801a0815233000194800c02f0e40076080cf3b003cc08036080425b0014ac80260b6558001ea1e47400582dbb1404700f5774003a1569d80006c68ea4005a08009230456d88048084828023a080180701d0c482300804c9900076c800c080009708004a902603d0012032938000c080114500ee90800a08020ab003b7c801e08001995c9280804420be08003608002f91b6dac803c0808c8f0072f4805a,
  0x4ecb040072080010d00f468820c27a340015407fd880020080036d080061f00660900d208001eb08001fd07fae5026a020ce000241b314800300b8ef800ee080125f02493c8126083bd73000510800808012df005b00802e08028c109f2dc800e24da18000c52db70000a0810a75002e8c801264d9e800200830cf1000448806c084237100052080d208014a1005f6c80d007a1fc0018080d0ff000b3480ce08008ad0072b080820800455154cbc800e08001c90515b081c008074a701503086920800283747344801c21888c0020135ecc000a6c9b4000080803f91001550803c099de800242c9150000a0801aff00bd54801408012b904439c804c150ef4002408177df000c6c804a0368c001a808000f100fab080060800bdd7949ac801401b7640064080017b018c0c8038c7d33c00040819fbb000324802c44e2f4003408003ad00567c80260800623042370802e0800f5b05dbac8008,
  0x1e229400460808cad00dc98803808034bb0040788178080016705af18804a0801c5500757c80a6080007114a4f88006454d0400143d7bc400a2080014b27c9408006080178d046114802a08005d10189208016363da4003206bf50004c080595d000378800201c8f4000c080158f03248c806c9c35740004080f0e9000234801208188330000a880560801a69000f5c8072082b3d500005880a0080d5770023588014088ac79000020809c0802ecd00762880460802fdb01f47c81c8025be4009e0800125080040f0206f101ce084bdf300025c803a080058f00630080560800a630077bc819c08005db0c2d6c82b408042e300737c8028367c8c0078080035b00906c802003e8e400280800aed5ef05c810807e6fc0074081a98f0006ac800a09894d9000018800e0816ac30003f4802e131a6000440a44b110000088006080005908002930341cd0036080230309d520802a1b1d6c005e60ef100104080187f00189880163ddcf400f0,
  0x80115f0016bc800c25ae74000608096fd00030081080800305005a908026080116f00292c800a0a09b0006808b29d3000040816208006f71b16dc8028564cfc00180800557081d14803c0800e873040ec806608041350003788032258e5c002408441d90003ac8052030e280048085c3210000488236bae3d400662d99e0056e4bec94003208133cd0000e0805808001cd04a5b0806c0813bdf0005e88018082c1530008588032074f9c002472925c00480800f5b00b7348036020480000423b818003c0800b4778750080200802203056540815408003b903b4488062090956100001c800408014d51d03ac80240883e8d00006c814a0800a5701cd708078187c8000603b19c00006080127307c8e4800e029f08005a465644007e0800e1d00386880eec955ec04a608aba0f00004080e8095d30003204ef3400120800c7700ed8880600466580006080177b003e44800c,
  0x820cd7000144800208042dd002008801c123d80005c0825d11000208807c084d5e70000308050170f50004204207c001c1ff974005c08005b31036dc801c090f0c002c5b1bdc002803c2ac00080800f4d01f8ec800c089104900004480484c961c04e60804c0102a33880523e7f9c00869d608800c61e429403d22f58c8002a079c9c00340804ec1019a7c8092080002b0b2778800a08038dd00e9ac80660ef7a8000c0802ba9006f60802c084815b00005880040802851052a4080240800a3d08e4e8800c0803fbf05d660803c080195b0008e880080804fb701b2a88034080026b008f7080180e81400042058d04001802307c00120c0078001a0803eff04b45480460804ee9021c1880060927561000024803608000c502c550802c599578001c080095f001c20803e08020e7002914802e929da800de6c7adc009604ea200014080017f043eb8800a,
  0xa955e80038080e257001a08800c21a70000126b0e0c000a04eee800560ae874004c0804e0500030c80f20800f0d004ca08016080671f001ecc800808000e90e51fc8006080041904d158820e04bb3403aa0809a7f0018c8806a081efe5000414800608081190022688036081816700035480d2080076116d0b88038080019102afb8806c021490007808007c9008a40802eab8dfc002a08002bd5cd0f08018081830b0007e0801e7cf374009e349cd8000a0804a230217ec801a121ca00048087d8c300005080ea3eeb04001e317380004c08010c9001f68805c080010725f0f0800c08008e1001ad881ea2ef65c05f608000c71538f88070080575f01e8b8804801a8980044099c20004e3d41040012084fe00034246be800141a8e70000c080f8ab000568800a6fa95c00085e568c00485d595c008a0229700012993cf40028,
  0x81d71f00012c8026080546d012398807008002dd08003fd01baf900200800d4f052528800a080018d019b2483623039200010080b6330049808452570ecc0030240a2400340800101025e548018028fd400c808032d107937c802808002c500c7d48060083b71f00003c800c029754008070ed4c003a08001c904b828801408015c1012dd080180800df317aa608046234a1400080803acd05fd5c802203768000b407a2f80092078cbc008208004a938e41080540802479008d7880c6082fd9d00026480488b9fa4004208253b500052880961430ac001402c074000c2c76f400341781040012b92bf000920801e3d011734801608001cf139f208396144da400564379680018202558000c080254b0094c080c0b398c0006cc9cfe80214080819d013440815e0a76e400120227e0000a080085d008a84802a7c6ff8004220454c0036,
  0x8007d302575480f6080a039000c7080540800125047c7880161c2b04000e0808ad7000400801c0800071080013302d5890012c5844c005a0810489003930803608050ef014484801a05c7b0007608006cd01f56c8072080002b3e74808024080260f0019988048086b0770001688020080018d01e308800a79d2bc00240ab5f1d00000c80ea080d04b0005b88032540b0c001208002ab11aa30800a0a9e84002cbb50ac010c0802c8701a5bc80560800d3f0021808370022c20020426c658026c023d4000900eb76000a20466f4003632c57000042f82180014049f40006008002870800557012a010022b1ec1c003608ae10002a080648500473480060805d790008708084166e7800020d7d14005e08017f50050e880500800a81002bd88052,
]

theorem S0 : RSFrame.seg 52999919000000 52999919996786 0x410400000110500114000114100000414410014410104104000000110004010414104004514004500014514041454514415555455544551415554551555515555551555555555551514555550455555555555554555455555555455551555515555555555555551455555555555555555451555555555455555455555555555555455555555555555555555555555555455555555555555555515455555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999918991808 0x0 D0 7637 = true := by decide +kernel

theorem F : RSFrame.finOK 52999919000000 52999920000000 52999919996786 0x410400000110500114000114100000414410014410104104000000110004010414104004514004500014514041454514415555455544551415554551555515555551555555555551514555550455555555555554555455555555455551555515555555555555551455555555555555555451555555555455555455555555555555455555555555555555555555555555455555555555555555515455555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999919 * 1000000 ≤ n → n < 52999920 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999919000000 52999918991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999919 <= b) (hhi : b < 52999920) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999919 52999920 RSData.cov b hb hlo hhi
