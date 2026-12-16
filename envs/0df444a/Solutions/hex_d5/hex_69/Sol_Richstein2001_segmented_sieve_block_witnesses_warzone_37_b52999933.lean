-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999933
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:17:40.49672+00:00
-- url     : https://prove2.me/submissions/c124e7df-17b5-4ad0-9a94-cf81d22445dd

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999933. Every even n in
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
  0x80119b11302880180808ba90019388006080bcd50035ac804808011ab0028448026080017b080030100acd100a808020c301ada080220fefac004248a548006008340630001f880ea831f0c00b0bc4dfc00b404f1ec019805a5a403d2080364f020968803a08011a70085bc82de086e5f7000148803408006553be7108006686d840048080016f029e5c801208000591001d0802c080015d4b60c880540717b0002808000b3216fc08018044010003008000170f78f0804a1c40cc0004080aaab00510c803e0806c7d0002a8803c080114502d820808e06399c01825ad900000622d524006a8aab60003008000f1025740807e08018c7040dc480560826dfb000578800408000e31571d08054127f98001a0cda0c005401aa1c000c0800c410737e4800c02421400060a6bda5000010802808006d38be00080021000013b1074c800a260778006230676c0034b0c82c1622,
  0x800151018c0481720805c4d0022b081380809a9d001440800c080051517d558800e02dbe4000c0270c4003cca547c002a0803a63000448804c084f03f0001b0810a04172c001008000430a6a04c0c2080103d02da1885760801147003c5c804208027d10bbe28804c080096b4cf1108068080b56f000b80807c080030501ad48801ec2d57c001e080006702adb08030153ab000620802527000acc80360802f0901a3808016095569b00000c80364a7bb8000c0801b2f097590803c426cd8002640fa14005a08010692c59d881c83623c80004080019106c6c0802a080003b080003d14939500e602cf6000040801837007578806021fd6800781dd648000c083018b000090811602707404c208013c3026360801e068dd4001008007bb001e548014080051bc5c7d4802e08005bf0030c08002030a7c00a6080025100b790821e2fb5d400fa08001a30acbc08014080009d09ddc880180801ef70009f88010,
  0x800cb503aef08032c4178c000c1b801400400802443126a8c8018080035f8a97d480c20808065001e4080c40800ffd017cb88006080775f00f36c80624a778800640805411000ea0800c083a5ef0002b880180800a7f030d98803608005950dc43480120807781002058806e7a920c00280800fa700963c801e0800025080006150bfe1001e0e6ba4009631c60800e62736d40052080d9f1000138822e266b8c005a08002a19594a8806e080d1170001f4814816086c0330080007f0800139099ded002c0807853000d1c8016735078005032f9d80078061af8001201e16c00b408042c000a08025ab001038802c080040900ed208012d1c75c001e261ec000120804091000cac802e080cbb9002f40806e06691c0022028260013262c82c0140042bd4001c080001734358480020805e2b005600804204dd8c002a0cc0980010083506f0000a8806e080079d003b14800c,
  0x8002bd318c6080f0080274d003fc084aa085345b00027c801a08006fd00750880dc0801aa7080700801e0800679004ca4800e081589f000128809408000250800133b00281000879801000220808d9b0082748042080a43b000f7880020c6c04000c080ab0100137c8036092ba00034080b131002c8880120800a8500c72c80140804f6d014f2c80062a93200028381e7000263bc7ec002408229c100127c803c080319902a58c80600800b8900f11c802408001e7033e14800a1a335800a20804a6b0004448002167b600024903ff8010e08013810127dc800c6dcce4001c08042190007bc802c6c3124001e080f21d0004a88042080044504f9fc800c0801ec5003ae480120805189006e7880700800de5017aa88002176da4003608057e500a598802a08026d500238c805a0ad840004e0804ded0014e480e20233a000aa08004090b96448414441014018c64b2240018088354029a0443a8007c,
  0xeebfc007e0e95c80068040528004c24e9a0000cb7d068000e080036d00e13480300800679419a948024080f65b00219480100803bb901f58480560800419003a4880366c04c4004608148fd0019808008a7b2d001145aa56800340801e710049208026080087100543480160822b11000078800e0800b47013cc480d6080010d00e22080500805281025f008070080029331ede0808c0869c310000c8853a0808ce30006ac80420808bf7000290809c73e8f801080d9448001c0805a11003ff0800610dc94004a08024790015b08028481560003edaddfc0082080006b080015114fd610170d93840001c0821c6d000078800e023d2c0030036dc4001e3b11d0002e2431bc000e080738d00024880120800455003e448028080195b000a14802a080067f054db08030089df450000f0803008001eb8e311080720804339000d8c8024dde19400f028b8dc016e080002f1739e88024,
  0x805c7d0009088018100004308000e506c0b90096081c71b001954815c93a54403e80800071080025f0f2f1d0110082505b00056c80240e870c004003ef04009e06f2c000be080625f020f1c805a08002b3628b30802c1aa268009a0a77a1b00000c80360802f4505a588805a07f23c000803d324000c0f8bfc003a082ee35000528801e080269b01ab4480c00920c4002a351af80042080043f00459c807830fd2c008408400490001d480620d7348011229b3bc014609d23800960807f61000e9c83060a28b0006a080042dc8a3fc80080bae54003c5ffb2400ac185e5c00180431040078080a20700108c80300e531400aa0d01a8000a08010211f0adc80980465ac003a080b22d0009308056198efc00dc0883a400aa0800bb70191d8806008007f7c7f61880a6080038f505e9c80fe0800713005450822208003cb45a9fc81cc0804bdf00e7cc8318,
  0x8000bf080026512650900580811f8900052880fc1656000050080085d4b7e20801e08031db000c74808a080357700d430810223c264010668100002e408004cf08b1c8805abb97fc003c05459c009a083dbd70000d8800e24397c009608037a9003010802202445c002a617478000608010790e2644808c116354004002199c007e08071db0163c8802c080089b5c5700809c03a6880016087714003804b16c002e080f3d7001b90801a081482b00017c804e0804ffd00200080960803ae50003dc806a08013af0dda0082a60801eef010aac854e093058001609932400800da87c00120802d1f000bf88036791c6c002e5fc4000038722530004c08020c3006e28802c0962bd10000208028025050002c08254b10001a880ac0803c7100546080c208037610038fc80460806227003db080127cae8c005608009ef001c40800608001b101297c801001fe3c0026,
  0x215b9001440a5c88008228338c000c0c62340006112560002a2f21c400380acb4400220800aa9028188800c16b9000050116aa000d8080269f001270809a08015cd023cac833c200000d119a8482d208000a30417e0803693523c009c219c7c001c080050b08005990070a5001a0801b410af51080d24fe06400780832b7f00016480ea040f480010080002b080023b287d190020086cc9500002880460801d95033dec806e080f3af004f60808e6045fc00660800c1100c5b880420800097080050901fd4d000c0808d0d0011f48030080557901604480480806e9300045c8102080008908000b3021f49035608007bb002ccc8036ba3a70015003829000fa0804465005ed480366c3f3000245d82f800061c5c3c000cb157fc00ba08012373b48708050191f500054431d0800660806a7b0174dc806408051b900165c80902b64f4001408002590596a4801e08003130aa2908054,
  0x8022310344dc803e0802f8304fb5880040800047034560800603cef400c27e0550009a0676d4005c02bdbc0054021e3c00482e831c007008001b10123b480e40af1f402e2080007108001f313ef010006382464004a08392000400365a0029a01c8e400ba0f628800c8080fd99000ad88100203b6801d4123c00002c080148d078868800c0b2f90001008031a9001d10800808392d10001a0805a0313fc001808001b701f73c80102eea2c003c045a5c001a08004070056b080420800a39004aec805a08001df013bc88022080016100d4dc801a08004452a8000803c08004ff00980880280832b1b000078803e06ac6c056221acc80120033c18007208000dfa022dc8012080006d986430809e14dff4000a062fa0000e08030bf029a74802a080cca70067f08042becbd40012ba4088001008014bd0027188008022fe80024,
  0xc1078800e6083241700004c8136a9fda000120f462c00621827980036081fa35000674816c080d73f0009848002080023b065ef0806408000df014d4880de4d685c04da08020ff0991988108c9037800140800fd9006bc0807202b774003a0f4e4800300fe748000c08000436326d0804a08044ad0008a4801822f234001e0801d9f10acf0806608002f5017aac803c084c73f0000dc800a0800d03588f188090080013900c4f880440809ac7000a908030051310005a08069010014b4800a08019b5000ac88008d9e698002e2fc07c023408000831377e48110a1aa540028080191b002cc4801e0806305009ee8803e039e74005a16b6e8006408002a500df5086b6083f0470000dc800a7ed6500012080392501f35c80184fdf34003eacd680001c080249b000d08803e08044090014a48004076adc002a8e4c7000020fba6400420cf7480022,
  0xe12bc000402822400180c15cc003c0801df9012e34815008007c9d6c10480ec08b6c7d000014820a08003df01988080dc2429e80290acd0f80034080068300fb40803608027b9009b94804e100a58000c4661a000e6080023965a994808a07b4400030080051502c1a08070080041b018900809808255f10007f0810c0800d2d0c12a8803e08006796ad4dc800408260ad00008480020803feb05857080840801cb5004f78801008001610e506880060547140030082e46b00006c802a2f0f2800302054e80038160c7800160800c0b15a4dc821005cc34008c450d04014ac6d48001ae04dcdc000208020e7002c60808e0803dc100174c8020081f5d9000b2482d4210d5c00fc161a8400de3adc8800140801c3d00d6c08052089064003c08003c7027a14801a01cbb00036033674006022edf4003caa6824005e08000b5026790803c,
  0x2bd70056c0fb7e8008a090f640022080042d00a980801408143630037d8802a0800043184a44800a91dd300032080031376dbcc8010081ccc006e080386f006b30805408139eb000968804616563c001e0293a0002c080ac39001a98800c08f6d3100005080540a6ad80040049e18003c0847f750001508230689a1004780805bb100534080120800653002c4c80300800a6134620c804a080136d0081f880e40b77a0001e0801d3900e3e480362ff4e80060b09d98005818e358007408003d1006ee08166080017b0710f48002080020b014ef080589a4220001a0819f150002ec801614a00000cc0800dd361ad48804405d0a000be087a44003c065a6c00d40803be300063481780d86e4008c01f2ac01cc080d535000834802a0800aed0026108084081c2dd0013f8801a8af50c003613da2800c608095b90004e4801e08018430011608012,
  0x800f470da160801208000bf024b7c805008003051045948018091e7c008e080242900309080440aab54f000008804c7aa390002409cc18003c08006fb1689308032080dd8900566c801208ddbc9000038802e08979cf000024800c0286a4008608030d70006888018dc8bc800ac83aea000bc81dd0803c408004190e1ea0805a100009508cf7c81be56b45000340801b250b2368809e080025f00d09c827c080032b01456c805a055c60001c08002ab6b94188020028f18000a080279b00534c800808008330380ec804c080022d013be4800c0802f4d00d3a4807a1ccca0009c1a0f080024080011b02c6e08058080015b03267080c027e550000e080972500541480400802d3b00140480120800175c51390c0849590b8001e080386500aa1c802408c5d4000cd085f4014a123c4803560800a8105d164801008038dd004d1c809e0b99f00010100001f8e4eb0800e0807e470010e48022,
  0x5b3fb0002a08001bb07ca64802608000493f5b1080183b0260003c0c3d880010453738000c0800a75012990806208013d500553c8064080011b010be480780800233b443bc8030080098504b9b480fcb3507405f002119c00760a97100036080259f00f594801a08000c5066bb0800a080024b067914803e0d08e000180577d0007c01e49800420978b4005a0800059080015b7983c1007208021590012b4800201b32800fc14daa00010305dc0002a68fd6c0062814d98001e0b902c005e0803121001230809e3a604c009415675c00381e0fbc0082080e76b000558808c0802063024940802408004499c344882340946339000010825e0800e1d05862483eadb6b80002a08005a7003f8c80761752c0002a080362303e07c8006080005308000950d3fe100120587f4000e485020002e01b6cc00d808019330010ec80b40377640006,
  0x8198bf0004e0802a08006cd02d24c804a0af4c800f60801c4f03680c801808001c100db5c800408004c70a8c24801208005b3a8ea30800e4a585c005a08000716a78608024070378007808047fb00dc78821c08001010acc1080280785a0004e08009f75e1cdc806608d63370000788072080017501ddfc803617d6d8002416716000420800f5307c9d4805a23bc98011a080052706ab3c852a69bd200004029a48005c10000c50e1820803008023090356c080781414d00034080260b025f088012080083f00db6c8042080011936b1c0801e08001cf56bbcc8026026768001e7d8f3c00480827d79000764810c080580f007734810adad1c0019ea76bb400060803995026f78805408006070718d0801c080483d000e88803610956c004408010390063dc8082dc88a0008003f7a0001605516400200800137053e3480185ae7d40052080beb50014a0805a0800af10b3cf4801e,
  0x80285d005b8c80440806bbf00061480fa0e43d80188383ed80094031b30039e08081530141bc8054ccb5240222080201d009e68805208016bd003f0c800c2adb0c00320800ffb03e4e8801c08000950800427068011004a0801f3900a18c810e1251e000221eab9c004208022030201188018282678001a0201f4001204ead00034080137b2152988044080112d0dada0801c08017f301ff68803c0826c270000f0822e08142c900174c84340e16ac003a08003b90142388006080e275005874801808003a90049ec8024d9aa5400140802f5100064c800c01c21401620800a3900199080a6080006d040fec80b407f0bc00201297f400282f7354000208008ad0ddde88030ad83e800460a35e1100000c8024080452b02d78c80860b2b5800521dac3c003803baec002a08024b5009a4080e80fa590022a080aed10004fc83e29f89280002080cc4d00158c803a,
  0x65420003a102624008c23551402380813adb0003cc81ec0d1e5c02641a67840006080143306136880568b4efc002408001b10babbc8040080004f0379bc8008083c8270001dc8006659c78002a0803c01004dbc802a083dd890000408078080009706f35080480800125080028103a9c10012080b795002114801608022310a76d0809c080049300a488800c08047cb03fd2081320800a9700489c802c08002f9009f5c80647a64240140087e44003c01baf400c629a608021003c058016e3c761c01980913b4000a02e30800120567fc009e0867e1d0000b880900471b8008e945504003217958800a008009d90ab3a8808c086ae5900010080040806fcd005778802a080159b2c5074805a0269d0009e08021fb0021ec8048080052705a9ec801c03851400180801871003c0c801a2f070800a60951c1b00000c8006080008b08001b1029a91000c08000a708001391a9b39002a,
  0x801f390232e0801aad0cec00a0088fdf1000024806875cb8401c80456a403f62eb5e000725bdf3c001c08000710a323c803656ee48005408001cd02b590800608029a1006b34801e08529e7000048803208088eb00866c80600d1ac40198123d5400100af224003608006f70db8e880de080134f007ddc80661bedc00132435dec00742c43ec000608070ff0013d8800a080033d1a769c804a0f1340001c0866c4100013880b002457803520800409218dfc807a08000b308001150bf1d10208022b000008828f10000c08130eb004178805408a14890000b080424b2bfc00a809c336700001c808801f344002c09ddd400280802b8d0039fc807e0802ea30017888288047538000c4bc78000360d6f8c0032794bd000100962275000030804a0804ce703130c80240806f8f00073c806002f92c000aa5b5e000080807e6b00ac908018,
  0x8132f7001c6880324fbacc00c60464d80064081f1450000f08618994260008008016a9018d608016cf8244009e0805dd300aee8806a15ed9c005609df58005e024fe40054060744009608011d1004338802c7187900046080025f0173c4804208000591ce840804a0ac37c0006080321700052080280824d0000c08000b508007b5023209008a08001750151a4800e08023b1000818801c045510002c100005905f7b8801c080134908d240804e0326f400c03a9c1400320ed04000de0912cb500004c827ad6df1006240800e75076098800c08001af08002a1032e5100300803bb903a4d0802c081bcad000238804637998c00920801b590015b8800c986c90000c08109f70045c88006ce2e1c00222df82800360800a6f0021b4800e0671c000100800ffb003ba080b6811a8c002a08006ad1515a0808208009eb001ac480420801499005298802c0524000010,
  0x80065b0032c0803a12a20c01a6080008b08000f111cc0100180802197149bd081aa0806b570004ac805808007e1044fc480740800c6d0096d481686dbc14005408002390800337010715001c080f20900030c8032da6c9000a00800151302eb0801e08069490003848030045e4c0038080043f04f33c8042543800002808005cb00f690800c0800295942108804208018ad0069e480681b05b40160080295d0371ac853c076fdc00d608000e908002e701faa100022d706c005e0800bb9016920802c3954980070113d480048061de80020080026b2d87e88028080110500c4c88036080038b018744805c08005db0afeec800a200000539963080320800c1104b064802208001e70243a8804a08012bf3f8e34807008000b303d464805408050ed010f4480680d4014000a078828002a17cc1c003c01c14c003208018a706998880fc0398c0003a0803c0d0438b4800830436c000a0801807024708802a03654c0066,
  0x67f60002208062ff00d0ec80840803bd700483c80ae080465d0005b882f408002410d08f0802c48ebd8000c0819b6700226080b80801ab90048f0810408003730064d881980801885003a2882aa9fdd4c002c080327b001244803408505790000b4800808008bf01982c80280408840002a8a340008e06726c003e0809f770057c8801208009f5693f44804227008000400802fdd00660080240800133080087100dfc9005096c368001608201710000b48168080002b08004431f16ad002629ef1000720800133076fc480a60802e190184e0818c06004802ea3fec9c00280800a6301f89c80120801c7300ef4080140800239015538803c08033eb01d6e0800a63c12c003208007570fd888801808039cd00330880100800ef9001548807a080004908001511eb5550034086c1ff00002480243b7b04004808003b3005514800e0800283096808804e0572a4004c08099af0002dc8482080c3ef009730801608016e118050480240800dbd3425c4800e,
  0x800dcd012d6080d6374b2c000804eaac0048080682d002b7c812008000bf0c556c8016080038b013ba8802a0a8834006c0801fff005754801e08000ef00f60080020800409009274815c082e1810000bc804c080266f003dd4802416449c001202754000982b4b3000040805aef001638805a08016750013d480540800d0106e43c8024087135f0000cc806e082a4a300077880481dcd880096680dbc00d0080c20300108c84641502ec00161127e800920815f850018ec80041fc8e40038182194005a08006857026c8808e08ef5c003009b94c004a080044901a5a8802408001b7478f1080ca08024290007ec824e080161501286080280544b00026080040f1eccc48028080006d080035507371d001408000610af21c80040819e89001014809009f6f6d00000c80060815ee9000198802c0803cc7001b4080040804de100e86880380807cdb00038880601100780004080010f0349808024080555100b208802c,
  0x80084157926880460800ce30cb63480201834fc001c020e8c00387c63dc0118080009d03defc801801d364003884f6f400280270b400420800e21016110801a0800337097aa480120808a7700a6588054080046999aa50834807622002c81ec450014008006d9005f90802e08005570100a48026080820900099880220812509000e7c80480800d7908355c8164ce93fc008e0238500014318608004c08005090249908036080088309852c802601c6d800346755d0004208044d7015684807801a514008c0883e400240804963009f94804241e858002296b3040012080086900b790809208001a308001b100a4e50438084ebff0000c4834e080166f00ce60800a088434001808002ef00597c800208007091e8908802208016af1c37948026080132d0258b8804804dee800062f24d40004d652c4001e08009893115f8808011c848000aaf74b4001a,
  0x807d3f000348808c0acf30002a09576ed00001c804c0c606c00500db89c00720936dcb00002080a0028560005c0b1a48002808c7573000048801a06681400340802803008bbc80020807e350018f880543b93300480082ffc500005080be6629ac009eddacc80004080045d0396f0807e080290500df44803e9278680048087af2f00006880820800125070b2480022d2fc0005e06092400d4368bfc00400801ecb007d9480260802f4101ffd0817224881400060800a134f99208024065ef800361000043085a7c801e05fd90000234d2940004080cf79006204805071341c0234232b4400100245ac0032080169f006d28844a0801763001dd48192077aa0005e376e0c00540643140024061944003e0f7b9800ac0867f5b00006080120808041000f3c804e5860e0013a135f5c009421cb04003e,
  0x1d69400140800c1106f1fc806430e5140006080004308003591181d1000e080b52d0002748010082324b001014801e080c46f005da8803c080013d62a780805008008690b74a0806a0a3052500000c804e05cb5000480801c33037560805a036a8c00920800139010838802808003c738461880de080007f080041b01f855013203c5b8002a189cb4002008053ab000644804e962198002a0816ae300173c801e08000e31734f8827401d01002c4872c5801b24e7bd4000a08023bf001b9080020c2ffc006c0ee66400601209ac003416829400da08001911c788880480803e570024b8800408017e90356a080240818d1f0016f8802608007db103b7480420801741008a28804e0808e750001dc802808000590a527c804e081799b000f0080149adf08021c04bfa000220205d402708ffc340024080025101d58c80440802627000a1c810c0be9ec00020801ca3004c7080a608085630006e481ce,
  0x801b05065fdc81dc1a0bcc00f408164050007ec829402b4ac01aa045fa80060080009501c3c8801808aec8f0000a8800c0815a5b0001e080200800b03b6e6a0808a080005370e91480660800883033200801e0295340006210998002a080057700436c8012025fc0000a1a4774003e394a9000284a3ee00072082134049a0802b6f0029d881921d4044002e08009d900a668800c08016e1005f7080260533a400840812fe90014d4802808006551356fc801a386c78001605bd4c006c0ba1a400a450dc040024085a05900007480ba15547000060801b730035fc8018162fac006408005c9052f8c8024081241300030c801e0d3068001e0f6f540012080329f000d6880842d32a00072080071f006bf4833e0801639111b8081c20800445003de4801c488574006e080ded700339880066131ec0016080016704989080960a4934000c,
  0x804735003e4083682b54d0007667739400982691ac00526489f000020838dbb00020c8030ab2f44001201b8c80012080c2050004cc802a080043f05ed30800a8e7c04000c081ffe10002dc802a0802d49001170801a0806f7900bcfc80780800557032bf480a2496c780016030f9c003084711c0030052e540054045d2c005408041bd032bd48200080025702795c80fc08138c70005e48138c920540468027bd4007e0802ccb02d248800a034914002a080008b49ad90800e60538c005802e4ac000609dd6d300001880c20b735c003a4853a000446f44f800c0681578006c0803ed703d9c0802e0f0aa40012080002f08001af3912c10006642aec00140807b4f00089c800608701f9000100801c080015d0114a880564c7c440016080013d080019104be1100125264040024c8358c0054053964009008011ef01d70c803c,
  0x8006fd0178f4803404ecfc001e0822bef000a08808037520800fc046300001c080e4eb0005288210080005919beb88018c36d98009209cd0400361a219800480fc7e8004608022f70036fc8080080565d001f34800a0bf808002a44a024001a084429300037080281e456004b80fd49000b80800d8100f300808c2dffe800c408008f91802a08020100002b092c20801c03c738001a7c28a4003a04fa4000b62661ac003608007370027e880220801c2d002e74812e0800eb7044b4880280818e7d0007688032080306700514c809c0800de70087dc802a0802fcf0024c8808408000fb026d80804202236c00ee080a80b0002a0802008031d50056e0800a080049d05535c800c29178c003808001c104510c8016030f480018080046341d2b880540d74c00248259fd000be0af2cc0008182f2c0054d4abec0022080006508de88803c,
  0x806bbd0008ec8064080108500ab0c805408f67c00480802b6f08229c80182dc00c00027b3ef000944eb988000c08111d30004b0810808000ef0172808074080333501f47880700bf5f800780802ce3012e8880ce060fbc00f608004e10518c081200800a8500200081aa0804fa500061c80ea01c50803300800ad902ac6880103b6c280014a0b830001c08258650009788044080017b020030800a080b3f9005b2c8008081c1b7001c548034080811d000654805a17f070000808cdce100002080a008bdfd900006080a407aed80028741708003007e108001e05cae400360801ba70b9340820408001cf0edaf8812202fe540018082b6fd00007c804c08001071da6b48066080bc9900a0e0802a53595c02b237d7480302048a3c002408001c1080028306859d00129522c800400cb418003e0873a2f00007c801e0800b5d25090080063983d400764eec2800b6,
  0x3b290001cbd19c8000608000830294cc801808004a300dfec80fe080033500fa4080b208001f3038acc803005430c002a0800905004c68800e0808f6900027481b60800da37fe1a0801c0801c2b183af88012080004708000df531ef5003e0800edb02a32880340839551000420805c4abce8004008005cf06c28880ce132c7c003c06603402040801d6307e02c81440800eef00e674837e08000c10bfca88052081342d0041dc801853376c0042080224f044d90802a0800e95007e2480620800761006dd880286486d8005a084642700003c80440bb3f5900000480e208014cb07cc0880b008020e3002f0880f00801867002ff8804e083d34500012480040811081004a7c800c0807d8f004584801e080003562a330801e081916b00009c801208023ef000b70801a0c08a400525aff780080394588018a08023290612cc811008006ad0b1b4480c64b759800a808002090161488064026700002c080f791004d98805e0297cc01f4,
  0x8d198c005a08003b9053a9080026577dc0012082d1490000b8803c0506b0007c080009701b168802405229000900800265b11e9080e615dd8c006c080606b0016e48070147c54003008100a300585c814caa8ed4000a0800dfd001ec0803c0205c800bc0801e8900613082982ce920012008003d70049e080380800b9303137081ae0800d03001a3480c20d579000120a29dad0000148018080067f26692480ba08048f7000398802a2bf6ac003a187e00002a081e8bf0001bc80c00800301b6165480ec0bf19401060800923003648802a0801525025efc8030080e34d004cec8038088c6c00d208001e7351c808154084d4e9000138800c080319900b040805c0800b29004238805a23c1140006080010f02b6b88034134ca002c608028030335a4837008000a75f265c8030136134003e08001c100e1c880360803dc90081ac80126aaf98001c0d33b000260809fdf0001c4802a,
  0x51003c000c080134300473480121b8e200006049dc400380806a91000af48058080150b0021cc806008068c500b934803808015050572bc80300736c40142023d6001220800101b420d4808808001bb008a0c80480418bc003808051d30005748004b5ba5c00268e3f7800820800977135dbc80f208079b7004db0822c02d6d800245d67b0004a05ab14005408003fb057694803c904564008e086edfd0000608092091ae1b00001480363e6630003a4e153c0024080079d15522c8024080026504f19480ae080485501c350801808009a322e3008026086c0a30000dc80e4080221b0d5394819e3177d0038a288e54002e069240004a0802c93011ee48034081ef8b00012c803c080259f0077c4803c0802629005ab480de3fa038008a06221400200d23ec021a08008db031830801e0801147016f448002080004908001190e9531000a08099d7002154803e036a40005e,
  0x8971f500001c80a80800511008f2c800a04ef18000608c1e4009c15a8b4013401b0d4000607492000ac100002b8963b8801808010f30049388050042ea800a80da97801b005d4d8030a05097c009e03833800900800cb301a938806a0204cc002a080e639001110801e0cff9c00c608008e9027d0880300815d2b000588804a031b7c015c619edc003cb8d594002a08127c9000130801608003f541c21480080803f0d001094801603f018001e05ff4c009cd64214001e0800a6302299880c6909594003e08004a309eed080a01920300026080018529ca1485ca08024f70052d0803a20193c000c0802615013f74800c08151a900222c80060a944000249d6e1800262b0f04004c024a740014037dbc00241d269c003623784801bc657dc002ce08002dd0578dc80260a89f0f000008805e,
  0x61f8c004208250b1000198801e041994000608000711495e08008082bf010001f0800c08009c73ca2c8800a56484c009e080031310991880600cce6800600800503015bc880c60aa7ec00fc0cb2f4000a1acaf00008080142f360e0080940800be9085548803632c394000e0f65f0002e0800c3149bffc808008005401c008000ad0218f4803c3788f402c408025190300cc823c087e5110000dc804002bca4006ed62da0000a080634f00285c80fe0833e710001308040089f7d3000030804e07de74002a042d2000140aeb467000008800a390aa40020083492100014c8012654b80000a37230c00262995a0002a0800c611dd964800a077fe800baa6616400cc0278f4006208001b7080044900f1b9025c080079d003690832008031910039b080e2080cab5003e948020082211100007480123d6cd8003c0f72b0007008012c1002790807a,
  0x800647172b4c805a08021b3023f608024080155f04ea78806c1d2a00004640659c006c080044900459c803e081a6930009208028080356f005a30801219c4f4002a100001308000958e82e900021ac054005886733c006608003fb01264880064aa36c0054027f54008a0802303001e308006775b8402661f3778049e081cd2900007c80d80808a1900d37c804815813400e80e9bd4003608388db0001808020a9c540008a08006c507520c802a082308d000208801c10dfa000240c98b8000608000a70168b4802a509ec8001208001191e8124802c08016b5000f4c80ae08972b500002080160804243002094800c9096b40008186b2c0214080041b003e6480064315c800720800107047e7480300279fc0030080058f019cec80422ebab0000e080044902d25c802a08003fb0136008016b1d74c0300ca9e3c02660813685000d1880b405c7a0021a,
  0x8001cf03360c805608022b70006c880120841b010002a4826208098b9000900803e10f60400726ee160002869eeb000060f5ebc007408008e93fce9c801e02e220004608000b505a834808c080071303558480280800295035034802608003c70041608462089cfd700006481fe0800d8101b760800a15d8e400a813ec0c002c0801b25076d7480fa08006170067b0816e08028db0008c480a4086806b000034801e2f3b30006406034800021dcf3c002208013f928fe0080060647f4001e19393800b40c6510004e02fc1c001e06b988001e0802dc5077b448002080f377001bb8809608002f5019fc480360804b0d0003a080040801e890fefe8800698bb6c000c08608c300003c80780800d1f004704806208179f50011c0807e6980ec02ee080028703f62882c43f9ca001241140a800602b34280008217df8007808011d7008ff8807008005cf0318a88152,
  0x801b8301976c802808002930087b4801e0800409044160800208ba98500005c802a0800b6f0015c8804608a594009c080013305f2bc8002264c40004e080018d0692bc8072167d400054037a0800cc080d1ff000b008058378cf000720801e0700108c809e08257b1000610813208010fd00111483b20805bf3021858807e180000b29b7c4801e44e170006208010e700c80c8042083b233000158820e080207700be8c80d408037f3001eac802a0800edb0a15f08024080527300b8d88034094fe00066086b74001812dee400027c98e000660964e4002409370400d608030a30118e0807e02e5e4000c02574c002c09697ad00001c805e08000890332b8800e0c9b84001e080a87d00d9a0800608029f3000ed48088dd56ec0378080028101293c807a08738cd000160810c090743d00001881dc081391300013080401004d0001e08007c901aa3c8012080002f06b670802601c4b40028,
  0x80061f15853880200800241168f98800a4f3d04000c080bce1002a3c801a4d10e80016080069d02757c80083ee0cc0028080146b1081148080082e3030004348046705ae000de08003c722ca04804a08003fb01745082b00800ce303225080da0800b6505f8ac800ac037f80014b264c001f60311c4005c0800af105f63c80f008069bb004e9483520ac0980024080013d08b650804a080580300032c8072080088326a578802801ac880002080017f3b900c800c0802a8908c674803408000c502568c801e08009a9064b48801a08009850194ec800a563880002061e640002e08023ef0f7cbc80380b3c74000403ae84005608000f1085e40813c056bf8008c080006b08000c15ac17102f8080016f00d5c080a235672400326df0e8002e0386dc0138025044008a096e39d00001880720800bcf00174c8044533fcc003a0821775000498801409345ff0000108060264d300042,
  0x8000f1038658802a080015b05bb0c803e35c5a8000a4e092400e00807c0700df6c80240800c890caa1480b20800061056f58835008003a90c69588022081479100234c8078859974029008b35c7000014802808049030005dc804a080227303c1308022334e0c0036080028d00edc0802408155f300334880540800089031d1081820ec074000608010a302a34080223dca04005008031d50074ec803ca0c85c003608027c50008c880d20800869032d44803408008ef0235bc808a0298f800240800d4f397410800e0bfec4002a0878ecb000020802808006234329f0809e444e9c043e08167cb0010d881624bb2b4006408018eb00b12480060800139080031d00be81003c0803bc30004c8809008434ff000048803202554c01f00b6c1c003ebf33a8004608068e10002948044080100301cd9c802208014d51ec3308074077368000c2dce90001e0801349007ea48034021c24002a0220980060,
  0x800c410016dc80de0808a0b0001a0821c109a48001c10797000962fa87c0074147dcc00c00801f99000c1c80042b455c003601bac800d8080031d030fa8802c08088210007a0803647c4d4004c0800cbb002c04800cc6b04c00363723d8001a0800f6b0136b4801e939c9800160806fe30090fc801203c078006c0800e8f066cc080540800c5f002748800c477f000006080011b080013733309d006638b248042c0917d00002029a440034080588d008ea48042082fd970001e080bc045c5801240801003111de08294080bd1d000258803208001f72ce174804e080782501370880d207fb1c00460804b85001ff880181534c80032080049dcd3c84802a080184900d8a08024c1a098005a08009f589da3c8016080022d0223988002106394003c080146f0339c4800a08022e5000678801a1d8c4c00340800943010c1480023d6bb800b43c5f2000c4,
  0x80826f000c68806650882c00400acc2cd00000c80080805d1900b80c801208010c10101a8800a1df40c0002080241700134080820801f97002b2c81aa08005fb0ee15880e0080071300378881ae0801343058d94815e081435d002d708006080ac3700c89c800c58c7bc006c59c00c0084a90c54003c982b14003a08001750098a080068acaec00ba03d860002c051448003a5e8d4400380826fc300074c800a080015d00ce108048033cc000a4080254308eb088334b935b005d80802cb7006860800a04464c0012080327b00df6880548f6580003e080c3d3000224800408000fb017cf480205bc354002a4a81c8006a116964000e08200b10000988076156c24002638b0c0001801ecb0003008001518a4d50805214b8cc000c08019c70a2a2c803c065fac02060baa3001922c2d3c005871628c001e080279b00d3208122,
  0x8001cf00b83080520945b7d00000c80060800251017e8080500800ce3028be0801208022e5000a0c800608016ed0bb5708022080035f012564807e0489f000500800581004c70800602afbc00280371f4004a260aa0001c053bf8007a03af7c00120800df3001c9080dc08998801700800305058b888012080ef9f00091c8046c926b80032b5e0440006080085d46055880060809733007c9c8004082d39100009c80620800e9b00290080dc4203780116081e7310002bc807237a9180348080132704e75880dc08a16e10000308030115dd0006008000c708000fb04b031000c50bc9800720cf084001a080686300b360805a0800dbd005c448298b990ac0090080269b00315c80482ba28c0018081cc4900024c800e08019b108ddc0805a0808c53000d94801826d134001ea473a0001e0805c77004a5c806a0804751007770801e080059fb0c1b4800e08003f104c5e8813c08017b90183c081f4,
  0x27ba40106080025199ac3880ea0801bef00e5d4841008077590006ac80520802573004380804408d00d300005880163316d4000208022bd004a188016080082103374480260e69f0003a080145900dc8c801e03be200050080003508003010f9b01000abea9c400440800d0f337454800a080075500b3d08066b348f4003208016f704aba08180081183d0003e081b408002f5007c38813aa15a4400281763dc0038080764001608345650002e880b4da84d00020080e4b5001390804e0800a7f00e44480a0025d7c00060800097080026903bbf9007208390dd00005480666ae558000e0872a4f0001ac808ed7e920003008037c900138080387e353000e4058058006c080235900b09081ec0800397d622f8802e08072cd00158480544420ec004e080006109a3f8800c0a3aa0001e14b26c001e24f7c80066143e5c01e6082db2d00069083360aabd400d4081fa5d0003a480c6,
  0x80b2b700420c81da08057010034b0803e080121f006f7c81720810b83001b30800e1b2aa4008a1202600012041f8c001807d75c0012080038b08003f500a79900460996a5300000c8048884f340012080061f002a48809c0800dfd0643b0805c0352780090aeda48001c04e5a000260209cc0030080033d0abc1c801ebfc25800182c066800ba0806c2b0009bc8204061cb4000608001cf00e600800a0808fb30001a480ae080001f0973508024080353300313880e4080009dc7ff80813209735c015c5efb0c02d0088486f00006c80bc0ac094007656e92000380802a9d0127d0802808016b5007920804a0ddd5c000605e40000120867e310001248028080321d03ae0c8044080161301ce448064080022302817c80261264900016081d50d00030c80500802b3d001e14803c08010870113b480780800eb103d0048052056e6803440803c43003ad0802e080089b51e9f48008,
  0x8004a3140eec80de46120800080803a1f000cf8802a27085c001e097d480006082f0a500074c804c729e7c0006043ff80012080875b000444801a08005cb007430805808000c50245a0804408018d9000e38804808015bb06f75880940221a0004a3887bc015a03bf8800f8cfa2c8012c08227a7000a3080ae0800b15002b2482920e673000a4081ec8007e089e08700008c810e058610019c1a79d8000821bb78004007ef78000e063134006a080d62d000768800e08050ed0003dc80400800de700cbc480a8179db4003c10be040068080215b000b7480a8082c02700038c802e394bd8000608051110041c480900551c4003e0460f0000c0800b51234c58803a0ffb7c016a0801a93093070802a083f1910000c48064080156b002bbc82f4080127302e194801e0800e5916b930800c08f49fd0000188050113858005a080055700bbf48160,
  0x84fc33000150809208039eb000ac4802a08027ef0031d880347713900056163504002208018a70144c080620590ec00642e3efc00900800053080035905e2e500089111ac024421342c009ccb7174010a0800b6500805080100829cf5000a5080140895b7f0000c8805a0800d4f0013c4802a2d842002280800aa92911f080d808145df00032081f2080118101130c804808055f3001e8c810208005f33ed448801608018850090248012080031d006cd880f6088e8e50000cc80060800239034620801e0878d1900012c800e0801a6b048638806407fb0000622bcd8c001ca4a09c00b40802329021e1c803e03b360001094740000aece487c0008022894003a084af590002a08054080892700a9f880b60ed87403e4080065b002f44801c9383c4000e075f70001e06fbec00b40808ba3001514803c0236b4000a08003a90129c080b41493b800fc06a26002d6,
  0x8276f70000e48084267924002c08242090001b480403d1574001e0804ee9002cd0802c39ea0800104f44180194080230900251082bc01b1f80426063c3c0036080f40001e1528d40036080095923f538808c080001d7dba0080060370ac003c0806c73000814805a081039f0002788048273b4800707bdae800aa080b8c70004ac80240442cc00183fce5c002e0800fd300651080180800a7f007500802a08f814005008046f90008ec8058080263b00117c80020807ba10004a8802227cb64001473309c00060808143006fa08004027108000e610f9c004c0818c97000234801a080bd9b006a10816c8d9df801b2020fb403a0046dac011c35f27c004208236d5000118803a0801cf900093c800208001f7028640806c080d44b000ce8802810000ada05cd88036105624002a06c7080038080152b2803e8801c08077ad0043b08090,
  0x266ad80026094982500001c80040b83a4006208038e10511d080d0039f90000c05b42802b40a38e4f0000108070080944500297080e417da3803b410ba8002280800e0914ef5080441ff2e8001208105d90035b4803c01e5e4003608068710009e0800c0cfb08001e01c93400609594bc00480395a40094086c52900003c80088aa66400280801a6b0528e48002328750000a08003d7008b74800c0829f8d0005ac801e05ede8001e08ac74500009c80560877005000020805ec3f02400120808bbb005640808c10000594177d880520801253009144803205506002aa0800a85001d7c804408958400fc25a96c01a20800ffd0019688206bcffd4004608029c3004fb08062081e697000cec806608005e70028a08012080309506920c8042080014b080038b04a1e900580313c8000804c2e8010267e7540010ba7cd40024067b9c0030,
  0x80380b009420830208012c12e41f481f60d13100152080074f030ee482b20499a8014a0801163017b4c80120863b0000408007cd01e918800608001f7007584801e08003ad006f60801a02cfb4003a080080f001f08800c084b3850000608014030c38001e01cb8c001809037ff00001c80183626a400a01a094c0048081f51100009c804e082b05d00075080120c71dc004e2a1f50001e080259f019b0c80542a651c001e04abb0003008004933e3cd08032080008308000b50f229d000429d08400f0080307100ba3c8648088965d0000e4803053a80400fe19c958010c141120000235c92c00100e2be4003e4370800024080016f011e8880160813f0d0006548032085e20100002880ac0801e2f0b043080b019075000840800125011c388004080087100eee0806e08008cb1f3444804c0800b5d0025448026080b9a1001960800605339c007e0802027004bc88028,
  0x4311c004e080109307611080141ce6e800280801a3f025ff880180800ac11b0ee88024080259d00276080b608065ff012964800a080207d02d66080bc02ad28000cc355d0007629ef14002a0800295037bf08014080175d2be11880481d6f48001c0801505049aa080260b732c00a2080012506c23082b808003d701f8e0800408002ab099eb880420838cfb0000fc8434030bcc014808003a917e434800c076c7401762e03b800280802f450247c880380804f3f0127b8804c080001f080014b1ae5010096a5c8dc003027b124000208c6fb900005080521d6124000607b540002a141504002608002a500a660806608000ef0913fc804e0802eeb003fb8802208031ff010bb4800608002330070688096584f4c002408007b50078cc80240800287346df4800e47e6f000420ff884001e08044ab0005f0803c08926090000c8804e05113c00105b6f5c0056049b100028,
  0x976b4000c08011e703373480341e49ec00300806b87000744809001bd2c005008007ed03128c80360b60c0000a08000830327848060476d0c006e080756b00529083640829f11000138817c08084230003d080ca1ceda4000608000652395b08084025de8000208006fd003f14803608038e30036b8805208005656d392c802a0c2940001408a405700005881ce08006230066f48028080103f00d7f4808a0801de1010398802628882c005a088465b000028802298c3ac004a60cdc000040800065085de8806208037030056548046022c68001e5ae39400440bf1621000004802a0969b000541582580022081da3b00180c8020082494300008c84ea0806c5b000210801e08003fd003f54800608f538001a0800d8d504a9c84c20806b5900161080541be6c800060800d010e852c8018cd5c04004c2692a4001e0800043133bd8800c080020b0b31008002088da250000c48028,
  0x80050b24d014808c1d2ce401720800e570116a0828a080295d03f4f4805802b4f400ec080166907ea6480040801a7d0063b48008080045d025544804808552fb0000c480100298a40098085007500008c80700823c59000ad48056080004f061c00809c48a74800c603458c00a07fd40c00240a76dc000608008c305b0c880540808f230021008020080046968bb408004080a98b0043688018713778001a2df8a400e40805c8700f36482a60800373011440803a4fb774004884e25c01a63482500198085cbd3000140822e01d5cc00462ef0c8005c0809b450047e0802208055390009cc8018080094f6722c480065eb8a0003608003a90201cc805008016e5001a84801041f64c003042e07c007808008ef913104801a545b10004603165c000c08000e30800133023e75007806c00c00320a56b800040411f0006218c3d4024a08002d701b07880e6,
  0x80305502a0b481be080062f0de3508034956ad800626fa78400189de9ec00820471f0003c0800f7f009348803608020890dc404824608168ef0003c0805a080085d01d13c80cc19acf40054d2608400740ee594005409029c00701e47f400200f974c008e66df80000808017e1002d10806620db84003a081120d001a708044089f161000028805a080269f0bd93481e0080002b0eca0482820807633000b5081ce66977c00580805d5b0003e4800c08000896620ac80060800233008ac0801408652cd0000288022b063c400960c18d80074081994500014081860808a6d00044c80283e66c40080080380500ed348016082d289000078801201efcc00540a1a9c00200801d390068b48030080240b001b5c80b244c898005c02687000520a9d6e900000c802c5d236c005e8c1318008433db30007808001f3008b80817a0808ec0138,
  0x167f7800600803497000478806a0800295096924846e08090c100022880080800445272288800c08103c30007108024040b28000a531a74004858332c021011bb9c0048359d54004208001df0efcd0801a2e2d3400069a3d5000180801d9900f8608064d1c448000e05a13c00540801475009974803a0800035080006b049b61004a16900c000616af80005a0800443003e6c801e080bd1900311080846c8a38001218df1c008a0800905c099d08034080008308002d70c6c79019a08001a300cbfc81a2080d2f1000450813806630000780801a1100b31080200803e57048b508034080511702e75880aa7e4afc01e4030d1401b21238c80012080011983be2c80b2941160000e0d2e84002408000ef02848c800a080cbd1001968802008003cb0763188004080044500c5a0808a080b345000324801a024688005e119cdc007a080177b01d42881d4ae1c0001ba,
  0x211380014080006b1adb00803008061e10029608078080057707595082e808043a500592082a40802f7d005f588032033fdc00960e3f68002e0807a69000b4c801832b65c002a080020b09d2d880180800b65049b788036093ad4000c08009f5002094801e08000fb2fa46880440a26b0002e0827d8b0008c4802621bc38004647931c005a080083f05398880020646b40046208248002609272c00661860e0012a0800b5751e61c80500ea56c0024080473500036480a00800d55144774840208005db04ed20804e0684e4002a03009000320809bb10014bc8012565538006044b0a8002208030010312b4801a77da7000f0555710008204e144013808000830404ac817a821d48000205986c00c0080b94003a080096b012750801e0800617041e7480081cdc1400060282880004399030003201ab5400d2,
  0x8018df0598c8802a08363400080807efb0008e48076080098510de9880aa0800d01017084850208000612c2fb080440806e030078c880760e14a4000208015d7101558803602ed0c00a61d1f0000800800f25012e0080820800955114264801a08031c30025b8800a04d4b4000e02453800044df310001a059cfc008e1809c0000203eee400120803f8b0012e882bc08082810010e0801e089327700003c8030080028313fb5481260804c010333188002d35e44045a0800151070e008014080338300180880782373b80136d124ac003c080eea30003cc80ce331ee800180800335030418801607e144000c6d773c00382d3d340010096d14003007d8ec0038080138b0322cc807208000b304631080a8063ce0001208072ef01653480162f4810002c080565f002c688028083f9e50003a883200804b6d0057b8806416932000246b54b80078,
  0x25ba2400dc122e1400f60a0b48006e08004e100370c808a080016108001eb0cbb2900100800bc300136880a40907f33000010804c0803e090021a881a6080094f01408c80e4060884029a055990002808006a121e7c0806008007bb87f78080f0c440a000d48e2fb8000c080796900056080280800089080009d0203d1003053d390001a035ac400840800a8b34b5fc80820802069070cb08014080a9930002f880286e3b3800ae08046d300ba6c803808033eb002bfc8058081694900024c805a08024cb04ba9880840803db500a8c08008a91dd00090085640d0001f0802e08000e902a63c805408c4e95000054803e080428500b030817208009432143ec82ee01f7d0027008001a508005150091b1000e18679c002a080743f00038080061ac5840078080127d04962480280210fc000c080a03900273c800208010210172a8804e3d687c014233d1e800e4086a9ab000090805c09c61db000008806008009e3029c988070,
  0x800287010428808610ed940172080001f08000430dd6e9002607807c00064cc6d000280801e3d002100802008002c50215c0813e545134030408000e90206348062bc58280004080017b5be1b0808c594f28002a036814009008062d700808c838e8649d8003608eb24000806c82c00580800a93b50164800e08004c1012b80802e080455300072c80509b6ffc0010024aec002605a2380028096c4b3000018805aa7ac6c00920800277015df08082080014b00ba0c802c30fa9400481da98c0028021ce4005608000e90587c880182799880004836bb00048082d985000b4081e008000c101ba808090542ca000d2080003b05fc0480e62c18b0002408095e9004da8800c08001a5497950805a08003b909f67c804e08154010001408046c3cbac002008000ad043a74802a080201b1644e0800a02535c003c64da5401144ab1040080,
  0x23834000a0803bcb002a308008041fc000be080c98f000bac80aeb2e498000808082f90005c8803a08033a304d7fc800608005c9007ba88018080009716ba38801ab998640036080071f0069b882ee085dec00a20800407044278802201acc4005a0804b0d001a70807808009f702e38080240810b6100241884c40800e7d018d30801c08cfca900004880320844f270004fc80061c2248003608007f7202b2c800489c7e4005c08003a9009554800402e9a4000c08044a1050b2c80e05dcac4003aaf29a8002404e9c0000244be340016080875900d7d0800803f7000004080017b00f7388072083c12100027c81760965a8017e05d054003008006a1b48c34845e080305b0007d08004080045d0261a88038080439300b8d8803a080477100035480600800977146c04810808011590225cc80200f1d74000a08000c708000e503570100020800bfb0701a480288a0e7c004464cbd40046,
  0x8001b1416c0c80225c371800362e8e040054080107902040c8006080031d01b228801e02e8fc002cacb25c00520e3f1000747db2e8002ad3045400b411ded40150080009501dfd4816008003ad7ef93c806e080a931000f508064081aa8f000168800c080654b0035d0801408000c5080010d01926900340af440011c17f84805e0080044f212bc880126d0ac400180801163001c1480080823be700022c802e08002ef07af888068023c9800a20f009400d85bc21400ea080e9a1000f1080941375f80014548860000610193c006408115d9004b54800e0800b47071b30813c0800565003678801e08007735ea0dc800c08000970f7a1c80d208001f306dec0813402d4b803600a34c8000a08003c785d79c80301876bc00840445bc002a0800b1b21d78880b4080008301c920804208005fb1bab0c80020d2a48000a08008cb074ba4815e0aed3ef0000088012,
  0x1f8900030080089f3415508024080072700c22880ec081aba900011080642f03b800b0613ca803000a3ac802681ba3f8003c0cd4400096080052903e34c80300dbec400320827109000f708064080004f08001190488e9024013222800360800d5501785c801e0425a00062080867d00e27c801e080175d000aa0801831e85000120800f0701167480068087000024080491900c1a880424196b4002808002e70161ac808008308ad0008a4807004a57400b43fa32c00200d801c00c40837c630005c480020b437000160802309059814800808010c105846c808a081f7ad00178080540a3aac70000088048080094d002438809693444403ca11ca7800da0800509009d9c831608004270338b8800c080014b01b1b08030140b50007e084ff9d0003b4800e0d88a800104544b8000208001eb714a6c80e401f514004c080229d01178480380a477c003c,
  0x8001c1080038f036df50010083a0c3000744804a030f38009a01f674000c0a74540110080180705d5e4807e0802683004fd08448080017b0cc9608152083a4a7000124802408000f1415db480220800377149c7080241ac47800061b5f04002442f48c000e0801369027f08807e08003a1004cf48004080133701376480b429e914008c1edf3c001c08036b900359480240817ef90002ac807a0f0dc0004e080184300be7c8048080023300f62c8016607fc8008425bba000e008fdfc70000208006055ae4007208068110009d0802208207af0002dc85600800fd1003e24830608033f1014920801c0831ab9000078800c0802ac50414f0800681995400200541dc009a083345b0003f0805a08d14f5000024800e08017630eb300801808036cd02fa7080f60803e11027334800a13c530004a319684003c0803fc000c35da34002e08004a3a1c610800e080020b08003fb00c6dd006034d5dc0022,
  0x3c06c003c08000e908001371135a50072080ee63001b1881b8080229d0ccef880e4180000d90b8c0803a06f204005008013af17845480ae080321d0456b08168b54900001c08044c9022128806c7c827001ee0800f0b00328480240874ef7000044800408002f501968c8012080010f080019102bf210078080c829002670808a08006fd138b1c8002941fd800300830bd50001e880ca4708740072080e357000cc0810208c9dc00a208076730031c8801a08023530007e4803c08007d300d91c801e080058101621080280800f43008340802008002875c5c00800a080e95f0000fc80480322d4002408000b5291a44801e02320800e4096722d000030800c08067ab0009d8801e87fce40002020de8006418acb0000629e20c005c08a73c00be08000e501f950803c080b49d00025880180800d8b2d49f8806c12879000061ce5ac003c080161900294c8006b552a00006c954b40018a17d74008c,
  0xf79e8000a080184900af2c801e080141b046ab8801e062b1400086d2f2c000a080013702e518805c2163e00012080bf0b001d24802836d22400660802395000a2085ac080003d175b48804207ffbc0002080006102c84080120800373093ecc803a1ddbb800600803f6501027880b008000ef0800269041439007008009f743e078800608078e5006c548024da61cc0012027ed00002080d259001c9480060800043059ce080780801b37028c3080280e8da0029c05b688005a17282c00180888cbd00001c800c26554400900801475001aec803408020ff03447c80440800493010634803c1f8f34002827429c00d2089970002a08003590481d480480849de70000fc80c8080532301b55c8052080431f04d59880aa01ecac025c08002ef9b21dc800608000c1030f008044080d94f000e18801e0800b3f060014801c0800aab016e54807220106000a84e8a30002007cdf0005e,
  0x8000bf27f8948020080025933af94804e080021d031bc880121c70a40004080023989ff048008094b7400c0080de4d0019e4806c199f9c005202fd90000808002d77c5a60803a080b2a900a7ac803c08017f50059dc805402a024000208001a31c1438802827bda800380aef38008e02dccc00062a2d6000a202f5bc009608000e30946b080c00804253005c10850671171c0154035c0400ea080015d0443288012047e14000e637808001e0804801000d6480420902cdd000028804008001b101207880440803d4305ab60800c0a1fc800183f5038002408000c108000df079a5100d60801bc5017f7c80420800c072ff160801a08ea32300006480c027934c015a0264d8002aba203401020804459002d6080aa037b640010080107b150d2c806c99a97400200800f4703f8d4805a738e20012008001850ed1a082c45689e8000c086bc0003c,
  0xb69218005408009c7002950801c752e980032080083300233c838e65fb08001408055ed00c850800c080160f000ce8800601a6cc004008022a3001944804230c55800420800dff0174cc803c083068500050480140c4b8b300000480280800dc777a42c80e0080acbd002f5c80727897d001fc080018571eff8811c0dab40000a08b1a7900006c80868c4520000c046ac8008e08000e904203c80204741b402e20800e7d05a0e88076185b1401ac088bd8700001c8096080059f01d5e88046080a3ff00e1e480660800655002760800e019e340030598144004c08001670b89a48006080020b05ec8080361406c40024080031dd7753480120efd18005a444354000601b768001ad4dd640022ddbfb000020560cc01180802683022bb48188409b0401b47f749c05d808259870000ac801c0800bcf0139748006087bce90000308038080545f007fa0802e,
  0x8009a9b4201c804a082a2c50000708060080fdeb002cb080c6080006b08000d30e592500dc0800133039c84812e0801723008c50800a080657100bcac80140803e290012ac80280fd854003208005cf0f69a0801208001370b17e480181109740016080821f00f7e0803808002ab02b930807608005dbce6de4800e08001af00a628805202595c009008d8ddf0000548038183e0c004c01babc0036065d30004276b54c011032cac4007612156001b206d29400460810c3d001290801e082ee79000594801e08000950909a880f0a00308018008016090151c8800228a2e400121f11b00028077ee0000608013d500216c80ea02e080003605b86c001a110ea0002406a958014808008bf065238802003c92800247cee8000a80800bc3003770808408002b3432bc8808a080038b00716c81d208029ed0025508344b42eb801061bb364003c2e82ac0056,
  0x823b1b000c54805a080735700c51080020ad39c00e408013370b90ec80100a85dc001806c81c00600807597000264802c03d64c005a019e980034080268100e0a08056080663b00292c804801fb8c003408006df0f8364807e772e00000804fb700090a085f00006278b3c01183651e4009803364400b20800fd1073800802c03a5f800520808baf0034d4803808016250aadd482a6136688045c082eda7000970802e0406140036080096b2954e88044080044908bfc0801002c8e000360800ceb0d69748048080205f0913a480380828169000c44805e0800101151848801e080042d00c384807e0a17c000781aeb9000260800ae5009c9480820800b51005b8080aa08019fd039034800c08008dd01ef64803a1888e0002a080de5b000564800c0b2be40024168c3c0038080115f0042ac81d433a6b4042a083bff9000180809808029e3005b908046,
  0x31b30c008a08009c702358080ae0801a051cd40c80060800649007338801e0800acf015c3c800602d150001a08000ef080028706c765006c0bac2d300000480241cff0400040801307045f6c80ba05fd000006080010708008bd00e5ed000c08018770c9bac801e08046c900702080305238c000304177e0001e1d7f0c00181900a400240801faf0012cc807e080848b000270804e080024104b114809c907dac000cc0ddac0408080043fd4d77480f0048c3c009e3c0e380166c58b9c01ee0814d0b000c1081ba082e6a9000abc804a082554d000b7880ac08076b7000a50800e19a56c001c082a0d30001ec80080257ec003608039a101e04080106a4820000e03c3440006a2d2f80018080074508007c9002769004e023e3c000a0802fd10012788030080d82f000168801208004c70044c480c208006cd4e78b080640800b4703d96883a40db70002f808021590139b081864a84c40030,
  0x6ca38001a08005930bb594804e034268005a2f8f5400dc0f1a4c00180465e400120800287159f78802a0802c2300bdfc8012de0b700098086e93b00008080d008000b5029d6083de0824f850006548372080877700024080427659fc009608007e10027f0800e17c7d400123812b0003008002cf020db08072080041b00509c803c0806e9f01a5c48094531f9c0008a41c7c00426826280046082f7a70005ac80082961c400420802135000838805e0809ac700345c8020083bc6500025c809003ee1c004632097000023824e4001609b3a0000c0853f8001469b1e00012090c6a900001c8012080006512e2d8801c129ea0005cc02ee800a8080c69700224881620801183001b148288d06de402dc6842540078087e5c900005c802a20b71800600800a8b073ac880120258f400220800b7b002520806608002ab24672c8060,
  0x800a57003bcc80300802813007c9c801208089570002d8800a7c0a040066d799e80062080244101a764801e13e178007224e3cc0094081050500182481940801997013ab48072080036d01cf008186080624b01c09480820815aab0001508020081bfa7000cd0805208000f108004c1038d0d003c225e7c000c08006850fd044801825cf5c004208044d700b0288038081a64d001a68804e33817400720804b0d01e598801c081cd290005a0802a1ca244000608ae0230000c080d8080015b01bc3082301a831001a20802b4b09adf48026036a60007c089d031000048804a080136d00610481ce080001f0800029304cd902be0accf40058080059f1eed6c801408028310027c4814409103bf00001c80100802d71001d4c8008080016f01f2c480040841f11000054801211274000720802f7501c1ac801808007ebad5a4c803204d398003c0800e87042790801808327010002e0801601e4d4000e0c3058000a7ebc040006,
  0x1cbdf0004e0e510c00340802e3f03c7d4803c080793f0004448044080026b04780482c80801933234c6c81b63c3c90003e02591c004e0802a6500669880fa08129e3000804800208025f90007008042422ad400480805ba3007ffc801c70edec04e2061850001208006491de45c802408131c50033148010080098fdc413c802a1f4bb000120800065080008903591d000e771530002408164a1000118802208e7940006080012508009d900dcc9000202c7ec002815f87c0044080b7a900017c80720800edb380ac880220802af1006384805603fed8010e048284000608007ed02936082140805f27000678800c080055d03306080262308c4000abf6dc0004209ca5c0018530424001e080285b025a70808406e088004e69c5dc00d20800a7f1b973880960804db300426c802a08033a300c408803801b418008226721c01d005e12c033a5a16800002,
  0x8010af01cd3c802802ec8c0044084f8410000dc803a089010008c33251805fe082e0ed00006c80060801349003bd0800208000c505210c80300810111000e6c807c2f850c02ba01a90000e40803dc10003c88016a33284001e08010b117c730800e81f44c00960800b65004aa88006080096b00bd74803a0800095026d48801808044bd000648805611dd3c00640a35fc700000c803e04206800460800071996204808c0800761051874801c65def4002c080170f0013948058080b03f00614480080804577000a6c802e08025ab033138803c08000ef3eeaa081b80be93002ee49c1e4010e080634f0119d881d208003b302dd5c80aa33a040004013f140000ebe7624000455077c00143a0e8c0016080313908d378803c08d1ca1000030807e087fe5b00003c80da080099ba85aa081129685ec00320b94b80042079a44001024a23c001255e9f00020,
  0x8d081100008480a2080a29b000bb8802ca442800006080067900c2ec800c53cfec006608002ef16d570801e2af824000417951400142a60f4000408018b30034748104081d1770003bc808209e670003008f7f000440800f31162338826e7d69dc019208009c700661881200ca69800026d7aec000c0812f4f000214809a41a49800c008004e1058548832405f01000360800503014094801404df9c00660df3900030554b10000a1107b40002080013d080017b011fa9001c080305b0039c0806e0802f5705dfbc803c09970400665d12e000180800d1f003310807808000c50a79808022176dfc01460804e910059f0800408074b101a2f880500804f67005678805a08012af00261481ba123ea001080801b6b03cab0801a02509400160831ddb00099080488ba9a000320807d3b00023c80242842f4001c2d672c004a3c80a80096,
  0x504638000a080224b02061c801e0800a930077e8800e088f3470000948010080095f741a5c801464ae340006700288001ed3589c0036080405d0027408028080477100b67080c8080b663008da0807e080130700328c801808004450a5cac81800808329001ccc84e408017e910eb0480660800301199320801a08006072498bc802a87e4e800c6080432700088c813011d51c01e261f10800ee0801505001344800608002f50153008002661624001e4fcf40002a080206900e24c805808178210004748018080023b231bac805a0801c45007e7880900975a80086030c04005201bac8005001ce68001208147410030ec80e4080599f00260c80fa04e408014a08000c175579c804a4135a001300800329355e008048034e90002a80784c03fe04d2a0003ccd853800780218480022087687900006c801e0a4d18008c080254f07e02080182a5cf0006a,
  0x800359d9dc0080362c95dc002e01f8a8002cc3fca00010087fc0001a080f5830021d4802a086d980058b98bd801e20d93fc04c044b38c0018080fcfb00020480fc08002e7d3497cc0180803c89003e64800202d6b80070550e180078050928001e080002f5be24c8138080050b05d21c801a0d80b800120f1d3c0130083baf700018c805008007bb0432948006080254309f63880782b1d880028082ffe70002e880388b32f8000a9eb35c0086080058f096608800c080284903bce080780dfb1000ac080095500655880240800dc7021ab0800208003cb05800c801c082673100081c809808055b10037dc859e229c08000c080080f705f3080201d8d30002e5339c4005c080a4b900094c80722b7968002e1f361400b40800115080014b1cc71d000c080010d9d9cbc81e0080011903930c801a08045ad0004588016080526d004e8480d20803afd006a688068,
  0x80075501c800805408011812daf38802a084f0fd0000848030080370102bc7480141638140024709ffc00102b21bc00380434cc00de08d028014a08012b515d834867808026c30043f480d2085925100004080060803ad50029d4801c4c356c000c1e7f140072080045d2d2b8080662f03640012245730007808005990dc0e08006098673d000024804e0800acf00997880060801a7d0c76748042312588001a0802975026c3c80960800e57006388803a76644c0018080102b00264c8002080917b0009a0801002a6c0004808125d700021080da0813af30001048102061d3800222ebccc006c27935400081468f4000408010bb00171c80841c6fbc002612c5b000700a5db0008a080bbb100683481140e3c7c00c00801d9500648c81580804ed10201a48064d5c0e4004e08003b90246c0806208000a308000a707be6d0096080013704c45080460811fe30014dc82a2,
  0x802635000c1c8028080067f03fbc4806801a42c024008311f900033481b6bf7f280270085ec5b000088801e0801763000c14808a10001611c6718806408000d308001c110c111003651fd4400720819b730000c08098080077904db70800407876800e404b9c0003202801c003a84cd08001e080295d0040ec803210c86800480803307001508800c081565b000fe08058080006b044fd0802008032cb01ca30807c050ef8005008005e70063e880a036a2780072080014b00e70c80300804b3b000564802a0801b2f07a340801a49893400220a60980020794798004602d5c4028408007c3011744805e065b98031e0800e090016bc823a08000ad08002ab04c8d9002a082a7c3000084802081925c0036ae8a880084080004f05f780800408021a101642880380805029018da880122062f4000c0ee87c001e08137e3003f70808e026424006204b7d00028080151f0ba3608030,
  0x80432500040c81d40cb1ec0054080dc9d0036a4803c1dfb4c0022080349d07b4c88086080013d08001f700bdad004608022850f9e40802008224a1000380801e08003fd01334c801c080060d01f23c8042057ca8003c08024a1000ab0800c08003df0e4a98803e02409400460800761036f30803c0e5c08001e0bff1c0006a16610007e1719e400303000003dbd344800612fee8013808a3f6700007881040800443008110806c0801a8900086883de292d24013c03ddf402ea080002b07a21080360ad2ac0004080320902b47c802a08006c51e0bb8801882ea98002cd6a26000884b3a50003601f1f4006608001bb0145c8803c080007f0800095229021001267ddcc0002080a4ff007eb8801e02092c01bc0801115141fdc810c0800a8b103554804e08000e901851080680800481018d00801095dc600036b9f3c400060cb0e8002c6f0790006a080002fa5b5a48014,
  0x5d13800020800af3011ccc803408000712337e480440c5c88900000481ce080016704a06880cc08111e9003400817804b6f0003219f4fc0064080fe750000fc80060802ba90048a8803e97b1cc001e08009070faf6080a8080103f023690801e1fd1640016d41b58006608079f70009848042082c9b7000168801809f69cf000018803208002870065d4801c080033d192c0c811a04a7780074c7a8d000822956bc00500809a4f0009748012082190b00090880160894c7500003c807a0800e71005f9880e246bb0400f204466000942a15a801e6052704004201d8f8005c08003015f8c30800c0801591001348802e080089b02718c800e08018ad1a47a080280801d87007f50802608075e5000a04802436b41c002a08000ad08000b5055d4900dc080c28f004830805a08011f500927c8332080006b08001070fd44901f00800265009a08801e080f0bb0024fc802608003d1005530802801a6a000500bf980010e,
  0x804561000dd481ee0810f1b00335080580800641b328008002083b24002808d82f90000548042080049300c3788002080015d08002b3026c85001008005a789b56c802081469c00182926ac003610e928002a0802a4f000d0c8066684ce8013222aa5c010e0800713002e88808808004c100a2188018080d9a5000288805433ada0004808006fd77e410803602966400386a422401a826832c005a0ca9500024080f75100073880440e072000820802b9904982480fc08003c7080041b009175015e156c5801f2c4eac4002e080102b004cc8806808002410080c8806c080a22f000640800408037ab003d988090080014b00e0b8801e0f06fc00365b66b000080800be9007760800c0808cab0001e8808a0a7c9c003cced7f40096080001f3abf10801e29ca34012008076330032248004080c3250014ac80127abbd8008a080425300054c80f0080d21f000a4483e0080195108c3848046,
  0x6c744c0026080961f0023308046083b00f00026480fe082347f000358806608160090000ec8060081fff7000a648004ccb7840008061b7c00a208132b50001a0819e31993c013806593c003001ba6400ac2354c4002a0b5d28003e080119b03df8480820800481011898807208002c500ec4c803608015b501285880240802507002730807208006a3015e04800c0285cc010208000e9030e7080140839cef000088813e0800f2900134c8388021f3c00060826fb7000c308002021a3c001008001a5ad24ac801801a8a4003e08002a1025600802213b5c4000e579320005808a3900002080075100d7fc805815831c002008013af07c5ac80249e7cd4017862ff1c010808000a73b53ec802c0800d210ce60c802840c6740026368e40001c255048003e48457c0058a9a274009208001c906c6588094080146b3a9830838c08062d70129f88136,
  0x80008365e99480100800e6b01b8dc8194080471700b02480fa080c45700367880c80800c910014d8808a4e094c0088080004904f1ac8036929a18000225ac84001c3a1f0402360801f75002a4080b80501f00032492784000a091e59d00001880200800c616716a8803a03e3ac00440800655005fb4801e080023b378ca082920f98dc0086080061108007270037d1004c180001325bf78801e08021350095dc80960dac7000983374800142080252702354480b4080223900507c80066cb928001a08050ed0056848018085092100034c800a03dd7000fc06e4d800680803e2f0009f8808208007f75f72048008081d00f00014c8012080146f00253080f4080062b002dd8818c080006108000c1806011002c59192800221ae98c049e080b3e1000168801208020b90512648018180c8400200818629000914803008163f10003f48012080062f0f2620801c0808c1d0099188014021dc000400817beb0006c08012,
  0x42562c001205a6c8006c080025f0e9fc080720824ecb000134848604913000240b7132300000880102db7a8001a080001f187f7c800c1246cc004e0800f6731d300801e08408c700015480221ec780001a0802359086d44808a089f54d000038807c0806ddb001d40803c080055700f048803c0a9890007ab0a0bc00fa1ee1d8002c08166a3000670819008015830174f0814a0849e4700015c800c080012521d5cc803c08019fd020544801208050ef0002e880fc08002ab071f7083ae23406c0084430fa400140800c5b3e339c802403cd8400041cfcbc0008085e39700004c80300800a2185f1248016080792b000858803e65399c0004374d9c001a02b78000601ba940017e0230c40056192dd80004d8ba900062080230b05ba54816c0800a8b159504818c080161927f024811c0c5c8c0054080067922549c80100801da50007a480080636940084,
  0x805bfd00b628806c8525a0003e0801a870d3eec804c08000f100ecdc80062547000014260f38001c0800ffd01cce080300801f7b01464082ee1b383400a408003350053bc800a01dce80026ad6ecc00060817789002810802a03e24c0018030484005a02c8b80094080df00312025f7402d6169980002613884400121209d0003a1a1a5c000e0800313080039700e781000c080146b0342f8800a0819945001074807e0800d2d2bc3988014b6b93000a808058730003a080d608002c5007d1c829a0800139d74000804806ba300026029624001e07c828001e34affc000cbd2fcc003c0800a93009ca4801601c290001408002591ae95880061bdbd40034081b1670005dc800e085402f0001e880120876bc500005c80780815f7f000b5c801c20010c009624cfc00044190dd8002e3b5554001e082ce00032,
  0x804639000838831243097c005a08eb30f000050807644b5b4008629eb0800be0837a0900078c8218080063d003e5c8070028cbc0126a9d8e00054040cc8008c0802653000ce0803407a6e80026081b29f0002b48022029d18002608030df00062c800c33a72c000a033690008a080017f00dee480300a552a700000c80387a89b400240802185003bec80406909b4004e47d288007a121dcc007809f58400180801cf3002414808408031d501a66c80be0804c57000a5081860803c53000a8c83b608001672e87b8801608001250c08f4801208072c70009d88014080c6cd00122080181089d00058080268f005880805a08009c7059c9480440803feb0011bc803c089627700008c8072043c48001c9b7870006e09688c000c03bd4c00601af914001201b7780048080392f04b1b8804601d9ac006e0b28e0026a2a4f34018a,
  0x80316100593484700800ffb1d560c8018089167300001c80420800e1703c620805a11d82400160802e970012c0800208177110000ac806408024b500c144809e1ff0b80018080127d0023388006080092300233c80cc5d895c00d809f4ac00a01f7a84003c05ed1c0066080109d2a06f080d23242dc000c08008330256748018080010d14025c801a2833d00012080481900b70480162399400038b91d1001c0080052f00b0d084da080012508003f504a755013e5b9860000e08001c111b604801e152ab8000c0800fd30053f0801004b690002a05e20c000c300864000e08003b9b08d6880340807771009f6080304fcec0000e080946900280480f02f720c0006031b380082080f21b001bfc803ca70e1400de08001c123a0008026084d58100021480520801741017f7080720890dc001a02e838001e083d67900008c80183e404c0042200000508000975eafd90180,
  0x80015d02a8dc80020813e8f00056081000f37200024080229f00a608802c042580000a08011472cc6ac803208013ff006f988016081c8710001a480020802d4d04fdd880280805f9500ea48808a08001df08a804801e081d81300034880720290ac0072080360503e8b0804808001510221a080180499b00018ba0a80005608047ed00cb54803a17e3200032cad7c40030bfbc2400580801d890032c4803c0fb1b4005a3a2240025a0807baf0031248270a847e4006a08004eb01d80880a4080157f01585080040801079003dc8801a081960f0000bc80a608064c1005208803008002ef00dba880a4231760004603e06400660801609011bf8801a080021d02a56c804e08002331cae2880520816f510012fc802a035c40005045e96000340812d250005b8806e1365f40030081013b000644801c9b91b40054092d88b00000c80302c93ac0066027c3000f0046650022e,
  0x2dec4003c08048ef005e74806808e9beb00003480ae225f58000a08007eb00b6c480d4b3746400526ef8680102080169f011cc4c1100800cfb046e6481a22e5ae002700800d030203408168080bb090081f0800e1101740060094b75300002c80544f5d7c002e080f5fb0056d08018081f0e700042080480802351020670803e0801645000bfc803419df4c001a30996800ac50832000060806fcb00225c80020800185de1f70819e08004070184cc8058080363707e564800607183800b4082f22100015080560800d3d01316c8082080047f3cf2408074080aec50011f88030281a58012406d8300020911690026408237970002d880f007c6b802040801511003d4081806f0140001c0800a99146538802408038c5000540800c0816ba10002588012080085900383480420800071080008b0507010036bfa3b4007e03817800240801c4500ef1080020802beb001a44808808022b7013674800c,
  0x7b5eb8004c020940000808003370f4670801e0722d40004080139301029c802a0803ebf001728802c08046270069408052022a4c005008046e500107c809a036528013401e2e00120080028340b82081c6086142100015c8018073ddc00380807ced002d34847a080003d0e7e00802207a4fc00060820377000e10806805e120004207d10400700800acf72e8bc802008008c300dccc81080828a03000094806a08026dd00094880120801d530376ec803003ad04002001f994001e0b65c8300000880e20804f7501727480c22b4ef00244080db31002268800808035e7000cf880280807fc9000ac8810401a720006c080114524edb8802808008150431888066080038b080044f00542500180808c3b0129fc801e36c6c00308024d10007c080052f2efb78802c453fe0004c08eea800067bee2c001e2e338000182e83f000ec0925b801267525dc0010,
  0x3244c00281f64040008a022a4001608007b52910a8800e0f874c0040153054005408044a100e5bc800c570ce4002608925b70000b0802420006800520800ed1173ff480c272d600013e0802197001094815408003df00f11480b00866e4004608000659e3b5080f00800371009ff08068089896f00004081de080e14f002f9480a40bd82c001e0800bf59d37008312080006108000670a22ed01060805617001c508008937240000c08000d3027cf8801608001674877ac80140801df90023a4801008002d707263c804e5f056800063c408c000e0801d710131b0802a08002e708005d100e72d007622929000660800191032c1c802608003592b8e4881800aa9145000008802a0848f41000184803a127b300056081b0310000bc8066085986d00002880b2028524053642375800d808058df000f68805e10c89c00300801d7b13464c801408027e305666c810c075a140090237cfc0002,
  0x1c490004648f54c00c002edf400303de09c000c080930100cb4c80241d3c4c00125c8d400014080686b000638804208054c50016fc84181488e4006208003711f0d60840e22bb44001608000b505f118804a080848300032c80100240cc00e0876f5c001008002a113e8f480081111e400280800d0349d40c802a08001e7b73810800202455c002e0803b8900efd080860806fbb008dec80ba0801b05000d908006082315f000ae480283a43f40032080055102ef1080541eafb8001037e048012c080009d0800119624a510018088c0fb000060801e08051c101511480364371a80056028724002209ecaab00001880660805399000d74801e319b00004a079e9402340817693001fac837212ae2001480801a6b005430800cd45db800440801e07025bb0808eaa2f740044049c24005208010c909211880e010e8a800960231d4000c,
  0x80538700061c8036286f30000a0805461001a94804287fd08002c080130d0101e0804c0801f97002898805616a89c002e08235610003c08014080002918567880b20800be1068d9c808c0d56ac00825ad6680018080046311f74880120d1a9c0036080023b934b78810a08027550e086c82a60b3d585000008829a3be13c004c08036350059c4803608000b508000d36078c1001e080c1970001bc803080b0a4000cbd8b4400429dd7a800c20804601000f74804eb20bb8003c04825000ee0800a9300281480960809dc30091c882303dac980148078b88001a7725d40054089601100002c80106e937c000895adb4001e0800f2900539080288d9420001208002f901280480a2277fc800c0085b19f0001388092d9f95401cc080085d00369c80a408212d5000a6c8012080149901df30805a5028bc00dc0998cc100000c815e39740800060c7c9c0036,
  0x80069d1b08c480060800409019410801808168d90012008024193db8003e0957247000034801c08000ad08001c90bdf9d0014238e440022890388000e100009701f30c80820800b5117f0b880c0087ab7b0000788020bf414800d00800e0977701881c40801b31000df0800a0807d53001494803229bd9800880ec44800b003ee4800100851ee700007881fe0800ad94ff8e4801e44e710038408010730f1d8880c631944c006860649c000a08000fb080064701e649007408013c300e210800c0ce06800700805efd00a5d8802408081b3011eb08050080028702b63080360806e930085f480281cac3400320c6d70004208837a100012480066623e0004e1ccb34002a041bd0034822cd20004608001990800265022f45004e08b1c910000a880021ae2ec0046c1c038009008717a900019880240800f0d0024c0802608024430606ec800a100001d3713a080f2080059f00ab94835a094466d0000388006,
  0x9f4d1c006c0b9eec01b63ecca0000c080026502fb98800208dce1700007c80fc022abc001808001b705000c805408000b5119ce4803a080048b2a1d40833608001f30df25481ce040ed8010a08002f9094da480360808b09001438801c08009234ad480802008017c9001b408060a5a28000044f2f48001a0800119018c04802a09a0d8b0000108024080064d00c4888040080009708bc08801e082e001000084801a080ad53007858804c080163901ce60813a1d74840010080260b0233f4808a087408900004881c86d4aa8003c08001c912669080541297c800260800be9493324803c05ca9400360803445000748807208b4bc013821596c0016774b5800740804ded01a7b0800a45b484001a08052c9008b2880d20805827004054803014baec01e63c3e68005ac9e34400100841dd30000848062080173301f78080124fea3402c4104f4400342f0bd40018,
  0x7fdd7c0016072f00001208005510399fc806608001df04d1908060080619300933080f008106010000f0820a2294dc0164082071d00070c80ba0e23a001860802f7d0034b4820e0800e211704a8811617a74c0010068cac001e080007f09f63080060807ef700783c80846a96d4006e0808a4100068080240800133870298802a0800409080049d00850d001c1a89a4002a080274d025c388044084cc490001d0800a082284001e059e8000e0135a4000d002c6a0006e0801bd101ae3c817421a8c4019cda2bfc000609a7b80018080059f052098803208009f5030704800608015b5231f688040021d3800a40800265080026b009af10372080cce90003ac80d02f2a04003647a9c0005c08003b30087b880120a00ac00160803f3b01eb2880440802e030126d08052bafb34004a08027c10b6ed88022045e6400da080003b241d00801e189124004008046df021d148030,
  0xce280004408304af000058804208001df45a414800a08000f115876080660800d1f027eac803e02904800064ed29400360800527006ce08094080046308005d500877900fe15902c00e402bb4401b60f962802b6080ec29003b648092080013d0a16f882aa0805071001d0480027a0b60001008410350003c0803001cc20006e860c5c00e2080011900cb408032080005308001372ff1050040113124005a19c668004a080b4770001fc804e080058f7a7808800a41283c003011daec01260800f6b001908800c080329f06cba080f822c7900012080224f00da5c800c050e64002e08060530006a8806602367c009e08005ad24cf508138083243b0000a08256080271900900c82300802c8700055c80841e350c001688b1e000aa1a5fe4002a04b458001c0801ab9031080801a0829b0f0007fc80540800dc7006254801c08002c50fe31c80120932b570000188002080064d0080fc800c,
  0x8001fd0c144081760804a8f0029bc80340740ac0060080006d08003010324250216023b80031a044f6c005207d4d8004a70337c001e080151100cec880040803b530116d0800208029d500085c802a01d9a80058327738004408015cd06ecc081360800737496c1480980801c2d003b9c800a342150008c036308013802763800b24000003b4567cc002080035f0057e0800c080064101d978804208008513551248004353a9c00140d70ec007c083cc9500044480020727b8005408033b900c77080a612807c002a0471f0002a01de1400802aa9b400ee019e60006e08b486f00008c82e6080012572f6d8802a0d78ec003608023270032b8827008033fd05d0a88026080a6250009ec803a4fa238003808016c30516e880465c613c00240b8d94008008174d100040c8096b33858002e02355c00c2080017b0268588046080011500ebd4807e,
  0x83748001e1532040080080319f008434817408000491e6acc81c602f688011408001b777c400804402072802349fe450010642ee2c0092146ea00126083e04500014c804c6e55b400183d356c00ba1a371800900b4588008a0800b2303b55c805c4ddcec000408013df002acc80aa27db50000c090f38003a080179f2c0004800c10b15c002a0809b9f000978801e158bd4006e0808ad700110081b60801ee30030ac84a408016b500167c806602fa80001e080d211005ce480340803143000ad480f0023a6c000c0805b010006e4800e64c2c8002260e6dc0050022e7c00700806011000f84803692c4480048080075702f9b880c6087a2c000e0802afb000fe0800c3a44f80028080031d03fdc88030c4e3d80038080fdb7000f9880180b15b2900000880a60805ced00078c81140361bc01580332b4000a,
  0x80149901848c800c20a0cc002c5f7e3c00a6028f38008608019810801ac83900896d4004e36c1400018036910000a57567c001e08371b900054080aa0800827009ea4808208011451ab8d8810a1a8174006a08005c95d5a0080184ac550005a08005cb00fc24800208001750800371018359003408003f10279f08026081254003a0800685333ed08024075f4800da080079f0fc5cc800c0806a8700ec8c809ac92ce8002026b85800fa08181810001a4802a056760003c04f398007e28ae8c000e0803ebf006df080a0080011b080017b024391033c167da8004a08000b504f234824c097a8c0124080002b96c30c800e08484250002d8818016ade8006c080022303ef308046080417b00c7ec802c082e5bf000124801c33777c004e080b7cb000f7880020399ec0006458fd8000a08027ef0242f48078082fccb0000e48018088e84002a0800fef0043e08024,
  0x867d230000f0821c086fcfd0000788018080011b0b39b880800304480016026424015208024b500384880280800b15001a28806203eef4002203e340003c01c0680038080abd30004d8800c080013942c740807e081c91f0000d48024080222100082481c0a4abc4011a0800a570187c880260802e9d0038e4800601d4b0006002393000ea041dec01bc0801e6d000afc807603b26801880801025001648805832f4d800180810a800864300c400284709f4005a0838aeb0005888038022058006407f740004402f308004e08008a575f0bc81720800d8b0d0bd880301695d8008c11b7c001ced068bc00fa0375f0008408058a9000378820a08181f100048c8026118e98001c0a5c300032080476f04b80c804828b64c000a080008b055e48802008034c90602c880180800313006a28811213dc340242080022d00dbb08016,
  0x71c4c003c58f4dc0006080819b008310803c367c38001e60eae4003601ee70000e10ac6c0012031e7000280800a75006ae0802c10890800ae08005150421dc80667d6ea000120921d9b00001c80dc09732c003e256a4800460800d0f00de6c811637897004f208140930000f482520806887002c7880663e1d54001608001b103af50801208000bf080024b02a24d01020a1fe800740218c000100801f99000960800c090cd470000188012355d7c004a03c2b0001c08012d10778c880327e89e40006c52d78002804dcb8001e5bc65c000e0800fa30155008010170460001898679000c808011272353a0802e08d2e7d0000848048080cc43000474804a0800d130081a080d00817cdd002a00801e5ec674004e034878003e31832c00c4118494036602536800600800083080018d06fe59001e0803bcb0051fc8006,
  0x803f370015a88018839da8003e4daf940018179af400b4080dbb9004604812a05c1f000440810691001dd880d0ca3cc800203ca5c8014808104e7000288810a080477100e64481840800047080091d03fd8d0012080047f006018807a1c996c00240800e7d0023a480ae0808ce3003f8080e8080d265000330817608004635c6d14811208000c5113760806e01cb8c002432bc4c002e080028101a8e0802c082beef0005d8800408000711113c08062080022d08003010070e5003a558c48001806d24800d80805c0f00793880420805077000cfc80260807271004528801008018eb001ae88066080bdd1000c6c80c008001cd00cdbc832a50cd18003e96cb1400240800425c9316480360899d8002208008e114937c84705b7e640022049080005cd0f8b80016080d855000f24809e247660003608008411ac20c803c0441dc005402283400340800529bad86c803e08000a701cd50802e,
  0x8023f9000d74801e080229f0e6c4080180801da5095f7080240801445004ed880060804a0f000c0c800e0a06a0001e0804f4901ba34803c099a3c000a080079f048f7880960a97a3d00000c803e04b730003a066bc4001e085a8710003008042088b6a90000cc806e5ab06000043e11980060080090703277880440806943007310807608005d501cc14803c04205400020ecd58003a023604002c0805e4005e2ad260007ebc56a40012151d4000980800d3d003bf0815c080013d0800191052ca900be091734021e08021a10350e0806c080ba07000548806a02ddec00241015a40042080052f006798806c080a793000210800e09fc5c00286df44c006c08007cf2d2634802a264a6801680b69e8023605ccb4000c08001670a240480a01776cc000e0867dff000148806a080db43001be480a408345d300013c8004080093502928c80683eac040016,
  0x8008ef0065f08028028620003008001a3026a0080560b5c540040080e1970034d480a801dd6c00908b90bc00421000011185a60804a571fcc006a234ee8004a051d0c00287099740006080017f080080500c2890014229160001c18a818000c1189b0017c3e69f802b00800653cc57a8804846ffc800e0080b56700128881004111f80018388b18027202a63401f60800295013e788048083feff0004f8800608011c505dffc80080f0e8c000c0800283069ab4804e0849a8f0002488006080940900257c804c036ccc0018023ff4001e08002cf02a34880260809af300eb54802408007cd1603ac8048080cff1000b2c802a04d78000520b95a400300800b2900147c8002080094d00f9588040796188001a1091b400420806ae1006040810208044bf000a84847a08119890001a8825608441df00039c80f808027d1003a0c8012080006d47e4188046,
  0x82983f000854805a080002f0a8808805a03cc14011e08058ff00046882541e4150003c0a4d080022075edc00320800cb501a470801008001a508002c5020c1100081e026000ca0801a8900d0d480a21c5918001e2ecc5c001e9a1f1000560800713004f3c80340800871394be48032082e6cf000488807602559c00a22ae38801940868e7300004080a80e6ed0001c05c41800fe23a5fc006c09cbec006a689a300018080281308442080a208007c30337ec80142662c400040214ec000636fa2000624e2d6400420dca4802260844f290001748128226a2c01440804f3f00a90c8052080035b1f10d080984bdb200304080091d02ae28804445b4d000480803e63038c80805e080006508000e5131cad000c08002cf458814802015fe54001c08280fd000294801208000a701a250802a04e00c000e0803653023a20805a080170f04b634801e,
  0x6e10b8003a13a7fc004223fb2000800800c890096e0804608900fd0000848024024e1c000208bb1f50000288004080003d1f0f80801e08003f508e11c804e08006650294a8807808005db399af880960802a9d002d24805cb1fd34002e0801de10d720880180803661053e6880240816000014080010f0800595014849000a080023303f5ac80260800529015d78802808000b3080022d019b790098080786d006dd8809a0805d47002a0c8320080f22300032c8418080134500267c80140800acf1fec4c8034b3c3dc004218114000320800053225efc8030b9f38c006a24f31800380529b8000a0827427000b7c80841411d40170101044004e0800617005620805208002094c34348026128b90000620120c004c080022d0148d480022d560800060800f0d0f3c9480520812b810038b8801e0887cbb00003c805a0844abf00007880a8099fbf7000018809603de6c0182080139d004ef8803008022850224c88006,
  0x80035f00c7f4805e089268002007c5b8004608011a7005184806c081741d00009c8066168dc8000e08000ad08000fb1987ad001e595900001e0800b7b2fd7b480460801a7d002d4880204d253800fa4640c4002a087d935000090801e08083d700a914803ea5fe18001242e2c4024a080148d002dc081b208019b50112e4800c317fd401aa0800c25090010802805e560002a08053db00063c81f413873c0292080724300384080480800f0d10e510801e08009ef005844806c080002907029cc072081c23b000558800e08601d300010c800c08017771b6d7c8064169e3c00140823e81001144803a50e6e0005c080010708006470139e9021408071cb002f4080600823b3f00060080145c2f18000a082d8d70000fc802c08011a1062824801e08038470004f080280828efd000420801a043964000a03e808004208020a1002f6481eebc0378019e192844038e08019ab0247e080266a54b4001e,
  0x807cdb004c9c8004a03074000c4b2454006603f948005c0e9830056a0e518c032401aac4010808030df0211348016080018508002090797e9001829f1d80026a84a14002e080092f0087c080180805d55000630807e0803581003b34801a119260008209b383b00000c8036024690001e080183b0476f4800c8d35c400780800df30013ec800208107b70039b8801c0600900002080559700119c80342dd4ac00bc080083309c80c801e3893f0001c0a9e480026485434002e0835a95000570801a59dbd40046080003b08002cf050af100541686d8006208344f300027480105ddfd40024051ad401e808001cd00e5dc81960800dcd002fa081a00834f9f000160813c78994803860800d6902bf94801c080433700a53c80500927d400180a3684004e08009770034788006080033b069274802e2ad710002c03c448001e08002950210bc803c,
  0x149bd8003c0800aed0027e0811207edd4006009532e100002480380804d41000fd480a601f2c0024802857000e48240480028036c4801aa4f5c24000e5eb9580052052644002c10aa9400240800fd9009be480a004ad24007e0803ae1000f788002082ab8d0000bc80420800f3100ab2081780804fa5012c908018022e000050048be00034080015b029568802003a08800705f99580024080f38f0020d081ca41597c03ea0e3dc8001c08009fd01e570802c0ca018001603a38c00060800161018420804a0800f670050a4810e9d36f000064fd6d400840829fe10000bc8010c65c4c004208003cb018af880420800cb30d436480140810d1100184c800405bf440018076c5c0090080160f0de0b4808a0800869009060804404c98800100800bdd58f488806c0dbde000b60800dc706785c802e0800083080008b0c163900c2,
  0x8010250032e8800e08057af00cadc8082080358d07138880a2080011508001510e1925002608ac16300003880286499f8002c0806e45003bf0803408008270620b880960253440008120784014208012292e1958802c080085900b390805208024410128f4803c1deaac025a042e600262080d73f0004a480ba1b7f080032187124001603e14800c60b96dc000c08003b9006cfc805c08402f100004c801218b2580036282a0400a846541c004c09e7cc023ac2d39001c2080106900809480020807993002c388016060d14001208c3ee300007880020856fbf000304806c08f12a100001480187b19c4000601df600040080a7ed0022e0807408118fd000988810e08002590459d48030a5aa6c000401bdbc001a0800cb3022ac080108d04e00038080116304aab0812626876c00400800aa900351c822802162400480803d7502312480320375200024,
  0x8008ef020fb8806e2cb994008208029f3012be880a80800043080010f0df1590014080392f000650804e08001370cef5480a8080e3e1000914801e08009ad0a92c8800ab4e28c007e1225680056080659300143c80845f4e6c0070080152907cf5c813a03f97003ca0857ee9000234806608013371c5cf08032098f440018080b8130004cc801801ecec00ac0804fb70062ac806208059f3006cb08088054a20020628db7c00a6080143305a6a88054034860017c08014bd0026d8803414c0400008093138100001080660801ca3004b94801c27c8040134025c4c001e08033410012e880465c0ae400c608024df002070801808058d50098408098084c07b0002f0801008016e1214cb080140800f4d02dfc8813e08013ff121d3c81066eeec000aa01cad40144021ff4049208000e5014fc0800a0331d400120800e7d00cb88801e080457f0011dc80123ba678008c080319f01d1508004,
  0x80008b1a9958805a08000b301871480600828cc9000a2c8096d9c96800ea08038410022a48074034e8c003c08011ef18370c80220806e9f00030080060801541001ca4809841a80c0072082d600004080247f007488806608001c101bf6c808a01ff08008c0bd02003666771ec01a83cbcf400800f952400d6080fa6d0003d8803608210730004448014080092b425254802a0801db70225b080160912cc0002080077300580080100a46a0005005c6c0009a08034af03b69480060800061080040703660100120803a51001f8c80320819289000c888024876b90007e057ea400e80802861002fc480a2815fa0012608011fb0f5f3481e60801a35007848837a08046d303b3548010080184d0176c4807a082e2c7000100800c4a2c280030080959b00978880f601c40c005e3dd8200128ce28b00028080003b08000530c4d4100200acd0000280800d3d002c108032080028d051e3c8022,
  0x7402d40002b08f18000c0809f8f0001708028080a757000600816203321c03da5f0a680004052380001a12e35c00c401bc9c005a080003d080006535b2910018a00260002c081d28004808026dd009538800c3f172000060c448bd000004800408c04d300005480200800ffd1691cc8028dd39dc002c36904400160834745000078803c0201c0000208054df01324c801e028600006c20b9a8002a0800fd1092c8c80f602e67808040801da5003520800c05a088001c08009f5051f9080180800061344160804a043f0c00665a0500001890cf50003a080010f095f1c803008006f10673a4803e080146b11d580802a264cbc004e080874700029080300801bbf0043308052028374001e0800f474802d0804e08064f9002184801208000890800305021e11000c080035b065dd880120808981014d6c803608004bd052128806e7f723400100802fcf0008dc80ea,
  0x8019a9012090800c0800e8f00427880260801591000b9c851a080011b12a218800e2a588400520825ca30000a8802c081e59500116080040800dcd0026288008892ad8003a0800283095f34801e0a8378004860f97800d2083fbed00003c805a0800bdd81ed9080623fdb7c002a02a87801de08002937231a480021d6348009011aed8005408010b106c130801629f52c00145b42e40004080946d00474c80060816735000ac8800c0800239019590800604c26c001867cc7400380801e490f57d4807808083cb007f2480d65a9348008001a7e802ac439790003a38ce8c00080800e75014d5c812a81a9c8026c08039eb0090808180080dd15001d80801008017e9000de0800c0801d99003f48805a3933fc0018083814004a0803161007ab0810639bf340030032c34000c0803be30143ac804a080612d0053f88078d97738001c02f5500012,
  0x54714003805f024000c08388b700049c805408174c001c0802f0b027fe480921798c000a0139f80005c08009851a3948803c081d4b9000f508106080069d00294c8008080616f006824807c08105cd000d148024080589700210c8048080010f02793c801e080045d12133880982f49b801c00302e803ea30ecac00060941880002cd507c000c973cdc009c02e9640090080a46300082480100829ec012e084010b0003b8804608000b54ae89c801e080179f11796080440800329010bf88030a0a6a801006e05080170080078b0f0c688028080d709003648801a082ede1000a2480ba1bea20037ea20d040052023280003e36232c000a84c2d0001a080063d0027148010080440900627c8006080095502b4d0806807dfc000100802b6d00f5a08116aac41c004813e82c003c1637e4003ad87c680048080254f055398800c,
  0x7891a4002c01e34c008a03f0e8007c03f3f000d808282230005a080ae0801d53001d9480080800a9925b134800608001a55b0e08805a08024cd01a14c80600c003e100000483649e7d440060080020b10eaec83900800af125c614804e0808ac7005b50800e50305400300833eab00006480cc08002cf082724805ac03458004208018b3185d44804e0801c8107f77880060800acf00c04c80be080010d080010f228181007808014d50028b0800e0800f67001bac80520800557004650808c08097eb0002f8801c0800c91300d80800204e82c00a83f52940034186d5c000e0800a13001f58801e081e8870010dc804c0801127000fb48068588dfc006a0800277080041901491101b2081cc8b000094806a0805d6d002e68802c080da150009a0809a08001c145bf9480180813ab7001f448030080b91b0012fc81ca61b9880084080db91002440802802e3b004aa080b9470002c4803203896800060e47b400660800aa9055de0800a,
  0x8baa8700009480220800a1305f940801a080038b0ae5e480120800e87011138801c039030013a081a02300014c802e0628e00014080e6d50043a8802a01e2fc003a11535000fc080ffa7000af8806208164ad000ba48028080188f001c5c803c1194b4005a08012370063d8804a28cdd400f608003b9237238807008086cf004f08807407811000900800709771790830a08005d503438c826c084c43f00026c8012158e4000160800047080006190e19d00022c5870000a4a5df40020080028301193c80285ab664003001a19c001a06ffe8001602358c000e085c100298080011b080015101506100ea08000596f1f74809c0800d5500f93c82e830b3f40062080015d010cc0800c264898001062e158003273b6a4000c0805d05027664809008001eb00d414803c08483590003448028285d44002c01b78401601e981c001207eaf8003808324f50000e88022,
  0x8003d700fcd880680387b800060be07c002808057c5000fcc82cc04723c0088024cfc00181af5bc0182080017b08b880803603915400881d2be4004e080eb8100013885461277c4005608092ad0098b0800605c7ec00180802dc7004d148046080015b031878800e0a2914001e54e290000c4d3ac8005214618400740817e57000b84802a74e2f8000c0800107ae7600810608008e9bdf38480060ffe88001e080fadf000294819e081165d00015081620800ac101191c8002080002508001670ae8f9003c01f450009008000a7065870804c8665c800260c9ee1100000480c40800a7f0089dc800e09d808001e081669f0000d480240800853018eec8004026cf40086080d17700679080120802f7d0a3354801e08028130beaf0806675d30400a80239240036080090714a6588030080c83f002ee88066081169f00086c80ae02668000600800f47011a40801e,
  0x80187f07fef080566e5c1c000a0babd0001e080024104caf4805c080eabb0002d48334072c8400b60d36180004080fdf3000480800c0800c4100142880360800ce3291b4c8026407e10008208000a308001b1077c950092789608000a05b62c00980af94c001c196524010a08016af004e88821608068ef015e9c82ac09ed8c00520801d4b080550801a084e22700035c800410000353aa754805408003f1b81ae4803608432110004808012020364001e080018503b2e0803e098eb4002abe44b000420919c4005821d80c0042080244100cd38803c08006a10137a0803811a8f0020a64f45401e608007e1494e70806a28a30400260800acf20ef10802e081ba1500015c8036043908000c08005110035d080a808002ef046380804211283c002489ec74009c0800869d3cc1480903300e4007e02166000120800683a3b3cc801a08015170f8e288040,
  0x815dff00163080160800935003654802408017ff02b53c80d2041268001a081bf37001e2c809602001800280802077060528806edd149c001e0807a27008cb0806a0d0f5c00329d8c08008a080481900c3448078080028d965374800c0802e2d00508c806c071be4002a06a81000b40800301012368803c0801d9f0072b080180f71800024071278001206736c005a080115f0554e080340800989a96c0880661a12040050080155f005ef480120a84580040081676300085882ee0800257080055700725502d683ee6000440945c4500003880ba04e004001e0cf818004201ed84008a0807a57006190804208022390561dc80060802ce306860080160802ed3019a0480200804603005d14800408421a9000204802408002a50ce8a4807e080e9b9000258805c0993a03000010800652c1e400700802f050309e480d208000ef02490080b608014211fc27c80a6053ec800320812d19000cf4806a,
  0x80001f08001992a5e01001008431ad000360807223232c002a080377f00d0988030223ea80072080620900318c801a059f50029a03aec4005ecdaf4003920811ca500027480460806aa300acb08044080170f01029880361308ac003c0bfdac006a08001a59e7ff08002082d19700013c80c41cc38c005cd648f40082072a38001808fae1d000018804e2654f4001e0e5500003e0817b390001ac80100800cfb00189c806c05dc54001808029a700753c80c80807b2b003644804c080a76f0015b48054080041b01a514800c08002f5075f0c801e073cc8002c1c636000f414fda8006c080035b0bf5e0803208001af012d54805e080013902a600802c06077807a2080142f0680f4808c082789b0007cc8096082acc7000920802e080009d080043f01e6850066080c2ff000168803ec582d40052080009703ee0880508755a800040ad2b0000208029e902d71c800a081b6cb0002588014,
  0x80131900127880600896b800480801f9703e6e8818e14cb7c016ed795a001fe0c90bc0024121f4c00160804b43002610803857e740004c08002ab18f9a8804204a5ec006608096d1000df880a8081da950000788008099938000c200c60003a080033d0090b4803e080024b08039080ca4e8ae400120800d01031b788072080134300abfc80a40d20c4008418cc5c01ae0885b610000788138468d380060080163d046c9880420830aaf000444808c03ac4c001008004cd005e748008080af7f009db48010080429d01aa6c806e0bed3004d4086f40300011880f408433ab000120801a082b6e100062c800a0803e57001d8880120800d3f1522d4801408181d500014c80060803ec5004580803605e0e40096080044f003398802213a274002a51add000800994e6f00001080a0080058f23ad50809208147bf0000bc804808007792af5bc81980837b7f0003ec8004080f50b000f9c8092,
  0x80d9eb000d3c819608001f308133082b403f848011e01a7e40126098880003e0800e7d087074801005508c000e07cfa800120800bcb46e034801e0af0580016080040f0f861c8008d15e04005a08196d3000148803008a65d300002880361ec2d4008808003fd0adafc800c080327b01353c8038080017f080035501ffad002424a03c004c08024bb0013ec80b40801df90089948104744884002a0819b8f0000b0800a08270370000e480120df9f800680804c73009d18802e080016f6affa4803e080eee1001070847e08000d308002930596f5002a0816897000540802c0ea928001017f14800183f98e8000208074ab002f44809a080020b014e208056080051b0448f4804608004a90138a88026080082700269c818c08070ab00416c817808080e700137482666ab3f8001c08000f195e590800c080ca5b002b08803008154b5000918800208016ed00a96480300801fe700acac802408077210006948004080035f17baf4801e,
  0x9630c004e08028210007e0806808004b1006d70800a026484004453562400fa080119b015cc081020851647000084822208ed14500001882300800097080043f03be1901300803b110385088002031ed40012080095f014110802e2cac3c0026081242d0019488024080011b01e3e08048082a235000d70802a082ae3900007c803a084e3e300016880a20808bf7009bf4806608029bf003978804e0505bc0092080051b005b48802a28576c008e9d954801401f5bc8011ad07e1c01d40807825000644800a0801cc90055688012121704008408000a701806c802a08001bb0fc798804408056710037908058080037702e86080360703440036080a175000888806e13958c009a0778680084046e30015008009a91209308008082ab3500074080167104e4005c2a9d640064b8578c008c08be561000044800a08357ad000048803e58f5740006080202700a820809473af5800ce,
  0x8044f90007f880800da79801240800097043f808084c3a158001a0800dbd1ce6748082a32cc00006478f5c00aa2dfa60005a084360d00010c80d8081052f00193c802a0800f173f41c88094080072788ef00808c080033d1e1e288186080048b009b8c805203ab18000c08011a14ddc608072080574d011a84801e080035f00b1008036c647f40030080090525d24480201564b402282e2104031e23e1a8000c08024a107ed908004080348b002838802c08009250076f0803c92b08800160e5f2c007e08000c110e2d0807808083cb000960807858a7f0000c04c4e800840800b930d3c50801808001bb02e2608024081b655000c7881280806c97004e98806c89a310001608006792d44ac8030080c0290001d480241459bc00060800779003ed0801e0800af314e61480302768640006025368007e080004708005db051145003e08018430057b0802808030e50356a080080800fbb27a330800a,
  0x80220f01de4c81260800223101cf880824a92d40102080a4c5000f008020080e4230001c08012080059501f93c80161fc7d00012090916900003c806208349370001d8808e11b41c00b6099b0004f20b699c033009125c002e0ce5e000da0f91e40048080040f032014801c029724001808036f7001adc80c6080163908824880327c252c000a080002f177870800c080006b08000c11c0ff9001e0adcc4001a6ac888000a7692cc003e0803b1b02f0f8801245055c000409b91c0024080aceb00291c80240803ae5025aac8030080006108000ef5bade5001417e8d4002e08010a511ea8880c002c448004a080019932dd6c80467cdd480072083db4007a2e2e8000d6409a04035a01e720006008004250077a08266080232f0225f4804e08a868004629e5b4003c080e44006e089f2650000288012080060d0049b4800c0ab34c000a,
  0x8000291526108030080510b007a708042095bf6300000c800e080022300cbf0802a081087300463c80781d2c0c000a03be98000c08011d105d7e08048088c99f00003080500801763160150819005bb9004220810693003ab481420800f43286a8880300841f8002608002cf30091c812a0800359080059f005a4900322ce2bc001e0810811000518813808080db0009388040086f580054080a3e7001290805408d09ab00001880021bc29c0006b20d18001208005ab00b7bc80460bc47800320801609001514803408674bf00012c837207345800205c22e8000a08087f7000bac801a0809787001130809a26256c001eabb2800012080634f000d2c80320810aa50007b88052080cdf7002fac802608001b70800a630082d9006401b3c001ec0804c67001b4882ae02a29c00460801df5001680804e0800623451c8c8048080028701fbe480200ad38c00120807c070129d080040802065006918800e08302e300052c803c,
  0x84fa4b00007c801ea00228004e36b3d4003a08000c50f11e8814a08252df000ffc85d23875300036099ce1900001c801c08200f50001a4803608000650283e08014641cd80088080005908000b5631de900021404dc003cb50b7c00820802d9d000b88803c080017f08001a3112b9100d21ce39c0020290b4c0040080cf370025748002258f28000c32f810002414c9c800d608001cd0f465c802409e754001a040e80001208025f700b134801c408684006608000c702f5c8801e0e25fc006e0847c00078ad4970009c08005b30224a8830608009353c71bc803c08002dd1ef3748436080228500ceb883020819b0d0019b48004080c2bd00033c8008232a24005201b43800560f8c8c0016080017b1badd0805a0801ab901ea5c8020035fcc001e475a2000229b4e1c003ca5dfa4001408003970a933480040800971036a8c800608026d5000a98800c,
  0x85b84100021c804a085fc6b000080801c08068710010f88026080215f01124c80960800071020d5081660db9cc007808010e70040a480aa0a06c000a20968067000014806408464bd000294807861fb0c0140080070914ab2c805a03d450001c089948100001880388dff08001808003130066c8800408050a1001c508138080003d0429c08044081fc80024080019908002950245b1405208003ad30c2948002080010d02c188800a083b2d90001bc806616a6b8006008e5a804ee79418c029e08001af08003b9021db100260d53f40030086b8e7000034802425011400760887eb7000030806008878f5000030803808000d357f5008036a624ac000a0800d81499380800c082b6df000168806c1a6e50003205e624000c0804e9100256c804637264800aa0801b4101bdb4807c08218ab0010ec805a0800337005e08813208002c5088374819a0801a87008a70800a080017b047c34807a08015cd0a2178802e0805fe700b8d4802c,
  0x65698c0082396828001408030fd0008008004080033b1ded28803c08000350544808008080048b5c3e108072ad2ccc0024080030540b9ec801c080042504fd4c800ebc72500100080015d08003730195910090a27230011608021b500152c80040794f4004444a4640052080d1030022508060080017b653b5083860800ae704cf24806a457c5002b80473a00006081f34900056480325b4b90000a1932b4000e0241400040080001f080006b0f90c1004a496e4c000a11881800141f2710004e08000a7bdafc480220800827003d5080f8094ffbf00002080241ff6d800480800199080023b0243390028080010f0800115047ce900540810c81002f1080c80810dff0001c0803c02ec78004608000b301ccd481a4085ce1f00009c81aa08000ad081ba082a60800cb901e1d48020767f8c003c039314007208009fd027758816e46dd7c000c5919bc004803f7c40006194038000a,
  0x8013f30b6f4c80d24a514000360801d7b0035f480860650d800460946a2300000c80260804fdb01e7d0803a080006b080017503eba5005008028d900128c803c0815fcb000ff48016080014b00bdd880481270380020080263f005f688514080012509c84082400297c000b43f199800440801c2b001370803608002e3080060d007a15002a080061f60e8d0804008062e90006f08078082b0bd000060803608023f30061ec80080802c3500f44c80b4080763d000514801e031d800016080008301dbec806e01d7f8006c17b06000304e0ec0004011b140002664369c00360711b800180a51d7300000880180ad8ff50000088028080076114e7588098036db8004e4a9a2c003a0800fa700232880c208008710080ec8448083e8150001a480a4080080502644c803a08002bd02173880060800a6700ae0c8014533c440066081b4510007a880a00800a6103df688068ac274800c408005cf14163080ae080b0e90002c48194,
  0x2448480062613e940132063e5006c016bc7000c0081c2830013f0800a08017bf0b16e48050080bd3500124c800695b0f0008e039eac008a0800f67001c20800c08ab96b000018800213e97400060814c110001b8800a0801c811cb36c8032273440005a08000bf02be44805e01da9000120802db3013eb4802a080035b01ec78801408010690105d080220f678c00362b1a00003c0998880024080014b08004630270c10048080158f062250836e53233c004022e834031408040b7015004800a08068800500805f090002f8805808001cf8b6ab880840803a67006cc080122c297400b40805d0500063c802a080000b6a96e0803e9fe2f4002a1cf67000040803e230018788018080033703823880fc23e9e000360806c73016b9c803608000830297d880c608010bb00650480182bbbf400060800053057e40802021ad00003a080061f006b94804a10c5f8000a,
  0x8000df321480801a080128f00808c80224b5ef800780800de5007db8809c081a2af0002a0801a915044006a08019db0055c8802008002ab00d378800a080db91000114803809f0dc00a0083f22f00008480140866c9b000044802a854ff80046022a4c0098038b4c00ac13baec00da3ec95000420803d9d00056c80160812c010001e08050080024b16cc4080840238b8000c1def6001a408029110bfff8800a08244bb0000fc810e08131e30004c885f0080201b00099880040803edb0027c08086080011908001b7038d65006a08000c70284a0801808015b50721b0806208000fb0a0334801c0806b23018d5c8020d655ec00160801607004cf8800809062ad0000288078081774f00057880a008015c1098b98803003f55800860800fe9002f54804c337e3c00323e07200018d1f7d0003a7c13ac002c031534006c7994e4006a08008f979c30880740803145000a10801008004270379b0803c,
  0x8004490a4be08062080163900169480300804d9b009acc81ea0929b8022a08799490000f481f00822b11000fcc8050080010d080020b017f2d00220b1ff000060819c8700011480021291c000221cf26c001a4e6b7800041694400074080041b02e74881687f136800300800bfb00b3f880d2081a6930005bc80600800a9700a394800606d0d80004084f2cd0001508102080042d078f2480b40827f590001d4823c57291400462eee4001160800923ca9bec80460983580012081ec7f00173480aa8241500018a919e00088086b50001e080207d0053ac811a10f020001a06b584009a0800dc70a3338807e14d50401aadbc708000e08003ad041ee4802801f6ec005608001cf008c90804e08061f100c5a4801c08001150e2194800e08005ad0d74e080ae0803cdd00092c803c0808fb300239c807e023cf00588a7864000cc082c2d50001288022431fdc0072,
  0x48e66000880224d0030808073c9005140800c0800f7f0060588048423a480058070638000c0807957001b9080120800053080016102e7c500240804db1000774801e01f8a8003c08059db00759080cc08004bd4ba9c880600800455005448817c080b98d0002e0806008003c7012e6081aa0800ae703517481260801f67000b00808803a6b0003608045ad01d9648018080015d06ab5480200805a1f02a1ac80a00800305013ac4805c08004e17a04ac8030080245f00085c806492a48c002a080091d02a720801a0c5d9bb000004856e8ad4700084080038b007f08803c082c05d0000f080260d531c0046082538d000228800e08009710179ec8082080058f005478816a0800d8544d0ec81cc081c60f000114800e08013ff00559080361ffa84003c03a20400120800577094a48802209bda3900000c80ba1c46700002080425b00061c800a080a9870001c880240809f89002f708020085e1ef000050803c0802047007dc8804808015411369a88064,
  0x254b400160800095080010f0473410026080090500400480d2055210002a080b79100a45c800a1afe9800380849f5d000398807008006a3002538800c080002b0d2600800e08032b301cd14800c02bc3c00480808c9f0016048048358f4c00460f912000bc1714d80024d80ce0000c080016102ba9880280805dd30064c88026081099300019c800c080003d60aff4802a0878107000040803008002c5055460804e080d2f1008a74802e083bb0d0000a8809208006bb002fbc800409a2d5100000c801ea15f800080080001d0b638080fc08062410086f883b44fd4a0024c9c7a48013808000b308003e504dab9002e080006108001250ec72500060800509a0467080620800347b79e3c801001d5a4000c171ccc003e0805e7500cb18801c0805b2b002d0080660800f670b3f7c803808218170000a48082080040910e6c0802433c438007808012fd0040c88024080d4f90003c0805a3ae774008003871c008e293d300008,
  0x8625b800400809c11000c188018029c58001e080368f000e7c8006080005905ca008018064ad0002413060800aa0800cbb001384801e0a064800ae0803acd0063d481185d83940006c38e2000120800745003c848012428088001218e484006608001f30c1728801e08014451fc05c80140c7dbc007c0800bc3002a3c80687a8a2400cc24e2f405aca3d5ac024a080051b007788805c08003a903284080780a4a90d000010801206c124004e08057d1004a30800a084b03b000054802a080023b22f3f8807a080e6950003ec80880d24d400140800977566f2c8040050f4c002a059e68006808207410014d8802e09249c0012080078d61b768800c08013c3004d40807808008f904ea50802c08006110046a8801e11d0f4009008038c5020b9c80ac080e1590002dc802c01b91402141fa00403726a3fe003660803ba70008dc8012080009dd1ce508002,
  0x8006497b2d0c800e0729d0004e38547400b2041eb00002080630d000f04808e5972d0005008009550017f08040431a3001ec08010c927175887320802b3f00093c808a033cc0002c7737980004080cabb000a2080322c4b14002209cd9530000188008035db8000c0803c71003770806a08048b903308480660800047075b70801408000c704f2b880128e8a94001e080b9510012b8802a03643400760801b59002448803805d0c8004020f1a80020080032bb00a688012081c67500009480780802c17000e54805a1f51f0000408072fd001668803e080430702fc0c804022269c00180802c2f000f2480260800d0f2352d0801e3b1dfc000c08000d30800175076685006a5830c8005a2c058c002c08063d900037c801e1708c0003c82f1f8045608172670002148084080416503f2a4808803e5bc000202018002400801c8d146000804608007554fcb9c803e,
  0x801253435b14803c0800ffb0c0f5c800a038e38006209c414f00001c80100720e40066a61418003008026ad02df18800608010b10088ec805415bd2402120800ac1c648b0804036db900066329964008c080017bbaad54805e0802a550045308174080384b0007f8819283a024000c04eec4000e030850001e0800061039acc8100022e9c0030080cd6300122480062cbd28000ed8f124001e080125f0267d0800c080377f00879880240806d2500091083060f9ff403c496f42c004a0370d8001e60326c0070a3ec5400062d4b0000020809d2700518c801e080083fb96240810c1689d8004a0f3bbc0018150614008808069c1000c3c80083bf33c00240f7f2400100aadc4500000c801217776800d2099af2100002480260800c770c14f880460819e230000b4800203fc38000c3baaa0014a02756c0010,
  0x800a496fab4880060800fef001cd4804e0825bdf0000c080543723a800f838a1580052081551b000d748006033438003c080166d1c950080240410e8006c08001616e08e0802609329c0102080b1f50001d081ae080298701cdc4850a68eda0004a039dac004222da98005e08057b500b2bc8012059358000202b72c0048085234001e0224f8002ed246140008081ba3d000184807c08002e7623d54807e2377f800020801cf300123480300559dc004002fa9c033cb1fe040026029ab00018b4c8e0002a089a68b00003480d608043a5001da0808603b8f400640c0714001a1f1b88001895d4a803c608004c7024efc80d8081e0cb000124801008001af04536c8012081f5d30006788042060dbc000e197308009608002a54b71e4800a0f0948009008a0d8001407c54000d008014a10826e0800e,
  0x813b8b0000c8800c33bbd00016081ebe9000da4800e08205750000988064365dc0020c01dc78034e080110b2542f480847d701c00160828ccd0004c8803c0806f3d00042080660fc5340044104d94003008002f500d0fc800a0800101080021d02c8f900361ea23c000e238e50000c0ed148005e43da0c0056b52d90031e080299b000f34802a0800a7b002300802808006cd004fb080326a01e400300806b0500031480043180b4002a72f750001808005ad00336080660fba54000c0809343000ad4800608247550005d0803620fe8c00600a262d100000c801808b6e1b000024809208010bb3558b0851608000ad0e2d2480de0801499000c88801008006fb0ae8e8800e04651c002a066278001c080114505574080500497200064c050b8001e0954a5d000024805697f5d0003c080a56d003518804c4414e0000811a1f0001605bd64001e,
  0x3fae48000c08184f90000f0803656c3c4006008008ad19017c80480bc87400840800b7b002b74802608000c708001af021581005208000d31d700c800e0f5fc0002e03b94c004e13ab9800aa4909fc001c7c48a4006208018490104f88004168f3000080800ed500226080d0080eb09000240803c08000c708000e503e0e900480343c8003cbb92c0007a0e957c00602be85c00ac0801de100279c806889d574040604888800300804193001008801208002c59c53c4800c7c8894001408002cf03db348048285484000408023350252fc804a6fb8e80046080079f0e8014806c0800cb96dcb6c802008000b302324c801e020d580028080dd3900145880120578dc003e0800ce501f688803c08050e300062081785e0d10003605022c0002797e40004c0800119080012508491900960800757a5a1f48036080009708db70816e0800a8513b1a4807208006ad022ef08074,
  0x2361d00028080033d02d5a0805adc9d1c0012080e1cb0005e8800e81a124005802001c00020807d5301445880065372ec0004089c3400201a14e400b20800eef02b7408050080ae490001a0801e04c7cc0010c6b34c007e01cc68002656003c002e0ca860000e081093d0004dc80ac0800a7f34c05c813a17c5a802e8080bd1900210880ca08004b108006a1007255004e022bd8000603bc3400243efc64001a086154d00019080d60800dbd0035dc8072080003508003011a7961005609234a300003483dc14a51c004408012b3006b448028080041b0201fc80021feca00012080199905e72c801c083e9b900009c801808004190483848006082eb050002b8800e08267110009a480420801aad0754a88034035ac000180801bf7000f308012081286b000414802408010c900258c802c02babc00240801931074c3c81ec08002ef01fb4481f208023330d814881380804e8b0021e88058,
  0x87788002a08001b701192c800a0c4ef0005c0949bf700003880ac0800139080021d00c841002c080049300fdb88130080f18d0004088012080018d32a47480620c11e0003608162df00022c81680800b1141b4e481922ef0c0002e0800ae7092f04800e0800115013b38802e08001750192e4801e0b55900104072178055c0305100006a895dc001808141d300018c80320801421013930806c179b4800283a8d380018c1a5c8001e033c24007e08026ef000b40808a03ca44001466c5440060080a32b001934801e0802a9d0019e880be0372540042369e5800c645816c00d208068110110e8801a480c94001208000e3027d00800c6e4ef8003008008a5006da88042a587440004d7598c0092080036d147d888004080013708004930370b1057e837c04023a0efc20001624cc3c005408003ad007a0480800800f170032cc801005fff4003e,
  0x8002f9150e8480464e8e080020181e38005883275800020811225000ab4800408049e700dd4c8122080067f00e87881020dba9400ee080044f1cd56880b40803b5904fa1080480f6060000c080051530eda8804a080003d08000671720950072082cccf000130800a08300a3000354800c7f94c40074c7c964001c0b5c2c0014445144003c1def04001e0cd2b8004860ac48006c0804855006d4080840e2d3804540801c13001d70802c100006737194880240800c7707a41080043316f80092080017f2c1ff480c039ff44011208015832cd1e0808c082505b000ab8811808001a306f708822e0a845e500000c80440801915007c4c801c11a4d4000208009c700c8c8809a1728b4006003b66400320802a6b016760800a081c489000ec4800c0807c3100753c806e0812f79000788803c0803ed703c520804213ee54004015cf9c004e314ac0000e02d92c0036,
  0x3b87800109c7668001408001df31b040805808012d100c63080020dfccc001c080079d003474805008003130430048006080011503cba8800654d504001808000b3043e14805418458c00e805fea400608b086c00206bdfa40012c5c6f000165cd084026c65583400480874e4003c0800713011104801cdb2de40026080023b0242c084b00fef60001ebc3edc009418b3dc001a3f3c38001e2bb14c001e10ebb0007c3c8e38000e3b9b94008a08003d78fbda8804608006b92bf3a4801208bcba30000a8802a0800c5b02745c8068080321d029ccc80f43b3c04002a08000f10800277064849004e02942400cc08003b30b063480ba080085da72c508038c595000006bb0814002a0804f2502f720802e080108509b6dc801a08005c901c4908078c167200088b793f00516083aa9f00008480aa090cad70000108006,
  0x800b8d001fac81364a289001ca081816d000334801c08513cd0000cc802c08013ed00101c80d011100c007208000df04dec88018456d380018137688010243d67c000808006530bb7b480040802da901038c8020080d39700014c801e01d630003c080027700bd68803c0803a13009680811e0801f5100560481da01f2f0004408006a302498881ea080698300b5d4814c01fdbc017a01efb801fc08000b50735f080200800f5b0e8390803c081ac95000ba8807002f0e8001411dc700010080006121d95080780803ba5002b208008854870006608e4cc000a0800a13028230804a0c0b6c000408005fb1018ec805403860400260800a930cf3a0809a0800a854dc4b480f608002ab0f03c0812608011fb0451bc802c0800d8b003c04800c24a414005a08044d7006310816008037f306651081200b5d1004fe0e59ec00540801ebb0010ec80381c08bc004208008bf0a8fb88018,
  0x3bcdc00260803cdd053ce080280800b1b0026d0803e282dcc007e0804f6702ff088072080966500a0cc803608017d5000cc8800c8faa70005415096800c628af5400d00559ec00f808318a90008748022457d28001e65b884003e042530003c0802b6f06e82880223a1ba40032080be6f009df08054080100f04dc08803c243d90009c28d0d800a024b688017473d07000540800509155d48813e0801c4500192c821810e97c026e08001b7021de0802a084e0c7000234816e01d4900038100000d3ffdc0c07208df5c002e029e800008080149f08df10803008015371ddcb0809005c330001e0211f4001e08003b3071308800608051b9016ae480120814fef002ac8803c31a4100010080049ddddc30804408010035f03788154080e4c700018080de080651101c194801a0800251020210805e482064005002719c005803399c0104,
  0x84561f000254802e0830ef5000798800e031bc4002408220f700013c8072047b00003c0897b8b000088805e983a9c003e080a6ab000430803a03945c019a2cb9b8005a1202fc0372080c75700515081da8ebddc000608113bd0006d0807c0801147002898800608281d50003cc8008043fcc000a08008bf024ca8800c0800c11082950800808000c50385008082aec21c00f00298d400444e51ec008208004a3010d1081402ff710004e08167630006ec802e080014b0162788006cbab4c008a4b85c8001e080062f0800907002c95002a1c7208002a080047f0070d4800203535000220800119043254810e080008908000c50625b104c8080458f00cd20812c0810873000138800206319c00a00803c010188f480261b67480060080c289000ab8804c0835d89000360801408d2a8002808003df03d008802c912cd00022051c6c002408047dd0165b480d80e028c00b4,
  0x3f5538007e1a5eb4002c0265dc0004028b6c006e08003a1012050800a0801b73002d54800208041f9021ea8801e0800653013b8c803608000bf0800607033af10006a1e244000c4f060c0012767b18002204490401d60d36e80376080013d0374c48026080fd7b001ca0800c06600800181c6708003008026ef0b4728804c111ae0007e080763d00054c803224c040009008008ad0800a13001a21004c1cd02800622cd94c0010dc1ebc00a40f34c401ec026974004695023800260cca34003cbbbe5c003a080be150003c08030080032b016860801e0804d8d0058bc803c18ede4001e0800653577530800c111048005402f1f000324cde24002e080004f080033503b791001208227330000cc8174afda84016a05aa10012c01c468019603a68c002447ad8c014a74b770007e0803b1b00c8648008,
  0x80010d9963f08006081460f0000b48030046f5c0078632ba400380800b7b0029fc8064080008b05a0248036080448f013a70804847acc000362bad3c00680ee1d400220216c002f605945c014e0802a6b008c8882187faeb802440803d1f00ac808012d98bc4000e0677c000300800761002c60802a083395b00019c80a609d2c0002a8e3a64005402aec4003608029a70005888038080a3af000178801e06ff74009c03b6b400a80803aa900041c802a0531b0010c089b273000018810a8a0be4000a08000b3080048b049411000e08316a9000134801e0805125000328807c51e340003c080389902ca488032082cda1000764810c08002f50053ac812c080028703924c827e01b0e8001e2913f40016080a1ad00573080261faccc0018080010d4573f4807808222c10000ec807860e6fc00100800fe9001a648108080060d00314481568372e80348,
  0x9981780092090f3400242d896c00302d313c007208064c9022778842008001cf03a628823408016af0bf57080302d05500058080060d2ffe20804203434400365b3e900018080074f24480080240bcc5800d4d409900046080644900ed6c800c04d61c000c080012501422c80366b4a08001edc773c00240b93c400680808249000f94800ab0fe8000cc08008dd653658803c08f205f00003080422face4000c085038300021c80320802f57027fb080700800be9006390808005c8f000b4080006d0800071396b3900040800f5b0854a0802c9681e80040a38e58001e0a19f4001e06dc50005c08000ad08007570227a9007811c468007cbe353000ba080148d3653c480541a0124001401f37c001608010b1020940805a142d640084100001d95a1d4803001b24c008c080cb050071848048162f44000608006111ff5d08010,
  0x800be10377bc80c008271fd0008ec801c0596dc0096b0883000440d62c800180517d800700844393000138803c08003fd13f5c0801e0527dc002c136e440082080b6ed000a9880021c3144006c080e73d00014c80280a974c003845041c00100ac47c00120802b55042738800e0793b40012080871d003ea880040800ad9698880801e09e85c00120801d7b003ea0801209a7f400c608d003f00003080244dfd48008609a0fc058208001df076028806a08006fb0028ec80860f54e8004c35cee000320da62c006003fe44003a089e9f500004880140827bb3000160801e0434bc000a0813d0500027080b60800067080009706683d00163d0fc8002a043c5c0054a9307400780207840078384f9c001e08041ab015d208018080066513e8d0803008009c7015810800c080064d0026b8801e04aa5400260970900094,
  0x2520803ea,
]

theorem S0 : RSFrame.seg 52999933000000 52999933997576 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010410500004514414504014504104110510414514404104114410405455514404545504554500554514515555554555140414415554115550515554514555555515555510515554555455514555554555554555455555555555515555554555555555555554455555555555554515554515551555555555555555555555554515555554555555555555555555555555555555555555555555555555551515555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999932991808 0x0 D0 7548 = true := by decide +kernel

theorem F : RSFrame.finOK 52999933000000 52999934000000 52999933997576 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010410500004514414504014504104110510414514404104114410405455514404545504554500554514515555554555140414415554115550515554514555555515555510515554555455514555554555554555455555555555515555554555555555555554455555555555554515554515551555555555555555555555554515555554555555555555555555555555555555555555555555555555551515555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999933 * 1000000 ≤ n → n < 52999934 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999933000000 52999932991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999933 <= b) (hhi : b < 52999934) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999933 52999934 RSData.cov b hb hlo hhi
