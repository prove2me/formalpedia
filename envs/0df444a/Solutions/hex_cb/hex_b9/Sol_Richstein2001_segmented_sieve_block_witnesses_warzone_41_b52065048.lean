-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065048
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:17:40.652574+00:00
-- url     : https://prove2.me/submissions/7ac62332-1952-49a9-b114-0aa79d51e4a6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065048. Every even n in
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
  0x60c7c001202a508001e08008a5037c1c8070436f2c00120800595006a68803c08017e900a050803c235cf80036019c5c003c08036b9000cfc800e2367f8006440d910002a0819cc900111c801812e0f40006117d8000180aabb0001e08529c004e0803079000588801a1291cc00040800dcd645d2c80660800c8993681080ec080dd57001d3885a426e05000ec080092f1601488018089abcb0000688004086ed010000c080369f003c006c0800059080065304f70500a408e009b00005c804208017270019f0803608058ab00e6e480420825d030001408004810078000608006f100873c802a08003370067c880240be3b0000c080705700ba18805c342040004e0ceaf4005e0801d4b00a4288032080026b061b04800a084a4af000150800e2ffedc002208000ef0104d08024080019101b858801a08009a300ea04804608038c9000a38804a7304d40042084224b000470963c,
  0x13b41403540805453006d2c8168299304008a12dad00008137360001c0802e03011bc8809c622fb0001825f380000e0f376c001e081d0f90004e8801008006490ea528801408006a1006b20803c07a1080006080014b1e289480187dee1c0004082f28b000084800819f2bc00160800071080018d35bed9010a05f4bc00c012b614025c080040f03dadc82300802c23000a948384b9262400d62fd37800c8081e3a90006c8801e0802abb013afc803c080005903af3c801601e8e80018080012500dba88018576c48000c081ed6d0010e0803e08021e5006fc480820806109009ae0800c0803a030030d880442d238000344d5848000e08050ed0003f4802a0a9ee8000a6682440008081cfe5000be480067676a8001042f6a800840a1f10018208ceb93000044811a8db19801e001baa802c40809f95000170819e0800bcf244d1480b4,
  0x1fa94003208031c300d108802a0802ea500896c8016080507700edd88032091ac6b00001c802a7a5520004208061c9022204801237b878001808008a50439e880766b0454011c10a864017808001a303348c803e0af1c59000008804e080326307196c808ed272c0002008001a500c70080760842f6b0003cc8002083eddd0000d084c808256c10000808004080dcc7000498801e4058ac003c0800883016c2c8024066654003c080e53f00015c80320859bf30002608180080578900382080240769e800240f81d0002409b1b8001cadded0002a0809cc1000834802008340d30000f4801c080038f48752480500c0cec00040804f8103252c801e08012d1001020808a0801345002d6c800c0801d890204fc80f6080010f0c3ca8801e0803a2b002db48012080002f0800493131b3900180803ec30005b8804e76ccbc003e0d42a0004e5d6efc036a08125ad0011708036080766f0038648024080b4670004148120,
  0x8020b9000e28802c080065b3f826080280b271000320b2ce40016060240001a933e2400c60800f7f00188080186d405008ac08001d3013ef8806c069460000a08001a506a4dc80140881e4002a08252e90001d0806a080374f016eb480661ad6f0001e08a94f500003c802a08005b31d2620801e71625c00bc040754003493741c001408005650071248046080008303d8f080440a485800041000025242d00802c087e517000158802e44265c00740801a69001054800a080002b0e565080260b61c400660804b43000c5880280e81e8003218077c0016080201d001908804e0802b3100a8fc806c096982500000c80200813199001acc800a0829eb10000f0802c080035989586880d608002f508005f3005e5d0098967db4029e080197900456080660800137080035502073d00de03d3c8060008009858e03c8800801a3680010041ce8000e276ff4002219e8280006,
  0x8020e30018d88102038afc003e08000470587c880a20800b29002aa4810602bde80120492f4804f80808003000b58800e12f47c0084080013701525c812001ddf4007803b974001608008cb1150f88030080b107001ea8800e31ac840058080114747025c801296ef5800960800d2d2d969c8048080013d00b4b4804e87e0d0003c09af4cb00001880381e2518003023a778004e0800053057094802a0201580010080052f042f48801e7b1a1c000c08001cd08352c802c08082f100798480360800d8705ab60819e3680ec0070080079f0039cc85040298d40258080042701896c80f2080009d080013d188a09001c438b10002408095810002e8801a0c0904000408004552901b480122c9418000cb0b290000e0807f79017bfc800c08070c3000dac801c04eef4007a1661b0004e080157d003cc4801881307c005808000df015fcc80440a121c000a,
  0x80003b15b580800c13edc8003e080c221001364807e080103d00e330810c08000ef0269e882580d4fb800d2080087100b9c4801a078490002810ad0000ba08002230543e480080b23c400660624d0001e01d524000c08005b3112ef4804208004270121288004143f1003b408016ed0868f881ca081b6cb00097c8004aa87f400140855d4b00002c8066072818009698d0bc00540802b99008ce48060796e740054080035f06e374807e01f8e0001c1c66980026080122b001cac804808013670f5fcc801c01aff4004e08001c9080029500a639000c080121d011760800e55de3c00960896e93000038809a080045d003abc81d00801ce100225480e80843aef0001448086181d680052080003b08006110605f501760801d210029f8801c0287a0008a08011fb1c2bf4803e22c7b0006602e3dc00185c5b1400240801aa706a91c804e08003a908006a3005a11001008be129000030800c,
  0x800923027fc08210080076d03d860803611343c00300196ec008ca54cc400849109840030080254f00a31c80ba080191500b2a0808805ab700050080275500259080ba091c6c9000014808a24978803580800dd30010f880900858a270001c8803e08031d501221480e80802a5f0009e4800808009850331948054082813500013480361d186800100262f800121a4c840042afd82000062c3a3c00a4080228501dc2480420830e09000338812a6c5a6c00440c74d400580820545000cb480d2d621c802280d5a98005408023bf0185a080c60811bc90003b4803833128c0048080013308fb9c80300b770c000608254510001a8803c0805d790007f08036080621d0039a4805230be20002c080011500e968809601e64c002483921c00640806cfd00e04c818628050002007bb50000be0827d39000114805c0860f25000284801208217d90011688094,
  0xd4ae4000860922040024083ce27000514803617be8000120801933002ac480820800727011b38806c0800751493680800208562f3000034805808018c7001fa480360804243008a6080420800b9b88e21c80020801a0516f4c8803c04e3a0001c0d6128007a08253db0000d480b208004cf0f2fd08032c9ba440004080bf390033b48080080716900cbbc802401c894000a08032cf00ac6880564acc54001e0ce4e0003008000df026bc0821a08005b300cb348030083af6d0004d480b608003710463c0814a074eb4000a318378000c956d000008597e500040080ca73000e7080420800049035a84802c1a7e5c00ae080100303758881ba0822f9100029482b20929a00192095ebc00661becd000440801f0d002108800c25ec50001e0389bc000a028f8000788bc8f00024aa06b8000e0ba855f0000048022080036d0059b8801408005b30d16c08040,
  0x836dbc001608001b700e8088032080016f01776480040309840042572268004a0809ff500176c807ccbf784001a0806df7008cf8800409ccf000600800d870163b08026055a6c001c080010d00ec04804e0805bf3000db0807aadd8240028080041b003714804803d41c00023565b8005e08006fb05abac807e080da1d00306080da055bd4000c0802e970203e4805419c75400240777ec02f40800df3004b6482fa54caa8000608019ab001bd480040801877003f5480063b43a8006011461800140a00c0002218887400860314900094080002910bbe880180809d010001f8801808014a101a71880200f183800a00800e714c1b98803e170bdc002814e0a40020080c655009c4c80301f16bc00a208006a30081b8812a02d09c007a18115001c605be0c01620800b2d01d3a0800618645c036c0800355015174807e,
  0x8000bf01338c8042904ea8012c0e5830005063b5f0005a31bd84000403beec001e08f20800240802197005910803e4dc56400fc313ec400a002de7c000608000b32528d080269d96f40214080008933ad4c8270080dde70029ac83b608821000227c10c4005a082b709000198800e02a2e4000a0800ab5075fd88050d86b380024080035f02d920802e07293c01b209e1a00052080021d007fbc800e0afd60001e2db26c002208a36000981fadb0001e080348100f33480580d50cc00060800ef92a56888072077d54006e01ce88006408004430399f0802c080f50b00102880ba2ce49c004c039504001a84aa08001802f638000a0a093b300000c81700804dc9000bbc81ae08006a134318880f808e493d00002883a008003cb2d6858809802fdc80052020f7c00020276d000ae,
  0x8002e704f4708032080233300d9e4803001c244011e080268f009b10801208397490000548002139798003a117d2c002a0838e0017c08004cd035b5880dc12d5f001506cfed00354084437d00049880140870b5500004080121ae3ac00300267a40096082e0ed000670802808005cb01d7c08024119aa8004e5746ec00d80800371125ea4802a08000710800101045679002608742c10000c48028092de4000e080801d0002e080b408012bf0035f880240804ac5003eb0801009366850000308032082e94900032c80060588e0008a08a86c0028019e0c0042080014b0217388044a3613000067a663c00a2080127d169ae081ec080352d004d68842c08058f10052d0815c01f988000408009a300c870807a0216f40012039158003a080a4c5000f3c80c001f35c004e43b3180030080bbf70024d8800c0800257006f90804416827800160800107080023903000d0018,
  0xf0cd8007e1a910c003e08030370107208090301e8000eed229c400da0801b6503b830811208d77e300002480b43f39cc006801d53c00ea08579bf0002c08030080d5c7000aa080d008001cd00e34081b0107520032a01ee4c000e08014a100b2d080240800419043af8806c6e371000167eafa4009e082952b000a488022080aa390046a4801a2005f0011e080db430002ac802c01eecc002a08020fb01aab8800c193e10000633f23c000c3ebd2c00760804d05002e2080184e8430001adb7f84003c0818ded001954804656f9b80374071210008808100e100228081b208016cf0ead34806c08059e901d9848048934a4400e40800185034ef481021f50580016080ce510014648078bddf44003208362ff00020880040809a55000ae0806801ceb0005e080137b19cdf4804e080a9a3000438802008135e5001318808208051250026648012,
  0x89dd1700003c807a01a4b000243cf448007024dc68001e080391d00111c8066080015b028b60809e9872540156322a6802a608001d304bdac805e080002b08000892af811000604aed4003202648000222ea58c000608068570002d0808c0ed6e8000c080046302e10080760800c1109db8480c60c913800240800241080028301104101268cd6e40132158cd000c8080004908002dd033a0100100800bb708eda0800e081794d0003048040082de6b000174801e0835111000108801e08002c501ae2c805008005bf06701c804608008a5025ce080480800a9f00da708012080214102ccdc82ae082dfad0000d08024037f280046296db4001e080038b0800859004381000c82ebe80020080047f021e48801c0a98f001fe0ef604012c06666c00320805093000cb880300803f79000488801c08002590150608066081d0ff00074480320807105009830806c0800bdd019df8800c582c80001809b030001c,
  0x8271a300034880440802e3300503081240a93f802ca095ab290000248006080062b5846e880329639bc0022274ce0000e9dfce4003c20bb9400ba09c23a300000880640800ed1025b90804e03b0f4005c6acb7c006428230c0036080d69d0001f8803e08116410015f48034080a4e10003b48080081075d00571c80ae0804a45012488803c08005110154d0801e0800a6f0dd47c849208009850092f0801e0800029421bc48022a873b000180800061080013907230100300802e2504c860804e3924cc0018086172f00009c802a081786100108080749af768001e0f9b14016608029e30046b08002080019953e4a4801e080d177000af0810e080291105c33c80be08003c701eac880da083454f00007c80220801f1b0b0c40806020b500005643040c0100080020b08002f5016ecd00a4090784000608006f70d75008034080011b080013d0390d9002a08007cf35c48480360e3568011cae93a0022e1af0a400a0,
  0x6f66c00200804f81000f74801c5124e4001208000832556a8810821010800424a583c00020802bbd0b3ab0801608005ad002fac801217d720002a0a680c001e08001750acb90802a18cb04003c0804e9b000a5c80740801381009a9c801e08004070078a0803a4f295400060832db50000608006327bac00900814d310002348036080008b1cc7b880aa26b19c00be08009a3003cd8807408002e700715081b40205f800180804393005f88801a080010d080011b07b5d5005a0aa870015c0806b9f0086f880fc080010700d660809003ab40013c08008f501204881100a95c8007e0819eb30007b48052724f98005408b8895000060804e0801433000b4c805a08057610006f0807a1b98e4009408001eb13290c805c2d6f44007e0803413030ac0803a052d1c00984c339400340800f5b363f5480140806d7b00022c82b0080269f03c74481440803a1302c8ec80860800af15a0e488070,
  0x8006df011234802808066b90043a4800c6ed084001808151cd0002648030081d58700068480b6080152901af80801c03be08004410001bb359e40819008006652671e08098589370006401b588014a096536d00000c8060328e24002c08008c30126048286165690024808030e5003b208016081aec900018c801a081fdd50005008004a152a800240801ec10168f0802608017f50033ec8018484a8c00340809161000fe480320804c330340d8801c08003b300bc1080301d9070009e0801a35002ad480840806943005c44803c16fbac0066080045d004dd8812a0852c0f00029481220800ec33edb908162080161301a26c83ba08005f343b008808443c330003a080194509285c802473d25c005a080030103180080260805d1900092c803c31f534006c06a8740016333fa800c0080135701bd0880540d05f000361420ec008c0833d390001ac8024313ebc004008001192b53248030,
  0x8036370171a8802a2a34ec0116080188f001ad88088080036d19d118801402f750007c24e1d800422a0d7400ea2ac3c003da0d7fcc024a08029e901a748800c08016af1acbe0801408020c50525e88030687c98003408009f50023d08020080059f2c1cb0804210f1bc002a06f36800ac08083350003008072089b405000024800c0800445003c3c8080087937f00003480a0080451301139480ce479b78006008e13a3000028801c081d50d000ab0801e0806221000444805a0801ad50011408020076c00000a080229102d4ec80621ed41800240801db7000ee0800ad5b604003c49ce6c00120c231001920800841004b248284082044d000754827c34a05c014a2faa880022462a7400600800b2d92088c80360b5038002008aca5700002880040814c750027c080623d6bec004201cb08008447cb10000c77d898002e08047dd00eb44808c,
  0x8021e9000d1c812608000ad3bb5b881cea065f4000403f1a4004408020110528f4803a0899b8000e0c6274002e112380000808060bf0013d08004094a89900001880aa08008417c6f7c809408047cb0007448036080a6d5000180804e027ec4001ebdce8800080800a490121d8800409711000369e844c0018080a283000354807e1a3d4800d20754ec00320801d2309089080ea0c35b8d000004846808012cd012d7c832e04cd70001a88e71c003008086a700168480040d2ffc00120800a13005cd0806c0802965018d688018639588006c13ab50001e08008c306bf948044b45614001008002ef00d8e48014080103f04060c80040800fad002154803c08020ed004734801a0803e0f006b908060080cff70001908012ca959400040810523001a34800604f1b8002403621000240801231068bc8800802ff4800289e4e8800d408001f3008200801c,
  0x169ab8000e0801d6300b6b4807e08018710026208018072d10004c092658000872bb5800040807c370014408050024ce0006443e198002408003e5a9f4d080200800175080035b0194b1001e0802ea30218a4801e419998000c080025f047fc0819208018370022dc819e071060052e0a5bbc001c081e4b700008480960801e0b000f60806e081325b000ea4801208005e70208a080900800097125b00803a199674001a0319b8001e0f8fec00220800833027ac88012427854003608000433f607880300defd8002645048400120800c31002938807008077f300e808803608016bd090ad4807208092d700f0a8808608001c98125fc801c030804001808021130fb31c800e6de2d8004c0801a2f04bc60809021c3000060056340001e4c80840012cbef2000960823603000264804e08011150985f8805408001a37ee850803808000170800067259901010808002bd08006650053310186,
  0xe46c8010813406800282d9618001e0805a4d0004a480080809e530006f4800a080b2bd00016880129a9ddc004a0800cb317f32080ca0800ed50d54a4807e080134300d110827ecb03d400ba35e520027c081bcad0000c88072182f5c014a0816c4900049080760804bb300e304800c080c7bb00419480960246000014080127d04e7a880400800a99002628807808033ad002d48800e093c94008406a18c004e0431680034080033500bdc08030080177b1c2120804268861400140804109014cb4805a08010931f4980804604d37c010e02e4e806149cbc300090a46210000c2b2898002809b7a8000e08730b10000ec80360988600018080137b34d890815a080269b0171e480c008000e3043e54800208098b90005d8803a0800bdd00201c80260800d550116f8803c547600000cc9d768001882f418007608183250005f48024080a0d900063c8066,
  0xdc4a000503fbcc0007c0649c800560274040096080bb2700119080e2080cfb500207c806c080206500b2748080081737d000d0c83420b4890005e08053ab005db4800c080018d1427c4802a09f2e80056d9fe340016080023301bd50803e0800d810526e4802a080103901c300812615d33c01080800d1f01aaac80ac16abbc00bc08001eb04ef8c803a080cab50063608054080170900a788801aa43bac009008000df01dfd4829208000e9297cc08002026ce4002e0a64a000184e2970001e27c5ac003003e31c0008080491f011fe4801c0acb16500000c80de080059f72dcb080c00800fd3020c70801403143802e60800ceb71ef74812208002f5008068800601a57c004628014000203fec80005a0e9b04028608006a31608c0830e080026949f5ac8028cbb9d4004808044ad00087c801290fba00008080018d02ca70800608008bf03dba48036,
  0xba9bd8004201c6c40040133bb4005408001af08003b300f15d003e172e1000360bf7ec003c270a6c001808017e900dbf4803434254c004e03cc48004208006bb008a24801e080c4370034c88036080038b59ea4c801808010c9000d8c80660800fa70418b081080800bdd8528a0807e08003f10044c4827e08009770690e88006081ca7b00154c80640801231000e1c84e8207f44001e203f48003a3e2284002a19e180004a022624007cb3e08c00260ab06800720808fd501066480222ddf8000680eca7000600804e9b0015b08066083428500071c8030081602500014c80165945e8003c08001071816e0802a041d240008cdcef400220800985098388801e77ae1c006e1e8060005e0802fb30040a480ec06afc40178042a2c0018080191518ec1c803c080162504311c8012052ef0006c0800d8d55e2b88008080f7690005388064,
  0x801ca300759080361024d400b01fb3a4007c082e21d00009c81520800067025738801e01becc00340800dbd01abec803c0f483c0048080065b06e5bc8032950518004e53a5bc006c0827e8d0002bc805a0800727004f10805426acb80316060d44000608079b1000a5080c6088146d00008483020801619005540805208019972044148030083d457000114802008001fd00a6cc802a05c6f8003c08003ad00a9d0804c08002410a6a88805008002a508005810072f9013c08000a7080017f237001003803da90001208009ef01355c800c0801df50060f4805802d7a40032025840005a0802ed308f80c8004081447f00017480060801b2300811880720fd9d4008a08000712aa080838c01eaa8022808003df1ebe2880340840b2500009080242eaf28003c080006d080031d02d5d100024c2e4400ac0998509000024814c0aedc400ea06269800283e08f801642f8010000a09d1640032,
  0x1f92400160a9d58005a080048b95220c804e088f695000048800608083d7001e9c805a08000a704528880d80802c770162d880f8d8540801ea13f9bc00320820bf100007083ba03001c003404f29c000e0806bff0118d88016080066500c15c804440d8540042363040002808002570269708036080e329005cc480180800f4f02edac803c1924ec0012986958003c08002ef402540805c0805bf302b3d8819808001b114dcc8800a08007c30b93ac810e080023950a258803c8ffbb0000c0800fb5001908807a13885c002e0801591000e8880320809c2f00017c809607af08002810000135bf248803042a03800020831a5900006480a20863563000040808405c5b801120773dc0032080946300031081780345c0041408003ad0050e88086db523c005804be4c000e0800101082fc0803052f160002e08003a902d774801a08015d7006910803c0808c8f0002788004,
  0x80c20500018c801404eb5c01fe8088a000220800cf10077dc801e08001510576608024d49508001a494ef400b208039b30024c080960805cbd003e7c801e142cc8003e080004308000b3041d3500160802bf900831081aa080e383002604802c080073771538480660802c69008b1880423fef44000a08000430ea7e08036088ebd70000fc80e008020c501b2548006b40308004008005cb20eed8803808017f3002728800a08008271858a48054a992fc016e99d92000c68db52c0038a9dc54003cd29fd400cc0814863000944851c3db18400de06ec200034106cc8000e8cc4bc00040800e4b08f43c803c97f80c0006037e9000327c59dc000a083bfa7000408801e0800d5500606c806e08002e3004fc080780807b3700071080644a2c680056021f44005408044d7001084800a02b6e00164106ee8006c103180003a08000ad04329c8044,
  0x800f0d10f560802610e46400ba1aaee0002e083d8400182a2d840018080146f003b9480600929781000024800601e198003c0808db50002a0805a18a53c004a0bfe48019c18eca00096082bfd300021c800ed0ab2800062fcccc003a0801e2500aae8807e0865039000084807e080085d01b4e080260806803001a84810e0802a8b0008688006080a0fd000a24807e1ca390018a08042b5000e1c84100819fbb000254801e0800e4b22b58080300802eb70168208010080c5950015008006066a1400420800851a80cf0804808001394fbba0801a080c9170002a4804611052000324f71040010060354001a08307990002f8804608005c90120fc806c083966d0001448084b5db140020080046903bfcc8048022154002208000a702f838802c081365b0003b0805208006c50c7b6c80fe0899300046509f1c00d408002f5060374817e08292c3000240817c3828380142,
  0x91b7400be077fa0000c3096d800240801c1912da40801e083256f0001a4806c47630400180db66c00060800c41039390802409e1c69000018803808290bf000a28804008002c50b3c5880260818427000194801c08002a1080031303339d001406276400648e07c4017c113a1400a00800fef01028480087bc0c4004609617a300003080ec0800af30ca258812c05cd40001002e860000808001cd056050804c080c8a100055880060879b5f00003c801e080059900519080780804f7500b7c0801408022250033b880040801115081d508026080099b0067dc801c080db6700012c8066080417b013140801e080348101c26c802a080c491008fd080443dbdd8003408026270033c0800608000f1080040702c4fd008a08000ef039720801e0747540024083975500050480080835eeb00016c806008ba85f00002c80a21ac728044402470001a2055e240026080481900ab10800a21156c000208007091222a8807c,
  0x9df717000008802408008ef0889c080280e1510002008002ab018dd0801808008db00ac00803a08afd7d000054802a2a05e801260800065185424800e080059f0599b08066080153706fd94806c080013702665c800608011c3012760802808001a3080048100b4910002036d6c001808b3c6f00009480ee033b4000440800a932f9ba880180802273010d1880d8025058005204d4b404b207f330002e08002cf00a62c804a0800fd9002fe0800418f6480018080018512a9c880600808bd5000a3880b608069c5000f8c802808003e500f6cc8012080096b52e7f8802a149934009e01dbe800cc0800a313794e08060080079d014b60804608040eb00159c8056080a4e10003588040100003b04eb28800e08005a700e9a481aa0800773005228807c01a5800012080044500927c808a0800515130398801808000f1080025900f7690038080422f000d58803c4332700018707000013608012c10060b4807a95612000b80801ebb00db30840a,
  0x1a550000b4c14da8001a1508ec0184082df710002ac80060800a63605550801a080af090031248004080159102df54801e0796c80050a2cec80058da014800020801a7d00c11c8046080016106fbe88026082d8c001e01c13000520801073002ba4810e080078d3ebb90803808127a300014080e8d7d3f001ec081a2190000a8811416bb100174080383300b6b881d662dc14003aa84e180020080cb03001a38800639e944005a0801147002d68802402342000580811da10003f080563578a4002e080585d000378800608024b5000fb4804a146d08003a0801933000e348006087408004208874f9000144800e7771d800360800da3004c4c806c08000c514f79481ea08019a91639b081d0081d6e70000b080600800a850557308012080cd5100048480640803ba505c3f481e6d49808018c08009c70d5de082b2c0572400320804c0100156880160b30640032,
  0x1b7cc000c0800509014dc48040080e1bf00051c800626cec8003c483de0009c0959e801c20802c09000dd480201d3e3c00dc06533403726044e8004a028aec00040801f9d00b424801a0846ccf000058803608065ad0015948010565b0c000e0802e7f00ae5080460800b5100dd3480da081ad170018b0801803f560010c343cc8023c51f6b0001269e02c00160b0dc0005630be3400a21ee690002e080008304bf0c800c0804d65001644802c08001fd0476a4808274b38000f00807e910062a0800e077824005e07f21800080800359008ea88304038d30003e87d99c016637ff0800620807a2d00274c80a80802f45000ea482c80807577004e84808608054350040e88006080006b032a6480120dfb68001e8ea944000a5515c8000203cab4001e6633e8001e0802501000d0c80220800d8500f888803c,
  0x21267c000e16f570001c1b1a5800120800e7538555480120800c950bbdd0807e01b20400267ef578000c271b100010087a23f0000f080900802597000b70805608086c5003494816208018d900a540826825e45000180802921001740803c08000b50bb9f8801a0d852c003608673010001e8802408bce870000a0814202055c03320804fff0015b880e801e288006e020a5c00420800b51008ed8801001c7e800240800607022ce08048100008978c39080ba08419d50001148032082cb010004788016080007f08001a3058c8d0018080103f0258cc800e0428000036134194003c0800b1100737c804e0806ee900988080461f69a4005c2abd9402d6a911d0038a08103450001e4801c2bfa640002080091d04c3c0800a490eb4005a080189b1491d8803c0801bbf0ad100800608b6fe700003c8332029290008415ecf8001609a9440044080006b648ee4800c,
  0x82d1b1000094804208026050008e08028100008b072630800e08028df04083480240255a4005e0ff5d0007e1f8d74007408002e3017a4c8036080dd150003a080483c055000220643740018080ce7b00114c80427feca800560782bc029805ec8c016e08008ad002b2085845a4be80012dbffec001808009ad038b84801208000251913e08028087adbf00003080143d5f98001615dd4c0032031fe8000608021850037b480043711fc003c2d10ec0108080042d0610d480180800d03003abc80020802e030026088028153fa80072086cebd000204800e074a3800660800fd15c7c64811808a252f00009c801202ffe800146c9bb0002ab9947c001c01a58c00028f6ae0004e01dc0c01aa4cfab00112080b449000234815e080016108001bb01e1110078080574d0005e081c0090420006608011d122029c807408044ad000e8c8160,
  0x8023350164cc80120803db50032c08004194028004208006650a6aac81220816a0b0012b0848c083332b00009880c60803daf002d64801c08002cf006c9c8006080a6c100343880180803b7b00cf488060080009505d79880500800a8100c658807202192c00a04745ac003608001f7676398803889fa2800660e162c004607602000540800b1b004a588024080017f9fef7080720acad6f00000c801a03bf38003a080099b00204c800c9a716c008c080030504f664803a0803ec300e580804208000a301c6bc804e08010a33db1e0803e06d85c006461fcd4002673a3b0004e47bb34000a08010fd016260801e0800125060504821c10656c005a3e5f08032a0801c8d0128f48260080d489000e5c800a01af70011c213b1800be0802e370465cc80ce0800907004b80800408080bd000dc8806008001fd040d288014080158f009850800c0807f190002a880040801b411c2e70801a60c5d4000c,
  0x3b14c000ad29a2003d40804e67001b388036041c84004808809ef00006480c0051244001c1a00f4003208a91a10000a0800c035d880034085f3d10002a080500801e710007c0804688ca94009008005111ea47c82a00831ee500083481b003585c001e080005908002a11c8df9007a5656ac0030c8182c003a118d700014086b01d0001b8801e7994ec006415aaf4007a3a7e9000300800503004b50801c080163900112880021b06d400480809ba10001c4817e080157d002b6883f64a4954002a08006df002328800813964800540800cb91370308012389744003008005170038448006080bac1000220803a08000ad74100c806205a2a800280800d690c8208811c1d2ca0015401b888008c0243e0005a133ab40036080042d00a3008022c053ac004e08139970018608066080b48b00039c80980800b99271e04801208013f3010c00804e,
  0x805f1100df0c803a0816793000738800223547400042dfd14006008048e5008a8480300800b5100d17c801e08b4b5d000060803c24a84800c008002e3014988805c08051a302e7b0806a1cb504011a080013300c378807808689b9000078809e08000c108001a50380fd0480b7e29c001c5cfbbc003208014b71b4a6080280803cc70025b0800e08001f308004fd00efb5004e01d1c800a0080052f005028839608003730adbbc802439027c0008080366d00f754800a304e00000c0800251022bd88012088e47500009c80020974c000580803aa903ebb0802001f5d0001206169c00301237840018081a5610002d4807c05220c01084fe2f4010a0800f1705b10081126c6dd400c601b9900102096b99d00000c817c5a4b040034105d740008092b09f000044802a0811fa5002e1880040802e0103fa80804201f98c001208006fb00fa08802a0c6354000e3a7248005a,
  0x8e19f700003080740f09c80006080357700b03c80220800b03026cb880922876b40126083677b000248802802c32800ba26268c009e07193800ee080004f08000bf04644d00e01b9154004e080269f0015d0864c6a171800a81c4f2800ba1783bc0066080011b9ef958800e0802e0d00e47c800608000c708000e30292c100660750ec0082062850001a08012cd33ea348004066cb4002608006c500cff8801e08001a3463dcc807c080015b6c5c1c803208e7193000010802405ead8016c08000c525b2d080ba08005d5032e74808008017330041fc80040809c6500036c807e7efdc800d4080b71d0018b0811a0a86ac022864e9a400ee08012df001290825a02662c01140814d710001cc806408c1fa900003c801e08006495ce3b08012080da0b000d1480061733a000621b303401600802717082d648008080425b032c2c802a080132d003088801e01a3e400100805a950004748050,
  0x35d0000143bd478003c08095b7007ae080180563f0000a08019810993b4805428064400503b361400063b4208008e080099b137e1480a4080955f000224801c0bb074002a0806f83001008810a0800b0304b0dc8198599a4c031c8a70ec00121782a800500918680066081a9510014cc800a090daad000018807808020e3071268804e0bf604005c454d0c005484566c003608005cb93ec60835817e4d00032430de40060080071f00a39c802208000a3080030505eae900180800161080025103ade9007a15ee6c001008003e50a7454800e085374f00005880180718480022088bdc300009c81100800b47097b6480a808079b70070ac851c0805a1301e9c480160343e0002408008c34707a8804a096d7c0016080096b0069d8806c080006506fe408012abbb5c005a03d60800180808e75005bc88074020170003a25e09c001e14f2e00018,
  0x8016bd005ba88064080cea5000c60810411a4d800c408003472f10f080d408030a9004448815613df8c028208045a3000bf8803ca51580001229669c0076044f7000c8080083f0d88608022060aec003c080009708001011f788d008a0801e1702fa90808c080398b0067788028c1a6e8003808002690b3458807c080107b0750c081ec08000a31329488024080028115072080120800cb51bea6c801e08000e504ecc08002080049d1cacb4801208106750001d8809c1484200006080cbe9000154803c080285b07367c803a1246f8000c08002ef00573081ec080406d0092e881ec0896835000060827c7c0d5801808e4fe80008080121d0157b880844253f0002442c368004e45fab4003c0864517000044805e0fac9800ba0800a1f00633c80b6085d3d70000c880180800eed4b5188804221b36c000c08007bb666524800c08000e530035c80400adb4400a208001c911193081e80803979000c208010,
  0x8318470000e4800c080010f08001750fdc8d00120289f8000c0ebc800096082179f0000b480200814d370023e4800a155a00002a08348250000848068052f5400f608021af025a50801c01a53801820803aa904a8c480346ea294001808002dd03945c805a2742a8002c124e5000228f71ec00d802e6d400d44577fc009a0800c111017c080ae0800ed109e10c8006080043f132e5880ce18000078d18dc8046080015141b3b0802c0800b5d003808808a08089b9010a8c805a1f9d30013e0805803000e748064080028300927c81b0080003d0800095051c2501380800e09001b24806809f3d400104cfadc000e080022d3b93b0807e167824007e10000490faac8805a01cebc001c0800a7b006444825808062410002c4814a0d16e80006094af40038080082101ce948030080298701eb8c80220331680044147da0007008002ddc711c08002375fec00780a36e40012,
  0x803b5300a17c802a0806c7700792080240801d7b003948800c53e80000180801e2515a5f080120801271004df48060083d80d0000fc800c08001c10129e4800e6c6778004c023be0000c09cd4f100001880d4080042503efe0806a08abbe70000b48078080035f0800427004c2d005437b2dc036003666c000c080f65b0004ec8062bea3c800900499e8001c08009ad002d00802c0802add025c1880541868000388080483d007770815c080e1e5001158803206159400123a0f10004c0418f8007208009430317dc801e081671100010880740432500018094bf19000020802812b67000420855cc00123c3a38021226a60400a81ebfa401860800bc3001b58811a0802113019e1c801e0805f77023b58804608000f108001010bea4d003211f8b8006401d34000a80800ce50020d0804a0817e150007dc821a081a7f1000408807a0804c6700540480f64bbf180022087b9eb0000248018,
  0x803bf5000a48818c0800419007b7080a0123090017417daf802001b009802da082507300024c8036080831b003e88802c0836b71000310800a0819b910008f480800768a4001e22d8a0000a08023e3006144801414fe4c002a0800293021bf08028063c0000300800c9d008ca0803c152c28005a0f003c000e08069c1004688803a080018d02b92c80240a62b400320820bbd0000f880e82307a8014080a9f8010c3659d0000663509400746664e40030080153d00ded4801811bcfc0052101388022aa94ccc03ea06ab800090080c2000040800cf11dc4a8802a0800935081dbc80120810f3700012080c00884a000780800b2d010d10802c080035f01ec38815c081a5f7000b6080d03b39400030086805d000060809c049248000605e7f400300800503042354803e080013900c1c0801e62447c00120bf2600016,
  0x8002ef0442008106080091d0086ac8096d14af8006e0801bf7058384806a0800265013ab88060145458006c083e02f00018080de01c35c0122096e800154818fb8020c0560c000180800a3d14e45080120537dc000c0348c400d20809cbb0060b0808230075c003008013df113c94801e080006b080033703db31002c0977f80154af4c700042a8c9240002080565f0029a8806095b7d8002e864bdc005008010fd00b8f480d608039e5002a60814aae5f64014412dbb4003e3170d80054a3f46000ea13f5a40178038fdc032c199934005a0248b000125aa5040004080048b1dc9f4800208002f5007360802408019b10b51f8800a08024670059c48018080037700a4f4806c75b7cc0002019718001c08000290621c0807a8ad8ac00120800f17005128803a0213cc000c14d1140060080a44d00017481fa,
  0x8003fb061d10808608002b30208f4802e0801003358ff8803008014800028953e400100800d55267bf480ea166170000610a07c0072019bc000da10c97c001c08001cf06444c804406067400dc08006170330fc800e0804903002668802e080059304328480c002e20c03a410408402e6080004908000d3063b590168080741b0034c8804e08006d307bd448014026b9400420a5c70002836efa0000c082d683000078801208bf689000084802001be540012023e0000ac06a158003008018ad00cf18800e01dee4000608001c1080025101d5a1005e22ab44003e08005b30065f881200833325000598807e044cfc01da08187f7001fa881688c78080046030d140012100002b0aa7a880c808012970b141880ca02d0fc0044080214f00150481120800d4f137778802c97c51000960d537400420f9be0004c08545800ae0800f5306a6148056,
  0x7d46780014070120001ed2238c00043ecf94001a0813435003ae8801617bbfc002416080c023c56908c0064082bc9700012c820008f33c010c086514f0001a4829c10c10c002208000c708000df064ce1001a080a64b001cc4802208286c10000d88008080048b005cf8802a0801fff0318dc803c0809f23000c7c800608007ed06224080400737400026084e92500008c80544c247c00580809f8f001044803e0a70e000245b6e680022182e7400420802be7000c30808a08039a7021ec4826608010210028d0804608005d51126ec801208003df003c00802611d724000a08003050338a08002082c74900008c836602765001c2122a8c00220806ff1011298800e080568f000f5c803c0888ec500001c800c0842e5700026c80400802359007ee48078080082128287c805a7ee2c8004a0830740064080139300b58c80480800065080006b0c7a4d001e089802f0000f0802a08009e3016dc48066,
  0x25e78005c08437b1000190837e04460c02085fa0fc004a080a3db001990803408008510160f8805a038d24006e08004b127b578802808127fd002418802c08000c508004fd01637100606211f000ac080511100487880260a274c001c0806e9300660c80961373e800c8bec348000c9b8340005a08184310001cc810c9cec64008c0687ec007c0802329005e1480600806be10015b48018058bb400b6085df0b0000e884180800f0b014688825a666ff400580879187000054801a080226300c7c0804c080496901b6788026080004f0cb1a4802a08010f301d61880362565bc007004d3dc0054031d4c001e080006706b2c8806201f93400105dc96c005c080009d20d8fc809a384dc8003c081f42f00015080e6672efc014a080975d0037908010297cf0001e080071f067d7c800e0809d310044a8803608c14e7000044805e0839ceb00009080480801ac9215880827c,
  0x74f7a8001e080220f00c57c8018080276b00e3dc8026080009511d46080460819f03000294808a080098900d8c080020800c250049ac802803492c002ad36428001208000e908001d30e0de50062080fe9b003bf08054124438004c2ed4f001800809fdf000b708024080327b01bd6880b408008e1003e40805667e8a400360822ab7000368805202b05c055a01f4f002980400e000060802b6f0086c4800e77223800122bb8fc000ca0b46c00061a1df0005202a0cc0026080246b003d40802a080059502905c800c08005ad0cdebc8004080d0e7000bac808646c0c000be08020ef08ce5c815608021f50051d8809c08008a510bc60804a084422100007c800a0802abb009888809ed9346c006a0324a8000e035554000608017b30aaf808088080158f001c5080a80800af304032080aa0804e4f01b8e4806c5f2184001e256048002a08030ef00654480840b9ca1b000004809a,
  0x8003fb25e61c85220dd21801f2080085f01b82c802e08c076100004880180801619001668806c08003770180608044087a303000038802808d9a8001e08001b70094a48002164a68006408028d9038b808014217258015408003b942c750805a08011d72e1634803c068cf4002a08249f10008d080aa039664001e0800059033e60803a081b3470005dc800204d66800640803263000de08006031f5c007e08021730006d880cc1068c000b4059ce8001408104ed000130802208007cf0ecc04801e144ff0009c283488013808008cb0061f881b262a3d4008815462c0026066ae800700800f4d6397c88048089133d00010880321312c401cc080446f00852c80020800e6b00f958809408017e9009270809207a1a400fa082206100010881d6195a94002ad17b0800ea0801693188e1c8054080083308c5948004020e4400060800679004b18803e08001e70696f4803a,
  0x1556b40076d46a48000c15d9e000560c32161000004801e119488007c080002b08004071095c1002408001e7034548803e080c4bb001d2480341a04e4002015a78c00be0801ef7126af88032707abc02b80800ed102a9f480d008118e50000cc8002080023b08002c501f721007008008ad019980801208002ef358cd48002080096b045c08800608093f700877c806a3a8498007e0808335004ac4805c08001eb3615ac821428000038dfe7480184f2fb40084441eac021002816400c208005c9106c40812a0f56040014080338300472c80221a7300000e08006fb0a2d94800607665800180801d53001768834c06f6f0003e053fb40216080010f00fc988016080059500d7dc802a1555c8001a08002d7cd14ec8028088d0170000248002078320000a06813c000ed26890004203226c003a095a4fb000018807e0802fc3000c54800e1c55e000220a895400f8,
  0xce543400ae09477000de32eecc05d008606b300006c801a02cc8000240802ce1000da8801e0800c0b001a2480060800469065d1080180800617035cc0802808006c50669f0800e0453a4000408005ab47be9c809697ba2000300801ee3038f4080500846d410000a0803a069f0c00024585a801380d6ec8006613578400600829c4002808002e70447b481b602d33001e20a8fd4000408075e500183c805608067e501bf08818a378bf403aa86a5500048080152b00a180801c0800f3103844880200dc8880166bc141400c0083befd00048c800e08004092542a08034080121d46165880080839c9d000428800c0858db7000050801c080413f005688804a179624003c0805c6f00bbf48088090c9c0078080025900780c817c089a74008e32b15800ea0800049045e0480501e3d84005e08002e73e7f78802c080824f012fb08348080090578dfa081fe,
  0x2498bc00040c5fc400b6048508006c0824bfb0001c080a00a788000780800083b6bd708002084fe5300017c80285b6ecc008008019b50563bc81240800115080016704f77d0066063ac80006080a3d500c2648006080019140f2f0804e28dae400242e914c00c206bc48006c100a90005491bc380054080062b7602808006080076d0025cc804e0a0268001608000df483b94801a2d26480168080e62100011885a00800175025f58802208005fb002ab480140813b11000164800418990c006005d384008c100ebc002e0800239010a40801238e7dc0038080035b00af04806a08001b70fd458802008007cf51aa48803a8a4cec0066088c77f00010880140806c83000250801008157b7000390800e026cbc00760800b576d021881100800fd90075388060593bd801360800907002754800c0766ec0054098d8400600803d6f0012fc801205d0180096,
  0x3f53800224dea4c002a0800083080008b0825f1003602c3ac002608025ab0100d881f2080097103efe482c80833fad00006c809216fa6000c424c01800140be09000100b1b70004e080ddcb002874809608004eb040a588002081bf8b00058c80ee10edc8000603992400064a7270000e0883940040080336b0051fc80420ab930004a0cd4b87000004802408176cb000344813c068de40020080f75100011c80460805a770075908044080a58500057880d20800c6d0e75cc810e08ae5b900002884500802e2d00d9b880824c119c000808014710053e480640802669005bd4800c08077cf014484801a0801ad505488080040800455025c0880080e1418006a0800d8b0072fc805a0811bc7000660801805c37000126789b400a808020c50029648020080064756a5cc803a8f91a800de08607df0001a4802c4e2cd4005e3a16b8000208055fd001cfc800a0801e0100a320804a,
  0x808af50117b0820a279b3c008408002cf022364807809a9dc00100828a8d000744801e0f36d800126aa6dc00540267cc007a1f0318003a0801241014034802a2f53e0001808108eb00021080360811e570004d4800684286800900453d8001a0800f170d315c80a613489800260802dc50004e480c6033f4004a48ea2a8009c0800d8b007540802e080030180703c803009d71c004a0399d0001069a8300036612594006069cf54002a01dd300014080169307fcd8807008cbcfb000018805a080024b0178ec804208006a3068490803208093b3000bec808e08009eb3653d08032080069d0037dc80ee0800709dc2c3080780418e0002a0801d350034bc807825b78c00666b589000080876400046669dec00180800e35001224805427ec940066080b14d000c30801208541df00024c8018024c6c0042080003d03aab88038,
  0x80518900b5ec804a0818bef00026080161b10bc0038080108500aeec806408ca97500003c804e0801b830085e0808c081f2bf0002d8808408009770961408354082ed03000248800a0386ac004208012df2ece00800e67804400c4085e8050001bc80060800a8b010410806e08aa0c50000c482ca08000b503616080420279dc006a08003df003c788018a6d9580018081662b0004f88096080361102ef5c809658d490002a0801ae300477c80a21afa480030080008b08001a502e339006c0801b91008d00802c08006a30171e880281164780006345e64008407407c000208001c101dd4080100802fe7001ce0801e023ea400b60277b800a2080041b0b15d4802e080019115b1d8802c08228bb000080819008014cb01b7208056080046901614481ce0827a8003c0fb0e0001208016550044b4802277aeb8003c08001511f8cc0801218a074005c080164f006d7c80ee080021d08007cf00bb0900f208098f9008204826a,
  0x8003cb025e3080380801acf120ec0803a080351700c984804408588d30001f48102441d40001004ff20000e405b24002e080038f006918801a257e34002808006c50065f4803608005c90dea98801e08011470c396c80c80800577087844815c080017b0175f4811a696500045c0800b1120ba48803608001f305725c810c5ad80c00086ac35400220801a7b0025b080743542d80004080b435000180801a0800d5500d8f4801811bbd400040309b400426ad730001808001c117d8a080180b79f0004e283a34001e4a56c8000c0801b4f00c24080e4080754d0007f8805c08092d50013c0800c08097b70010e8805e359604003e46a0f000040808d230088f882c008065ad01b988806008063e9000ec881c62d3564002408021350007ec822a0242000048025df0006404b7f8029c08027530850f0807cc63258003c100001708000490ca2010002080621d001b348004,
  0x80055719c29c804808093c70116dc805a0801f0f00e7c08120025f8000440bb1a8010e085102b00005c8070080002f1ebcac802a0767b8002a0828085000354804e0c481800261973b4001c081063100348c8020080189b04db0c809a0805d17002f40800e0800581009a54802ed69518001808004bd09c4f880420803b5f002574802402ebe4023c08019310e1afc81b608002650087c880ac0803551005850836e08000c708001a3079cfd000409fcb4006c05a534003e8bdb28001008003d1003e58804a08004bd1c34ec813e08002ef7409988070b714b8003c08001cf062df080721c682400180801529001cec804208027c10064f88038d040980036049fcc002a08186cb0000c880ac08002ab01dc708080081538f0001908124080013d00bc588146033efc00884e05f4028a0286a801840800abd003e10816808001af0594608002076874006008007c31f85ec806408003590528b48012,
  0x800313012d38801e08000530726fc8002080016700a078808424d210001008020ed0430b081a60badc400de080c28f004a188064080178d000a80803c08000ad08002f901ffc9000223dc4400280802a0100230480620222d0006c08005cf01407880b855027800cc0324f000aa02698c00ae0806e7b00496082da0802e5b07ff74808c080098978628c80120803e650019f0803008008334076508004080008308001670482e9001a080ea6d00041c81420803e23001d10810808006df74f640823401afe8009656628c00c00e1834000e441af00072093bb4004613e1e0003e08104bd0009ec80162693e800120802303039a44801408dcd4007808000a306ffa4801c29aeac00840802abb01da9c804a065678011408003f5006a40801808016e50031d0802e0f6b1c002c08094130064e480f60ab5900360080253d106810814a0dca4400400800f0702c5d48002080a355000b18800a,
  0x801951000e7480a802d64c05be25de30001e0801ec1011d1c8010082344003c08003ad2a85bc802481018c003c08008cb011184804e08002a13cd8008020080050300dac0802a080065b003544802a03e158000a0f9bf400f608057af000ca8800c959d00002a04335c005008000671c5e3c802808009ef004dac800645dcb0002c0ac2f8009a082148d00006c800c08000e901aff4800c15d1040012244b900050080eac70032508004080067f02bc088168081556f00295880800801dd703891880f01d02e8009c01ec400004485b0800120800025331bfc802a08008210024c08132080004908000ad06278500a2080024103b35885001544d8004008a33ff000018801a064244000a080008b027c908090080027702d030804e20eadc00669406f8000808019b50400b880769127ec0008094984000608005810f1df08012d2859c006608006bbaeafc08004,
  0x802cad000ebc82140801e1303125481b0080138100681c80240806cfd0061a4805c08000ad042bbc809a080023b0800293050869006208019fd01396480841580e40010ab23f4008c08114350037dc8016080002b08000f1061e79002a08319a50000fc80ba02e4a000688f6c30016c0800a9f001db8822a071a7c007625fd280014886df0004e081177f00034c8006080018508001cd054f0900180ad03800480800fef01c3b880e40441a0054608022b700199c8016b23ba8001e0804c01004bb480080d40b4002e1a5d4000181bb8b0001808004b100d26080060800e8f03da94802a253c80000208029bf01da1c805208002f5004b48803c0805cdd002fa080140a6cd8002209885c00783e759401ee08097250011d880c44c43a00020081a77d000aa08022217404001e08000430542a080180bb3b000921aff3c001e0809e530004f080060841840046080008302a558815e,
  0x2960700072b648f4000608004d5005e20803c080071f0246788006080025f080044900a83d001e080015b02baa0802c54b0d80004080039729ebc0812e080247d0007b4804c084b08900030c80a40803e2900c48481d2bd43e000200838b8d0000e080ba1985b400a60800065533ca080260811e6f0012f480820517b0033e081c7e3000a6c802408055a9016cfc800c0804e85000e74811216dc10006e02945c004603d2d8008a0260c40002080084102a3b0808816f8000012080035900426c811a080052f00403881e00801541014d48804817263801be03e4ac001608000053dcc50c072276084004e0822ae1000150802a09dee400144f75940018080c6b3002a2c803c30727c00e8080002f3791dc805008001a30164a4813e73526000c00803d2d00212081cc026c28002c080038b07c09080460800fd9003684800806379c006a08298490000c080e030208000f6,
  0x8015cd002df8802e08006230066b4800608001f30f10e0800806ec500022080009708000e9059ba500380588ac0004044154000208010b1061010803c3d779800280800d2110dd78800e27376c0130080465d036b7c84c26764e8001423f5a000120b4b0c002808009551732ec8060083d87100018c81228f6e2800240811135003160802a2046ac001c962f94004a96088000581c023000661d94fc0030bad49400201c8b7400060940c2f000028804008000350bd1f88044080c8030036d0802a1ead54003012427c0006080bde30010f0802e0804cfd000a2c81160800dab0041a8809c080015b01a470805a0800f67293fe4805e5d38a0038c6be018010c0802da10019b081a008008c304aa5080cc271b3800a6881acc00300a5172900000c80143e17f400520253e0004a041fa400600c4e3e7000004802808003a90a06448036,
  0x4b265c0052429b88000c0800059060c0080382c0e70002808019b1001a40801e080067f023ba4807a9dbfb0014808e080008a1dce440360080c76700066c848e951a70002e01da5400362a43f8006e031ffc0048c3184c003a08b70f1000018803e02f47c000c082c6cf00091c800612cc680036cc98bc0010118d7c00206365b4002808013bb005dfc8068080702700031c80580800e87134fdc80ce172b7000225320bc0066080002f04e60080a40804e5f00b378807c080016f3b1540801202ec5c005c08dd929000044803008003733b00ec802a0801003001c10803a393384002a0802acd006fa8820a0803d1b005634823008002f90587d4807e061648001c2922c000320808f710003a4800c046424007c0812db70002f481dc080123700422c81a2080a3af000210829a021aa4000e02560000061565840036,
  0x7bf9c040e081018100088880202891180018113e2800180bfe88003a0632f4001e01add800302a7248003225109c000409d6c2d00000c80c6179d00005408000b30391c8804a046d44000408008ef007c5c801402d4f40016082238b0000a8806208518c50001dc802a95bd50002e08000df434e14802c087cdff00007c80ae08016f72509c0800c3e924800c08f9c18004e080024b00a6cc804608004a90034808026080c547003b4486543d283c01a808006cd0123e480060802ac501af10801e080881900075c80182b0cbc00140b15b4001208497ad0000c88130080060700262880144a4350004c08015b50015188054322a1000240280c8000c0800481024a508014080092f0150c880240800581858020800a091ff1b000024802008000b508001b110a89d001808354130000ac80040a76b5d00000c810405126c002808b698f000024800e6e5f600012,
  0x800d8102d1bc80060805f47014c28802c4bd510004e55d714002a04c2e0005a0560e4000608033070016608004083c7910002b8804808e128002608003c70455d4803a080025f07c038807a03c854009408a78c02060de8200132092d8c013c46ebdc00540804aef01812c8056085bf1b000230801203a16c00fa1d3298000284e11c001c080adf900221480a208001df297e5880e6393c4400de0800bdd002ab0813e08062dd001964807c08c3c3100002480800a2ba4000c06f6a4001c01b87c014c1ffb5c000408007c900c0cc8020080125f003b9c80f00d285c006c080d5c700014c8010080008b080021d09ecad001808000a308002ab11a445009008055b100039c802a08001a5085cb0802c8c17780004080191500e6d0802407b018003808009890023a880960803f650013dc808208025d900c2e880d80da958001405eab0010808086c500b6c0847e,
  0x6fae0005c45a928001e08062170064ac801e01da50006c0295b80028080009d085ae8800c0800a390123308012721e9c00d2081878d000348809ecc8a5c008e08007eb00a05080ae0801f990ff09c805a080a65d000180803202c0d400b808001a30093fc805008002a136236c852c038e7400020800653a19a1081204d6510002a0b6ad4004c20745c0110a925d400483366940036038b78000408277cf000f6080a2080a58500351c8014080a2290002fc800402e584005c0b020c001e0b70e800120800a21001f84800a080cc190009c080021e9ca400340802a6d004a7c80126d8d5000803cb230005e6ed504009e0802309088e288022080001d08004eb07ff8d00120eed700146080166d000c14826e08003fd0052f88102096bc3b00000c803e0800295012fe88022080138b3a5924807808068ef001b0c80503e927c016644ec98032a,
  0x81880500249480061593d00010080139101569080d80800049080010113b5a1406618675c007a098b6dd00002080900800bcf333bc0828e080023b08004eb0109c50046082663f000138823a08045f50065dc80d20d41000002080cf0b005d94801e24cec0006008044a104d800802808154d30000f0806c0c7788005a02bc4400c0080006d08000a3681bf5003008012b3154cd4805a0800ae701e3f0805c4f82d8005a019b0400787293f400cc05a64400900801d1b012e548018080098f1a909c80103be164001e080180703f0f080180800125016a40808c1b3d88001c08033c10020d080b43d37b800cc080503f000450803c0800ce300163881f40257f000060801393045fec857005561c00be72b8f8000208005db24c86c805e08071c90009a8802411ffa00042080001727f894803e3d77e0001608011d13b7024800e0855111000188800a0529bc00ae5a9d6800de080149f002a548006,
  0x9ab2800c008675590000988064c812a000bc0e396800be0800b1b00d854820c343e6400e205e830000c08020e702b1e88246080094f04182c815211372800ba0806f1701059480be08244810008b880c80804609021e18801008101870037f88006080fe9b000294801408c495d0000148052084337b0003f0801a02fe2400240289640004080015d08001cf0126cd001e0803fd30016b0824695b884006e369bd800280800c61275bc880080803533000718800687b10400120801a17005f08806c0aa8c001bc3aaa88049602c6ac00180863fc70001d4804e0654f0001e02fc4c003608017770967c88036d5ac2c0108a4505c00080821c010001cc80280a224c00020276b8000602a58c001e0802cff02c000801e25042400540801d6901d12c816024e304002c1e9e740036191e58006408bb81d00003080380cb4e00072,
  0x80008b01b774800808858dd00013480420800265062c90804c1b4f6800200818b99000728800c080033b1c7de08060080b91b002da0801601a19c00d447cf440006080098f04d30081080d12f000601ae870001c08010250d10e8800ea62ae4000a63b4a8003e0231d40010080044f2b5ffc80081143a4006a085c083000048846408033a10015808244147a68001a080064d04d6e4801c486a14002a2c94d8004208000173e2fec8002026fb0000603c664008e081c853000708805a08046430231cc8032100009d161930800c0a3718000c01fac0001218654400420800d693397888060080038b0efc3880a001a508009e0c1984002e0800059080013d0bbb01001e03f57c00560819cff001cb8800a0801ec100231c81340800ac100277c801c0804b1f0036248066b52cd8000808000c708000fb105249001e08046f90003d480285117c4002c7776ac007e,
  0x724200036080440b00e094802c40b97c000ca979b4000a08006f7002c10800e0e5384001c080038f17ac8480020800259064a388010080b08d000f78806e080045d00422c803c0cf72401ae08000e303d518809e080052f0265cc80520800a1f00aed880a8080109104132880480801d39141978807a080051508005c9004a0d016e080401b0069988202c2414400e60800cfb3f0e488120034dc8010e08000e302ca7480ea080a2bb000a5880280801619014aa880300800853005628801a080b435005144800a0f4140000e55f0cc00340809bb700404480143fdc540072080103d000d90800a0ef9dc009008002c50378e48006080993b000330803c37af8800b60803653007954805804f824003c080181d000b1c806e080a6f70009e8802a08037c9026a3480f0da2e4c00be01dda8002c557d8000d008007cd0052e0833c08006170351d882ca68bf5c001210000ad0207308024227e6800a2,
  0x8012d103171c80600ff0b400540d272c001208139b5000fd8801a080040701a09c804610fa58000e088def900001c800608033eb009620807007d280002a08287230000e480662221e0005a057e640060033c84015e0800a5785999080700805395006a5083b408000c7023b6880260800c2516587480ae0802b3d09adc081b6231eb40048080008324a2f4807e0800f6b05492880229853d4001204f92001020803899009924804208399070001088056084287b0002e4801817e37c0036080142f000ef0804c080565f014568806eae2a5c000408010f1001b848132ccced0025208031ed0006b480560802441000da0804002f8e0000e08007eb006404801608036070688c8801e0273240038080d823007ea4850208005cb55bbb88038125d0800fc0800269068b0080303015e000640810b9b004de880140828b000660802051008714801838e694001c01bb04004e,
  0x80f35b0008bc800c080b6ef00233c8052080081503e3888006a28754003c1643f400060801327001188801a91e9340048032ee400425f31400004089748003c0867c6300024081d4080083f069bb8804a080006d080015d0a1da5018a083460d00009081d6080cf6d00179c8036081023b005968802403b030000a2bf31400480801639001af4808a0801727000f188048036d08004aaac28400126e5cf0003a09e7b400800806377005aac8022080811d004c98802019e3b8009008002510238188046080016100f1d4807e08000ad05a27081346bc9c800c6080025fcd184c861c06e2a4014008123bf0008ec804c080a41d000a14804e567330001808005173a36e08062080160f2cc11c8030080134520c51c801638f310004416c1d8005e13677c003e08008db0028708028285300000611a0e4000808019ab000a3480160817cdd001248804e07002c0024,
  0x6421cc0010080017b26409c800608a7203000048802612a61c003408026c300153c804e2146f80008081de8d001888803008476d10000b88016080c65500012c801e0802b9902067080180204c00012080b61b003f54803c0f4a04009c080166900e5bc80140803457028afc80280800d3d00c8f480180a967400600a0feaf00000c813208005fb002d6080127d1f840074bf9a7400060a2d7bb000008801c0801c810ad6d080123c7cec00e6acada0001e029aa4005801a394008602eee80010080059f1cc278810a04cb4c00a801bc6402d60822f9900029881ba05f58c003603a42800060e14ec0048080067f00e3f480484278e4001208002a15d48a8801a4b5e6c000c96d1ec001c0800185011d24805653e2c8004e08003130758bc80060851bc300029081ba2dcd140032081451b000668814a080025116f79c828c0853c8900033c80ec,
  0x80063d2de804804c08002330dbad48066040a100012080376100804c8048080091d51f234801e0800bcb03bc40812605c3c401b251ca30002408032cf002e58807e3789bc001c080201d00bcdc802ccfa84c00100327cc005408002410b534481220df550011a16d1d4001c08046d300063c80480800abd04712480a47133840064087afa50000fc803e3a3748019c0800c610054308132080189d09606c80fc08052c900549c803208009ef2e7c5083bace04440022290988002005b748000c0828ec50000e0803c0802a89000e188052080b9830001ec808c08220df00013c80040801bd9055e3c8042084c03f000120800e08023bf0f375480189cc4fc001c084521700030c80082718ec000a08008cb502f38800e93cc1c000a0576a800780841b0d00019880061c4c9400061152000078080e159003e70817c95ebe80594acdbd0002e08010e72092ec8068,
  0x801c4f08d8f4801e53d120001e0801f7b0169ec807a074a700010080438d01851080b61fa884003a0804bb3000690802a08000e90394748074100025f013c3c802a080472f031a6080d20ca1fc007004a69400b6d55d10002808000ad08000c10dbde1003850e8d002380800f0703c8408038080030501d590804001e5d0002a08000710f021c82a20801693007f788204082c875000050800c16e77800dc0a872000a808001391c98f0804828f9800080159c80001c0809b8d006ca880500366980040c4ea980008044d68001eaded8c000a03d7e800480820b690000a8806608037f1006f84807e0800eb900195080080806d4f016360803c080cc2b0019b8801008047830004f880305f3ce80096061b6c00428f7768019208d0b1100003c806802b25c01da08033410409f082e008003130e9970800624057c00260a535d900000880480800095241918802a,
  0x80051703e8508018044580006008383d10003c080b4080013301e618802c080c1c3000200800a084acb7000054806c13aa0c027206b95000ca082c03f0008ac804e317a0000740805a7f005e58801ca927e0009e019dfc004608077e9000348811a46acf4006c08002572ebe7c80b608000e30333a08048b97eb0001808008e1437e6080a00808e7f005ca0802c28d34800843536c0016299b4a400280807f3d00bdb4803c01ba5c000e23d9c8001cd9dfa00036a7f1e400d222b990006208003e50040dc81b69dd6e00022bb815c02c0080313905a8e482d008015110018448018080089b001dbc800a0800305027138800c0455a00018041c70004a1debbc007610000136cdb3080720800a61001d64803008034a5004fd4803c2f1d8c007a040300006a080017500a08c80ae08027c1003a50802608008f5001d44811e10000832157488036,
  0x80144d216354804a080032b84bec080ca09f34f900000c802c786154012c0235c403700801d2301536c82660801bf700df9080b2080026904dcc48012080016f0594a8800e08078a10008a4800601b020000601998400640813e91002eec80b4a51854002435f19c00e608192590007d08028078780003c080010d2c27e8802a0800a57062fdc805a080004f080009708b801004e139aac003e804088000a08030fb001674801a0802b6d010760801802ae30005a087146500002c8016bb04d002100801025002310808c0db83800a60802be7006ec481d602c36000246f3f2800063eee14003cc29cb400780d3f5400be080028708002dd03a54900800a96e80034080011b25e540800c025338007a1a6fa4005405f23c01fe5f59f0008808002e7018000815e0834fab00004c80a8aac90c001e0800e573748e8800a0a1f8cf00000c814a08017f50018308030,
  0x105004003085285400280800049080009724afed001a0800347005180801016b6600030080018d026d0080147d27c8003608008ef06328c8010091463b000024809208004c101f8f88006080018501534c80c04b5edc002e0800dcd003b40813803c4b00002080d643000634804e081cdad0009b0801e3233a4000c08000a30cc7b4802a1b87c8005e0802a0103755486b09ccf3400340200c4003040976400140840d63000064801807d6ec004c08106bd00012c804a2727a0005808002f503d710800608069bb00053480382e88d40024570b84002808009ef00533481020800c776162a880ec080153d00998080780a2f1950000108042138ecc0022080b465000288805608007ed320a8c800408011810a56b480060800f670026e880903f424800c22be48400703fbc7c004408014bd01df8c804815ffa4004e081f0f3000f708016080011900ede48068152d5c0040,
  0x80202d048100800a289a04000e049870000c03b72800104d8848000e080201d00403480220beab8002a08000b304a04c804a080e83300013080ae0806023004c0c8082080254b002730813895448000f20650740064023dcc003831c4740114081b72d0019ac80c642e89004a4086997700020880400a38d80030297e280044025d0000120800a61003f1c800a08002a5080064700a969000209a756500001480640800fad0e9afc800c3a7cc4000c041f7c00267002800046080792b00168c81be1de2f8004801dfd8001c0650100006080204701266c80801cc87c006408062d5006bdc801208000890506b880c201d71c01cc080011b0800233078f8501a00b7afc000408041f30071f4803c080080f020e14800e080007106b9c080900809f910014e08010080044f0235808072080ce0b00246c80d20813205000c7881983a0548001808055d90140b8801a,
  0x80e86900197c80100802f090116c4802a080089b7b4f80807204d574000e080bc5d003580804008000c516fb00809c139ba8009c0801bd9031e3080240844a9b000168840e04ac64000e0a607000120a5334000c080b5a30004b4803003ee5400580800757018b7c80140358e40124113eec0156080013d09b718806e2c6dbc004203fff8003c01c27000340803c6b0009d882a2080397906f65c8012100024b0694008088080119b0ff210801a07112c0028874e6c001402e94c004edbf8380012080135d2a0f44800411d2f4001808057af0065948098080030100dc6480700807d1b005304806c03b0c4024e4835c8003c08443930000508034085eea900019880381c4e2802c24df1540342933b70002408001af009dc8801ad7477c000a08009711f87e0802048a820006c08001f3009c6880360800a9f0020cc8006080360700307080a8,
  0x80139d0012bc801048d344002a08019ed0035708066080134300b79c80304377cc000e1f7ac8003a02f9dc000208026f50eef90805a0814e8b0027a48006080052904df30806413f3f8001434e2c0001c01b678000609ccd9b00000c8014083746900004c8082080080506b61080183536a0007e10128c009c02e11c00b4091ab7700003c803c080039702ac24802a0906a8004402729000a008119a7002fd080d232f76c028e40dc7000368123f40302080c4b7000340800402c478003221fcc400160800593009a68801408001f71f2580800408000c519a328800e080ac3700147480b4080c34700810480660806b590155f8804e08378a90001ac80a208030fd00410880ae02dc7401e004807c000c08000e30207ec8016080217304717880507886480094067b60001808016d30075f081e8294260003a09056c500003c8014080024b02b8048048,
  0x7f35c001e08a55ed0000d8802447e1100014080bb1f0086a8800a31e03c00320bd670013801e46000120800425383314809c080e1ad00050c81320208a000540800c5b00161881a2084bd7300027c8012073b900020118130001608078d9000a2c802c173714001608004e10049208030ac9c8000ec2a9d4800820800d012f5adc833c45fce400420824433000e28808610a83c001e4566a0001c15cf48003c089df000c8177820002202499c0006080013d011670802c080008b06fc8880a008033f10049c8801e24e90400180800ffb03c86480fe0804555038570804e16153400901043b400420800089066530804008010a300e07080fe04fdb4076e480788003c08008330157c08034037bd800420801d63043194802003fbec0058d3e57c000c2ee5dc000c0665ac0042441ed00086,
  0x80c1330006a0800a087dfd500009c8018cf8184000808005d501129c80180857e9b0000ec804e082bfd30001c080880800065080015b0e4091002a08022a30508d4826c16bd7c01a27a7fc0000c3a699800020804f1900a2748006080862f0043b8808eabb5bc00e60800b3f052030815608038d5000c2c831208b4e4b000020800a0800355038ab48032080562f00ce78802a1a089c00408b09ec000e0803eb90008c8806a0800251080042501bb1d0006080b8cd00331880fc0800101288d20807801f0b000381c8ec000780535d00006080a83b006cbc800403db3c004808d4f5900003c840e029bb000f60804f3f02ad7480123b6880000208085cd001e448036080431f007630802a03c014000a570af80018080041900fc4880560806ebd01e76c801cc41dfc001a0820cd1000760834808043a5000c70813602fc7c000808549ef00029c806c0800c6d0178f480660dc8b000960276ec0028,
  0x3ed204022e08795d90000d8817a08000892c0664801e080144500322881620b478c038413d514000e3702b0004802ad00001249af140036082c4fb0001f0808a091deb300001480642dfbf4003e01de280010026e98008608b84c00a248318800061b092c006c02648c007c0c408c00140816e730001fc814a0800191019c9080c6023474001c083c73100017480380800a6307c70c803c08010fd001304805456479c004c0802197001c1480aa085af000a04a31f0008a10cbcc001e108b400060080013308001a31426810018081ed150003f0801a083653f0004fc80fa0809b1700d8a883ea0817581000384822429857c002e080566b01d7f08042083cabd00003c803229a9280036045c34007e08075b5006220801c5024e8004808018df01312881a408005511e2c10800224dba400420804453049c88800604080400ae,
  0x52f408001208000df080040f01847d0096081653d001a788148080077900eda8803608616b700026480d20801b590132a8802c085dee10001008004033438009208b62850000ac8048061b34001608067bd0109088014871cf000841ef778001c0aca1000f2083219b0004b481c202f428004e2f76c401e003f3d400c0078afc039608084050011c0800a072744003c98b4dc000c080065502478c80360fb190007a08028db000ba480040a839c00061006f8005408001c900d0808078050f7000060fd05c0036080dd0f000198800608f79f300003c805c080062367167480841498240040081c91900008480480fd32c001430140c0066203c380012081640300026c800437131c006c0829783000204800601d32800840800c830357f080300805bf1007d708048080015b08002e305ab41000808018430053f080840ace6800f0080317f0033688022,
  0x8008db40156480225dde480038080033b019a788012058b7c007c080004708000a307067500060801f670634b080380800b9b013b2080227b90b4002a08355e7000078802a08017950644f4805c28b634002208b267b0000488036034fd4004e045e70005a085826d00012c80540801ca30046bc8024080010f22eda4801e08000add49130805a08056e70085d480140823b3f0004c4818002848403dc08004a3080058f0068350044085c2c70000648012080868700323080042f2ed8001201e744000206eae00042080728f01caa480400821f3b000084805003c28c003408008c30745ec811c080046901c5148154034c8c003c08002f964563c800649209000240800eb1000f7880020800f95052eec80660901580024097310008408115070001d8815c038bd00070080adcb00015085ee080006d08154c803008064c90035c4800c49e3b4000ec5eac0002234ff14000e080078d0d3e20800c,
  0x33ae8400f885e25c006008414c001602b9f8002608035bf00086c805e08013f905031080240807439001a2880488e717800141138700090080483d0205f0800a488034000808010a5013fac8012051298003008041b7001528806a030dd4003c080001317ba94802c816914013277e7e003e4081b059000988803698a13c00760aaac00074080201d000da880f60b635401da0f7388007808000c5080022d14f499000a09033c000c01d9ac000c080018d00e15480de084e6170000a880180268c800540807af900e910802608005c9002cec8036221df800224fd19c008408380ed0000b480483dedec00a20a2f780024080067f020df0803203c1f4009008008dd0437848006603ec000042fa1c8003008013ed00d218800608010fd078c24802a080440b00ee9884c429207000ae042344023a03b12000ba,
  0x8001c901cc78801e08004eb005ce4811208001d308004a90184f90122175cc400460800ac1032f58804a19eb44039c4ed1ec000a08000b508000c7018a9940200800a67001588805865ea880014080020903f80080780802a8b015a10805a25f2bc0024080013908001eb0a204d0028080090558e504808422f0740062080032bbbe53881bc0804963023a808030080155f0861a081cc9d2948006c0810ab9000150807e8dcb7c00360800d8100b628802005f0c800340801bc5001e6080d478bee800460876b950000548012080a207000198802a0d977c00360800f25040248806e0802861000bb48036045d400016081af650002dc80360809f77000768800c08000950310b080d2025b8401d608009fd0134c080480803fad001a50801e1489fc003a25260001c2089cf4100003c804438acc4003c037b3402820827ded0000c8807c0682800036085a64000e08009f71f38e8801e0801b5914ba6c8214,
  0x804f6d000970804656a7a400803b338c007609c62530000188014100000d08000bfa7fff1002e0cd20c0050080ce21007f64801e15d9a80058080e1cb000288800209c2bc000a081587100057080620804c9900377c809c08181f10025c48028401acc0066080059f02686880961d9124003203fd1800b88b1328001409131000362d83e4004008051e30007148042281ee000066fca4400060bd6780008080f38f000e98809c0755c000ee0330b40624080042d7934948008075bec0012080017b00d868805808001b1080024100b0e900b004c1c800280f40980032080848b0013848012020d80007e082961500020c8082080191513cf808144115ed8000c094ce000060816f9d0000b4805c0800293536ce4806608004a308005990033710018c70660000c0803e570003e8805221ebec004808011394d9dfc8038080035b0161fc8004312c3c001a,
  0x5c4840048074b440002ae09b0009c08001850138388042178e3400360812e410004e8807208010c913a0bc806a08008e100c750827c080202702f478828808007510b9b38809c91f17000983783400096080881b0036ec80164a6388000604a4e4000208004a958f9588082080007f08000950dd005028208003470812708056080186702fbb48018080004322b82480123bd53000482c21c0003c08036f70009288042449f3c005a5dfd700016034c74002608005bf005018802a09dab2100001480520a8d20001e08003d70049bc80020801e250225e0801808070270060b0804608006530055a48014080098900faac805a05954800840825073001040805208000b30266ac805008001f70128fc80060800139067af0800a08005030030e480380800c9d8407648096d379c0004ecf8fec013608106af00127881dc0800ce3058900842408200f9000768801a080167506080c800a3dc1d00080,
  0x816add00021c801208000a32bf68080020813f0d00044c801e080036d42464080900e4ee0008a30d244000c0802a4f007ccc825c0ef1cc011421369c007208016cf12f990802c0816b9b0000b8804e0814e13001414801e0800c0700280082ce080230300186c812201ab6000540881c8004c08004bd00b3a0800c08019a90035e880f00800b11010e7880e61096cc000a03c078000808005cb01d848801808005f300e0188024084380004003120000124b48e4009808004c127ab94804815e85400ee0795c000aa5aaa5401c0b8c89c008006fa4c0046037260003e25777c01360800b7b0044e880660855787000234809208b0551000088802401c040023a0800bdd0244e4810208016f9002858802e0db8dc00061cbae0001208003290dfd1c8006028ad0004a08000a30342d4801e083145d0001a080341b3a08003c080090501320080ae,
  0x8014d51e4800802c08001198b4848808e02205c01ee15eb1000e2057dd4003c0813823000c0c804208020650008708014080f17b0036388016095544003e04cd2000300813d1d0005c0802a0801979001e1c809464ff2c002a5f319000da09f70c0102054bc80460035b38004409d6ad90000108004082a6ef0005e8800208101f5002d1c801c0801525011f3480500800a8107d71480640820c45000f6c806e0800e87005cd8801c0800e2f00a7d080bc08023c500123881500b5944900000881f008002c5006f18801863c228003c13adf000504395b00004024528002034dac8006c086197b000110801e0af46c004c0296c400c608002a17bcf30801a02c17c00420a3cd8029e081188d0002c481da080099b0085c880ea3bc0ac00085c2e34000c0be959d000004801e0ffbf000460b3dfc0002080052f002c008010080009d08000fb027421001e,
  0x80085f005028800c080e639000f60803ca03ed800480800f4300163880ce10e44c027615b17001ec09af1803cc071d20004008000c7080055d03b3a1000e08a4ed300001c8064021c9c001e774a800044b16188000a08d76d700003c8036080435701f9388018a37418002a080017f01f734806c1776b4001819239c0006080004f090a20801a2fb8440198b02a54000a03a488002a080020900e16c802cc36ae400c408006cd1e497480323f9d90003c0800293046888801016f878006c4973a000060863a4900015c801408001df0307e481c008327402c408000b302a954802c1b499400180230bc006016054c01c664be7002642f221800900801ab10090788008086bbdb00003880300b4ed8002a08005d100c7048046021fd8006e04c06400f6080289f016510800c0656a800040560d00018,
  0x5e53f4004002a1a4002c0801db302cf4480be2b842000b0080581500044081089a9e7003d66e037c02a608003375a40f880b00800b23097b988016082a331000384800e165d300040037e30001a387164000a067668001e08095b900516c809c02385c0050dbf84400580808dd30004a4802c08006a3007f0480068fa6200028d261b0005608001c90664c480a032e5cc004e0317280020a330d80088106f0800e60389b4004e0803631000890813c080018d02e6c880da080217300744484da0802c87000e90805402ce1801f8040cd8004e0800c4117eef480340800443003a14800608018f508f4d88024081ad89000540801e080e7550019bc801a098710002802f580001e080092f070b0c803008000f1011de4800c08000d3b34c3c800e08000bf08000fb01bb51000601e4c4003a080303b055d108056080643900763c807e0197f80028,
  0x41118000e0efeb4004208082090002a8801c0800c250030308074081410d0000b880242f2e200004080713300574880960801327006b6480d808005a7002e2c803218e908000408002cf71523080149703b800820800e2f00180c80ba080035b019050806e0802cdb00080c80123817700028084f73f0002a08002c5047c0012080121f043228807e0bc02f5000004801808021f103adb4803c0807ef1000314804209f737500001080240800425024428809422ffe0027033e400004e0723e401e008001eb04dbd484b0080534500fa8c800c054c84003e08fc32f0000108018189b8000060bb135b00000480549860a400de08012b900bd108034130d88004e08001b705c2ec8002050548003c08020e70ffa10801c610ff8003ca811a000200800649006820800c0800b5d0018e8808a6082dc00067303d8002a0800a9f815efc802a08082cf005fc080460d1f1c0020,
  0x81d417000158827408003c70b4b40800282777c003c0807a1b000a1c80060af3abb000008802e08004c76afd7c8030081bfef00096c808a535188001408003b30251c0800c0800c89001df8807008079af00328880621ea24c010c08003df1c5d2c80360800b117edc808026080089b020804800a330960002036e42000b208024c500e73c823c080090702702c80ea081ad130019d08060040a90000404fba800420801369010fbc806e0324b8004008013bb0251b880cc0800517018210800c0545b800bc386320011a281044006c080028302f72c800a08001f32af240803814593000dc024ee80084405510006202a0140046080103d07aac080360201e4005c29e8dc0046080028d00c9308042080002b08003552330ad008c08001f369cbfc802208003293974d080ce08000fb010cac802a0809bb10005c08052028bfc015c2f46cc04700b14340028081d2c0066,
  0x97e10500000c80de080112701e798802c45ef80001873dab001000800e3503b670803203ed74000a085e17b000048805c0ed9e00004679b1801a40804ccd002e50826a0800427006b04803e080388f00b080803008009850b8be080e25c694c003c08009c734d9f4801809ad4c042601fb78002c6b8d9000180802d4d0012a0801c170958008008000a302c888802a0802333001d74801c4541ac001a0800b15004c888012317a140006082e1db000068809a080003b0ffa5c82060800dff0622788172081090300012c8032080003d8748d0807c06073800060806673020f1c807216459800ec08551890000508058b24ac000240832c450000a8800e19c4840034080121f02db7c803c387444003e0800d13002c0080341401d80044083ed6500007080060821059000074806005969c01300801f9900174c80421849e0008608006f700997c80be080003d110dd88158,
  0x8499070001688020105c88001c08003fb0c9bd0806c6e4be8001e0800c6d0ca944801809d7ac00b60807633000ee0801c080191b174b588012080222b001464800c0e2cec000228ad5800760f3d8c0002086ac8002e02e02c00fc04359c02b20801d7d1b720084bc080003b08000f10fbb69000612a9bc000808109330042d4806608604a90000a0801e0800653263a2c80222a5460002c08001d3016688801e03595c001e6c9070000a0800883007d0480720800b1b004488803808071590033088036088575300001c802a2522a8002e0800d8b0053348002080049d00431880ba01f7240040080ef9300081c805c0803dcf002a74807e04dda0007008001b100e640805c081ac470003c8815404e060002c037768002425f7c000245592b800480807f6300a5588078080e7170007888084080364d000530801ccb28a80020aada18007c0800029062d008036,
  0xd456c000a081059d0000f0803608020c50017f480060802b6f008fe88084ab597000bc678fb800a208055f300040480066a86380022080058f0d863c80ba13db50001a0819ff700019c81f2026828044807f368018c195cf000420802c410266c4802a080c3ef006a08804e08145f90039e480322e407800941d337000201e785000181e08600004080ff4d0013c8804a18e2fc002808062ff01160480380800b650385e48006707cc8003a94fe0c0024080a60d0005948048080c133000294802c4e5c0c0042080694f00785080760800d0f0605c4809631d68800240800a75567bd080325bc9f4005a08007c300240880420800e4b31f40c804e080040900b4e886060801e950068ec81ec118ebc0052080048b0b89b080aa5d1444001e08031990925a0807cc4eaf800ce080023b01608480283e607c00380802c5900f26c8048052b8c003a,
  0x8001bb009560803a0809b95005d3c801808018d7001f44804e0800709001fe080020912cfd000034817e08455f5000360812814a5f00216080115913ff6c84f25bacc0001c0801669008f28800208035a100373c80045fb2e4001a080575f0002f88054083f15500016080180800053065d70802820f460003c0808c5d00ac988084080045d010fe0800801b5f00018080055d0732e080820801ca310e7a4804205cbf80054080151f0bb6b08024080008308004eb01f18900aa081985900029c80521c4a30002a0809ce900da048006080017f6435908042083f1450002dc8006080be2100078080c601e204008c44e18c01f8032a94032202146800386250e800280801da7002238801e0800a9900b07c80180804297002cf4801808001c1090aa480240805047012b7c803208001f708002f500e661007e0f274c00d008004cd062a3c815052a784001813f50c0038080243d00401c806009e9f0700001480c608018df0423f8802a,
  0x805d170240a8806e0800ce50053cc808407856c00060800e95003958807808003fb164108807007a74802b46c224002743914b801f409097dd000010804248b2e40034080694300065480900cc8c400060822a05000078803c696ea0000e020e1c006008007eb0da2b480220519c000121065fc003008001cf161bec8098082fdc100021480fa080430f00040880300800823112c68804808be18000808002f500543880300804787000a88802408022090241f080287468e0001e080051b11f2bc804a0800d69089ab08018080366d0048a0823a0800653002dac83c608000f105ab2081fe082bf6700010c800c08003b900966480b418ba64003c0230b4000419f944003c083953300014480bc080269b00c94c801e0801d890015c880940816f61001b30803008002f5005bb08006075ce4003877d31400820383100014080103f00dc78802808000d36a62d880480c55980044,
  0x1bc330003c080013d0bd58880620800593040d54819608854802e216149c05460477a8003c30eac0006c08108a7000ac88020080871f000908801e01dec4000c2ce20400060c4c4800460801d210ecbbc8008080064d068a64809602570000420800d8b1014bc801e0800aed004fc0800608029230930bc8058163fec000e759668001c08000710800161086f11000c0800bf581bcb88030080003b08003ad03dc9900027d480c004c08007c9048aa480200807d030001f4802822446c00aa080015d2a8578808294ffd400b608029e3079d9880ee084a27300003c847cb2762400e808019db0184d480020802ce30075e080420804ac50043fc8036081686d0002b0800a0ca9140030080048b01f284808429ec8c006e143a88003a08009ef002bd4813ab56570009408006d34d3a18808a0b7bc40008080335f0008ec801002d90c0014080ed95000af480100800a3d0151bc802a,
  0x8006bb105770801208004cd3e3c8c800a7130e800180809a4f000228806008c38bf00001880720804511000e348026081c145000668810e083d19b00015480700841ce3000084801a08017f5001b98801620de4c0066081357f0006f0800c204d6800060800f4d00288c800e08001a30c01f0800a08001e71fe9e4800803106c00ac08002590800427006d45015c24753c01d608005ab0038f0802408005810a2ae88018160c7800ee08007ed007f4480e0080a7c900575c82b009693c0152080205f00359881b647551400340802c5705e074809085d7e40026081db15000268800608018b300c0c48016080010f01a40080020803581011734802e6d7fa0000c0812e23000528805c080662900185080d0042bd0003e0802329100ed480340800e9500779480868ae540000a080387d000b34802408005ab0057248006080a6bb000438802008038990114e8802a080032b0c30d4801c080244100483c8006be0e000006beb9e40042,
  0x8015f70040b480a20801169068800809a7ff41c00060234c0001e0768240044081cbfd0006148178063aa400cc0e565c004809e817300000c8102080854b004260827c08041cb001de880480513d800081261e800a6080059918c69c805a0800e3525abc880e4080017f1c4280800c175158003c0811a950008d0809e7d84d4008403623c001e4cc5d0004208017ff000eec806c08006559b9c8c802208009a3004e30806020cdf000d408015cd000c58803608004b1003ab4800608d94ab000050809008df45900001080303cd450022806dae002d408007094244b8808c0801ad50033a0807e0bbf7c0058080027702eefc802aa36260000608000c7013c2c801208000ef0a7eb0804a1782ec00a002c43c0030080028d066594830e0803599000ee080062685ec002a0800191220d80800a08002a50eb2e4809e090cb0028e01e1b400d0bd93540122,
  0x294fc01320800283039420803608010e703f15c81e2080d0ff007f1082c2080502900030c8078035bec00c2c8dc68005e08001a313eedc8006080033b21af50802c0bf678007e2d24dc000a0800943268d28804408077b300214080a8082be6d000af080b804e000012201f8f4007e08008830eeac0804602342400d4294e4400a090bbd40044093aad90000148186080079d94af48807c0800fad25e0c0808a52b93c003e9e3a50001e083ddc5000404800a053be00008445150001e080178d0059848016113e080024080161b0ab720804808754550000308044080035500ca5881ae0803bf505957480301a5ee400180f16d4008408079930003b48032080247d015e3084140924380252080019105a1fc80ba08002dd02e61080160800223b577b4802a05295000842cf328003808148630002a8806608000fb0d2644801cbb7484004a080015b08001f30140e1004e,
  0x81432700087c80ce08000430602f883700800581022ff8800608003b90047f481c42b7dbc007608026b308d10880f2080120d415b6480ba01dad000780800a630e17a08106080100f222b94800208004a3063d70803a067df4004a568018002808006650411488012092f81500000c8008665c9c0022080020b038ac0801a0800d81006cac80224da8e800185c236800061b609c004a148bc800be0801bf70082d480e0080035b008fa483400ff89402ae08000a70de9e0805202ae1c0080083a3c100006480720b3cf8005409fffc3000010804808005290033e0800a0825aa50003fc80440858c0d0001dc802e080824900190880261fb5ec0048080c4a5000fbc802e5bc110006e08000c10800251035d2d000a0800025065b8080ae080658f002034800e08008dd00afd880e809724800265c0ee40024080059f012364800a0aecf000062c289c0032080063d067160807c01db680012,
  0x80f4df000278802a0808ad100b11c8054491a94004ecc30b000100b5fb0000c1778e800260800b23397904802a0500c8000a08000ef08001df05a4ed00120801945001f80800208001a314d304809613727000300807a0500259080a20816ac300049c813608010f101be4080f80824b6b000790816211e17403462fdf00004e08002f9022bcc804a01bfb0001201de8400040802fab00153c803206d64000cc0481280154080061103c30081c4021278003008115e7000298802808024fb001c688006080c691001d7c8032354c08009c0801c27003b60805a0802089007684801e080045d61ad50809a089ff4004209328800020801a0304f06480820c9d500026080f70f00150480a0080039700cc9c8036064e18005608001990800665016595004e0842f7d0002b08010080006703fbd08036ca1c94002a01d9700030080016701c5f0800208005510037dc801c55c2e40168,
  0x80cbfc0024085ffc00122d13a800484c0ce8007205321c00040800e7500350480180899f3d000054801a0800125dbc0f88016080240b006b94815c046ca40252080188506fab08492080040f3b571c800839c61400160800293381150802a080017f036b4c806004194c0080a7750c0042080055195ceb88028080193308b0088026080187d01f1b4801e04996000600936661000020802408058ab006718802215dc4400d8c76a94002c0804d95021d0c800c08131e30002e480d20803daf004510801808009230147e080242fb2280012080310901b2e4800a049620002a04c5cc0068686d14001e0800151080017b0200c100129ede9c0010080b3ed000bac805c080059301b1ac80485e00b4010604a7d805b20800e3502f64c8014085857300005c800c02dc2c001e0af478002408172e5002300801c5b34b8001e080296f000aec801e08017c90065d08014,
  0x6a6d84000c08000df0418248064083b5d500036c8086202160000a16e78c010a080031d013e68814846e5b802dc0800cfb0bbb3080540800f29007728807495f6600036668df400ae1d582801ea55110c00322c40e001f60800335019674809608aab21000048800890c4480006080118d023164800c06bfe4000a0805c89007080803215c764014e08189c1000180803808018eb000d7080122af25c002a0811c9b000d48806402fc100048080b0e10009c080060803ec301e02480680803143000dcc801c080031300f3fc8032d43ed8003008000c505b9b8802a0823f5900006482c80f21240078080326300153c825a0800713d60ae0824c1ef5d8002e0800dab056e4480b40800db7001ac4812e080020b04995880be51ec1c0044080157d00129480be07eac8000c06ccf0002c120338002e08002d769e4fc80021df4c8001e0801eef04154c800c,
  0xcf6bc0006080092b036c2880100804e790007388014314a80003008034c90027a081867f341405e210fe70001808010c9026720800c03f5a800944afb20004208001f3042654801e3d0da00002019eec0046080008b08000e5225ab1002a080015b0dd3dc806c08022e503870c80a8080a699002f34801e0800463004ea8807e0803df30103d48054030e04001804bd14000608000c54760b880967ff554002001ab94003019e424001604a100000c080181d0011888030080c8b70036d8803c08000952af0308014082b591000398801608043eb002ba481340800d1f03997c8022ac3d1001940800ad90097588538080011556a8e880c60808ab3002484804e023730019a0d0b4c0046b053b00012080148d0322ec801e0563d0002c0800649007e28800a0ad8ec00bc080006708843c800a1986d800501a7db8001c0800c117ec960802c0810873000508801e,
  0x9aac00010027f6000127178dc00206b24d4000a2758f8002a0acbe40020aa58f4005e0801acf0060d8806e049d24001008009231a325c802c08002e709180480464e931800140923b2f000010811a080055d03d2d480360809991000b308078183c40006a08284b9000654803008018fd00cb4c816a08006df2ea0688070087678005c02db60001801c9f001ce080006b08000df19d1ed022e08005ad0148d880427fe38c00100da6c4004e080160907f48880f2080064d2da1cc805208054f7029cd0803c08000710202c8802008018c103c7488030be194800d00805b2b000d9880c00eea880156080749b01137c821608001850128a0800e8aabbc007e1224b800181c55d8013c05cd60009606684c001401e7f40052080266f042c48818001ab680090080021d08007cd008a790018080a5610068e8807a031fb40036078fe80072,
  0x801145005af080120800c5b2986a4800e027a30001c0f6d38003e2d9724002a815d28003c6106f00012b73bcc01387f9334010e32570001364bd614006c0b1c3c0012082de53000258803c04632000bc086eb800be1364ac003c2d9c3c0024190d7c004208000e5017958800208048590005e4806a0801079128a308020395cb0000c08006d31bd1c8815674f564042a08011a70029b8800c08000df0463e080620801ac9051bbc8034257d5400c608000e900f2588020080071300c298838a0817c5700118c80280802a8b0419048048161994000202ccb000886fc7200018127dd00092040744007e09c6b0001008001254b51908018080064720fa008014d6aea800361b517400065008a0003c0803d1f019a98800408000bf062a60803808005931907f08184080095f0408488480080708d0028688014,
  0xc32868002a0801ca304626c8002ce6c2000240800ffb156bd8809c466460001c08023ad0817988008af8868004808039fb003a18802e022ee40002080a3b7000398801c0800119080051503087100aa02706400460802e0301da908074080faed00293880ba081015900143c82641ca68c0048318c5c001008568030001a480f208005d10a34988064585ff0006c08215f500061880024ca024006a080e23d000de0802a0db45c003c0800971036024809808099af0072f480880344dc004a224d80020808003a1005070810a0e973400b808007452d89ac801a080248500be58807c08088ed000540801e08086f50040d4804426e95400220236e80036089214000208024bb001018805e08001070818ac8008077474006c065edc008a938350033608154b500060480b403d5f40004082cfd700045c80c6080019100fc488026082fdf100094c807033768c00c6,
  0x58d7c002a0804f19001638805c01fbe00046080059f0067a480a8080576d007d1c803e080204d001118816675b67c0020102b5c000a17b4880008aeb918001c3800003731ea080860822da7000284830001cd4400600800c0b002b4c800a8b47c00014080800b00609880cc01ef80039615200c000a028140003c08013ff008688806e080078b004dbc80be08008bf054330801408010853a7578800ca24910003a1c3a04000c09a05c100000c80300803635002cc4800e08040b1007fb8802e08025130285b4804e0800061080017f035e51009601dab4003c080268f013b5480e0080236305bec4806008004a307e56c8040a460c40006038e80027c020358008a2e2504000205a9d0001034c29000f8030e2000360800f5b09053c80282e4c7c000208008db2da22080b8080189b0055b080420801583000c0c8186080013d01dbe0818218a4840292,
  0x80471700a5cc800e01ca50001008002bd026cd080b408031c301f1b88054248340001e327dd400380281b400280957e9500000c8008081c5c0030086f4970001cc8012707090002e08000c709350480303ee6a400849c98f4001e09491250000308008089d3d50000e0802808021c100381080ba4db014028e080026b0354c081dc0807edf000bf880600801b2f003148804e035aa4009407211400320cf26000280971d0004e0853b2500008480249d5bc4002408025f704a8bc800e0800fd33fa44880540810661000b60800a1144bc011c02f87c0148914574011c0800aed01805c804208002f5008d68805e1e26f401ee055f900052044a84002a08008bd51eef8803e0818ad900031c801e080024b024100811e1417d4001416ab0c023a435b4801860855d40034080003d08000b335a30d004408004fd96948480222ce968007e,
  0x800139080020b0f007d01e00c8704015cc93cec001c08006bb0b0f048002080279d0254c8800c64b560009a0815cd70002dc802011443c00a0080027730bb14802a15a398000c0216000006026c640002082a5db0001f08042080089f119fd4800a0735d8013a0803277023b248046036e8802c6080366b000d24801c29a05401700805aef00cacc84260800f0d043be8801e070a440048082b9630004dc8070084fefd0001148054080b50d006c548018080788b00e8a4800c08006d30e7774800608000650a9ec08002080722f01513c80e818dca400500becd790000048064086319d0000848014533b9c0030082e7590001fc80100a407ff00000c8078066aa4001408038990010c480d80801da500126480e20800335015270809001c59000241ea1b8015c080db2500615081d6030b6c0252084b6002040800751005eb880520800c2500be148012080083f006c30802008ae300022,
  0xb0158001608008290078fc803c08c38e7000024804208491170000c0800c36535800780ed918000c08000492e1fa0809602fa54003e0887287000148803a08011d10062f480d801f3d4005c095ea610000148016079530002604791400340800c83014034802a0a5f180014080049d08006830079c100400815cb500024080200800ac100ed8080160800cb3009dec80da080014b162560826e01b62400260800043080007f03707900ac4337a00008084e541000050819801bf2001ae0812c530002dc80060e57880080144988006a039e34003801f9fc004c081f0f30000b48036080224b000750803808000e902a940801e0927b7d0000148030b63a940046093048000602343c0036080009d08001070567610074080eed5000ec8803a0804813001ac4814ca6733c00c408f18a300003c83ba08020e301e090806808c296f00002080180800dff0b2df0800c0800d2b1048288076027e940020,
  0x2b4a400482f989c000a0804aef036c18802a0c1a7c00c6037de80048321fd80042080019901d19c8048080013701b4a4802a056ee00026af8ee4001c0841d1d00006c809842d114002a6557d800a20800ffd00100c83522a7770003c086c8dd00013880140800623091070803a087337900009c80600809151000264822808018b300a4c481ac07090c00060812080082025fa40060080b819001af4800c09a58400380887d210000d4800a0806641004ed880aa03b2dc002831d8a4002a080260507305080202f59700096080d1e300023c80300804ce7002abc8018256eac007208051490375d080961a7fdc015404d46c032603851001ea08011272289b48038bfeeec0016344520006e1d772402640ade2400c608000f1080017b285c71004c300000308000296608d94054080033b1af610800808006fd7b7960800a02655c0032,
  0x39e14002ad629f8002208002a5135e7c804a08027b30016f08058080001708000c130b4c1007262256c00f608001a308003b9016711004a0800dc92364bc82680801169005a3c80020543e8061e0b59c4002e025650002c10b4d800540805c05000b30800c2144480088080032b058cc8800230dffc0016b86158005408e21e3000030800e0806d730005e4800a3b3640002a0800fef0012e4801a0800abda2f3c88142080b83900117c8006080b7ef000828801408001af080020900df01000c080236b0088b8806608930c500002c80a008278b10000e480020755480022019f74001817b35c0074080979300022c803608004633cfbb08094080035b1a7d6881f405e600000c08038d7003ed880524ec234004e0801345041ad88032061e1400f64cb6580636080534b002b54805e0800089066ff08048080d1ff002460801a122b54003aa1ecc8002c080085f0d0420802e1aa7740014,
  0x818467001524803e0800923001dd880480800c6d001e0880c4080003d08000490bc76100240dc3680038082be7300011880d09a5c48001a080169f000c2c8054ba955c03360800a5700b2c0801808060df01d35080a608009f500cd14804a0800bb93e22b08498080004308000612d2a81002a08006d3c9cc2c801009abd3300000c800c0801237015edc801817b5fc005a01e150001801bae0002a08026150808a480181245fc00322ed488001c0c69c0000808007e10059b0801210fb34001608003f510f4a0801e0800071080061702538d00020800313340ea08058029a90023a08022b701854c808a120378039e080aee5004ef482f808c6f4f000024816203f5b8002a080282100102c800208000ad080038f03be61003a7263840020296ccc001c0697bc00260806593000428801e40c934001608001e708002b3050a01000808032f3008f90800a08007450ba30c802c0467d400700801693002ebc80320c48400012,
  0x843de90001b080fc08075a1019ed880440817f35000c5080c008000433f11f0801c0577c8002a08001bb1262f480800800277109e14803c01ede400360805cbf0142a08064a855c800306298c800080a4fc6d00000880a205452400222e632000140cf898001e0801b251e3dac800a04b5580006082ec3100021c8036022b300036080a23100bc94802a080008373bbd0802c080064d028748808203714c009c021ad4009e0808dc50002e080ac08004251fb9188036080445301260c802c0801a510148e480fc312a54000a0802e0d0017e8804e080d5370005f4809c050ebc0132080006bae3e40c33202c5640358200000b1eb79c80140c6184005a0812dcd002890801c86aaf800a29e7c3c001e132bb8001408033eb024ad0805a0800e572a569c805e080017b00a80081080b16300002080815300055c8010080022d0d2a8c802c050a2c0024190dfc001c,
  0x805a11005d30806c0813ecb0003d8809c0a14c000fe081f12700047c80a80800c410102ac80ac03d9a4021e5a89e000ae08412570000ec801608000490444a8802a0eeefc001408a97bf0000348046043dd00012088c5c007808004fd1ef4ec808411319c00480808fab00171c803c06e094004a081fd8700047881800801b3b00dbb881ec1dd34001e60837c6d000154816c0d650c002408009ad003444802a0800ce3034980801a0ca5225000004800a0800a9904a3b8802c0800e95037ba08030082ea150002808012080094306b294808eae27c000a808017f5002f10801e504abc003808ba86300001c80040196ec0002080006d04daf880287ef1f8008a0800a6700183c80246e75f4000808001c90432bc80461c527000068fac9c0072080009701a100800c08002bd00580880720250d4007e01b58802061a6d0400a2080293f00068884562d5234005e,
  0x80049d0800679006145000808020ed0085e4809c189c34001203ca18001008474bb0001c880200883fd5000028801e86ecb4000a055ed8003030ed18008c04eda0004608000e501392c8018081f65b00168c8002081ee0004c08004d500679880020815cc03d24eb56000720807a27001afc801008008e9026dcc803c080933d004c2c807261fb0001e60807e05000a8c827e081426300035880160800e1701109480141dac2c004e0802a6d000ad8801008008bd216528805a0803c6b01497c802c0803383000fa4807026891400720802861002298803c2802600030080011b076f80803e0801eef00bad4800608016af000de88018080457d0108c8804001d3e800560858d3900004c831208016c3001a18811a53f0ec00060800133080013d03d989001e0801ae301f88c80600889a7700004480460802513095730801e01c914005a08007e1007a40803601e72c000608096fd000d3880122300c4002a,
  0x47158006403b88000080802803034f90806a0800373303b0480aa08015430d83e88136080e71f001b0c80140811827001f6c82b20803551035830852e0c8b7c002a08039830102e080103e8f80000c5cde8800500808cab001748801c0eddb0000c6de4f800e608044d701e5b480229a672800180801807000a38801e15251400600b3904004e2c5c2000440802cb3037ca8802a080161b002024801c0800fa70b0e8c800c08242ab000144810a19c1e000180a96d000100801e3d00c0f0803629253c002a081d3270003308060080018d96465080c0080374f044670807a0e82ac006c080062b497fa4838e08084ef001188845e080cb350001f48018062f3c001c086f8750001ec80300800101094e6c8078080008b01f55480960844419000078801e080402b04fc2c801426d7fc001c65757c002a08014cb026ef8805a084c66d0000b4800c08006ad004734800c3c315c0060,
  0x2154ac000402211c00421126f8002ca91d10010e026434005a081eab100016082c8080178d06717081680edc0000080800eb105431080100809a910005708056cd5fec001e08024cb03f9b8802208001511815fc800e05efe80010080008b01a9e8800e081804900047c80300802abb0005b48066097e20001006f30000020800dcd00143c80300801da7000e84807e066e200006080018508001cf0191a5002a114ec0008a082dd0d0004c480160802da900ea0081980d4fd0007a02f17403dc08016390218f4804e05d558002c0afd50004e08005d501516c805e16d838000e2185fc033a08023d50575e8801815bb38000c080132d015900800808045050387d0802407d21800060802e9d0011bc803008227cf00050c801e0800fad020000800a0801f5106951c80d40eb8ac007c0802a4f004f5c8060080227502c9ac803008035bd0031d4805a08006a1470e388098,
  0x802c350240ac801811341400640800283056664802ac46008000c08006fd003d20801e080082100e214801202454000d404ac780028080595d005838801a084549700028c80be47f5f80054084d6090000908002321dfc0004080037329a594803c080f8cb00027c801a0808c1d000358805408039ef00097080240800aa9363758836a080273500132c801a01ed40006008004c7004600801c102d9800140800eb900c220803608030bf0032d4803008015c5000a3c812a47bc80000e2508f4001e1322180058080007101f428803c0800bb703cf0080a208534bb0000cc812c0803ec9000cb480da0c6d90005403a3d80006019a3c004e05cd20007808002930128b0805228b7d400080818c6b0010c4802a08032c90244788148080051107d86880241f28d003b40800773051408806608034a50320c4800e080048b025040800624cf1c0064089254b00002480120800071706308801a,
  0x800167267c5c8010080036d03d41c80480808c7b010dc4801208208c7000330802408000b3037548809c38a9f0008c080ae71004c188028080058169c198801808000a30800517034339004a0cfdc40034080d82900461480120800dc9002028800c08000e302cc40800208007eb0025f4801c0800eb901b60c80500800cf1010dec801208011ef001dc080b4083acc900006880a2c79034050e16e288005a080155f18bb44800815bf3c000608000c10c59d8809c12167000240525f8009608098f90001f481c60801655022530806008009d907d190801286a2dc005402f75400b60803e230013b8801c8568c00014081d7910001a8802408ccf00016080e6ab005f64803c080b6090005dc800c081267d00270c802a054540000608002f93a884c80080801039005df48082819f60021608034bb0090e483b62155b800c008019ab00a6e88004080022d0aa700801408006550618f880a0083a50b000048802006ccc800ea,
  0x8025e1023118800e0810e5300311c8022081b47500046880206c987800221a3184002608038c906dbb8801c060540000e029d1c001c4c2c8400c6197b20008c0806bff00e0388214315a20036809bedc100001080220590ac0006126900001a08001f3080032b02a6ad000c080370300091c802e0800883003258802408003350de27080f8080008908001393ab8e100063152ec00901cc894003401f86c0036080429d010620801e08001070254948054080191b00588c804e388560001802d63000aa0f15c4000aaa3268001e0832a0b000084801817238c000608006a141e77080e609bd7c000408001af080022303caed00360803a150045f0800c368a18007208016f70024e4805c060b6c0084080546100038c815627b99800420bc6ec01240806e4500156c80e6032cb000d80801613081b2083b20800107011de48194080cb170039048004080abf500ccb48014,
  0x800269062a30803e056a7c006c6a8e44000c080ad3f00053c803466afec00bc01cfac000c020d3400120811e6f0001188022081a3cb000174800608003d10333d8808a157d94003c080004f0ff23481220801e4d019e2885aa0805d05003fe480024f4c5000b4123658000c083d15700011080282cbf80001e752d9c001e08006b9010818800c090810007808000d30800503045001002c0800ce50821388006074bb40006080f77900037080160833217000084801e1476a8007442fbc00018080015b080710800c11f4380180080081500c7188048080303700a3488036080c2030023748006087c87d000050800403b0e8008a97122c002a08143fb00018080da08003a110ad3481ce08fa5000e410f6b802f49f578003360801633132964802808f4e4003008007e10f44c480420804229056820804408001b10185a8801608043330003e480180800bcf0030e4802a,
  0x806d31004238800a0800cb52889b48014998d140052080013908002ef068179003008000e909d038803c0cc120005c0800a7f019c58802a08002a1080055700d75d007622369800140805e850017c0804008005fb7770c080140809fb3000778805408001e7080024b007971000c080006708005650304a9010e043ea400640800097080035f06165d009639cee8003003d008000e086019d00022c801c08026830010a480aa0819e230001408022046c2c0008bef19c000c0892dc048604809800b408000612150e083c00275e000664b26ec00100800c1101181480148f5e940016b7d5600048080ae9d0035d0800608313970000b48018080bfad001704801a08003cb074c20803408902800080a2968008e08003050147848026080003b0805c0801e0819f85000154800a1295d0005a0461f4004a07b7d8005808011d7041fe8802a08012fd02210480428503e0005079bd00001603aa1c0042,
  0x8031db000d70800c0805d4700b468800a080855d0001d4803003c744001e0800dab002aa88018035568005008166af001318801c096600001a080993d00657480a208012cd017818801c0800d3f0181b080240807a5f007a88803681fb4c06360802eb700a830816e18db540014083f347000494801c40659c001a08003fd08006fd003a410156080007f305aac8072080040f02e15080a6080031303e9f4803008019b100b06480200877ced0001548040088c0ef0000fc800608010252a49c8803e080af2b00064c80120801567003cc8803a0f900c00380fd3ac00360800925002d888010080048b00ff188068116dc8008e0809931001914803e53bcc000dc080011908002830227e900c00801bef000e58800e3ba10c005eaa7bd0007a02260400120802ba90018c8808a3796b401920620e002b0822a8002e808438bf00045080ea31aa84009808007570e4764802808026cb00a6a4804a0800ef9001a088018,
  0xdf1a0000606726c002408026dd0007ec801a081523b000a28800a0804c1b01ef3c802a0800c834a901080922006cc006a533a4800c68b39ec005a0e09b801e038ba8805a20800dcd00c8cc803a0803dcf00eac08024d44288000e0800727002b1c802468ddfc002e8f17f8001e28704c005a080095900fa38807e05b0a4002c080015b1b3e8480100801e130273e480440800a8104d1dc809c86cd2c003c081703500025c80540dd254000a0876729000120806003dda0005a08005c900d5b4800e199730003c7fa9380066080a1ed0090ec809608000c10800125095ce102bc08000a308001c102848902fc0207d0028e0800443107c74805208001b1080026b06aef1006208007450678ac80283b4fe40032c325b8000c08013690092e08046053994001e0800355007c38801e08003fb01ee4c8036439050002608041ab000de480586ca8540026080103f08ba18800c,
  0x2f61f4001c0800139a3af4c80440cf4cc00b80810c1900482481ee4ad2f80430080025f080067f0093a9024c13d61000840824ecb0001688014145be0000c23c3080016080863f000534803005f4b400020800347080050300f089002408016db07ab70800402c238002c0a8470007208009eb009afc805a0800b1b003928800c08000a302e0a08024088a18004e0cafe1f000004802267b1080038a46bd8008408003f51b2d80805a08021e9020ef48066080201d006200800a0fed840030080489b0462e4817c17206404f6bd4638016a14c93c00480b4844005808000c108002f909f3cd00020d6810003c0325b8001008007271aec08804e01ecfc001a087fa090000688018080095f375608807c080012508001c1068a01008a08015970ccb64801e080038b08009f5003ed100200801da70102b0806a08006830240fc802008511a90002bc802a0858dad00018880c40802e5700dc80806e077b9c0022,
  0x8001070136b88054081012d0011e080540803d6f000448809608019150183c4836c09665c00521580100482162334001808000c70139cc8018081193f000664800a5ca0d8002a080214f00fa448024080003508000a70ec25d0048080008308001a51262ad00120806db7000258800c08007bb0073b0802a0801b2300ee44806c080335f08658c807e0fc3480020056c98004808030e50010a8804ca147e0002c0804603007c7880d830596800340800dc90068108008172ca0004c3533580062081599700022c851a3086700222a1cea4019e5aea9000363055bc00080800cb31238ec80040800409533a6c80261003400012033644000404f8cc0026080205f0d494880421965740060081a2bd0001c4801c12b1fc000802c3e4001604e630013208000a708000e901e63d00424f9a88001a0801169009fec80360250e800120802add012c7480345abf4c0014,
  0x80018d10c90880f2080f73100014c806c081dd5b00026c800c033ddc004608266a500076880324490ec000c1cfb5c005a0339980088114d38003c85b9c0006e08029e908ef94803a03c8d0003c080cf790006d88042489b0400901a7dbc000c080040f0087b4809608018d91646d0801856b020002cb2be080004080e66f00138080a8080009704f0b08020080031308003b300c3b100e8d6d46005a813a1b0002e26bbcc003e8a1768001ec3a1cc001608002e70105f0802a0808f59000264801a0800647004588801673683c004e0800257011940805a080004f080049d047c35000c0801025005e4480ba08001eb4f86008068d1e9f000160592ec0006045c1800080a45480022080013d05b29c8024081ac3500186c80ea06e658012208c5ac001e57efc8000c08010a303ca1080060a62ac001e0538b8007808001af0140788018,
  0x60eb800620823d3700008c808a080cd1f0003e0802e869bd4001a08025270bb2b0801c084cd890000a8802c084d61700004080160800a5700ed84801e3ba138001a080e03500042480be37a4d8011a0a2d83300000c805c08bb14100001c802240ba0800240801c4f15b91080180805b1f017d00805a08000f11a289c807a7b6f380154080008b5437b0849a24b6a4019e08012d1015440803a0810c1f000ec480663ad70000063d39ec0024ad0cf400360800199080021d027cc1001a0801cb50007fc804c0801d9900461480081b5c0c002208005d50796e0800606599400d40807d3f00238c801c07977c00065ae92800960813c2500027c80080812d190001848016080375d0126c080260800c6d00c25c805808011fb00756c80a4343afc000619799001300ef430010e68deac006808001f73cf28c818a0b4630043a08002838d0d0c8006220790009a0848340042,
  0x80245f01ebb88068165e480010039dc8008608000d304238c81f8237934002813a2ec002c080095903e63c801c08030550034bc804e0811237000d50800c080082707285880360800a390494f4804e0240f0001e080105101d34c807e08001b10accf881565b76c4017c0814813001004800c080c3d300117480640812c25000114816a3103000088059d3002c0080741b0119f0800a0806a8700063c8018080bcb700393c802c0801517009ea480100811b0d00024c8036080135d002538800c9f6e7000380800e210e0ec08030089428f000020803608005ab0634e4802a0201a0002274c5a4000e0a2140003406151800aa364cf404f20800e7100b0e0800408492670000a880120250a400ceb90bd800c00888c7900002880a008001df6f0a6881080804e950161b8803005275800060806887000504800608000c1c1119080242800005a4eb7880020801867010204800608002770202788040,
  0x143b400196309d8c00c83cd7b401ae0813f250035e8800c0afb3000ce0e698c009c08026690753f4807c2803bc000c08007cf00a97480120800eb93c5ef8801e08030e50005f4802c08010b103accc802e0800971006f48803c080006508004e1063ea1000c08000e50fab18806201ee840100330ad401b215c2200046080003508295c80020802327000d7080160571ec001287960000121dfacc00de1b4fe0003e1ecd7c0016081014b00091880b0080098f0051b8811abe7c14024402a81c01ca08001bb08007f700a899002a3814640010622aac003607c818004402116000b2080062f003c24804216612800ae0c04bc003c080f88d0000e48050122a1c002208010bb1d1cc08026080139d14e72c80182a163c0004d2cfb400200c2524002882fadc0012080035f0082f880920806f1f005cb4807e0259b80028,
  0xa9b18001a3c643c00180800aa90022e4801206ac4000063be3b40010022fa4002407efcc0032080019917ff9880300800a99001a4880841fbd000022080282100d9ec800e080356503d1e080400819ab70004208008080028708005f300dbb100840bca5800521c95b400260a4a89d00000882040804a7d000b50833a07dcac001a0867db10001b880185bc80800040c8f10004a08004c733c97c804e07a80002640833e1b00005881aa0800acf0020548010042c6c0006876c4800260800dcd10436c80220f1668008ac52614008608006bb002d08803a0806db101c7f4803e0809f7700daa88004b75670005407063800b03f2548002208423fd000084805c1d5f3c00940200f4000c0547bc00360805c7700e9a080720800edb0049a4806c080016f0137f482d85cc04401aa0c5020000608000c703a8f4803008070ab000c2c80ba,
  0x516a0001c0800c312dcfa880320802345007774801c0241ec007e082687f000210801e080004f078f5480244b7b0c001404edcc002201bd20005608002410d028c81840800a7b02daa480c8033014049c0816af9002b8c801e08019a9001e18800c33ba30005a1ec33c01da01af2800bc130a900006084e7a90001b480100802be708214c804208002e324f180801401af1800520803a8704c3a4807a08001df02c2c0801e03a3ac001e079e98007e22fb140012081f35d00105880160802a1d01cfd4801e349a40000e34ea340004036774016a08001c90634488046136a64004a05e028005e0831cc90001bc83ec03e02c00103c79440060c328ec00061539480516086fc3d000024801a0801bd10089c88010020748002c0800ddb0021d080161f5b94004a0d7210000a14b044000e080055707df20804c,
  0x3e9c700018433c2002e208000ad080031302049d0588080f0d3002ed4801a080151108b02880120800bcb02fb5480121319b0000a08019ab012c3c800e20bf600010d04580001e08022db00eed4803e52e27801361c809c009c08121c10038c4800e08029ab00065880304d2c1800124715a40046028a8800020805c75019154804608001a501f8d8805c0a3ff9300001081663b0b14003c08007ed6feb2c809606aa400062080c0d90005248018996e74002e08006a145a8f080ce080328d04a464808808016450f6edc8098057874000c2fa6a4002e08001070800581011761008c08005cb06cdb880283eaaf8005a12b40c003e1f42d803001c455800640a71c00050080283d01ac20825208ad49d0000a4808a0801a51003dd8806a0e12c4002a3a05c00018122b50005a08144e90003cc801217e848000c080314b003c6080509500000030,
  0x51b394009e16ca80002808320e700009083aa04df4402b67daed00032028e64001c08013451feb4c800240f810001e0809b350005a4805e08014d51733b8807a046fb4016008346a30003e4800c5c622c000634f800009ed560ac0028081a7f10003b4800c07ec8400540806f9b01c5b4804a0844ec30001608040080059310e8a0807a0855b3d00004c804e0801223022c3080c608044830043e480d60fd4e8019a313d5c00d08e77e401a60801a870ad668811e08003a180ea9481680800265080033b028bcd012008011c538256c800e08098fb003550807020a1b0002c2d4348006608001a504e05c8048081cd410018dc801e080119b07178080120801615021214807809841450000148034088843b000054803c096024016808039dd000594801aa18b98001e08017cb00778c8034080c9bf00012c8014080205f000b2c8012080be5d000278807c0244e00008043c1000a0,
  0x8001cd626920805a25b214002214df780012080122b323784802a085af1f000030803c0a76b8003809891fd000028801281e2fc001008029f3000ef480e40803e5700123c805a2940d8006e0800eb12d50848010080093509819c802405c574001208da2a9000060805c081a66b000e4880e2080017f021e1c807a0af3d000340839bef00010880ba083f6a7000384809608006f13786d8800e080392504c62480060804997032140801808e54c3000070804222847c0058080040f0036cc805a050fe8003801af380004060b1000920427dc03d22d0cb8015a08044290101dc80aa08af01b0000208028520c500050022f700028a3afa0002c70cf1800fa029244010414b174002e09843001880801f0d11e9a0800a080a099001644801e0800a6100fff080180cf720003c08000c708004ff034369000e0807939002ac4802a08001df080042701a2e9005a08078530003348004,
  0x80017b0187f8800e062a14000448050400aa080363500de50803a0d715400320825a470005c8807c0215400056080594b00abf4812608001df08002dd0097a90102035dac01ea0801bef0109b0811639d834007c080013907572c802605e70000120807fed015284802208007090d85e8803c0800d3f0ef160802c0a7f28300000880700ce74802d20800fb50085dc80a004857c00601011cc014c62a91c00be08053e9004830804a414e4400b235a168002a114b640026082af59000158802a080287502711c801c0800233080023b0088ed00560804f870027a0801010c14000269cbfb40024080153d0113548060080ae5900470c807208008410022788142080010d0438b4808a0800d690b23b080fe2f5cb401ae080045500e7a88012954c3c0032c5e6d0005408ca0800466e306400060717f0015e08012df02004483ba081eff70005208028080201d00ecd08038,
  0xbb43780148a46d48003211dbcc008e122ad8000c08073c90009f0806017e3500032080094f009164802827879c000208004b12064b8801c04bb4000b60873637000074821408007130028a480ce081ab09000f50803608025270010b480360ba1b8018a0804bd9004b9c814027b624003003ff5c007c180000d80408481dc080657101b094812c080545f0044d480400e190c009c0804a7d028a64804e080138b0a4aa8803c4260f0000e05b8dc002e081417d0016c8800649fb6c005408000ef03131480140800bc313274c8052ca591800a8080015b080025700ea49001aa9e79c007208a3dd500007081681c6cc002c20803c4f000804812008002e3080037300a89d01a641d19001b4080075500fca880e608d67e7000014816603b250000e24ed6400100801ae302681480480800685005eec800e080007f08003fd0404d9007808018b91fa578801c0800b99633ba08006bc41ec0006,
  0x80c57500053c80fa08069df02050880e0b3889800ea08026f5011a7c878c0806ae70006f4801808064f90116ec80120800481707c38801608316c90002f480260800a1f2137d0800a080082104ae1480320800373869e18802e164afc001a043138005e08005fb00780c8006080183b08a960803608003e5a47bc4802a3ef760000c080004304aef880120801e3d000bf48030b88564001408006cd17cfd4800a0817ab9000df8807e0800fbb01bbdc800804d4ac0012024dd8003005e238009a0800abd00234c804e080872b0007f880141cc28000521089cc00301195a400b60833f5b000170804e08030e501930c801e08026cb0013d8800a0e0e5c000208000ad01b2e08076080033d01e1a480368dab780108080e4530002e8811c2a628000300280a0001c228a680024219ea000060d14fc003e0802a7300d67881b00856e80184080078d0026d0801e0802bbd00993c806e,
  0x807f4b00069080025fb1840034682704000607960800300806f8f017c5880721990d4003c19bb7c017009e379d00001481a8080aa6b0008f481ee0802b6908e6f08028180000b211aa080d80803daf00d650808cc97d3801da080020b01eb24800a0817eff0006f08066d9deec00e001f244001e080b68700af4880940800329807a208008080f3af0016d0801608094e7004884800608094e1000468801408009a30053b0802401d9d8009a0a122c00503a6094022c2d08f400bc4f654c001c080045d003b4c806e0800edb00d1b083c4080015d080027700bda901d06740d8000a0aa568d00000c800c0abd74002008010a33b912c8010815d9c005008022db00370c801e2881a0002e042ccc005408039af0009cc80b0176ce400040a09e4f00000c805c646e1400160622b0000c0801d3f000a98803201dc0c00045329bc002c0801d750958f4806c,
  0x17a3cc003230e28800f4080003d080044f05be9102300801afb0e0b1082565c6acc030825c8ec00e85b197c003e08064ab000298800ab73ffc0026080087143d8e8801c080007f080015b074d91001a080544900551c803c07e2bc00120808d5f000680813e1ac5fc001c08029d70030e4800e022f90003476efd8004204a1b400620800c11002f00820a2baad400fc95479c001e72c03800160289440012080062f10e1f880840cae6000120800cb30082d4800c080195b01068c80060800e950041288066c766bc002a080038b022e788038081309f000118805e01aa6c009c04734c003c080107903341480362590b002ea0802051004934813e0803a2b06ab208034073b18003e029134008209bd1d500001880f80bb738001ec822ec008e14e59000148ea8a8001c01a6d00020080384b0175108048080006b08002b314d8010088,
  0x21864003e08003b33fe030801e09b0b40066082f0ff000058803c430010003408e6e91000018800e089a18d000034801840bfbc000c21de4c00b20816b3b000480800c0801e0b001188806c0800133bf9c108002080413f002444803608000b54baba0802a0803347001acc80ae48eed0014a64895c023408118130003c4849e08025b100930880120a6ed400524f2bd00002080085f11d25c8058080328d0056048026080de290004d0800408003e50094c88006092c9c700000c80500809d5b001654800c03082c001c0801709040d6480fc30f26400c01e2d0c002a0800a751349a0802c0803c0d054068800a019c2c000cbe350c00a20800d130093d8805608029a1019454802890c26401440803f5f017db4804208ac735000030800c080092b1c081880140800c07015d1080460800481007f44801207ec60005408063ef022b18800202b36c0006095139700002880220770340024,
  0x8141830001b080a20800a3d010be480300827f1d00009c80b60803661000820803a0802b3d001b24827259a8c802a455d70000083c12d0001e212f0c02583ecfa402ee019cd8001808000ef01be388010c48cd8002a29ce440030734bbc000608018a7001758801a080055d0033f4801808022e100253c80043e08ec00480803b2d0107ac801e520da000141d04e8003a08001fd04587c80600800eb700bbec8042032a00002008002cf0800313014fc1005a08005fb0a5fac801c080008b080024b04194d002c0821ec006a0801583168e88808a08002690b3a6c811029548c009607b818017e8f6b5c02f4080050310bb4c84260801f990009d88014020e9000040858d410002e8800e0800923b1c854804208103f9000688802e0925a4001408043af039bd4803a2baaf0003885982000243fc5c8000c080760f000980802a8b799c00120806faf005ba8802e,
  0x80492b000d38807e406f74024c02552404400535340022155c1000440809fc7001258804e08007db2d95748040b28c6c006208003c7007b088094080033717520080a2526cd400060800b89020eb080320802e5706c4548016080003b080003d0754e100440a9561f0000088052178eb40008082a22700031c80480800eb900193c807c080268f04233c80260801b73002fb0801c080001308005ad142ff9000c020640003e0296cc004e03a5f8009c08030fd00b0508372035f840172b4cfa80296065764001208028d5008ae8802a092970300001c80060800175080082100ca19001808000e55fa298801009ca08012e033874001e01c930005a08007cf005014801c0803e050007ec807e0801069197b38801aa349cc0028037c44002608002a501a3f8802e0804bf7000354804e1e192000420800251023a6c803c08115f1001344801809ddf4000c043ca4001e2961600018,
  0x8140d10002a48030d8313c0078079b1c00fa086e1c50001e0800814b790002a08015c1000b2c800a080314300589880207035f8001608034bb04be9480060800029100003b23cc1100144ceb180030080143b03c878805208000ef080018d1b240d005463b874005066808400a8080848b0001c480a208286670000b88064080692f00042080a802973001700800e57079e5082340800c0b001a78841a0800509043ce4803c08023c500079c806408002bd4d091c803035e614000608be793000048803601b0b400b40803aa50008dc8006360cd800144c6960001e080985100740c803408000f10a6c5c803c06741c003c0802cef077c7c8054080060d0283bc803808c2177000014804008025f700072c800819c70c0028a0674c000648d7b8002408012af1e86408030219060004808027c503c09080bc080020902009880ca03da64000608004b1657a98800c08008f91613a080620801dd7038d74803a,
  0x80d0ab0014dc80a80800d550c6984802a08029f3048af88018168a9800120b604c000208016d30245b0800408008f5006378802c08002f5194450806408091510013c8803e35aa3c007e57ffd0001c04660803d408551050001d082220803413004714811e080004f080009d8c9f1100260800a3109a6e4802208000610483c080120802f11021e94814c0c14985000004817408a347700001c80a82c006c0006080260b050fc080060818f3700020c80a008143d7000954802c0808321002c3c802808fc13d000024802402e97400062036b80036536a6c0042080088301e7f88014080044500e92080527f33ec009e080008b03520080be02187c00120805aef000360800675a86c002c48bbfc00708145fc06de4d80e0002465e158001408021a100ff7080460a39ec00301a9cc4000801b634010e048788007808005d1004bc88040040518001e1418040044,
  0x8d09cc0024081649b00015c802664d2d000280806ff7000a808042080016f00fbc4807808000f100fa74870a334a7801fc080c09b008a00800c080b683000168802a080063d00867c80080687f40012080b6b1000620806408008e1067b78800e081c9f90000a4801c089d3c00320801697006220805e08003a1006a1480080294bc000a08015c11e3f0080025c33ec00a607d5500002080bb4f000a5480120800ce5007418802a03f8b4000c76e6bc000a0800a2128e5b8810e0811527000984801a08028ed0006688022080041b031ee48044020464009c219b740016080116303e9b88020085898001c02571000260805bb100037c816024999c008c0ea704024c42c29c02e608001af179f5880aa1f52fc002a0801cc9004660801648aac400120b87d000380804a0f0400a08004bcfe680134547810014e080974900cfcc801a0800047080010d03c6e1000a,
  0x807baf001ea080b4080009d08000c111217901ce029fd404a80800e35087c8480d808006a100cb34800e08004a308204080060872d57000064802273e2d0006c08002e300fa0880440802ec10154f0805282ade40002042b38006408000a70152a0804a080285b0008cc8010071d3c000e08bb1000540807f19000328803008082b5005b1880280826e37000078801e45aac400120800e3b100968802a025f44003208020ef151ee0805e08054610005f481f2080015108acc083c208003a901a89483160857c1100027080080800e1d008600801208009d901070c802a08001a5248758803008013d5030728804603adf400320806085004fd88082d8f6e4005038fbe4009a1517a00030100011903150080062c59bc001a08009e30a8a4080302b1b6000249afef8006ac9288c00800a4f5c000c03b9ec001832635c007e0800d8d00a10080dc054f48003008263ff0003d88042,
  0x80184300186c801208005cf007ba880500c9238008a0800b290e71e48048080004f043d9c80820812fcd000180804e08030d70681b4803c08000f147b4f480b6039500002a0803929004034801e054430001e191aac00243faa0c004608358d90005a0802c080b8750001888004044d0000600807cd5000240814401d4d8001408deb0044e08005f305f2bc8098080128f001b3480c6093b76300002880fa08009550172148002b914c0000c08074e7000c68802408002c5638da080541930a8004cd62ea0000c41c59800020800b9b001d54817808001fd0b44ec80a4080c6b30008448004080846500066c801a080016f02e21080220806d7b001cec804a08002a500b188805808002410072d880020808e7f00fa4c806c08041330011e4803a08016f700a368804a08d8fc00700801159038b5c807208023f90397e08018082757d0000908008080016735b2e0803a08013190010ec803808019a3022cc4801c08021dd00ce1c8152,
  0x1ee1c00720806343001b9080a41a708800a80800071156ff880a80801a2d002398800408000597d3b20807a0800955001a848018082b2890001b4802809d8aef00000c802c08955fd00005c80340201e4009e080158f004ed083c6065f740196a90cf80038080026900a4d88118862ab80078080c27b0093a880120800bcf0017c4801a080149f08c8308058082bf270000608026080152b006d9c809a14dea000ba8338bc0102080009d1aed88814001cfa80006080062b62338c8024145ba40004080025705cd6c80260800ad901bb00802e0808a0b000a2c806e0806b89000448806608128d700067c801e67cb40000c0803835054338802e0801c4f0037bc805408001150a75ec806608029ed000df880ba3000003d396548002083f20002e7cc044005a08cb60900003084104166900268821ee0006e1413a40006080040f059998801611346c0026605e00016c046638001e,
  0x800017119fb882820a08eef00000c817c08027770d70d480340854a610000e4800e0803cf10095c88034080032b005730800808003a909140080060803f8b00257c8006cdbdd80084081541f0004a08016,
]

theorem S0 : RSFrame.seg 52065048000000 52065048997504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104510510410004414104500004514004410514510510414104104414004500100504114514114100500010514500010410504504514554154455514555555515515544505155555555555555555155555555155555555555155155555545551555555555555555555555555555545514555555555555555554555515555555555555155555555555555515555555555555545555515555555555545515555545555555555555515555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555155555555555555545555555555555555555545555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065047991808 0x0 D0 7606 = true := by decide +kernel

theorem F : RSFrame.finOK 52065048000000 52065049000000 52065048997504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104510510410004414104500004514004410514510510414104104414004500100504114514114100500010514500010410504504514554154455514555555515515544505155555555555555555155555555155555555555155155555545551555555555555555555555555555545514555555555555555554555515555555555555155555555555555515555555555555545555515555555555545515555545555555555555515555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555155555555555555555555555555555555555555555155555555555555545555555555555555555545555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065048 * 1000000 ≤ n → n < 52065049 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065048000000 52065047991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065048 <= b) (hhi : b < 52065049) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065048 52065049 RSData.cov b hb hlo hhi
