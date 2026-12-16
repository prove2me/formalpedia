-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065177
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:36:23.888351+00:00
-- url     : https://prove2.me/submissions/007a03e1-b77f-4476-ba5d-311b571cbf1a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065177. Every even n in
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
  0x3d33800f802e76800100801e170fffa88006266574008405dc0c000605aa38000e19b1fc001c0800c83014604802c1c081c00121a0468007808038c5007088806c08013ff00af00800408000df080056503a969001a081c9f900139c8048084381300007c8382080011500f870800c0802441000b88801a080686300f754801ed5041800100800a49010818801a05e8940070021e7c011003d7740262161730023a6d30a40054080035b02b0148020096bb6900001480940940b5700002480202f9aa4001232604800a0080079d005f88800c080f0170000f0803e08095e300025c801648bb0800082dde680042965114000605cc080054662f2000d6080052742e01c80260801a2f004df8801c081f26d000270803c080d6bd006d688068082b9800600800b65142f18802208009fd0046bc80126f66c0004a080028704bb8c802e0801241000ff0962c,
  0xcea4bc0002080013900cd00808408002f512d2b8801e080758900d3dc80100cf96c0002ce0d38003402b8f0002a080149f143e148062064178003a0801afb0042cc802a0800a3d3d7d3080482604c0015c0e23c800080805c7d0004d88018080014b3e5178803c0800c830a3850804e080b377000a7c801e03a1a8000c0c5fe0009c060c98024c08098dd0035b081d808022250f23a081ca080118d01a59c80a2087509b000028810e0800c25319a84806403d0a400140802a1301c96c8018080328d05f5e480100800bb93fd02c807209d535100001880a808088ed000d38802408018f501a43080d41f58d8006608038b7017ce4800a658968000202f6e400a81569d400280800eb102dc0c807e0801de10008888006c85fa400cc080017f080025100aced0006093ab07000018807e190884009008000d34bf51c80ae663ea001442ff6280032080e4eb005ccc81cc0800e3b3497c4844a,
  0x800acf01f6c880ec080046300da00801e0800a614e3e0c801c3f7a7c020a08006cd565de8804e57c03c00080b5a5400660814bd3002c00806a0800abd0e2d34800e235930004e055c6c004808006f1042c74800a0802e07013170802604d224001c08019790ccc9c802c080020903e05c8046080004f05fda8810a08016750f72ac839a083cbb10005a080204727e0029a080065301193c800608018670c5720801e080b213000e14812c0801fe1002fd480cc083a87300022c80420801d9f00bd70801c05ede8002aa6f1f4001e6ae5e80072074a2400061ba8a8003c10000490d98c08038081e0f10002308030080004343ca308078019d0000340800737020aa8802a09851c700000c80240c5a5400020800bcb001e28803422d37000f21c612c003c04ac5c00420800101adb33080ac0801c4b0a8ac881ec02dd80015005046001b0301680034e0801b7f00123c80f0,
  0x80345502807480180b784c006e080121f125830800c0801f850039e8802e081d2030014648008c1cb1401141aa73c002204e3c0002008012fd1b7600802a0277b4000608001bb1b1360805208004eb00ef4c8018023f94057c05f5a400e008297e500022480b20805b79002670801408005cb3ea8c8802a08001af2fa7b4801e08012530cf8d8801e118c34000c0803fdd00086c814808137fb0001d4801408005570086b480600805c4b00671c801603a2000018020bb0001a0802b6901d1dc802a0ad992b0000088052024d44006c48063c0006080022349b540800e06c10c00063bb9e800b409e340700001080600d897000881000043122fa081880804a8f00869080e82cb680036c0800b9b00967882a8085406b0001b8800408116b30041d080187e67e0003e08057d1030994801e0820a55000118803020cc78005e0a24bc00480800bc300a9448014043b4c005e,
  0x8040bd000d60801e0c17df90000048004080658d008364817008002770d415c80fc08050ed010894801008000fb01374c802a035f70005c0cfad802be38ec3402bc080020b080042d01ddb50012080043f4f914080500801b830f84e0804c088698003808010af003fc8806a08201b3000dd48066083d71d000138800c08023d50007e08054049608000c0800fb50c7ce0805a08044ad0066e48002082845900009880c408003053bb3e080380804b3b0025108102d169bc001217dbf800160d286400960285900024080cde7000888800c0800c07185b50805a08003b3155f0480bc103994002a07d690001c0800ce504e2e8802a0801ab106041480bc01f7bc002a080021d080067f00c6e9000c08845470000e0807008001df080052f019441000e051d1c04f0414cb40024080085f0a649481a6080029501cd9080d6082248100017481f408006c500d724800a0806e450005588024080009d0af1408014080022d04af3880dc01ed200012,
  0x8016d30aee5c804608005931eccd8800c088b60002448de480042227d0c003608001f708002bd024f490014080009501b8c085f405cb88013c08012df308460802a11cfc400120800f070037688042080023b3055a4809c0801f1b001be4800e0802653100c90800603f5d4005a080082160a310803608129af0013b4803c082c3c00040801367000d14802a0821fa10000f0806c71d61800420807f63000dec81280800bfb0032148082020760002a08021d702747480240809c9700033c8014c1c324006608001b1165170802a08003d1555db48066021370003c55bd28012a022af40042080169701a6a0841c0366c8008a095ac6f00001c807c0802f4d00162c81fa85f37800040800125041ee08042080e0270023c48066080018d00a050802c0800ed505dde880fa08391d30001bc807e080076100a398803e0800cb591ef34801c08000c708004c10151bd003203f1100034b2e708000c0804289010f508068,
  0xcee8e8006c0801b591f4a80801e080138b18b59c803601b688015a022bfc018808164e7000154803632720800884ca0b8004e0800337080033d0051b500366b34f00014a61ae8005205eb0c018208000a702774081f22c0f8c00420808a77001ca8802e0805fa10007bc80262653d0002208003554c3824803008035e7007cec804a06755800a81163f801de080179f006144800c0801369018bac801e0805197009558801408024d7005750801009fed000740800ddb00d4c880820802c2309c3cc809e080092fc37fd880580800281a468988116080577700400c80ca0803bd7000708848201e0f4003a0606c0005c08127610001e880429b495c005808006fb17e70480e604d4380066081848d00193c80f0a3abc400460def300008062e400036070f7c001008000df0a99148006b487a800620445c4003a080085f113cd081b208009f50044ec8024,
  0x80007108000d337dc0100a8753c70002208003b3dc28948038080726700063480360800ab500f97080640805cd10012d88006105954007808003f1003aa4800c080009579ce6c800808111970000d480a653cef800e0285878000c080009d08000f102cd81000a1c497c001e08050ef011df08014800d680016080079f1b8b5c806208000e503a318801e0800a6102dc448022083a2e300004880380802c2f02f0088066995194007856375c013e0dccd0007208039fb015d6c808a2a3838054c0688a000820fae54001a0800bb700f308804608008a503108c8012080019108001b705b759003208001a304b40c80160801f4b0091f8800e080003508001370e69450022080a247003168800604701c004208119230022c8805608006f700349481ea0806fa300061880180800d0100b688800603b664006806c4ac000408408f5000054803608025e100820880060dd21400780801c8d14430c802a0818af3000d98822e080006d48bf04807a,
  0x8077b9000660801a0823f6f000d0c80481ee75c000c03da1400ee02bd2801a601bee40064d429bc02fc097430d00001c8052080026502b27880f2085fbc300018480160a38a8003c08005cf0ccff080180801f85003e408006080d0130005ac806e032ae8001e0801f490034dc80a808021f100787c82820810bf50013e8805e10b39c007a116548000a081b5d70000b48012080039700ac2080669e8cd4002a080864d0033c0808c0818e71000608825e36287c000a08421f90003a8802a080020b0272f48072080026b03ace080aecb7aa4001a0a29b001860808785000bec800608099e5000848801c080046300b940801808687d70000308042080103f004854810e0804969043ef08048084a3230001e0807208000e9080010f07e54d008c081ef6b0006c4802408007cd0048bc8004054b1c003808002932e6e2c802a080024b00e81080280800a7522140086e67d23fc0070080afb7000564808cc3adfc001e,
  0x61a324003008008a50d9a4480160708c0006c039fa8000e08000d303bbcc80721dfab8002806c798007403257001da85437403940800905008ff480aa0873ed700008080040800dab00a278803c080004908001eb031e010002af1414006408004a308004a9006c8500e6c61628000a080132d16f1ac806208007db003cb080066559f4003a0806a7500f5708020b1bdb000060334640072183fe000d00842e330000c08008099a70005208015b509a3a4809e2df910014a03c76c0136227c7000a207460400d802070c000201d8a800340800c41015e70803808005d10f2980800c0867ced0000288076085139b00015c8050212aac003c08aa1d9000044810608071e100034881340822dc500031081cc5862a80020080010101d21880040938bb3000030800e0821c9500007c804008001f7008394806c12aa34014cc4c2d4002a080025f080044500abb10028,
  0x8032350925f880ec083727f0001c08070080095f1f5360801807b8700006cf0774003208026c90431c0809a080023b0123e48014a8485c000a08002d70134d0800e08036ad00555480726a2e50000a09adcc100000c804e0807be9011ee081e8080d94f00755082dc0804f6301c7c880403f22c80006080615b0007448012019bd8001e080611300b7e4802c08007bb03e0cc800609d103d0000088016080e4f5000b7c80b416cfec002c12993400b2088b31300010880120411cc000c080223900da94803e222ec0004009d74000020804087023dac801c08000a301db74813804ce3c02600801bd90115cc807008001615dd89c804a080152b0201a0810008107530001e0800e15cdfc0042380540003a081f86700009c801e080005308001a51453b1000e19768c00a806271400220800359080064d005221010e0805f330041f483d8080023311fb8c8014269e2400487a185400460f51900002,
  0x80016103fcf08014a56dd80022080ce65000144800e516e780096081c9c7001b2c801e01f64000280800f0b01e33080c83e7260004808001c16a441081bc080016f04efb882860813feb00029480080dd164001e080946d006080802e14ec1400180800dd5002ab4803c0800f6b00d1f4807208005e701393880480800a3901d778814008400e100008880182c7788000408b3ee1000030801e043dac000808206f30002bc812c02c8e4007608021b302ed408140080269f0c0c408078851e1000221993d4017408003df1822a4801822c8fc000c0801f390b313c8008080448300095c80180846ae70000748150050f7400e20802a010035b881260800a6300225c80aabebc2800fa08060df00b214800613af28000608006a111628c80021d87a800243943400036087a191000094800a0c66c000e406c40800f20708340034080188505f1fc81640802f4b000e7482e6,
  0x80d67b0062408020457b800040ca4a000012db1af400420800b6f02476880c0080051759d0a88090061a880074080045d1ef37081c00c1ef00398b18f6002044d7a78000601a5cc00280800d555cf10c80260b52b0001e08006d34888b4800c4acd4c002208003779d3ae8813eb17dc4004801f23c00120800ec3010038801406538000240800595004ca880282ca078000c7a76f0000e08e5dc00360800d4f57f188805408007790883a0807e0801ff3001bac8088080172301a57480122dd9b0002635e06c008e97f3f800a845ed18052a080035f00ec148232080103f1ed50080ba0d346400085007f40028083952700072c802a080be750019c8802608413590002548064080006d08001370a62cd000e01e41800b4082930f000440800604307c002208001af08003cb00c4510078027900005008003010d92a0802e05fd6c002a,
  0x801421004604801808003f1a591c4800c025f1c00820800095080009701fe01000809b45000460809e0b000f0c808608022ed0054e881fe0eb19c00dc0bbe6c0078082bb910000548012037f50003e072f7c00ac081618f00063c803008011d100cda480420801039005ad8820a080076100551481e0080194901d5ec800e01daf8003019c65800100801231001ea8800e525ab40034080074b01a6f4806c080009508002ab034d350078081c79f00011480920800bdd8327f880a008019c70926e880020801619007bac80160802bcd0008588002080036d0f421c8060080033d11752480901d3704009408001c105039480f80e5d6c046808174b500013481a4080552b00311c801008005ad03e0ac80084d7c4c004208011a5017ec080040800d2d020fb880140945c87000010800c0800c730047f880180806341000458804608007cd0081fc8086865030001c08005d50a10b8804808064f9000f4880240715e0002008217450000a080d0,
  0x8003770264cc80020814425000230805a060cac00700807aa5002a3c802a08003fb00ef58800e136f9c002e082371900033080321356c400780420ec00360800a31001b108084082ffbd000488805431e7c0024c0800c2f0c38d8834883db3800a20263e400060945489000028805e0801367062c1c80600801b7f0519b4803c080001708000bf536575005a0349e00032080030500ab2c800c19c1b402a00804d2f0006bc807203170000100801ddb0416a0805445c16800180e7ac8001e020cac00380288ec00040801a511f7e1480620800a3d005a5080be0806857003f0c800e7a9468007c08013af001200827c0914d1300001880ce0801c330018ec8076080143b00378080024df7ec006611dad000100829e3f000ab0802a463674004808012230044948020061edc0022080009708001eb019549005a04bc9c0144080051713eaec80ce0801e89034f708360080089f05755080a2,
  0x80005308001cf037141000e080079f00f52c8010080189b1a034c800ebc4028004208001150150f480221096200050080042d04610080a6ca2f240302a649b0001240f88c003c08001cda48a8c80180800a9901e4dc8006080036d00c308803408008db01fb30801e080085f251c64808c1413c400781a273c00a20800355168db88238b9f7a803ec297e60000adbff6c00081ebd34000a0848469000378800608000c7080024b04ea7500242170d4004e0843cf70001c880240800241053a90806e080007f022cb480060800d0302dae8806408001b120cb80801a0801e13069c1c80d608023ef001f208006427f5c003208006f700361080303b30f001a8203880015e46951c001e7a2d780010a09848002a08002dd00f03c801808016eb002f34801a080040f0194b08028080c6f10001e0846206da7c006c080f2bf0003fc805a08000f116413080440272480004080035b5a0a8080f6,
  0x8018df001dd08042080074f00437480180808f9900018c812e0801541017d40823ac6e0bc001808011a701a2048036081bbd5001d50805208015f700f5dc8012030168000eac69dc01200809da5001a2c80ea0f62c8021c080337305588082740808ecf000d388012080003508bb3c802c844a6c00b826768400060806cfd000360800811ddf000241000013cd9af8804c1c91d00018bbb78000560382dc00061eef38002208ae0400320739a0002e02d03c00362fd91800060800a930c3744800803611c008e7da960003008003590228c080360800a67b31f84816e0801ad700376881760547b400163a73a000548cd55803e40807fcd00099081f219df1c018c0fe994000208023bf003bb080040800551004698803275460c003a383e50000808038d503980080368bbdcc0036479d68000c01dab00028,
  0x8033c107728c8230080387d017c6c801208807d1000070808e08094a500020480364fc488000e0800d3d0e10f48046080a83b0002a08002084ce49000194800a02632800083a2ad8000608001bb1184d4808408032c90079548048a50c5c00240c76240052080010f1af83880720ce88c018edb22d801a2a1bddc00d2080006b080006d159f0100a236165c0002080457f0008f8816c0800bfb0a04a080188b9fb000327db1a4004e080546b0169908022080064d006f0c81aa79222800028681bc007805bd2c00060800c07066fc8801036958800380481e8005e0d53e400ea08314a5000138811012e648007804eef800d2407d74004608003b36187f8809e08020e700db1c801ec368c0045608006530566a480ac080023903db6c80120b269800060801da7057b94806053e56c00120800115189c18805005dbf800600db698007c,
  0xf0838004c084b5290000f0800c0801a3f012948800c7ec360002c354908002a080c827000a64800a08032770286e0804a080ae610016348114023c440102c7406001b02daa00023208020b1000b1c81320b83380038091f791000038801c55ec30003c1279c800b6080f01700013c8018080008b08000efb07cf501060837a1d0002d08078080224f03d68081da08009a31b0bf48044080022d070de48048080bfb900211c800a02976000240803fbf01c458801808ed7f9000018809e0800ae5001b5c8006080161900b7a080b8042330001e024e040032080051b056050826414760800180199280004083190009215d34c026e58c410015c58486800021facd4008e021bb8006239f134000c6297a4004e0807bf100028080e850229000a808038a70014a0803e0800a93001ffc80300f30ac003609e826f000008813c0801999003a208126,
  0x803c29004e9080b00800a6300587080760364ec060008001e70692f4806804b66400069db748000408536b7000060800e081eebd0001ac802a080010d011510800a318edc000e08000ef3ec080809c0881b93000038800a08004eb1929248008126c1400100a0b3c00b008036d104207480041b324c002c080282100b40480780800161012dc480b2080005923e830810e08008ad1ed50c803c0804be9031b3c802c0808ad70007ac80040804cf10326948038786c140004401a84005008003010983a48072ce5a0000de94879c00e411e13c01540800c2f0066fc80500825009000b44833ca8dd9c00d6080009d0809108006c48a7400445cba9c003ca43744000a08065ff002eb0810e06fc9c00062e38480038080b839000cf8823428dd70001c3421f80012080055702394c801ec562c800080800a3d3348888016189264012c08514c100003c800e,
  0x80afcf00025c8004020c940062051ef000a2083712d0000c482400800925615d54808211c56801e60805deb001794807408031990889b480900302e4003a080006503a800809c1c39f800d4135a6000160800ce306f7a4800808024cb0009748040b7c7d400aa4b6fb0012a080325901ba14809c0811509001b84804a0808021000c10809c0e5d480090080041b00a47880e808039af00cb58805008006d9008fc8801c08007eb03c0308024046ff80020afb42800a20c842c00ee06961803ce83955400580809d3100ab24801e0800097064a40806208009e384a3648258081b86500026c81620800ceb001378801208002e30096a4800a1123b0005627130400240801b550090dc803007319c000a02329800600800805005f58804a0800dd50141ac801c3a7dfc00129889f8002a080349d05265c8030080090789b35c8042080090500270081e65421e40072,
  0x8019991406f8803608117d1000574800a080082714cc28803c08005951c7f1080a202f394001e08005d10035d0801e085d22f00027c801a04948000040800dd3020d18804ed9050c011008013d90041fc83fc3f71e402d6080009701aba8801c08001a30103e0805a081239d00045c806008062830114fc80420800419007ff88020080139f006ef880100803437038aa8803c0d40700006080c7c000e08010c90122988016374844003c08000c5022f74801e08004c13985c880540803bc300a9e0802401f068005008013bb00db888022080183b014d9c8060080010f02f904802008009ad3c70f480b2080bb0002a5d534c0012d9933800121940dc0122080164f0295f0802e10434c0062081d49b00025080de08000c70270f480c681464800961dc594003a067bd8002a01cd1c003c080a061000e6480ba3ec50800180345d80078552a980006086b7770000248050,
  0x805df100ec548018084d38d0000f48012080023b3542008070080001718cc60807e08006a3094aac80260802cb70019b880d619830c02a8080011b0d594c802e08078d900f18080d2080052903633c801a0800779011638806407b8a0000e080a2790006748066085fa6d000028813e08994090000c482d4110afc012e01d0c800308bffb8003a0a58ac002c080a561000d04801e08012410013f0806a069564004e197a60000c221e38000208032cb00065c807e180098000c02bcf000340c9dc801340800c5b0bf72080ee04c8fc02663f7e980082080064756bd34802a04ba2000061fe12c00545e3adc0054095784011c0808f5900e6248034080010700fa74800601c27800360965cd900000c808608181510009e081563ffcdc00be0803929001f688036080006508001c9039c6d00c2080115f0354e880480ea998003403c930005c08071f500348881f8,
  0xcdf880006a4aa51c00143555f4005814e80c001a8d7f60003cd53f2800240be220004208115e7001cac8018aa7d4c003a0358f8006c08000472dfd2080361a9bbc00d23014d0006008015250f31b08096d0d43c010834bc2401581adc640252080af7f00c28080300803229000be0811808000fb70161081ca07298c00460800fa3212850803805bbe0018c0803079001ce88004065640004401c43800d85a9638007c08003731e3630800c06b958003008204490000d8804e080010100fe4c800e08001250b3c2080c4080c9cb0009d88020807278000c084153100010080108f62e00186080050b05454c810808021a1067bfc807e044b3805003ce588002208034c9021384807e462918002c08000a7080051703b0910042080181300a924809a080815f000a988014067a50004008015c11bb130802ca0af680012,
  0x8017b30c09848026061e100042081631f000844806a02074800125b42d4005021b83c001c0818197001284808608006fd002f50804608022a301ebc480d80802851004ca4800e0801337019108802e08004430132cc81fe080092f003fc0806e08045d90026fc80f00864a3500017c836a0801e49114510800e04025c00100805419001b3c803c08012c1028fa48042080012508001a501033901ee06a53400180800d872d85cc804c2dbc640008080f65b00112c8010081e62b000bdc806e49fb98004c087750000e080022d08004930103f500acb160fc00082b3894006a190ea80006022d94002a041f580008033928001205683c00248d4a44001e08411c1000040807c0802f270007c8800e08009a3001bec865e07b9900048022320004208001a305b91480aaabdee8014e0800b57005304808c14c57c004c019974001208011ab0021a88032080da230001c4805a,
  0xa6d2e000bc0a49bbf000008800c08161d7000230800c080c047005b48801e08010730042648030080029301129c800c12e5340006554de8001808344050003588042083210d0003ec80dc96cad401b21d322801500804243001b38808e08008c30a1e8c82763a8cc002880939d4b000030800e08023a709d4e4808e080675100d5d8802605f47c00120d71b8000408007cd40f2008026080903b00688c80ac17103c00c60c5070006214300c0028080581500102c80140800a992419cc800c0803b9b01937c801e0aa240006c08048e503fd18802a163dec0016bd67c8006c08000fb023f70801a09e53c006608005d101081080301a7a1000ac08009fd004b78802a080243d04b6848056081258d0028b880c008003cb003e08819e86f6bc036c080002f05f1f4825c72d7dc0042019ed8000c0801a6b0821108002202c9c000404695c00021223200022,
  0x8000d308006fd01e84100e601dfe4001208000590c1250801c0801acf0b19a8806808099f100a8c881364b5fc40102080029300ee98828a0802fdd03311c81b00e2dd4022e153808003c0df7f0001e0998e45000014800a463d40002a080bab50064bc80425a8b9800241ddde0004e0801145026b4480d816a67c002a10000132eab80802c03e9f8009a080071f004a64806819e2d400a608002830229c880020808c170001f4802a0808f1d003c80803a74492400a8059a3c000e0afee00064801be802cc0817fdd0023c08006080289f00142c80102b032c059a02e9e000a808000a30212d0801a09230c00343808ec005a080034706d7408026081dd050001dc8046037698003e080310908cc44800a0800b2d001ba880960800377007ddc800e0800e3b002750803ab27bbc000c684ec4001ab37e500030865cd000460a9a75b00000c80a2,
  0x6117d800a8080044f457c98823c1000011c5bf0080e403cc5800640800c2f00447080020881c2900010c801608033ad043140801e08028f70071dc80ba08007bb43dcd0800c044508000805ea380012038444002808174290000cc8090ce615400f2b63f900040080ebb1000150801a0801ee3126ba4808232236800500cadd8009a08008e900bc948078093773d00000c800e16e508001c080005902f760800c0934fad000018806008000ef0bdca8804208018070e4dd481d00800257439c7c80227040a000623f2fb4009a032598001842cac8000e0800a9f00ac84807e08066d10027a0867e08061910066bc804608006df00e4488014080732b00055080280802e850005a0802a176c3400028d5048002202142c002c019d2c005a080465d001dc8803a13df1c004e022e78000623e8b40006080264b0019508012080d0ff000e3480200801ff3118c1c8016,
  0x8021f50070d0800c07cd38006408002ab0d0290803e96370400220800a1f006ab0803208096a10003c480ae09f490000a7edf8c0012080263b001e788030080b3ed00b8c8809608008bf0042b4805a1d827801b89f57f800188d67e8004c01b840002008000b507e40080180801fff0012b0808a0800137084b8c80644ac3ac00560b1488000a0800a7b00de9c80547608fc002a25fa8800808b271800060803d3f000afc801e080007f0e22108036080020b007a5c8070019d7c004402d7cc004e080001312278084e6080044f01505c806a0804e790270608030080312705bc8080680445300046080028d01d6048042113d60001a4eba6400300c9756f0000048058080077300f12c8122982fd80004085cb0001a0801d3900733c801e3af160000408052270002b8800e0808d230010ac809c99623c02a60264880064063ff000b4,
  0x1088b8006e29daf4001e08025f9000e20809c43f258000a098f12100000c80a20802cb704e7508044080049306e788800c0802ff50073f0801e080bc830004c4802a08079cd00116080480aadd0000620902c012c08001c908003cb01183d01b00839cc0006078200004608016550274748006099df800b0080011501443880e808000df080026b01684900020c1d31100000480289fe1fc0054160f5c005a08024bb006618808408029f3005280820017888000a8879f10022e082665d0000f4803408005f301faf4803c091c9ff00003c80f80c90640048080074f04a18c80e408059ed001ae4800a08036610009a8800c08006ad2e2480806608001bb37a90480300801eef0021fc8008082192f0000bc806408064010006b4801a53ccd801665cae4c00d408017e900aabc800419b62400180801381000ccc806208016390367b8810e0292340022080cd63000918829408002c505445081d40803ec301e13881ac,
  0x8021a1001950805c0800ae5051a2880d8083e45f00006882801ec16801ee080b1dd002c6c800610de000052080017f0bf61c8050080175d09fd94804e0802fb3012a60804206d634004008028c1051ccc80720800af100e86880146d0a900028688a400006080047f00aa048018094894300000c807408175a30000ec804002fd9c00aa032dc80048080166d0041d8805e080549d01202480cc39360c007808018a70009b480061b0b2803d40803a1f03d9c081c80800b51726e30818008007eb0030b0800a080008b0800265068a6d000605ce50000e08032b70034848016081e8ad00034880440bb9c00022080a6cd00134480083f69d400be0548d0003208166af001acc802208010af0015d880ae0af6d40066279de0011c080b1410002188006d11064000c16d11c000608008537b4d98802e55e804023a0803b9b005628808a080001f3c1ac480c60560b8037e08001010800611027265008a,
  0x80772100acc480a208022bd07a140803a080340f0116dc8012080019915a06880320810d1b00017c800c0800aed026b848028743d5400148ce88c006a08003e500cf60800e2ce1840010db48b4000c56ff7c001e058e3000200800283080038f0057b1007008038d700a3508018080368b040200804208008ad0f02c4802c083440f00075480103fa3d4004e106db80020080f8b70013e882100801e2b07539881ce0be39c009c0828ec70001cc801c601b3c0084c6698400728edc10000602691c0020080015d01249c80d008003c74383fc802008041bd00267480280800151080018508847d006c08000ef080010d16202500200802089004afc80340801db3039804801a44746000480801f51000dd080160803a2b000da480081e92fc00700802eb10023c4808a0811167000420807e08014450041c4824603b088007a080618b00103c800c08047cb00bf8480300305b400600ba85c00420803533001bc8804c,
  0x8018550205a4801e08009716e6df0804a0ef97400640196ec0050081bfe5000dcc800a080ce4d000ba080620ae1b40052054a08006c2b3fe000260811135000acc801e0800e3b00dc5880520827a5700012c8144409d64006008000470350ac8032308d38001208002c502aa64803c080b587007b4c81b403c39c02f45c243403ce02204000049c5ef800180806e1501ee2880200800edb59fc48800664c6fc003c031a9c000408039a70356648014037864001e0828715000158807c0ffa2000c80aec100070080f67f005550801408000a35d1678808a5d7acc002a14f6e0004008c5b63000060803808000290beeb0819ed41ea4004010da840014aa677c000408012af0046d4803809620d900002c829a132ee00010021840043a0dc6fc001c0800dab04caf480320f72b0001602e97400c64ab668007a,
  0x8002c5012e44814a2fb958017a08002f90054d48234044e3c040c204ef4002a08013df030fc0802a0801c8d00687c802a0914e8001230a8e400120801c4f006bd080a8300d800032081ace10006448028080038b011484801801c65c008c086f5c00069163e8000603143c001008000f11fbef480a20800f0700a6f8806e080202900c124801008007eb20db64805a0858e9b000228802c0800d21093e0081688e2c70000a080025f29bf74802a0802d430006a880360a7ac6100000c806e080013308001eb058b81006001ef4000100d8ea0000e080650b005b9c800408003fd0075b4803c165144004a1f5ad00034080017f00d428800e026834009c080877f000a9480c63e5ec8012a0804fb70073148320080b9510002e4844e080041902161880b0080010d080018503c549004c080013d025b0080320803119005bac802e0810639001a40802a0802ed3002cf4800205faf8003a15cd8c0024,
  0x82535700030c8036083196d0006f0800886f32000601384a0003c0e0138003c080010f05b550801008008511057b080320c8b84005408012fd009d3c800c0801e4d00952480be081259f0000f0803008008dd009bd08024080383504ac28803008004eb005cb880080801b2500a618807009c97cb0000188032066ed4000c5fb154007c2290ec002a0801fa514d1b08020287630006c080096b012548801201f6c40054085525b00003486181a2b4402fa025d9800220838d9d000354804229c76000360805897008c7c800c2d5c94000c0454bc00120814bb70001e0800c69211800780800115080015d0a4419000235c93c00d6080024b1936988018090ca8000c1ae9e00006080013301efb4804e080438b0003d88014080041b068e90800a08008c32dfef480200806ebf000c44803408017a5005694801220b2f0000825c2a0002e080037101aed4801e0943f150000188056,
  0x17ca90000212997c0016029520001208a02a700003c802c06ef8400400819ecb0002dc800c080325d011814800253ac5800e408169b100140080460800be9015c0c80b60a82a802140359a0006c11fb08000668b854001a020d5800302345480012080030502a404806c08006230f5cb486820b53c8002476e1200008936bf0000c081db61000898801e08030fb0028dc80ea08000f108001c9166fb900580800fe90186d8807808d372d000048803c042ed000120801ddb13b03c8044080094f2c038c80400800133062634802a081c1bd000090801a1196bc001e081fccd000e6080120803af304ca74800ad7ba58005c0806b5f001db0801c0a9188008601dc8c00463f41a0008c0805bf10032188046080715d001944803008000971b70ec80900828c3d0009fc83f22ec7980046089441d000024845008003df154bb48006b62b60001a08006d30033f48028,
  0x80009725fc10802a026adc001c08006b9013e0c803201cfc00046081ef0d0001a480660800bb901f84880240802275047160800e02ac64006408008bd00d2fc800208e948027408034130035d0811008003fbadda1082ee78fee40054081dbbd000f34828e0447d00006501c8c00360801d5d0079d8800a081090300084c80120801039007620802688372400882a062400420800dff18ab00801e080003d0673a48030080179b004464800648d96800ea08003470dadb48002080059380db808034080023908004450095e9000808027530048f8800a08006bb109794802a08048f7001ce080120800e6b0bf00480500800e3b038fa48022080069d0036a880a41138d000280a9500007e08005c900e364800e02b5380052b4fbf4000c0800175645d74855808004190f963c804e080076100d9e080020971fdf000014803c136384000a080048101a130808c856768000c93826000702bbe400018,
  0xa2c21300000c80740802443002344802408010e70519dc82e86e851c004608855b9000030801207ba8c0056080051701826080100800985007e00807e2f15ac001e08002ef035fe8802a08002810baeac800c080010d255a8c801ab7545800166919bc00620717280046076e6c00bc0800b4700d89480101761fc001e591738001808002952169188048080040f00e268803001b5880014081df8100065080220edc3c0038080e56d001f34800a08007090098e88072ba9f9c002608010c9024bf8807008088fd00b178808408005fbd0f170803612f0240048187d4c000c035d9c00120872a3900016880a40d18700010080132701167080080a490003e4080a3a5000a4880ea70805c03520814093000240801808000531e44d0800801978000340805e31002478805c12b860002e0ec0f4001ebe7f5800080801931001df880460800d8d3059dc803e,
  0x4bc2ac0002974de800780800d13001b588004203970002606710c00880eb1340072036030010e4dbddc00243d9d64003e2bb01000040806a93003e888026030eec00340594cc026a0801d7d03c360835433ff48001a08000432c3a44801e08005fb002c38808e0488940020531ab40030107144001e0801e6d00c2308024189838016c080002507be1081381cec000018043410000e01a00c007e0804a8f00036880600891571000058804008025bd0010f880380801dd70d0888802409e5c0004e080025916a95c800a080220f001230802a08032150007bc808c08002a101453c803a080040700f150803608005f30cfccc801e0edca80002081e26f000b4480220856fed0000c0803e03bbb4002a0942b0004602e50c003e08022b70026188432080121d00ac0c818c080cdbb00070c8010080c6cd003c3c80680941440040,
  0x49170000608049df029e8c8066040488006209fde4006608000df026f38805214013c000e0804fa50017f8802e220a640054080095f003b1c801a08006fb01c150804c0bfa1800260c7ba4004616bf6000ba0847adf0003e4804408263a10000a4808eb087e8001a08002e30755bc805e08002814044d880262eca24003a080026908509880366f4fbc004e08175330004508008080004907ae4081080809805003910802e083c0dd0001a480ae0804be300220880600a345800680800e8f0041f880f40800805bd2e80827808001a5080058f018a1103401e141000080805b1f000a00801608052810070d480b40800d8b005a9c80386c11540016acd910003608001c105dfb4801a08004fd05fd70802226b5cc00861c41a0008403617801f82f138800120802c2f00511c805aaf2230001c803298000232238400948b7d9c00122a02b8001e,
  0x32e4000100d1a6000080804bf7020dd0804cae3bb8007e08010f3211524801808ca9c008ac81078004e0800b51026f3480840a31ac003214b19000780800c9d342a4080a808008a53d5c70800c08320830000f8804c081885f0000c080920800a7b03119c80c408001f3008304804e080002908000890575e90056080120d000d6480240801b470bf194805a260390002a0810e4d00266c805a089795700005881780800d852d8c88837208015b50041dc80840800d790011dc800208014590255b8801e08042550005fc8012031868007e080a8d70013f48082080e4e90001f8805699b06c013c0a6644008c0800685057c4c80040bda2c002c7f45e4001eb6ca7000280800593016320802a08099ad0007bc80c6080001708000610cc30100540870a8012c0803ba501980080260806c770089bc800c08002f501238c806c1023a40034080002b487ddc832c08008e10053ec82fe3a6a88001401996000b8,
  0x93dd8500000c802c09a2bc00180815e0b000bfc80060800955055678802e0805507009684801a080803f002eb881200803f5903cc38819008006c5055e78800e08008db0032fc830a0800fb50b92f8805408009eb0a7eb0816e0800511003d2c80a20dc1d0007a0ea6d40028080002b08000890c3e1d009620c040001e0801ae3006dd4807208068630004e080020901b4f00001480540802f570018a48022080082142c2708038413e400024080832100935880300de998001008000a703d9088026ba2efc000a08000f108003fb015169007408004450495b080061a5d14006a0872d00026954d0c00060ecfd800d220511400d0081c5d100009c8020108a3c03a8080b2a90002e480ee0803d1900085880480808563005208812c046e60018e08001330bf0d4820808009e30cc7bc802a08005150a19a080200801025003ee0801e7c1a2c000c06c874004053679c00680c2084005a0d55080084,
  0x80014b0753308006447e1c001a080031d080032b026fb1000408017330dfa8883060800e1d1ac7fc807e03ccc0008408000c5075af88062656f74000408016970c153c80620808003001928809a02be84032a0803c0d033120800809e290018408000491141f880a20800e270c3ffc802408008ef18e694805c08143210002448012080422f000560801808083dd001a5080a00837d2700009080084527200048629ed00012080082900556480400c5214002c080009708004810563fd00060800a1307850880302cc52800120807c69003674803a081a2f300039080320802f290696dc8004080166f00da04851e0f9bf800c03a1488004c031290000c0800355006b2880066d39ec0036080a535000540809804133000b80800dab1d8fe08072076efc019808029050012fc80080808cad0001ac801e04a0c000c4caf15800682abaf8005e080080f65916c8026049de000660819b2f00220c8034,
  0xbceeaf00000481240819c3d0001a480fc07ef6c0006abed1800180a6ff8001e0804a2303ca2c8024025cd40014689e24000a0801b250261a8800c0e32b000621c089400101b6654001a0804a5d013678805a6cdc0c002a01bb50006a0808be10002dc801e0805afb01a160808cbff12800180eaae80226097fbc00563ede2000b4618e78001e080107b001a6cc010061f8c0038080ecc900062c805a067d1800a00801bc5000f788078081604f00214880900800dff48f2e8806c0800761010050801408069430042e8806c2b313003a2066db40126025480006c035948000a08000a74d526c804802febc00060ae3a80008080026b104888804c080c4eb002af0820c08001b1066e7880cc0801181001de081321027ac001862b324002e08031db017310802cd31848000a4083840038909cec0022,
  0x80bc1d008aa88024266be0001e01f014001a257c9000040908355000018801e05a33c00ba01f7e8000e0787340004084757f000054804208001e72b2b7080aa645374002e080001708000b55f4061002a0556ec0032086c6af0000b8803c08d110009c080c9bf000538850279476c0012080017508006cd00abf1003c4420f800420800059080035b0709bd003c06e4e400060800dcd2584b084401ad6d0015608016eb0080d4800408002a50d3cbc8018080857b001974800203f188000c0e9170000c08034c9008b48803c080bb910001c0805a317e0c000a080fa5b0001c8801808053ab016038803808009892f95e880d0756af800300802a1d07ed3880360805efd0008dc800602b02000089a8b90002a10f48c001c088042f00005480d2407ca0001a76eefc005a024f980172022df4001e02a8e803f2203c7402c20da0700026,
  0x6dae5000308f16f0019e08012df0058ec80120803805001c50803201cc6c0030047e64007c08000bf08000d3098d9d0080042fac01366997f8048e030d940016080006b08000c10261610036080065b63f7bc8032bb26b0003a039f0c00380811f8700221c801674dd8000620802c1706eaa480be05454000600801e2f003a80802c019da800180812dbb001358804216fbc4006a081888d0002a0801489ce58006c080a0db001760801002fb800038a4d65000429320ec01020215d80306384fa403e408027c10006c480220813265000210806c080ca8d0010688108208ab80030aa41980024085fad3000120801e0800e2100270c80187e9da4004232ed70000e200494003408001a515933c805481003c003c0b775c000c0801cb504d634807a0800377006740800c0802e570026a8801c0540f000200a65e230000108004,
  0x870d7700009883042ac7e000660805b01009f6c803c0afe54000208429770001288004080552b000570800608010b12cd6b48080080f04f001ef4803a09489000203ab610003008000c10176b0801e193a0c00961009280016d218cc000212eac8002208099310018cc80609f79d40032037bd000be0801acf00a13480fe086a8d7000038801826eb58016008038ff004fc881b808003fb0187a88022080b7ef0002dc80ae09947d90000188024080097700dd70812c0806cb30008b880240320700014027b9800460800af339be1480800800b891773c4819c080035f0bfdfc82300ebcf40058051c3c0050080aca900470c8006080224b0d9958805e08006cd008f4c808c0696bc012c087d93500004480247cfe7c010e0a562801c20807aa100236c80360804e37000e088052080012503c5ac80061b4f6800302e5138009c370da000740800e09048a588034,
  0x803229000c2880de1081b400460800d1f031a10802c08002f9004bf8804615ed6c00261df980003008006070069a0802a080004909f6748042080ce930010d88010082a673000d0880320800af1001f1c803c5415c400180fe71c013608015430efbb0803e0804955000d0c800c080269b0eaf048058045bdc00303daa8400ba0785b802c408024bb02c49082dc020da800140d19f00036080041900694c8052080045dbe3f208008081a32d0002508006085e5c002e08001330800185097159002631911400520800047080011b070ff90002d9d6fc003408192470021b480440a1ee4011a03b57000600836359000050803cdbea980004095cd00008080040710d14081c0080163331254080620e0cfc001608003df4b5af0804a0802a730b9a748018080db310030f481e4080024b338c3481e808018b9012aac803a34d4000006085e7d700018c800602bf98005c3bb4300204,
  0xc7a91c01a008767f3000074806608596e300028080043c154800185a8328002c08006cd0152f0800a08003f101428c80206a603c004204125800341825b000120802e1903a58480021becc8002e0204fc0036080146f020f40800c2bf7e800120793a40006029f28012e080fe41000adc801614e9b000a81618e0002cc9c83801ae080036d15a86c80e0081173b0021ec827a3819d801169a2a540148284acc0036080052f00a530802a080008b08000a70b3dcd002408b771300003c800208084f1004670808408030710012f8810212efb4011e080092b007098809206553400185dcaac00280270840048080398b0006548008080023347690c8004077a84002611bf70001e02c2cc009a080029302c5e080ea076a9401b00801b7301a0f481ce030f300456082af9500024c801e0801795000c188032080136d000b8c8006,
  0x801b6500fc6c801208020ed02119880ae080020b022dc480080803577000a64802a0e352803ca05859c01020800f4d001fe0800e0803109000d6c803c167b6c003a080024b013fc8805c09303f7000020803c3b9d88002208058ff000c54801a080696b001fd08010034ad0006201c31c0066080092b007580801e0800b5102059483640814fe7000aec8074079ef40046080ff7f0016c881340da72000e2848214028e08020a1043ec080060810e470010d48014026894003602b4600030080229f08c140809a0800c7721c05480320802351000bd8802e0fa17c000c0806faf0007d48056080664d006e0880220802ddf0105e4801269ea6000268f7f7c00840800dc7002bac815c0802cff002aa4816e0800cbb1062e8803c080002b08003cb1819c10054c202e801f80819e2300053881b6080328d00067c80348494a4006628fa8800503555f8003a080a23100018c805a0803fbf002640805a,
  0x135558010810006bb017da8870e08245e1000084800e11af20000c08002a5080038f008f49000a08010a30c4554808408084830003e480620282f800b405e9c0000c537a1800580800ae704111880080ab958005439c2c0000608044290025ac80241577a4003c08073e5000bec800608055b7000fc8803620d22c00b808030a3000c84800e080038b2bfe10801608002dd047cc48006080120d01d628800808042910045c8802e9a10040018076f74007a3aba880004080006704026080606307e000301b780000e6090340900004481fe19e248012608003c70062bc815c07d21c0036240128001008013d503fc78810e08003b90547a4806208060e90010e8839c080041b003b50800a987ffc000c0801b25035394807e04d7d800320804771000c1c8046082b4390001688012529d94002a66300000300803c53001320801e06f654000e0800aab0592a88076,
  0x5903f4009001f05c0144cd27bc0020084e0c002e08002ef060978800e08032f300ddec800409165c000208009490a11d0800a08013c3005c9480201a8d14003c080f25f0015d4801e76391800100bb12800060800c11003bac804a01ac6800060800e1d009034801802149c00a60801241015a2080c6037b0c015207fd5000b80854400560c66b00013e0800a7f00290c80340800e17353f04801e30a7a0003e3bab44003c052964001e056ab0003a08116fb0004ec800e149b6000765d3114006e0b4228d00000880d015f798003c08001993573c080086a5a1000180804459000800801608007db003ccc804e08003b9059e688030026fe8002c02578000180777500040043ef0002a2666ac004a01d5a8001001d328001a0564dc0030cebc1c00a25582500004,
  0x800985027fd0806408000b33fae18804e059094008a08000e501ed9880680801b550317c8802e08003ad32a03c800e08026b30017b0802e0800a39001dc480320800047056950802a082701d0000f4804e0a4420007808005fb1761508004080189d00148880bc08055f30002908012c5de9c008a080da7d000788803682a85400ba08021c1053b18811e080fda9000abc8108086c2530001d484460a27400172080015d00b2a4803ec73820001c0800925062dd8801208004cf0763a4800c065304026a08015910edaf8800c0805399000900804e080a1ed0013ec8008035dc4002a080010f2a62008018029cb00006091de7d00001480ea01b65000244ad9b8004e0801c8d0010848034080040f00fdd4801e10002e309ee08806e08af34009408004d500f1bc8014254e240006947bd0002e080051b71442c8302a0573002c80800d3f01434080aa069484008a08082070013d88036080042700e57c8028,
  0x930a44007808000e51cce9c80c8080015d0800161130cf50016080007f07baf8801ec9018c00c68433c00044408f38002a080606500d174801c08038c90278f480200809f0500026c800ca42bdc000a0800aed21a2c080740800b65085b68805208033a10004ec8080080091d034d9c800a080183505ca608006080d603003594800e08f0f800101624c800ba08007f7009e3482948f693400e0b5d51c02ca0b10e1d0000088252d9da94003a08000d3015f908020082ca910002f0804e0920139000014803a080e48f0001808050080150506c5e0802a8f1574001c0a3d35300000c8018221e140020080094d0112cc8040174384001803164400140b8f5400580891ab700003c802c0264f40022080074b002ac0830613bccc00c60800827008e0880c2081cba7000f34803a4f2150005c0801115003a18802e0801777029f0480ea0b5218003c0800305cc4dd08054080016f40240882cc,
  0x4275c006608004b12806b081b801988002d60801b4f020c8c827c71c96c01800806989000854804605259000c005faf0002c01bcb8009a0816cc002c142c1c000a402648000808020a103cd488052d26d8c002608000f101010880220802db301425c803c09ec3400781a327400381cd054000ad6d50800629503ec00100800f25001e0c802403cec4001e0801c8d0021c08012080076d004c14801802baf4003ca31a0c003c65f85c002a0801fff0097f880060801bd700099c803c080ef9f00021c805408161a10007ec80120809bb700af98806c080020b08003e50160810032080abbb0008d4802a08062d7009fb880e40800101029900815646c69406d20804b3102033080285db5e0000608008e100651c802408000ef08002ab08d325000c08002092349cc80240803a1f02ef4480541a901c0012c5ec20000e0812077001c9c806a022470001e,
  0x9f6840080081708f000334801802b06400102aeb44000c08001f704a8a4802a7498b0001408000c7014e2880060803fad0023b48058080035b1a6cf48002080038b61a7888052080de6d000f6c801a082494d000110801008000fb234f30801a0804a890018ec801c08023270c8994802a08001df0964b080360800d4f732e1c802408002e39ff6b4806e08001cd08004c7022c4100126dc00c00ca080d7a70053e880c20803b59003424810e080031300600880420801247021dcc834008000c5080034702af3d02580800c770021cc83800c498400040619bc000219266800a00808189009138801a2a19e40004170574000ea17f50001e0804f090006dc80160806917010e78802acbd1a40006080eaeb0003d880025a41b4000c0e596400160803ea1009c00808008001e71f8d00804e20600c003c081ffff0000dc80760805c2901e900800e08000470800071bc6ef5001608824f30001088014631bd000580724e00012,
  0x63fdd0000c5d13b8022e08056710002e482020802777001c688032080024b01de54802808328c005a5867100062048884003a0804efb000528802a08041e7010134806008104a100051c805a080016f621bd080ce79b9bc00a808002d701060480e20813c69000a80808c0801a03079aa88036a3ff94003a080d72700034880660abe94001e5d9180002a080049d00b3f4801a08000652b0ef8804008055c90002e88024623e50009e0a1ddc017439d5dc015602b2e0010e03e174035423956c002206d368003e2f0044001c08006550325ec80a20800133080022307cce1008c080763f00066880521e431400d2080006b5f8500802603113c00fc0800427301c3480160a37700006738b4c00547c26b40012bfb488001e03bc640014051bd4003a034da0003c08009ebcfd668802635222c002a5d5cc8008e,
  0x801a2d04126c8036afb3b8001c08000c708000ef014b8100080d205000220891187000024800608009d9027420817c086368900002880480801271038858832808039b301024881086be398009008027350627d880ea080021d03a62c81500800b2900a11c820a0c8550006808009eb0064c080180802f510013d080220514bc0074080a45900070c804608008710a6458800e23e954000c08307c70005248148080122339378c804421451c0040083a63f000144802c08007090048f4806608007eb1b4a6880360807a2300083c80ee023760004201e1ec020403608400260814e130003f8807841d98800b408194990000b081600803095002b50801a06598c003c03c5b40054068fb40072055448005408015f7257110801c08001d343fa58813a080ae6b00268c8238080003508000ad93fc3d000836f4fc000408133f700108c808a0806f17005748805a083e7400300830d7f0000b4802c082a0c0006,
  0x804df900308c8016080215b05802080b408013190684488030037f08011a08007db02d654801447af04001c080189d00c3fc801a08020e3013850800408078a1019968808c08e3eaf000010833608000b508006b901d1dd00de08062db0030588006032cd40052080089b07e798801801c03800ba109c44004e62c4180014080810d004a3080160802f270005dc803610ef48001e080106950d56480ba356ad8004808001a301d9b8801e0583bc0008081167d000fdc80341650cc007a08010790013f08036566a5c004632b1b800420805117028fec803c0800869004e9c8044717ff4003a080684b001680847618278c00be08027e302ebd8803c0694e000c67544dc002a4ef6c0000808e265500005080580802acd000900806608007790032dc804a0808fd500656081667803cc002a08001c181018080d894eb7000a40336b8009c0dddb00012080094f36d8a48084,
  0x82265d000f84805c0800dfd07075c80b40802b97011c6c800a0802e190170b8802408000f1080076d00fff1001e06e94c023029d9ac0106475878002008000e908002830823a9006c080fc950001d080100800c310e22908006086801700009c807427c16c006613ab30034e081a8a500013c806064ad14003a1da30000307d5e60001e08007e11641e4811c085cb0f0000a48022788328009008038530005e88140080fcfb001088800604b83c0010080292108b2848042080061f0fb928806c08005e7040bc0826c02cc480018080a49b0035f8801c080080f41a78080902a59a0008c3afbf80024080296f01f9008004080007f055458c0360801f7b0065ac80843c065402781e7eac026e080043f2e7028803808001a502d028807c0b4090004a080017f00d9c4803c35a13c0114080063d00ab64801e08007e1128de080580404100008080006b06946080180de910006a080015105ee0c8008,
  0xa1e278012c08248d1000720822e4ab80c009e0800f43065f988078080040700a808809001b6580024a893d0001008037f300507080140802629005888806405e86000060800425016cec80864d18d800060809d0100d19c8046080085d1e6810803e081182100043c808a08037c9015c2080969dc4fc00120802be7000fd0810e0af90c007e080e2f30003c8805a1e5914002203ce40009c0be4b80090103a28015e1178a4030402e2fc0260100006120485c801808013491b3e84800a08004c100a4a0800601f2cc0032045e90003c080127d01aa58815604dddc000403eff400325d58a000220800c950075fc8042080204d00cb88801808002cf2df6a8805408df0000124299240026080a11b0003b0805e08417a700018c803c0800d2d23d4a4809808007cd00740c815010000070800125935d6500b2081b3ef000108815801d6a8000a08005a70474e4803c,
  0x80043f55d67c8006abd5a80008219fe800300b3e4801980800f59451df8834c08002bd0184b0827608a201f0000248132080002908000830f8101002c1517c8008e080077938bcd4800e12847000542dc628001e080e09f005bb48088432504001a0f1fa8001e0800761010b5c801008005d500f564800e0802c0900169080f01c7dd00036089ec400240dc6e40010080017b035d548012080130700d4e8801e07122c0068030c1c001c08000b39e23d4825a080006103b200812c0809b35000d7881d4064000001202e45c003c01ad7c002208003d164c1a080780800607094f50802a043a04000e080dca9001e408052080096b005154804a0806c290019a8813c10f1d000e4080138b146c28832c057cb0003a0800e71029e2c805a08007c300d128800c080009522ecf0801e1a4744000c0801c8101308c802a0883c8004a0800d8113b40c802a08002b300b3608034,
  0x222a8005404a910000c07e3d8003c0801e95163c80801201b18c008602e910002e33d38c002a2272200044026438004808056750006b8800a0801025024324802a08004190800841003721006008010a3002d60802c08001c102fac8804c04dcd00036b61fcc007e08000c7358b4880840802ce1001e008090080089b003c608012082770700008480240811f3900051c800608013eb299ec8809c08005090e4cf08008083d7d50000e0802e1c72a40032091db1b00002080a83a62b0012c3cc308020eaacd2400f007e24c011c03653c030c080049d00c80c80d8b4db2c005e080238f068a0080120246e4000c08000bf080025f02058d00421062c00042081ae9d0018e480bc32617c0010101d2400aa08031ed02731080060866ca900019480760800125363c18801e0925a8b00000c803c111fcc0038080160f006634802e080004f080006104084901260c6b34003c,
  0x8017b9009f0c806e043df800a608001eb52ae5c804202acd800140a541000400859ce100003080bc986a68001008009fd127a58802a08012df16a724801408001610124e4805873dae4001a03aee800040808d0d0066f0821e080141b00544c81360800aab3c75a8849408029e9006ce0804e05bd9c007008000b3029afc8002035f60004c497c58000c08767bf00009080da086160900006480481009f4013c22ccec002a94bba0000c725b68001e751bcc005017dc14004608003fd0350a080561bd82c00de0945247000028801208053fb00b29c8034080b0cb00684c802a080050b0300a8804202b1940006019d280008035de800460800347283eb481349ace1402aa080b657008a30805662e6dc004061da2402960ddd5801500839a370002a8804e0805abb0047d4800a0800283019278805c169e500076080189b00324c80f6,
  0x381ff0006008006233a7730803008274150001b0802c0802831072cf882584a540800a0926bf8003c08002817ca190801e15bd0c006008000d308003e5030c9d001a0808fad0001a081f20803263001e2c8184080148d2187fc812e25d818003408005652314b08032080316703cdc4803a0807ed30002b880080c6c28001c0800ae50142b08020080007108000fb14ed31007c081c8c10008b8801e0801f91001014801a074978001c08131990006f0801a0802eeb00052c803a0803401009618810e7c820400ba7bd7280038177d780030d44c08013cc3bf70036c080010d080013905f479003c0800fb5097aa080920800de53cc454803cc8c83c00120810cd30011e0808e080fbc30005dc801402c45c001e063ce000462833a4000201ceb0002aacea1c00ba08002873f88d88084080048b0211c080060801231066284802408715810000ec80100802027019f1480140801b31090074802a080481d00b33080a6,
  0x800f431dc08880b0080319f0726e880420800f5900349c804c0802467008e44800e2ce2e0002408210350014c8800ca1d800001208004ff4f4b4c804022871400322a7318005a0215ec0010046bcc002c421054005a0942e8007e083145f0000648040080337900140480729beae800f2080955d00049c80ac0801615005f4c80300846a5900003c801805004c0014284374005a0800061067f1080822fb914005a080616f0059b880a405ad90000408000610800139073729000c0801fe100345080e6020cd401e0080006708000710302fd01302fee2401104b5bf4019e08009f500500880a8080327b0019e88064194190006632dce4003806890c002a090a00001c0390a8006c6176d0006843f2a000dc080026900d2a8800c08003d1088110802c2afed8002808015cd040e7880060801ca3001c2c8054081cb490011f4803209cb3250000108010,
  0x6be78001608a9cc001e08011a100216080600800199080028301b1210026330a9c0006060ea8000a08001070800281010ddd00620803e1d00097080168a090c00060898c80002080055d0174dc800c0b06540058081acad0000e4817a08061910208c880860800955021cf4800408005e7012edc801a0801393000dd08004030528002064ef38003415c000035403f1f8000ea7875c00360cff10002439333800b48dda20002a02e07c001e082cd000400daf10003c047fe8003008004a9424c388024080025f0071d0807286b68c02883200dc00200801867001f64807e0801d35135dc08034080094d013a8880020e44ac007e086a0030000b8800c0801b5500c4408064082a277000078803c138300005008022211064e080e40808c81000f58801008006470214688078080013d077748814603d9dc0066080c27d0003b080243cef480478,
  0x80085f071b5c806208015410011a8801608016450054b481c2117d680182080747b002d94812408006f126bac48036080079f00a290800e08000c50c316c800a0816ef10011a080560d588c000608059b102d57880300829a3d0000f8806a1744bc00443fec8401861b47e002c80800737013710806e04303c01320a96f000f408049b5035a78809e0a248400be08010c900c8d0800c22f578000e08016bd121abc807ccc8214007881a1f40006048b2800ba080aa4d00993c807ed1f628003e084c1c0024283aa40006208858001c0802ce90912908038501e20009008001c1017f80802407ed78002401ee9000a0099870019e080009708000a71bc505000c080063d1722e4847608002d71393d0806c268ce8008a29ea0c000418f2c4005c08001bb08003130160cd004608006110ec1788024080116300ab9080320289c4007208001f31188888030,
  0x4b162400704cc2b4001e08004810c9c48803e01ab3c001049b00c000c08001f3054e34802c08185f500014c81140338ec00480cdb55500000486de08015c100183880124d38f400600822dc30001dc800a21e0400024d72788005a081e33b0013ec803217f66000520992635000024801e34e6000048086d009000030801208090fd00020480124f3968000c08018070033f0800c01ac58002c08004cf0bf260802208004076421bc811a08004a3007f6880bc12cf10005808002e7731400803203b90c00464b3390003c01c81800120303b402007e64540036031958001c0394b0006c3b28d8027e0801d6906010c800a0819bb50002e8805408052270069c080ba0802975001fd480d41aaf2c000a080a141003750805c0811291001198802809cd980030080016101e078808608005030cbc5480a6081692d0004b0800ca41b28001e,
  0x8006ad0ca38c802a0582a8008a0801bbf19503c804e919188002a16ac4c0020080092b005a7480421116a000060801945004f6c810e0804e19000718802408029d70025308046080010d119acc8096080163d0296588026089b55700002c81380800dd3010edc81a808127a9000ccc816401b10c011808076690018248336a9e1f800c8110b2800061ed5a400220800bfb53692880027dbec4000608003ad00656880285d694800fc080243d043890802a0932ac0068080625f01541c806008025f7031bec80042e7724000e0b66877000008800608010690115c4809a08002d7008268808c080ae49001d30801c08003a9090b2880120803cdf000e1c84020801f750c9cf080260807ba900672480060810271003e9880280800ec3003e88802a337f5c00140804e9b00ca6c809408008411f7d9c801a08000bf06af308024080079f429b6880e408007eb29cf00803602fac40028322af400080803551006eb48030,
  0x801a930062e480100220740032096e60002a08208e7000d4c810008000d308001332f148d003801c814000a0803a15035808803c673ad000e40805cbf0007c886de08002510e76e481a4080003b08000d34424c5006e0800359215728803c080214f002b70800c07ceb800060809497000184800a0808f65001938809608025e10268148006080064d002c40807809b7f0005a03aaf4000e058400003618d76c002e0263e8000c0800a2100d0208008090df0004808009ad06a180800c080580f0139a880a20800b47007e4c804e080015108008f500aa69001e0800b2d001a84806601b380001808118270001f080280b3d00001a08045bb0366ac800608055c90017c0801808013910337d080101b8370004a08006cd00aedc80ba12dd3800160802d4d092d6c8174080055d02f76c8306a9ff08002c2fd01004bc0dedb800040806f8f0024f080480844f5d0001e0805008000b308000b5a760c1005a02a3dc0028,
  0x837db9000768800c0b31c00050079fa000600434e0003408025cd005658800808000e5404318801e0219bc001e0803c4f006ef080f40800679660b288146080068502696c801ebf0a40003c08684a10000288028080065b10d17880862e670c02342c24cc0052080078b04c4a080260427240018080f079002b1c8024081751300016c80046e10fc002607afa8057008019db0042f88016341a9c00060803347001590800c091f68006c0800b4701f2c0805408007f709aab8809e01eaac0114d4ac5c0010a0ea8c00e40828fb500015c80060800b29005c40805a2d435c005cc9ff2c00700800eb101b3e4800cb73204003c796074001e0800355008118806c16647000aa08009a3082edc8052d6ab68000e080015b0446a4801e1bd60000040805323020f888030080fc9b0045d8801e08006a30038f4801405047400b208037a300f0308056,
  0x800b036a685480304c371c004e080a207000b4080aa07ac240016080045d12edc080560800c0b1d8174804008001075b29b4803c0db2ac00202d281c015a080013902032880540800101129480801a0a26d400c6135a4001a808094130017108026080008308001af30c5b5005e1f3788001802c5f8005010b038003602272401860801163001a60815091268000103429600014082ba77000058800612d3c400ca5336280042021924004208b8f0004a080009d6a624480460b3910001e11dfcc001e2e6ed8004208000e50d8f3c802c08004c10141d4843e080263b09da6082020800d8100129c800c080bd590002948018080021d18282c801a3c06e000280804357019b90802a080009508001c91c6bfd00200804bcb00197c8028068ae4006008000c161a904803c080119b214b0c802a57cde0003c1def38030208018d90014cc803a08000712dd890800c,
  0x129854022e08003d107ff4080be0813c970000e48006080092f007308866e1c16bc004208007510098f880407543f8003c080047f9929a080060800b5701557c805c0816c390022ac80420800eb90075b8803408003e57b5250800c080041b01c8d8802608082450002bc80360ed5600036cb6fb40070250f4400140827b99000424801e08006c50adcf0800ad0dd9c00e008010bb2cdd248006080c9af000730800a053a8400440802fdd0028cc802808280ab0000e4802a046d70002a0a2270100000c802a085ac7d000108809c080911300069080020802e5b016c84801c2139b4002655464800ba64ced4012008008710065748058080187708e38c800c0801993020fc480801249cc0054080bb2d006c6481e615ebb800d60801f0d001ddc802609d840003a0800d2d175d7c804e08244f30003308398080309505bc008034080dd15003228800e080803f006ca480100804919002274803e0800287655ba08052,
  0x5c469c00146ab2cc00960810567004e50804220f11c0006087a5270000a080fa02f79c0020db9164000cd08dac000acb10c00056081a2310003d4812a080077902bec0823038a920007008000b321c000808049a90000048505180002035224000608001f308004a30120e90072080023926d1f4854c671d9400400803ed7003744805608030fd05924080581e1dd00018080006d08000df199fe1000c08011fb07afb880540e8920000c66d398003e08003474d7a7c801607ff20002408007d3029478800239b014000a3a5180003c02afd8000808002590239d8800a04bd5c008426dc3c006c2dd67400360b09b800260804ea1002f0c804c6e744400480ec5a4005a01c1100032080001f08dbe4805401de4c002e187248001e03ff0c00982b637c002a0804a890033888076051c9c0020,
  0x80017b00aea8806810000f1021e18800a080019908004d5012c55000e0819007001cd8801608014e702e9d480560807aa1002260803c0d0868002a08005930a7af480880847b070001ec80780804ee902d6e48066426eb801020804c0100261c807a0801273073e10805e02bf8c00c63f93a80048073b78001a0c6584005a080023316f9908082080006d080013707aae50086c19b40039c08021e50affa88060082b05d000098816267396c001663e2c800800dc748006608eed1b0000148052080215b046db88024c6a9e0001a3ac7a4001c085326300006c806c1872840032080042700d0e883820801c8101443c8036080397d008298801a439d14001e08009f5016f48802e0a4e2c001e080003b08000a3250501010239edfc00bc0d11dc008e08015f700784880780bf2c802d608049d3001aac8108612d2c001e7b73800038023db0001e080179b163e2c800a3f2940001e,
  0x80dda100773c801e5758d8001c080380b02d870800e01ec14000408b08c002c59d9d40094080008903609c804a09389800100801efd0300488066080138714964c8038021d0c00220f3018001a75d15c019c080365302cc04803e08001b100f350819008023ad129ff0800cd458d80092094c1b9000014801c04004400180802b330009fc83260800ad91db58080660a131c700001481e4029934008010a08c00ee080015b080082300be510018081d3c30001208050080024b2daac0802808141d9001fb08032485fec001e16c310002207cfd40014048c04008e0344b80026080305b000704800608005fb0477b08294021c98000ab4d4dc003608008adb7f4688084080048b003840800c08a2b7d00001880020836e65000074801c080092f70824c802a02557800a408003e500a5d083fc0294f8017808029a1000768803208061c900037c80400821e890013148006,
  0x8063eb000ea4800608004cf1a0cc0808e0823fd1000c548012080049d07ad00801203b1540048082ec1f00012c800e08007f71134d080420804ce700c314803a0800f4f003fa88084151e9000441f433801560e3a1c007203e5d800280aa7d80026080069d0036d4800a1181580048023dd800a8080139d13e2e880021ee32400220801349004a40801e0884b41000054811c081aa4100025c8208971de4005a08011270490688080085933900011881060362ac0114051e1c0402080010d010410804e080a2bb000d44804e0800cf70106f88014127cd0001e022ccc0018c93d240018081888d0002a48022080004f0800511073e31001403bcd8002a08055d90011ec80460802d7101f63880324d41c4006c0803307010744803a08021b5000d98802c08002090800649008781000a08003fb201fcc801a0800593002b48803611278c05da080025f0074888026050b7c00584bd4f4002c,
  0x33c8000100801c9901f3e0804e0801dc50e5284803008f8a400320801b91107200803404537800f203cae4022c095844004e137c40036c08000c1040d288158080254300357880b808000b5080023b0a7389000c080147100363080320805c77000a54803c080051b00988c80040804b770065648056080277f00d9608004041718001a0800d8d0095448060038c84000c0208f400460809c2b00b280806c132018008c086510016c080106900e3e881ca0802b4b002614802a0f4af0010201f8d4016008000610651548218080c509007bd480e8cd9a0400060801ebb005100800c0862699000258806608002e308002f50097d500422b4358001a18656c000a273db00042132edc00080801a1703e414805a08001f3080032b017bb900360801807002e6480340800397003e048090080614b003864814406bfdc00b6223360039c082112700008880961bae7400f0081cd2d00055481c8,
  0x80210d00c1b8868204718400ae0802405003978800c0804c0f0004b0808008001b155a890800c0801ce10211d880180b2ce2d000008802e08043af032eec80b62100e0007808009ad29e810800a0a35540006048570001a602ec4002408002570800305009ed500168c695800c608007370056f480b612a130001c31558800020801ca5025d5c8066187e580018080cc4d0004a8801e10c5c4000a1a059800722922e4014a073110003812acc0007204deb4015418182400aa080015d0300a083fc08186a3000788806a0eb0d400380816d170000ec80220800e8f001920800c0800be9141c48802a23e3d4007e0f358800fc080002906900080840802a55000eb88026080358f02b9e4801848fd24000408001cd01251c80986dcdec0004080007f08000b52b48450024081548b000384800e080069d002248803a08079cd0180e480b408009ef03b82c80d2024b2800ec,
  0x3795c0006534c180008019ad8000c0800443003e608018033530002808024a10eece0801e08003710f0e7c801e080016f3c63788002080b9ef006284801808015c00120ea910001083b5900020080444b01a9f0821a0cdfd400ba0801115006168863c0801a4d005190800808015b501f480800621cf4c003608007510427a8802204c14c0020080003d05b4ec80040800a1376bb048032345118004005cc280026080143b28af14803a01c60800d8080615500eb08816e210534002c02d934000608026590178b8804e08088d300047c8018053744002449f81c001e2bf648004008158ad0000a88050083e7d9000598802a08005d11e59bc80121ca80000c635708c001e0d6d08003408035770035d0806c08002ef0f589880c6080298700bba4802414b22400da0800fb345f5f0800c08002ab007df8807c01e7e000680841b850001f08114,
  0x1cfa000ac0df4b80024080000787a8c080300813b2b000ba0805c08000b507956880340800d813a0a408008080051505eab0806cd5b75802520805455004ffc80ba080028d010c4080220fd3ec00440800fd300238c80ac02f8d4006208000530800089257df903d208001e703777481ce03a6d8002808008bd134a48801e0bcebc00720805945001b18800e01fd2c0034088464000c07f434000608001cd08002830112810042080002f100006709a08d002c0804cf103089c800a083af00002080b72900a6cc801c6f6aec002a080001308000ad55b90100120800af102d5ac800c01f20c000ca6b39c0002081a7970003c8801c080094f005c10801e086c0f1000114804e05aac8004e080120d16d79c802a284cb801e83651380340080052f133f08800e2162bc004006e8a4001808050350179ac802a08000ef029238806208009d90862b48028080b76d00020480fc09369c00560800e710129808076,
  0x8005b30191e0804e098b54008e08022b703b8f880720842b770002ac804e01f9380128080074b1016688570080badd0022d8801c087a2cf0000c080060a068c0012080045504113080f208002e70c3a84800a0804adb021348806c0803373001d40800208003a1004a44804608000430f5d90806012273000cc0801d3913eb288008030d2800c00800e750eed98805a37925c004603aff800560801d5306b5e4804608036b90356108030080513502a810807a02a544002a080043f0c074880120801ad5003bec80300800209373b4480162a8e3800a80e0fe8009008001a3080025106cbb9002a06e5a400381a43d4030008000d378ddd48316271e18005405b5f000020384ac000a0804549002088804281cdec023c266da40048080bc41000404802e7316d0002008077e9000bf08024080045506e12880040831fbd0000608024060dc800ae0802b1300168c80300806343001734803e,
  0x26b000010080044500ba608044082d19d00006880480800b479f33f880600803f8b00066881c60dc0d401c20c3b2801d67f521401002dae24009601cb6000aa08000e5080044503e0bd006608001a307750080dc0861a6f000048815008061c901a778800203401c002208010c93dc32080060800649146784802a0800e3501380080320803ee1023774801202a96800120500ec000c352b0400666ffb90000a080050901faac80aa198e180106080285100a85480440803a030033c4849c080021d2a0aec8008161c14001e0801c27002030805a083383f000244800a507af80044365b600036278f74000a0fb0a002b4a7580800fa02d27c003808107fb0004c480400800e7d00f7d48024093cec700003c80021278b8003a061cec0026029258001608006fd700a94805a06d99800a20a34f400440b6ddc00162472300008,
  0x37d9d8001c080fd55000cc0800208011a5005f9c803070738c00101e579c011405877c008008006a300dc84800a07ea8001b804a3b003dc03e8c800a40805e4900335080640266b8004a13d264004808003f5022dbc805aa104500102d86a64001e0a11eeb00001080c008002c5024c708012080d873002d4c8022535e18001e0800a7b0bfc64800c0804f3f004374800608017230049988054086a1810000c080780802cb300d410806808005c900f08080480802e5b000eb080b86a5d8000b048c9200280031560017608022750007ac820e080006d0800185054b29000c08000290800067061e01004408001330dbb7880580808a5f001ed880b401b06000020ad534005e0800cb366df2080260800eb70021dc801615f768002c08177110000b0801e0be1b400340800167a5af14802a621ca800120800871012d2c802a080002f149fa0800c08055970094088096080018d0dd5ec800e,
  0x80f7d3000a7080243e1bd800dc5064f0007a064b7400d81f5e5c00f05dc0ec009c085f64100004c818a08018d9003360810801d910006008002ab03591080ea08001750fee2c8008055c94002208005d50082f88008289be8000a0801999000c2480300800083072e34802a0804109000b7080de04b81c003608005f30156488050081e77900036880660d280c001613107000261192ac00ac047844003e0a13daf00001080400800565019e90802c149fa801fe191e9c01c8080033500d7d482d008008bf12d3fc822254c5a800280da74800120830ea50000cc803208017b900245080100803c89001f50805c0800293024ec88004082959d00015080a40abef43000008804011e90800f8080021d127a7880040800a390021f08018080085d022200800c08003d7006d3880e408003710ccae0c07208b014007a0fa198006c080031d66331080ee0521ac000e,
  0x82b71d0002b884f808003a90069788084722e200008085a0f1000050800c042268000a08075d900072c8032029080000601dfb4001008976c30000fc8014d9b9a40006136fa0004e362e3400900801ce10010ac80fc025b44024c083fd33000164800a0801f0102e8c080de01dafc002c08075eb003d9c802a0800c77002c38801c08001df027ea08018408270006008009d9001e30801e0804eb5007d94801a0800cf1752cc080909724a001c612b7e401d60cca28004e08003fd0800449005dad0058b343240024080227f003e4c804208006830080708020c149500006080277300103c805204dee0012608019490448ec8006388d5800360803983028674803628515000420800a970762e4800808001c10fd604801c17622c003c29e7940368164f74000601fe1000340806a67000258800c080006708000830267910038086caff0000e0803408003292332c880a4,
  0x80064905a048803258f93c0018080210d001814816e0801ea1003f5884660b2f4401d42561ac000808037d50690dc801678bef800320800581018a64801208491cf0000508018080305b0039408006080669500107c804608744f7000168801e080006d4c2444800c08004c70b8e3c803e01ea88005e0801b230008dc804a080010f00e48880941cbba0003c952c98001e100001746e27c8098131b9c00120801597002558803008042c500288880160483b400840800f0b25fee4863e02dde800720c4e711000004804e08001bb7acd68803a1b45cc004a0801f9d001c40808201f35c01da080ece7005cb8807a019dfc003012e704007008157d30007bc8050a9c66c0004081ec430004d4802408008f900396c803c0800175029004801408015430053848040080c28f0038348008080f58d004244802a08023c9002360801008001e7080026b0120c100127a451c00560803c1100fad08118af6d400054,
  0x20b8c006c080136702016c8060080009d61670482d2080aa81001838810e0815adf0015f4802a63b678001c0201c00020023d800024080160f03c8688010afe4680078080c4990072a880c60800edb01026c801216726802480809a570041a8807c083b26700009080540806a3d0004f88020c4eab8006c080014b5294908076080071f00a104800c08051c10221ac800608000ef027720803203013c007c081cd830018cc80e6080009501a758807e01a00c011e25e6c00236080ffa90017fc84cc08001330712d480240804f85004824804e08010e708f838802a98e50c002c5050cc000c05a104000a0801bd713ce008030481c200048087e10000c080cd3d000d08801e097c6e300000c802a2206f800240800dc700d7a0803e080290500307c8006bb4788011208094b5002994802403048c0020c28d3c002a2370880042080142f1e69d48006081bcb300009880b8,
  0x800a390e7e28811608001b108002bd035b9500640f3aa400de080005305f5c8800e080006508000b303a54d002e063ba000020800f7f02534c804208008ad42ca88802a032654008a0811b21000310805e05f66400240805071001b54811001fff4000a080010700eda880620ca9849000004801808010b1001c64801007221c0056080079d0056488396503d640046080230b0de240800601aea4002a080138b0010e080b621d5ec02b8080077907e1fc81440bd33af000004807608001a304da3080187004a0003001c080000c08003ad1507f8801e08031090054e48012019e78002408456290000c0806808e6a25000010800a0802063019914801208002b3087ca8806c02a660001e080156702dcb48020093c021000014802a0800925a74c5080d8080273506f3e0800a0d1ab400420895905000048801e08060d900183c8056082c8c3000aa0809424e2c80128081da6700014881de05556c00441af2fc0040,
  0x4b68e4002e0461100038271b400130080068534806080cc3fd128003c080049d514710800208017770382fc8018080812f000734803c15bb7c008206c060001201e2f400e60502f000dc254e0802b4081165d0016f0804e08006556b533480e808004eb0265a480241989e4003e53dda00378290270004e08017c90011848016080022d080044f023e39005a080032b94aebc8098021a9c01020800029080022307ef41002201dd9c00123f466800242ee810001801c1a000420431040018087b1f70000cc802a639dc80024080006502ab70802008324f50005b080d87c30a0000a0879f9700017480368c23e000060882d2900009c806657ae1800140801b2f037be0800c94aac8004c08007b50212d080c0080014bb73270800808caf61000020813c129ee80018080008b08000c5037e7901802149c8010e085f2bb00009c8200080490303cbec824a,
  0x1426740014080f8b700010c803422cf2c00127bf630003e3ed154008e05a5b80042080546b0008f480020803d210007d0813610458c003c0800dd3033cfc8054d5b85c001e0e8c680030080018d95c4d8825a08090fd0003a48064080017b038a9c806c02b44c0008080a8a900526c80b2080051105c5e08002091bd2d000014800a52ee2800129beadc0032c4858000ae06514c00160dae9800120800805060f0c80022ba650009c08014751a14b880400837f210000d8804e08259e100108c807e08011c506e5808014081466b0008a8802e080675b000dec801a0800683027718803a6acb8400b40ad064003e080004f166ed0803602e31c0060026da401ea080003508002f920cd31022408082cf001898834e0802afb004e2c80040800259080044501317d005614a86800281c5828002c0bda9000520450240012080163d00bc88800e6fe1ac0060,
  0x8036cd005c08801608007db0e210480d2080128f010188803808092b9000608805a080969d0028548060105aac000a8ee930000e08066470012dc808808009ad00a02c800808befd90000a482923a917001763b6eb400600e149c000aab789000120812173000ffc803e08051490009b081e0109eb002980800b57004f20801808001a32ba85080aa0f3efc006408247c0038125f6c001808e71400160fbbf8001208ea677000054808c080b015001474800ab6d8b800420803e2904e924801a08001990e074080300803a2b004220807812c950009a270bc401ca080158300471881d4080015bd34680802e43c35c003c0808fb9001164800e0800d01004130808ebcceec009801b104006608661190000e881d4163e700174634ca8007c09307710000308042080316d01cb8480240a1cac0090080ca93000174805a100008347d450801e0800067080011b2353bd0018,
  0x394ec006008002a5080045501c86d002a1e87f000d408001afb4554880660813895000ecc81543b7ccc002c08174010002cc80240235f40030080156512710c8010080285d024084804a0801223034c40826e7fee94001404b07c00d00800cf102d23480440bfe6400a00c7f74032a18000054b0000800e110e4c00bab437f0003c08094e1003818803a08022030197ac804a04403000706dc470003808eee00058041d30004203660c00c601ede000e6080069d087e3c8024094b94002808b35f300006c829a020658009608000950435fc808c0b078c00300822cd900034c801e0800bcf091c188006689c54002408019b50a6cdc8022080100f33d11080b008001a5272e90800429e30801500801a4d001698805008015bb1283a880a61e0a14000c081522d0022148288080001708002bd0a6a05000c03da1c00080801da717c44c805408025cd0052ac8006,
  0x80e74c006208044090358c08048080028302cfb08070080006504995080267e7034006401bf6c02ac01b35401f2767880008a08002698eb9e4800208044f9000c88800c125e1000281a5500005408068d7000738801a031cb40030051db4004c59985c00660800bf5028320805001d240001287649c0036097deb1000010808ab75c1400760800d8b002730802c080f8ff0007e8804c080010f0a14c080a40862be1000278802a08004bd007004806a190b9001a61ebcec001208000c701a0e0801203353c003c1d47cc00a66a57c800720805bb1000c24801e2c1b88007e084680500008480720804d27005958812269b5ac00fc080038b79eab48084445db4001608001b700c048815208009a32a4c24835408020fb0153d480068aa7f0005207d394000c08eaccb000024806c080e8750017c4800c080332b002004800603f8b8002a,
  0x504f78002abf1b4c001a028640008a6c1c24004608003470e3e20800608014a101bb04800608001750800425011149005c2afb500046080585501df34803206b3e0001c080036d4505888080080385301ab788010080f96d000af8807241ec14004a080157f00d9f0817e0f6bac00a80808995000ad480208c7124000a080364d00111080600c3e10005a0b160c000c08016750047648056263fc8008e08001cd03a3a4803c08305b9000294800808034f1000e6c8592080099b026b5080ec080003d04e68880120364cc00340800b29bff8ec8044080028700ed2c806a08000bf080014b0567f100140a8531900000880644686c000380804ac50078508034080b1e500103880121fffa4003e0f1d980052066924001e6dcea80014029140001008004fd815a6080025a9154002e08014b7017940808408005bf0052f8805a080001712474c80b6ba078802d6422dbc0034,
  0x802e1900232080a808e310002402bf8800401ebbc8005a01cf2c017412c75c00601717a4001e0dde5000200317f000840eba380064847b60011c080110b01e36882620800e8f0abbc4826c08058c70298ac812406fcfc000c08009eb00239480200800bc319004c803008052970005e4800a01cfc800c0260dd80008531898001208095cf00044c8058472fbc001a080246b004120800408fd48002c06ce00002a56eabc012c01ed24023801b27c006c1dd8640012080098904f758801a27976c007c83829c000e20c4a0001008010e701548080320635b4000606ebd000120839fc001c031a4c02c4517e8400424f1fb8001408004cf00d18080284df1f000bc10f808003c33ecc0004e081ce970000dc80b408004c705e394857608068450005b08004,
  0x21598000c0802a9700b1b0801e23301400e80804c0f0005c48050085ad3700013c815a08000650800191023731003008006fb0a599080b6080009d021d548022080297500084080180306f00050080fb2d0001308024039cc8005e080ac450004d4807a0801183011a5884180802a6b028e48807a080055d02911c800a0b7fc0001217fc7c0092080a1b70059a880be081736f000b94800808001bb08d1048052080170902fe38806e08005fb0033bc805e088a0d70000308038a6f240003a080103d005a6c802064bcec00360800acf136ae0805204b4ec0374080d3eb00028480c4080062f052f4480120800853427ed88032080abd30004dc802a080012503f43080220b4d440236080077300410083ac01c63800021e809c0028207d2c0098b18d8c0004066114002c0a50bc000a039e70000808060e901e820803008027d10343408040080ce150066c0806e0bbf5bb000004803408006530138b4806e,
  0x24a164001821d08c00240804c0d01620c80020800827014b90803418c37800084b0ed8007008084050139f88102aafdfc015e08010e700755881560297640046080127d11088080260800823589abc808a55c22002320dd2d40014024874014e0805281002268828e0e001c006e08002332f020080100801d21026e20800e96ee24004c0800e870077ac80061834e0000803a690007e379f64008208000e91e1bf08008080215f001d008024afcf480028080063d00bf5880060224040044033c4c0058406dac007a021470018408002f90052f8802008004cf0461f880ac080066505dbd080500804c61002a70803a0803cdf00141c861a02fb78000605ed44000a0821d51000d9880aa080025f62baec80040800fd90c1a0480608b0c2c00861147000006087ac03000064803a0806d7b00108080240a1da8000e5a6ac4002a,
  0x8000650403b480040800d3f00ee8c8026371540001c4bb5380056037a240030081faab00061c8016d5c39000f0080006d08001e7393b7100182a03c00002080125f02d8d48016167130006008006bb07b270800e080737f007c6c800c8a6df4001e09b4e0004e0812c2f001b8c803a4d3cd0008a085275f000114803e0800b290ee840810c09d2780054080003b10b60080142f15a8011e716a3c01dc08038cf0108dc8024ccbce4000496999c00360802fc3001998806e0e704c018606e2c0042a0801cf31c6e54806e08023ad000890800608027af0ca274800c65e8040012080112701d3a8803408f3a0002a0d67dc000e0800463003e90804c080122b0196088012080c7d5000174802471291400182afcfc00020803ed70121a88132080279502fbfc80340225cc0084080204d00933c802403f534001456bc9c0046077178004e,
  0x809f6d0001e4810e080276d02ac2081480800acf010470803c1fab6800480b29680050080b6e10006c880040801675036ea08060080026b0d7e20801e080d2bf00060c805608116bf0006b8803008383d50000988054081ed8500167080067e3a3400720803901007040801c080c15b000e88800801e9580100080373f0120d880d83c499800f20823f530000c481140801feb000cd483f408059bd005d84806208006530137f0818008214cf000c108166019bcc000c022974009e100001d08000b527b05100729158740018081001b0009bc805e04b720009c10363800540802e0d000e40801e08344830000fc8038080010d011384800408049e50003b48002038318007c0801ddb0177908006957fb40038080046300c1ac806408190fd0014dc800201c508008208026530016d4802608010af0114b88034650f700074064418000a0801cb500360c8342080002b0f027080f80806139000460843653ac540050,
  0x802f8300cf3080720804eaf0308c480140800a615b41c48040c30084003e02e56800d6a9c41c004a594b68001808007790088e8806456f1f000560800f290033948070025b0c01ee24cad8000408000530afe00805a08043a9000c54805408026590f0d4480320809e2d0001c08060b83b8000e80800151011c1080200812947001250801e06acf40048080ba6100127c802e0233e802d80acb83b00000880f008366e300054880a0055ab8000e7e529c005abf2c5800280894369000018802a086b4a700006c80601893cc000c09d7dc003c4c794c007408c7e8300002c80185e7384002a08028d506f5a88010080103d001f68803003b4a800780801f0100e298802a080132d08910c804e03097800740800a398f1800831225ba0c00be08086a7001c20800c08000df0b8ea88024080002f0800083408001008c0801c4b0056f880f4482d0001ce6762240014,
  0x180001372488880522e6dac003c08014710585b4801408224f50000748042026980003c08769c900002883ba01dffc00241c5bec0468036304002220aa380012080394d038e14800808057050014fc8006104648001c080078d002640802683bd8c0016187008008a03645c004405d61c004008008ef034974808a08057af003408800e346fc4003a080fae7000558802a0803835002604801807ce9c00967b8148000e0473bc00a208e1f800180801115145ec880069dadec006a0f64c8000c080b1dd00bfd080060abc9c002a7b6c90007808000e54a6a00800e54bfec0004be51d4010e080397d0036c081b2064d3c01840820f4d0000b4813401f954001e99bb3000600e1710001c080246b089b68802a024a4405720e1980001603d1940032080197903de50801e08000ad02236c8082,
  0xa80888007e02f4540186067d400138046650006e0810c69000c5c80121bb6b0006408009496d5948805c08000a32b7a7080700800eb702fa908072d4906400560804d8d001ba0805e08008290d60a4801e084c8ef000108803202eabc005aae9cd0017808198410002a080ea09074400e097fcc4002408001f7080021d016e75007206062000940804ccd00034880c202bfcc00b4080036d00496c80e433d6cc00520806b59011fa080060981fc002a024b40009c2655d802dc080008b2dc0308008080233303dc40800a082d4ff00024c801a13b21800a806df18007e080299b0d0f3c80cc0367dc0274140dfc01ec0800bf503f9548030080019943ffbc80440801d4105f02c800ab83c9800200801951000a2880040486f0001e6a2bac0042080005903ca5080081729c00034084c2dd000078804a09156eb00003480b408005511ae684808a,
  0x80b5a300073080ae5e9f0400c40803b030031ec807a07ff4800420801b5900586c801608169e1000258800209078400a008006ad2930048006025a28001e080b9150050ac803208001d301fc2880224551cc005c0800133018f1c80181169b4008437a6cc008e05d528009c7d99d00042080e5cf00017480ec080b4e500422c81c611701800e408004c731a9408330080010f080050b01db2100680805a17004c3081680800d01006640803c0ec768004c08004d5058b308014080357b002f98805a2a6b2c003408020fb0306248026049820004608003d10075b4800c35d39c00a80800a7b24107480020818cdf0025a8801c080124101ef3080183e1cc0003e081108300136480ea03193001380810b7d000500801e080677900049c83a6082fa9d0001c8802c080b5af0041208040080356f0064e0807401d408005406be300064080188f005f5880240b7600002a01fa7c0072,
  0x8094630013a4802c08006cd0027a48006037fe800240810da70001108028c31260004408067df000b988084080016100cbf0821c080370700e9d883a8080148d045f8881a40788c0009a0800191176304801e08001c9813c30800602682c005a0ac8f0001208efa4000c0801d5300747c8054080094f0d5eac801808044650023f480200877b0100008c801804619c006c081f8c7000cdc8078080078d49a5f4802e08011690e62c8802c234f500016036e640036ac3ae80036080051506ea6c80840454ec004e08c9d2d000048801408016b5026ec080100800c95024c60803218523c00f40802b7b001a1c801e0800fd300112880240800481022b3080f0080319f01857080ec0800259080028700cf9900040804847002bb080a208002ab00acbc8012048f18002c0803ebd009490804208006f10b21fc802e0970b0006e08003ad00958c84360804e8b000a0881040802047021e208064078f1800ec08004eb5648008048,
  0x6fb0b000120809ef50001f480dc080575f01d9ac802a08005ad0166e08030080161b21f480804e0afcec001aad33f0000608065a50092cc801c08019cf0035f480980800d3d0bb79c805220a1c8004e08e0bc00120803c2900a4e880489871c8000e08677470001c48028057ccc0012080034753704880560c938d7000004802e05df9000060480e4003ccddb74001808023e3046c74802408c7e400440801d7b0c823c800a082b1690000a880180e3fb8006608004252446ec80360822df9000270800608070e500108c817608003a9013eb8858603d95c00d4081db250013ac807c080949f00098480361deaa000d2201dbc012c0a056c0044080ee2100044c8066093820f0000108028080038f144c0080140802acd004778804208024290be91c800a080045d0041408024025fc8000e080dac900019c80480801b47012b74801c11a9fc001e08000ad08001913302b9000e0800e5d11babc8010,
  0x801d6300eb748014080b27b00b33c800a0801cb7000930803e0d778c004e0800bf50181a880060db50c0028080046305f3dc802c99630400841232e400b8133f7400aa0808ecf00182880340386d0000c0fd69800b008005cf0161d880180800185b0d45880a005fb380006080f377004d34800e22340001b60809c2f00242c821c2b9f1c04140802195004fb480100801565038d24800c17a7ec003e060980002e100006142b88c80a80ac53c000c080933d003ad4801e0a0c800018084f8d900003080a40801ce100221880dc08275d5000090802c019978001c08000654293c080080803127020630802e08010a500180c80720b1e70000c08009230028c8802c08074b7003400805408027770163d880880800265006d98807e080026b021f0c803c081609f0000b4802a08000890262808006087fd750000cc804a086d85f0000e08150080057720344080360d292c05be081de4b00017881a4,
  0x80d65d00021c8446080b4490003b884380b3198000a08046d30003e4801a144a600030023d40003c01cda8000a197d0c00200cc9ac001c01fa9400180b45c40008026c3c00480adadc00460801ec50013e0809c080310300cac880060817153000b348012080092f0676f8802608000a704987c800a0b8218008a1bd68c003c0801c4f00cce4800e057bb00292080223902493c813a1e612800b20800f3100204c81d601f2f8024a08008410234fc81f81b1e9c004408005d50351c4801c08000d329a9548024082ae8d00051c801808031b1000ccc803c116f64002408006df65df3c8032080179501857880242ae0e00012c7a95400240b866c0012078350002a20dc640018351374013808002f512841481620800aed00185880eeaf4c6400da3ccd2800820478ec01c23c21c002ee08001017e06e4800c,
  0x4faae0012c080014b00dda880a0080cbff00094880c608184150007bc80360255f000b4654e58012217f18c01e0080fa3f000364812a0800aab0141f08026080098f016cc480ca0800989017eb0802a066624002408bf740012226dd0007a08017e90102ac80281ab8b40002062ff8007024e958001a0801f9d037064814408c317500001c801c0801fd3000c248048a0bbc402c602543800760801ce1014cf48006046680005414176800140803ae500905080240803ec300071880706e22d8005c0803209000d108006082298100084484b42940840012080002b09ce2880360876c8b00006c803608001b11ef7e080420801b590102cc8024080144d03cce4805a0d0020003c08006bb3ce9e88032080162500a76c801c0813139003ec4806e029bf0000a07c1340092058d08000608000d307de4c80300801a3f009cc4801808007b5123794800c080f2b10004348010,
  0x829965000150804808006a10606008036145cec0002080297500d9d0801c080017502be4880743f4270004c0801d89001428828a080329f00062c801e08002a100ff288078bface8000c0b58800016123354001ad50160002a08001b103b8cc802402023c002808005ad007764800e081dcad0006f8801c10bc600026080a321003184805404e34400880806d39007584800c08003a1663ce48014083be5b00015480520813099000318802a080221b030f9c8032083740900004080c60800aa903775c802e080049302fbf8802c495e0006f60802303003454804208000650b0450801608004c700c7d48030080af130003fc803c31dea4005c034c640006083519b000098801604ebc40062b6f798001e039fac009a18b53800120800abd00bf048014080b23f00017c8012a4c69800be049e3c006808006ad36b65c808208026cb0008b880262594b40016080035f08673080c8,
  0x800af30ad6a08306044de400060f3dc8000808001bb00d25880300871d4700002880302184580016080009708001e701a96500120802ed30087d8800c7b6ab0000808003fd420d00802a4896bc001835b6cc004208001cd069a28803c0a7080001604b42c0026c4eb18008403260004480c38d0002c1ea568008ac188ec0036081d78000a3e8b24003008001cf00a2cc802417ea040006080018d02bfb080240250080176d89dcc007e12bba000520800a3d01f6d4822e08004553f11a08200080013905cba0801c03aae80072080aabf00051c804a0803e05004190800c362ba800340807e67000db0803c0800c9d01b5b8801aae8a5c00485b93fc003c08054df00067c801608183b30002708074310318031c080163300405082c00801d99058450800c0801fbb160f5880120800cb9008c74800ac82b6000a40955280064,
  0x4e324c002448c3b4003011b9d40026080ee63000370803c08092d7002968801c080052f099ea080420800f53001e6c808a080597501b61880b00805a5b027d888070080103f1e7698801408018550465a080be2390c400260807a7d006fc88046925c44052808171f5001b9c81a006eb1c0006082f513000370801c0800551002d18802a9917040030080147100117c8056135848001008001253e8a2880b62a3b5c009402ca2400320d7500001e0801a7d000adc80ac42c1a400080917131000014801e0676600192080144d00a4b4801e08006652840c080060271ac00161a6238003e16a36c00106a1f040084080394100279c803208391f1000280801e0802c9305693c8046080006d08000c10209b9007a0608a40042080009701d0c08118822f9000862121440172457920034810a9d0017408048b9009cd8801a079b4400724684900118,
  0x801e95012b7c84d008000c5014f84808a080179b003e9080120800f9500797c80180394ac007e080062319b860800a08075250003fc8066080005908000b57f998100c8b7c7f0002808043690004e0802008014b1017c608024080052f01128880044a86b00042080148d00227480020801c8d05fa088082533ed4000608005f300c678803e080ab5b00bdec80a2040b98005a01a24c010604141800e60819777000964800a027888005608029f3032a148036080115f00ca00802e080037308007cd00657d002608024c5000fe880040800185a9fc508030080005304e1b080480808af10002a080304b3c0000fc0800779895ab8812c140c10010a0801279012e3c808452a51c019206b1b0001c2c2158006629c52c0002461038001c0588f0003009fab0030e070064010c080015b7abb2480b60805f63000a70814a08017770012c481b004ebb4000a0800a8b048f78805a177bdc0018,
  0x805fe7000448805a527924000a22f77000baa9d49c01044648540138826e8c000a0501900066080009508003f10674c50006080079f01fa5880320800a57001f64801008000530634a480441a4b4403cc08032ed005cd480040503c400540803e8700d02c805635aff800363ec29c000a0800301004f088134193f70001c0286c8000608012c1002bbc8012080149f0020e88008180000508000677f9f190022b55894010e33a63801340808c9f007db082a6080ea11000334801c0f6264007e08006fd061bf0808c080429100bfa8805a08000c709946480c4089cc40014085743d000104806408018b300ee5c803608060ad018e4080620801b4103cde480100806791000fcc803212b168000624777400102af51c005014f3fc00a003762c008a084ff9d0000a8821803087800f427f5400002080a6df000794808e0801349001260800208037d5000934801c,
  0x8052c3000e5c802e08047fb001500803c40ed080032084c49500004c81960816bcd000138847a089cc950000b4804e08a227100001880785fc7a800560817ac00100858d4100003c802c0818bdd0000a4805a0800d2d299c208076080eb630008f4802608009a90efd58804e2486ec0034080af6d001734804a0803e0f020330802e08032ad0014dc804a0804f3f033ca08132c86234003008050e300bb04801e08007550814a080360803e2300059c80520800e87002bb0806e080281304b8ec817a08001190a4f0082d00802e25010820802a22c33c0004080606500036c801e0803a03002b0880722ab4cc021808d13400540802e0300164c800c02f12c00100800a6315e6f4805453c4e400620806dcf0014d8801c08005030e23b0806c123fd8000601a67c00122603e80042080316d009c3c80540800abd04ae1482420241a8023e0b8f44000e80d16000060ae07c00247f58b4002a,
  0x813d4700042c804e0e06400014177418001ec6ba2c0060024e74000a2cbdb8000c0294f000320800043063bb480120aa2ef9000008800c0c4bd0005e080db910018fc801487cc2c005802e67400927e9f980046425484009008005290071f4806e08070c300e23080600c63d0004c1d7b280050080028d017648808a798a1c0024080ec510028548006044590008a0461bc00308ae60c0034080c2030001d480200801bd900668c80820802f0900105080a808005f3003b40844c20ab78001c080031d0327308062832ae4004c01c62c0006d3e0780014086a3a50000a0803608083cb009f1480544db03c002815e01c006e1d2820005201d844003203f54800400801ce101672880321fd3a400e408009491fbd1c810c3de5dc006e080bf4d008a9881980806d4f003b18800c01fa90002a,
  0x3d1d4001605fbf8003808010c9001978823808020270008888002c68b6c000a08000172f5080801e08003cb6374dc800c08011693d3e3c8020ab39ec005e08024bb000d50800e2aa7a4003c5138fc000a024bb8016a085a2270000f4818c080146b01735480dc40994404be080632f006508804e0fbe94002808002c5088b0c802401f2b4002a08012af00db60801208960df000024807408003b90d3d6c8012080260b000950800c0816957000368802e41d714000e62b7200030080cd570038c08010080013908001c9081721002c0810ec10002c880529b0afc001208004eb1f7b808048080106900369080a44b6fc8000a09684c000e05c018004e4f16a4003618fb9000220808699001ca4801e267930002a080044502b14c8054082818f00009c83020a6490018a082e3f90000fc85820886ee5000138800208065f30081c4803608041150005f8801c0282f0002a,
  0x800c07002df0800c0812b230004f8801a08352610000ac802a08006470bca70822608095390032dc81980abbb2100000c802a0804f670003c0802006260000240b4dd8002207b984009e3a8658001e08029030006a4804e080bcff0026e081a8810990016408500ed000098801608010b1034a1c8012052278005408001bb3f8f10804408041ef000a2880700c44580032a7f84c0060080176322129c806a03d1700158023840013c5be888002c27c910000467066800600800293015fd8812801d07800a00283f80014021fb000060800e95014d34807208023d5004a008004302a180036083373300063c803e0e88b0000608001f3071b4c80a00685ec00ea40b5100122037d8c030605e1e001860800f31021134804c01f4c40024080211301782c804e08004cf07cbd880542290b0009632e914000208001677378c0804e,
  0x3f29280114802a40014a08004fd00771c80720a0968024008040f7013b18815808033cb001c88808a9113740034095c64002408029ab0bc7248020159c1c007803014c0040083797b0003cc80300fa89c000cc7199400080802a5f01630c80462fdb100026080073700f24480521336e0000808e8cdf000050803cd0ba88006c0801271049b4080820800fa14b3a4480743204dc018c08004270094ac80de13b400014a080e9150016cc80700479040062061c1800160850eed0000cc806e0ab14001da0647ec01142eb244004612fa0800120800d13006d448048080010108002ab012145008a7b78f00020080164506eb30816c01c2180072081f73f0013448042268fb0003241423c001e0368b00022080009510758c800c08001bb4ab23c809c75a6d4000c082410f0003cc802441fdb40054081e0b300123c8012,
  0x8009550bc8e080360b2e5400e01b031c00060800f5902c24880420800fe92b4fbc800403327c001201cde8000614a39c0014080094900a45480d2080df2b00086080163c4f74001e0800a57188508800e04448c0030080201b0034fc80120fde58007601f14c0036080025708002ef0098410050088d305000020802e080003d048dd4801e0817d0d001098801e628b9c003608000c1417d20802a2ba70c004ac3b31800900800125080013713e1e907503800f8006c08001fd126820801ead3894000a08018b30018f0800616cbe400ae028ab80002084025b0000c48010080025100fbf48018a4b284003808174c50009ec809008000c1025a14801c080028d0063548050146bc4001c080b015000564803046dc7c00028f147000a00803fdd002fd0804e79008c006608000c5062e08805c08003ad08f5f08142158ae40060029e8c008c080016102f6fc8016,
  0x800a932fdd4882b22902fc0048080021d09094c835a080a00d00064080f0164ea0008a08af90f0000bc8022080170f0184c88024080327b036e40803ca72c08001408005cf008620801608017d500189c801e0801cb7010518800e0769cc00400805cbd000264802004f31c000c0225a400520806e7b00036080aa08065e30037c4810e08022b700553080280801115008b208038080a9df0043d080180809a130025c080588a7950003804cba0002e0805c29000bdc800608009fd127938802a080023323736c8020234424001002781c00180800eb7008bd480d8080f17b001824802c0de9ac006a08006550172c8801e0800a310d8234800c31721400420800fbb0035a080240800515015c1880180c289800742824c0003a08000d30a74fc8498080220900423c805c0800463142c2482ca08033fd04d150803a080c293000144808a2f8a2800200805d4700054880340976e0005003da000010,
  0x81bd6f00013c85ec80be8401c42a98a40028080006b080077902d7a50024080050b61c3a48032927c0800060800c2f0255ec802e081c771000690800c06b088000603ed24000e06da90000c2c6be8007c07380000b608024c502c54c803408005c9002fc480020506d8002214316c0002080017b0abd60807808038530036b0800a10719c003c3b496c0020081451b000254808e080005908000e52bdf29008a0a00ae300000c812203a450005a14e0f402f8ac944c01ac09bfb4011a0800a3102c9808190083aaf30002a0800c080788b006408801e08000df0bbb54800e0804813014270802a0205e4001e886c60001e73cb340018080041b00f784802e051f18005a080610f001644804e9a6278003277dc5c000c10c96c00580df44c006808005bf04515480ac45bff4004e080025f0d57f88032a9d1c4006a0808911001020805c,
  0x9ad3c0088080446f000edc8018080018d08934c803c0836b71000084804a7924a0000a087b03d00006c800801a89c01920800e75004d38801c0619e000e605b57c0124c38e2c015c02385c004e0803bff024af8804a0848e4004c027c840006ac7040004e2878d400740ae71c001e08002650412008024083a38015a0800cbb0d58f4808a0800a670fac5082124842c400f40800b3f00350481f408001a50091cc80065630f000700800f4d298830800e0803d1f004fcc80dc08004a9080051b003325004a0800acfb58c088040056028000208000ad017734806006f52c00360ac118d000008802e08011590514148086033dd00082080232900b6c4807205c448002430b46000f0c01f80001a08e74b100001480180821cd300014c80581941cc007405dd9c000409924ed00000c80560804751011d10803414bab80086832b9401a4,
  0x6ff88000420ac3e4007e0c44000082022524002a080060d67ca5880423c4584001402b024006408092d700024c80060800481025ea88012058524003833fe84007e126f6800ae08002ef37ff1c81265d75b000a808003d7003ca0800408007ed1fd1a880243a51b0009608000830ac0bc800e04c418009a04125c00fe0800a634e1f488094ad72d004da174144000c08003770083948012080191b0f0cc0805c0800fad002e788010080041b03e8c880302287f8004a40681c008208024b50009308062080008b08003fd0a3e4500a82cf87c002805205c02362e92a0005e3fe7540020080051501023480220804b3b000720800e0810e170007b4800a0809521000cf08032080079d009824806602be8000a80801945018b908022081e557000e94801408007db019e7c80ac080033508004d500711d0030080fcb50009fc82600f076c0108b193bc0108,
  0x802e9d000d9480040803c1f0154bc801439ed04001e08050470026788016080113902457c8012d74078001a080103d03dae4801090b7e4004425c354000a0806d73008e38802c1f07300048080377f0009a0806cdad718001608004ebc01eb481769d4bf0051608004ff2283dc8252080645d024b608030080010f02b780803008068590182e080400809d270013e080080220f0002a080724300bdbc800a0800ec3003588801202fcf400de0267a800420809355007e5480122f8f200072083588d0004a4805c227f440012080b6d70001608042080061100fb748046080011b08001612b5691005401e3a8001a0b7254001008069a300078c801e10005f30040c880120807d030163bc8006080062f017478811a08008212d6b1c80361f5d98001201cd340038087ca9900002c811aa57d0000161d5aac05b2080156700f2d0803008002c52a7530802429fb6800141cfee00090,
  0x41a1c00ee040998003c08043f9012b10802608b0a970000c4802e08038c5000a68800808009430772288012080018508007d300b55500e43756ec0042668c38001881624801da05f82401e001b1e400062976f800280808153000c48803801f0d8000a8d459c008a0800f31001170800c080434f0010388050b59748000a080046304d61c8012081012f00330082720800515065a44844e18a380000c0801ec1008898800608007f706861c801808016550016ec80080802b9900da8480220801ecb0331c880600800cb358bfd880500800853cd0208802a1e91c4009408004c725eb94801808028f70793a480080804937000c7c819c080ee73001b8480620807e43000440806c0ccf8800040800191086ca0800e0800e1d028f0480241bb40400647ecccc02ea08bc9dd0000a0835208054610087b4807a0802363013838801219e9d400580a35e400ea165ea0003c0800065080006d033199007a,
  0x800be172dbe8802802a738009619233c0054022a7c00da0849c3f00025081840804f87000348805a21adf400b63fe128037003625800064f8aa40006080189b042510808608016c32a024480f40880d40012033d38006e082a2890001f48022067428000e0804a8f012c5c80720802d89002f68800c0800de71b3440800608000ad08002bd1238ed01365d50e8015803cc9801660823bc1001044807408030d700f34c80060800c95004078803604456c005e17e950009c0df488001e04feb4003808ce68700001c809a0acb78010e08111e90015e483b6056b7000100477f000b008002952b67908012080d9ff000c74806608161230000a0803001afc0004831abf0000a080006b1156d48018080102b00276c8042022e48002a09c80400563f12c8001008000b50954a880ea07ba7402dc028974003c0803f5f01b8dc8020,
  0x2491000040800a3907ac2880062f1924001a041938003608012cd4183b4800401e90c006e0810a83002ed880dc0800eed018f00802ace1f6c00144fb8fc00580801445011d0c804a0800d3d001dc080580800035272a90801e080023903528c80fc06abcc00260809e8f003a708036080031d37b12480720e374000961f4114003c08051df00bac4802a1bce980012676ce4002a43dd70005a717154001e08000170ae2e080642ea658008c0811e5d0002808144154e08025813257801c20802a01000614800a08004fd0045908006080016f31680c800e099c380054080154902446080660ad44400a20802db500d6908016080022d09ad648072080a0d90039c0800624681c00360ca818003603e07c010465333c001c52047c001e08002dd01e1e080440801d7d0008388064081e185000db08056081f1dd0006ac80d6096f7090000188098,
  0x955a61000030805c08246410000c880720e9dd4001810e6bc00180a28a40076923e98077013a75800c6069b0c000c654484000608614030000c8803427d4d000028b7d7c005ea7b950003608000e5041db480080805d3d008f0c802808000e9080015b0b35ed002a0800f474973d08012082afd10000b480360804c73002400804208006fb37224c807a0a8ad80024170bc0002208000a39c88d48012cf6c78001208000ad03264c807a0800a1f10c840802208028bd01c92c800e0800dab0045e080a622ca34000608000950b6aa88012080049d00b0dc8018080838f012abc80b00800a6f0019cc800c092e11900001480041ea41c00240800d2100155480302496e4001aa722580064080065b02df3080128b919400b011cfcc011208002a1007f68800c080015101629087e2049754000608038990068008018080041b0106f08034329e680038042ce80054,
  0x26388036c080023b243b70802c0801d1b007898800a080038f12059480a2085fbc30001e0804eca3404002008004430c556c800c01b064004e0800e75008ed0800a0811227000384803208005274bbab880120800d1f00142480540760b400300828a3900051480ac080e37700135c80f809dbac0136088e7800087839380040090e8800020d7ee4017808061cd01e0b48002391e70004806d0a000720b47fc052e0873355000020807c08002ab04eca8805a0803b2d000fcc80060800359010308800808012b5121e88801c0529e000208fe2a0002eb0103c005a0b4db0005408014a10929e88030080048b014f2880980802f27007618807008000b3021528810a0e91c400720803b9f001a808112080059f003054804a0801645007838804620445c002601adb0000a08001c95fffdc8048080394d000714801e01fe300042753f9c001a0311180004,
  0x8fe380012084101d00003c800808001f701e4dc80aebfba680046080115f00b214803008002f501c6ec801e08039bf0296d0804808007c3005520807a0800d2d001bec802806c114000e080152b0013c08016080055d4f770c806c080267b06d3ec800602c43000cc080038b095d4880481e7f0800020982b4000608009590024c88048083b580016081cb070005c4801a08002e32925b880c008000e51e10b8823e08118510014ac80c278cec8007236ea1402dad15d10001a08026c90008a4800a7c2648009631ac4c002a0805815001f68800e08005cf07348480540803d6f00713c804008006830164ac803005454c008c08001dfa04d44809a77d8e8001a09f2a4010208002593c8a80802e084abc9000054800e080169701e5d8803c080103f0b039080400e1f90001e026f1c0014ac3d2c0034c1bc9c029a081ec07000e1080f2080286701de4c807e08003fd0041308244,
  0x800fef0012a880242806e00084080014b8f5938800c08107150033008134626e8800780800347004738803405cdc000181d2e30002c08e5e8001c3bcb80001208081b300deb4801a10d288001e08002390b0d048004b0a9fc007e9d0ea8000808007cf00dd988012750ecc001808026c304bdf4804608003d703769880540800cbb42f150801e080160f00fbdc8132037dd001e0033690023a0800c9d014874801a4652f8001c0802abb0006f08032023f74012401ec6c00682cd21400ba4ac4a0000c02d00800c40800bfb004c80804a085fcc001c143fac00660807781007de8800c08015410065d080aa0801e17003604812a861768000208a49c00240801367005b7c806c043a5400160bb2d800020802ba500077c81b6080003b0b2778821c0803dc1031ab083902b2e30006453d94800c603e9f4002a,
  0x2b4db4003c56232c000812a12c000408083a7000204800c080040711625c800e0879dd50000708010760950002408062650061f88012080694901a994800e08002510800257042f39000a08449bf0001448012080006d080008302b111012c07bc780012266f040038743e9400b21343a000ba051a8c00ba080463304a1d8860e1baedc001c091ba1500002480328786c0002a08005e701e05c801c3e133c0002019d30004208033fd0018ec81180ab1440026052a50004c1068d8006e08023590065fc801e8d2f8000ea0f914c005e0800b117a0130803c0739f8001a0800b15002414800c080032b0098bc80760803857000840800e09e554002425febc004682a01000ba5f88240036080bcb70005d0800e08005b328c30c80be080116f00d248810e2c016c01a003dc7c04800835a6d000244812c0803b2300574480280815a430001a48036,
  0x80103f24a3b480122b10e0004806bff0005a08005291f83a4803a0800d1300a188801208008690155f48020083c48700014c803c080017fc7622c816e080cdf7001eb080100800043080005937a9d100c80a79c0028608003359bcf9483b045265c00588306ac0078080047f0d04f4815603e2c800780800139016548804e07413c00081800011080006b160fe500485c5a9c004608711b3000150803e080e1b50002ec800608015bb001ce8803a08000bf02a984807422bbb4006c08003e502d50c802e0805b79011b6880024b2c9c009401e00c004a0800a7f0246b8801c0803f8b0003c0805a088124d00003c806290be18000642b2fc006c1a3b1c001e0809ea100558880300825ca5000208802220067c00c60806727001ed881b80ac67b500000881b608068b102119c842c023fa402b208da149000020802a08633590001548046074b800002321d3c00280801511004584801408006d90108448058,
  0x3030805741019a0005408023ef03c4f8805a0804a6b031314800c590b8c001e01f590000808008230049a08018b0a610004e081421900058c80400800cbb00c23480500b22a400ba0812337002800805402b118002209300c003e1fd03800164fe0b40008061f94000c080824500c59c80a608001df08007bb008539003608000bf1df52c800228a9a800060a4524002a0272980006080275500064c805a04e6580034447f00005a0804f19006504805c5f3654004807b2fc00f00803c1f00061c80888e9cd402640824d870000cc827e03ed5000647744f800a80800409016c08800608005ad0059dc8030d5423c00620800089023f78809a090b7c00800332b4000c080157d00236c800a195ee800600801835044e08802c08009ad094f10803008054eb0004308078037040007603582c005008006fb15b9a48018,
  0xb6c2803d4080160900aa60802808033830079b080420802af10221048030ccb0f400260a32a00028276690000c74c2f80014650f30006443876800300805471002c88804408001a3080050b01dfe10024196328000a08000df42cce4804a080157f0216d0801e13b56c000c4a78ec000a2faaf8008c0800b230029908028136aa00104080d6bd0005c88040080348b000f18803608165ef0000e4800208045a3000578800c1230d00058080080f201de081ce08004192d35dc81ac07a4f40396094d80006a080ecc3003f9c80920801ecb009628801e0931a8f000014800a080005308001c138c5990020c7824800780800dd501446880d208217bb0014e4802e0800fa3001578800208079ab001ff480400804807018624801208028f7000de0806e697da40060080972b00086c805a415f9000160800ed115dc2c8090049224004e0819e910001988084086d505000060804210424401ca,
  0x20a70002e08008cb25a904801809a4a9d00000c80b015b31400764ca71802340806df70190b0812008006fb0028508008080038f08004430089c1005e0814ae90006e4801a071d70008408118e50002a8805408009352ada6080880800269099cf081e20857cc0016080100300a56080560800871104bcc804e40c0e8001833fcb8004e08000ef0800115278a1d0172083554f0007f8812608001eb36e10c80300a148400bc1b268c005e08001910ced78801408006231a05a0801808000470a205080100801f9d003ab08014632ca801c008ecc5d00001883260805b8700217c8054046ffc000608056d5000568802a147044003a0800107080042501ae2100aa0825ae3000284806408003df0091ec801e0815601002e3880240806b93000840801e0800e7115915c800608024c500bce8803c0800161080022d034f81004a0800eed00307480063eb52000a2a0e6bc00609eed4400602b6b34004eb1cf800078d8b7700484,
  0xb2d32800122abb74002c02dcf4002e089bcf90000f0800e08108110055c48040aaa15c0018080015107ee048042080dfb700630080ba0800089051c5480304d949c00aa08747cb000038800604a69c00220b9b98005636be1c002e171480006e072fa401841ee36401b608025f70548d081b246c654027a080f2770001c880427a2ecc007203e4f000502d3290002e24b3c400068b8918003e080281b002d04808804d304014008000df080e54802a0804ac3004f888046080ddc50003fc801408003d1065c84806608000e50339e8801208f36f700001480586be7dc00fe08aa0c5000058803a0801675015fcc802c25b38c00a80805f95000b2480dc0804dc90004d48066082a6ef00022880d80803bd105e038804a42d8a4018608006d3ba07d88060087366f000028807c08039ef00b73082180800c7306fd60801c0800f2500cd68808cabb8700060,
  0x5dc5000180800977196a8081c60800fbb0091d48344105854003a080078b006be8801e08003010b184c802008b7fa10000ac80100538a4004a1b6358004021f348004a01d3cc001c01af7c0002264548008808033eb051678817c29143001806dd330001c08003592601d880083409a8015a096248b00000c805a1104c000da0801f7b09d8bc820a08090df00eab8809c080029506914080ac080dfc70003a881500687a8000e0202cc003408000a30367ec80c20801d2302ac40800608011810022fc80820800cb5002310803006c9f0000c7d93b800180815cf1000eb880140800dc9014fe08108087e4fd00007082d603d9f400ba7109f0004608659ef0001748036080172727a39880ae066324019a47b4f8001271ec4c004608003a93f7c08803602a90c008c0807be900505c805a0317c0009c0b4758000c081e2410001f08064,
  0x2176003fc06b6a800c4105c600042105e640044080096b00c53c800408001e7013aac8006031140005a08026ef00428480200803a13064f648208080576d000c6c80aa08002ef00d4088070080586f000f488012080134f001a7c80c66282180002080032b01165c80120803325000a9080160800565178c5c800c0777e40014058144006c0800be90421e4802a08007eb006278802e7201ec004217e458000808146cf000458808a080902300148c805a0844e810000a080d6083e6230000fc8006080081501c72880a40804f870122e08088053d900428080492b03ba8080ae08080d70016c482620867a95000060801e2e6524002a03f93000500802a9d0028f080120800c61003f1c801008060370005c4800e084ae9f0000d0800c0800053080009709d2890058081b919000108807867ca8800329b2b2c00400800251187e248038080fa9d004b5c802206498000d2080154901883480da0804d9b019e88803c,
  0x80042d01aa8480023bec88000a087176b00005480060811255004a88800c080015b0fbc40800c08002c5054c48801a11edec010208000ad026ff0812c1823c80006068cec0094c98124002a89b83000600202b0000e0a232c0004082cb330000fc808c08000e96183dc80d8080014b0800335019d250126209468015a0747540008914c6c00886cb96400ae04d388000608003f501305c81ec09a95c027008002f900e6ac800e080040906aca8800a14877c00020f6e500036143914001c080052f39d2fc81f40800a61013afc80240806d7b00633481682306d401380800e17008a5c801c02f3040020080e5cf00053c80402c7bdc003208435d300008080a00800eb9003cc08012080046301bf0c8020059b9400d60845f17000450816401a6c8001008044a50224e88002080085f00520c801c080013915822c800e09eb3000220801b2504a67c80e6,
  0x4205c01200802c8700d44480840804de100055480ca0803b53063750806e08019ab001934802eb0db28000c0800167056dc0803028000039557e08080080060d0059e08028058bf0001e0c5e74008c0354f40070080661d0015cc8048103d040020081a9bf000164804208023831062888054106e20038e105b340090080519703a3d4803e0802ff901ca98811803a368005401d8b00008080518f000f4080760801229040efc8014080115f004f9c8288080156b0265dc811e08034690025e080900895c750000c08060080715f00a800800e0ae1ac000c0800fbb001f04801ec70970008a081e7eb0002748016080020b080037300c031004e08000350469148006091abe900001880740800a97001f408160080ce7b000600816a080389900c49c80880b384400080510dc003c0849a0900020c802a08001df080092f007e410028080004f080008920805104940e2438013c9b9a90003e092f2c003c1e49fc0070,
  0x12f0840036084b72d000408808604bb8400161e79e00026080637f0006d4802a08000c1119900c01608353d5000204803c39dddc003e0893859000020803605fddc000a6be1a0001a243dfc005808006a100d91480122bbc18000c0800c890600c080d808006f702d1b080320800a671eff34801036d5fc00ba021a98005a0801ebb15444c807a08016c307cdf0812a080136d03627c815c0800d3f0ff18c823c03019c0142684ee803125c96c4001408001df036034801808009253b92fc803a0313f80054680a300026080544101ea54801208003cb004ba080180800dfd0011f0801808475cd0000808040069600009608003f50047dc80f2080813100eef0813608560cb000084803c080266f01cc448006080002508000e361f801002c0807e7d00a768804201ff54003002832401bc0241fc0052080006b080010f02f89900740800593009ec0806408046df001ba8805c084bffb0001c0832a,
  0x4a8aa80046080001710e30c8026080079f048f1080040809e3300d158809822be4800780683d8000608002a1ba80748094021edc003609f71cd00001880140801d5304766080060803707000d948040bbddcc008408001b708001cd008155011c080147101cea4833001dd6403be7de0c8000c080058100ca20807405b92800305780d800ba08001f701d7bc802e080017b021318800e2b661c006408000e54ed85480300803325002cac80480832cef0000548012063450004808001b145918080085ad67000a80801337012520800403cb5800360800eef0028748054080ba79001c2c800c687294002c16de64005e1095a8000608021950342e4801a085655b0003388060080224b02f19880588b6908000e080011b08001cf0fc4dd0042080268f044eb88028082c8f700013882665f554c000605042006b4083e3710001a8805e46398c001437f624004c08024bb0e4fcc809c,
  0x821b7500010881dc08c530038a080040f01b79c8004029274002402385c01024a2a2800546ba1e0002a0801aa70080dc8006460140000c080021d1258c8801a02ee1c005a080024b00614080de08078c000408004253c7734804208000b30453a8803608047890062c480fe58841000460ac73ef00000c800c080092f00dd7c800e85eaf0002e3b05ec005a698ac0005008a1a5f0000a0804608028810005dc805a1b97200048bf6cd0001216ca4c003e0e9d50001e03860c03dc4fd79c031a082af2f0004a8803608003ad0149fc80661777300028080006b62250080260800df30355f4800c08412730000648064080094f06e154803c2547fc000c08005e7127fd4806208002d700e38080040800287009a98800808087a1005fd88006032d0400222a7878001e6869dc00e4080386f02d12c83545b032c006008062db0077348002,
  0x50f14c0040080187d0009b4804418ccd4009a02ae580018080189d279168801a0800eb900bef4802e0803dc900106880300a2018000c08002b36afc2080180800053080016756fd31007e08006cd7a6304803e0f2fc8012a080502902871c80ea0809d97000570813e0800f4f2a879c80da080007102dfa08046080044f00567c81560801583041e688026080095500a0dc804608006850c8370804e080aa570002c4803208079cd002d10800c08001af0d0ef88028080be5b0001688030125118045008000c51bf07880560823add000ac4800c02b4e400a8081de670001dc8028023964000e0803e770050d880240815bfb0017e0802201b35400803f418400dc525c9c0072080249b046440800808004491266b0806c0d95f8000cb08640000c023a68005aaaee44004cae234c002015158c002803afec003008013c31f32cc80020de47800c40800923d091a0801a517fc40022,
  0x80618b0154d88010ab0708000c0806377007800801e01c32c001e0802c2f0017e880262667ac0054039f5c0016080687100244880180aba38001e668db400d801b72c0024080010f0560048122db31c001800cfac001f8213a10014204c374013a01f7d802c2155acc002619d4280028144198006e432afc000663067000460cc77400382aff440004080ae2300311480540800cbb00630c8074080ecad006634801c1f182c00f608044db002778801a08002a5006b2c802ec496680008111ce8000a0804c73000d44807a0800871008ed080341ada08000c082dfe50009308072057cfc01760808587002ce082760800e8f004b1c81380800cb90156ec847a08000592be0d0800a08052ff019a64802614711000040800f0d026c5880021cda6400220c73e0005a080358f00042c80660801e130090608026,
  0x8000df080025106daad003c938d6c0026cc3f10009608141a300022480580fbcac00140801c551879648052080007f1637b880380736e8017e080804b00030c8086972cb0000608008dd4d3b7c802208001eb12dec080920800f7f002f6c800a08023dd001ba8802c080229f012910804c088ad2b000078805a02ce5c0008081967500092c802a1b7d80000408026f5002898807476e2b0004612e97c003e39a1a8002a08025e1001d0c8094080114703dbfc81280807a9f0010e4810e0952a0054c080748d002cc8813208005f305a2e4801c0800d2d08a30c806008066610021cc80060807a1b002ee080140730780004080006d08000b3029611001208354fb0001d48062080045d00a5c8800a08003b900972c803208001b706ea50800a029d9c00660800d1f53c4308006082cc8d0000e4807a0803607000550805204d9340008080032b009b8c8016180000b9e4db0805c08511af000088800607fb5c001cb2cee4000e,
  0x8000df01abc88312080002b080032922f25500a808001c1080039700e16d001a0801d350026908012080463d00b0fc800a08469090000488060058ab800f00800095044c58820008006cd10c688803c08155b9000dc08018080637100095080425f88a400de080151f000cb08124092958008a261f54006c0803c29003da48020080900d0002d4801c0c545400680f7bec004e0ec3980034061110000e0800f0b002a4c80065e9af8004008322f1000228801408002e71bf28080ca0807393001e3c8008a52bb4002a08582130000288054080017f6a3ee0807c0806c9b000408807405a200001c16ab3800420801607115254809602cec801fe05cfc4000e5000002bc7800c4de14cb7400f604f008004a080362302cef4802a0800089523af0805a0800f6b006b6c801801aa64005a0404a8000a0802a6d000594800e08002c501be788018069e98004e081edbd0005b480b208030fb08b6988042,
  0x903e1300003c800208035650049a8803c0800e7d000fb0801e088186b0001248064ca91dc003808066d1001a5c80ae0800b1190374080ee080037701101c802610544800400f466800024fe314000408002e746b714802405e0440092d3e46000180805a3b00035081120800aed829f2c802a0800c5b005b688050d675b8002a9ed0bc003406135c004e080094d143b80826008005c9155540801c080451100046884d408011f5001e60802601ebbc00520382b0001e080154900bfc4801401c2d4001c068bd4001e08003370749588032021614007608004cf007d28800c7bf030003e04e68c007e0801c27003688803c0c4540004808041ef000df08028080023308002cf0335a100c0080172704e1208030aab800001abeadf400040800c3100147c804e080002b080058f11767900200808995010628801e0806731019bbc802a0800f170012c8801e122914006c0800b2900f8b48106,
  0x1cebcc0030080074500c3d480b207887000141dd8780004189f60001a3e2de4000a080017b03e7d880ae0810ca3000504805008225890000bc83d2083a685000088851c025a800018080442300367080460817d7300036c807408019db0aa9ec806c081391300041c8010080092b04b33c800651bb98002009be58001c08002e708eda0800e08001d3018ff4803a1ceff0001208031430085d4800c0804229004bcc8006042dc800426c018c00383fd69400040801537004cd4804a0800463006f888016020724000e0800a3d02c4d08010080554f012570803c084dc69000078800808001cd02f3d880342111a00066563afc0048bd66fc01585f9a1400520800bcf040bf080aebac4a4000808020270127f4802a0ff290001075ff300012080e41900048c81f80971ccd00000c806c580c8c042e21a04801900808c8f002aa880a408000590315e0806a,
  0x58e58000362a86b4009c093c34f00001480220800209007758809e080cc2b00029c81200215d4021c7ff24c025801e58c01900800c6d0094d480200805413002894800a080029506444080121d2a7c0012080017f14e638801a08054a9010ae4800a09f810009c0800115022a88802a080549d01cbb4800608005b32c3a788138081fe4f0000788078080636d002c888030080028d0ca848803808000c702b6b880540809a9d001ac0809608011e70c1f9c824a08007d3868500805a4a679c002608004b1060a00801204c66c006c0800e591b7fcc8054080145900ea34806a0e13780308049ce802a408004930b21108014396f98000a3fc0b4001208011590119108018199da0002008026290005e0801cc26ef8003c01e27000840800955001fc88012d585ec00020815073001480809c757948012008071ad003838800408001fd7fe600802608007510362cc800a01a9a00086,
  0x82cda10004f480a0066d74000608092570016b0800e72cfdc00043e2b0c001e080069d1c9c5080f6080006b080033d03dced0006a9da180018080157f00289880200804f3f025f5880120800d8b00bc8c805a0800d2d00ad308004080013d080023903c0d9001a0814afb000284802a08000c701b9e0802856829000442d801800040800427926280802a0802419000c24803603fe4000060800dc90229a4804e080210d00247882420b8c54022e22da28024466d1700018080044901b480802408008f999124881569082ec010e080061705db10800c0258a8004e080d87300021c80906461f4001e0801d89009de0807e08005cb0039e4805450bb54000e04f720000608009c7003914800609a9e80036099feaf00001c8028080095900234c8080080155f13822c805a080289f00204880dc080015123ec20802620371c001608024d7009fa8800c080e23d001a10807e08005092a9aa4807aba21e00030,
  0x7567800020529c4003a080011b036b708020080046902651080420d0bc40034287b7400c0c5cf1c003c0826fd5000b4c806c0488ac00620800d81041b90803408477550000d880b402b5000344080058100bc08804c0802c17031e6080aa08005fb276f7480960707e0002802bbf000140804177010c28822008004090d7e9882640803ba50005a0802008003a115f520800c0800a634b61e880286c5628000607b17400c21f3078000a0f042c003801ccb4004008005d110148480060800b030226c880360801b9d1155848014022964001c04a274001aaf5e48002a080017f0099ac80a80a8fdc00420816097000110800a0800c91003ec4803893592c0180a83664016e0800b8901e370853405bb6800600801613199c288052100001d665cc4800e0802581005d38806a0813d1500012c80080802f1103e794800408018df01ef9c8096cc38d0001a,
  0x49f730027402d8e800327de934001c0808003001494803e12acf00058080010f0a2900815e0804561005594807008048970083f481e008000df26af0c802c08013ed001034809c08000fb07e91480f008066eb0055648016,
]

theorem S0 : RSFrame.seg 52065177000000 52065177997532 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410145540100411054415501455414014545445555551450510501555455155541510515450555554515554455551551455555515515554515415455555554550411454455555505555055454554555555454555155515555455555454555554554555555515555555555555551554510555501555555554554511555555155555555555455455555541555514415551555455555555515555555555455554555555555455555555555515554555515555555554555555505515554555555551555555555555555515555554555555555555555555555555455555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065176991808 0x0 D0 7608 = true := by decide +kernel

theorem F : RSFrame.finOK 52065177000000 52065178000000 52065177997532 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410145540100411054415501455414014545445555551450510501555455155541510515450555554515554455551551455555515515554515415455555554550411454455555505555055454554555555454555155515555455555454555554554555555515555555555555551554510555501555555554554511555555155555555555455455555541555514415551555455555555515555555555455554555555555455555555555515554555515555555554555555505515554555555551555555555555555515555554555555555555555555555555455555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065177 * 1000000 ≤ n → n < 52065178 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065177000000 52065176991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065177 <= b) (hhi : b < 52065178) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065177 52065178 RSData.cov b hb hlo hhi
