-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065145
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:32:24.914146+00:00
-- url     : https://prove2.me/submissions/6b18299c-6d04-4bc7-b7b1-6ba199d662bf

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065145. Every even n in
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
  0x9adc80010080061f416e38801a08d1ce300001c80100806a93000654801215393000327e6a34004c0800623206484807e08392800660803ca700131480da080c4f700020880ee4238c400063afb9001ee08398470005cc80fa84bfa000200881c850000a0802a0800c2f0463cc8178080a39f00024c82d60803367000510818008017f300729080f63fa92c00381b65d4002267f470001a080030550e3e4800a080aa6b000438807808041bf01ee88800e5a770c0006080975d000370803c08004c705a028800a09171c00680754dc00060b46b800123616c40004081b93700060c802608000a702cfb080360802b6d00100c8108081486300011c80063adf48002e08005bf1fc05c806e0800373009f10808a1ab924003408016bd003da4800e030bf800540a5a3ed000010800617aff40022080048b8bda0080180b18d000264cf7fc008a8dc85015fc,
  0x23bdc012cc8dbbc00b20824ca90000d8800808002650f0488800c210710005208004a900696c80080a99c40034080aa810014ac801a707f6000a0084fd1d0001e0801411d578008e080cbd70003e480061f959000a209296400300802b4b046e0c802402e16400c8504fbc001208003293737b0802808183110011a0800808019cf0009b080580274e0002a083b32300012c822abbc988023402c4500010086f9fd00003080380197800040080394d00090082c684350c023a646700001008001d32cb6e080a20800511062724804e080095942bd00800c08012bf024678804e05f8d4000e0801cc9001f30807e080055d03c244801205003000181abca00016687e04002421b0c40048335dcc00265a2530005a03479c022e02f480008e08005510051cc81a60a757800061a4e8400100838440062,
  0x89771700002c801c050d8400360802513001728802408004b10bf4f08020082a6910000708030080127911111080160801df5000ad480b408177350003cc8024080122b4210d4800e815d6800162e704c005485bce4004a080021d0c28108096080b1b900067483fc078b9c03ea0801a69012f38801c0800493073ce0805a080883d00096c805c0810c67001a8480401684d40020ca11ec003408001b106e454803e4cb13000280802635003600801a05e204001c577dc4004808016930092f4801ebd69d8004e09cf24005a080020b060df88006022b24003c08a7a0100008480080cc1240016050b080006080eee1001914803208016190013d880280ddfb8001e0800c1102c8bc80c6352350005c08004e1187a188022080014b05f13c80068b3a58003208112b7004894808a0800943004a90808408011e700c2d880f408002b301f5c0803808008f90988f0846c0b5bd800f2,
  0x80009508000ad5b0c99003c0800107142800801e1d7234001408d7d2b000014805808064c7006954800615a3e0004281e214008c2704fc000a08017b300267081e0080cb35000e1085ac08008f90802f880de080762d00906c800603e85000443b4988009057e94800160802cff00762c806e0809445000220801808029e3005c90800a080102507497c80500dbb74002a08f2905000028805a08025270007e480485dc6c4004208089cf00796080540805293000338801208008bd0053d4800c082d275000644800a080003b080012516f6090050d124d8001e0c13fc0064080f9e9000984801408000c108000c78505dd0070cd293c0096146fd0000e022324010e080013d06633886965ab5b4001c0418a4003c09be6e700000c801e080f8470031808044bd40e800640802c570011d080720805b1f002f34809e06bb90009408022250043f8804408065b9014920802a080a3af0009ec80040801c3d0024248044,
  0x8005f31113cc8072340458000601abbc00149ac054002808028c100288c802a39e670001e080919d00314480080b5cac00a8740b5400e810000b3019104805a1398900062085563f000044803c0806db1001f6c800c0800dff2c7734801e7d2d0000be1ed5fc009697ff68001808110f50025c88012080069d1fabd480f2028ba000300802ddf00cac0800a081ba090000e4801e0809d970003f08006080509f00501c81049e6e54000c0800a81019d84802808009fd0047f480122899b00084019938004e08000435db784804a080099b05cd9886ea0cd915f00000480a003ae3c001a0802be700697080c44148b80026107ef4000a08069b5019f08803c13287000420800e2f19e8f48014c1b5e400f66b66f800360816b0d000374806008000ad03d1748004d73754003208182b10001c080c0080017506dc408004103ea800120846a3f00009c804e,
  0x37eec40006080009d0800139016da10012067434002408001a51f49dc801e500a48001e25c29c001a0837fbd0002a880165023ec0012080545f0009d8801e0fd8cc002a168dc80012064f14003002d2040002c4c16000a03d22a0002ad65d1401b0080085d897504805a131e08006c57822000080800355da0a7080480800283007dc0801642d26c03a208002e3041a908326080023900a58c804e089c7c300006880400801615028f08806202df64001e080d0bd0039f880180800f29002f98800408041150018f0800c706638000208004bd5e840c803a08292030001e080c2080502900938c811817accc00140808fc9000e3c80420805d65003340803c08005e704a308801602c90400600805c2f02616c800c01bb3400020c28c0001c080017508002e7046669006e08001f70f3b9c8076082ecb50009c08078023250002c45c008005a0316cc06ac,
  0x8000e9a3755c80022a27e0005408007b503b438802e1dfe5c019e08001f703b76080800807e73004220806a02efbc00020802f4d0009388012081374d000b7480a2069460000abbb17404be08023bf002ef0801c0a954800200ec948001e0802db500179c803608016f9014ef080040800481004e1880ec0538d0002e34d07c001208001c9008a3081ce08000e52bdfdc822e03e358009c080062f055f20802a03d20c003e08001ebd6fa30800c17142800300860f7f000218800c08030d706c2c08030080085d0effe0803004ad800028080103f017070800e08014e300d10c800427f4a400140cb817100000480a0080c22f00057c8006080044913ba3880440800dbd1cf55081861c2b6c03e410e0c403ba645e08000a08069df00024c8006084f1800860802051004dfc809605acb0004217ebbc003c0b708c0024101464005e08006fb006a508042,
  0x569a8800840801c450163a0800c0824e0b0001e8801e12acfc00580806b0f000a8c801409e7eb5000014800a08014e30bc520800c28f7b8003c0800bcb048ed080b60800a63001da4801002cc04044608000fb00e378807e0e13ac00b484199400400811b1300018c80f808190f300022480760921a800440800c77213bb080461b9e340042a3d1600018080132d0270f0813806cc00000c3d8d98008c11f5f00088082ca2500054080360298440014af701400460800e2f0232e080080801b31192cb0803c080094d003a4880cc081069f00418080e242e49c021608020a1001e308170080079d74bf1080520809a130019d481283e948c00cc080043f0061b480d23ce48002ce08014a1004c1480a2080083f009c60802408008bf114978803e08067190078bc800a7046e80008aacf08000a03483c006630e898003e04a0440042081cf2b000b68803a,
  0x2cced00018c40d80004808006d907bd10802e08001a305175c80860800043039bd8807608004bd01adb48038080118300289c802e08003b3035a30851e0804e5f00d21c82a6072fc8002e081647500042c8068081095d00581c801608001a301daf08024383cb800a864369800c20801ad5040f0481b60dc7f8003008832f30000888004683700001208002591a4e4c8012080834100be08802c080003d08000b51867610030080020b0800503008201000a1c4ea4001408001df03cc448030080a6e70005e4800408005db8198dc803c12faa4005c08042c501fe748004032874001808023d5002cf4801208421000ae0802eb7000bac8042080146f000c3080780800ffb006900801e243c54015808038d70173ec81de08005930fae188060080b01b00055880fe1f73240412384af8001808173d70000a88006080018d0487d4800828b754000608006f704ec2080be080e1d1000ad4808408003df46d3f4805030ec9c008a,
  0x80148d0271c880aab65db40012bc446000340800c7300688880200803d910092788030b917e8001202494c0060088cf750000ec80a8080149f150b2480e828ad9c01583a8d940354080002f11103480b4080357b00184c80d20800a97032050816203f394004e080010f047b90808a4acf5400220800fef0ad17880440808d0d010a5080100808c0b000210805c08003590dc438802a081f58f00007c8058c8c5bc00860b72680040081c05d0016c8800608107db0002348006080229f002850804406782800220815fd700168c802408536f5000054803c1dce5c0006111be8004e080146b00186c801e0825c0013208150350016ec81f82cd87c0500081bc9b0004dc801208001b7013588801e080043f2b145c800463bf1c00320800cfb0467e0805e08353930001d480020878200004080170f03a128810e0730bc002408005a7868cec800c080057702112c801a0221a8003c,
  0x8003f500918c801e06bfd00008080002b4360008036080033506a2c4805208057af01359080320817dc001c0801ec7001f14800c08077b3004a3480080626440046085d677000120801208007ed05abf48030080462501bb04801a01cc48001e0800f0d0bcf4480220808c390002b8807208000971187c4802a0800aab041df08054080e4f50001f8800e08003130800449018ced00300800095080019926bdbd00585ff37c000608065ad01113080262c20c400ee41a6180468080074500355884aa08002a1137994802010adac002208001a3036a80800e08077ad000d2480700a41cc0032048ca0003008016c3000ec08024080052908fb48802a741d640004080044300483c80860814f21002e1080100809a8b0003f0800e0804819000bec802e080076d05c65880080800f4d109da880160800cb30028ec800608150910004b080140802029003f98802a04e814000c07e2cc0028080524500900c803608000a73a96e0805c3e57d80028,
  0x9588740012080120d0ae97080820289ec004e080014b019a10801e182d6c002a08018ad0fd7a0803cbf6aa8000c279690003c08035dd000468803c0bfa60005008056d500aa80805808013370856b080547fb348000e09f44c000a0800359008988800c8fe260006c08000c1080030505d79903080a2888300000880880801b47000d98849a378e0c000a080033700eee0800c0622c8000e08005930334048024056c0c003c080021d015554808e080064905e2f0809808014591085e080640313c8012069b598006c08006d911aa80800808063410044f08042080602300ae448006096fa00040080003b050a6080ea08002c501c8e4800c20376c00147b59e4000c0ba8cc004c046b2400020800c8307edd8808a31c0fc071e22e228000e080067900dbac8040082a57700006c8078082e93f00063c803813574c007e07da5000760803ad50494dc800c,
  0x80116f0052c880242440500062080008b0248a480d80a6c4c032408026c90100dc807008001672b050c813e037458001408037450338f0802a080017505385482200ab225f00000c80783fc59400420802a5f0026e880183234d8004464c1b000c40802507006708802a08009a9003ffc817c33ccdc00460805a3b004bf0800c086a5190000a8800c08009850049e08024cb824800083822580004080051716b60080320800fd902f50c80ca2c62c8000e0811e7300034480160800509007bc080660e69f40008480b0c00e4080543b00036481860534500696019c24006c0543d4002888fa94000615e6d0000c080baaf0035e88078a4e368001808001c1034d58800e01c1b4002401dbac00220c3c9000180815f43002160801e080059945095480a808018eb00e22c8036080548f000c48806e080b34500127c804620c04000128e188c0014,
  0x4e82ec001201aec8001208f97c0006080c395000318803c08004cd0051c0800e0d466c00280803edb02876480420803145002d908014081564f0007b88046084173b00033c80b408007130c432c800608231a30000788032080134f0434cc805a080a29b00401080401e82b00018080016f01b7e0802a0c374400ae0806bbd014490805657abd4003463111c009608000e505f85080844cb61801460800883005974821c197bac02d00250e4005459723c004c080aeb9003444801406e014002210f2a80032080222100185c80100805f110203648018019cd4003c0801279182ab4806e09d1d1900001080760800313285c9c805a0c039000240805a6701465880840800f6b003a20800e660824010e080189d00fc6881d223b4dc00020814927002380801e0800f5900dc9c800a080022301a250804e026fac000c03222c00028565f8000a080065b92c9dc8096,
  0x80044900ac2480760c3330002a081d05900018c80c85257640024080095f02e3c4801809d4bc002412dd74002a0475a800c4082b8f10001508068090760001c0800773b00a188036082bbdf0005c480620f4bf80010080800f0003788140031c5800160800c5f004c2c80a80816e9b001884802c08006cd08006d300403500760801a890008e881760814ddd000164800a080bdbb000c18801a071f5c003408009a3052f8c8242074888005e0800cfb76bc9c80b40531fc003008008f93dfa34823a080002b08000c7057c01009e1040b40004080854b0014ac801e0c4f80001208043570003e4801a0800655017ff8801808091db0013e8800c080012582d1e0802408002e3041bb8802206879c009e080062b82b398806c080395b0184c080280821535000870808408003a10800827006049002ad03f8c008c04714c006c24f77c03a20845e5100022082d001a1400210080084129806080120bfe5400b8,
  0x3618802fa083d7400220807e67001d708024039198004808151ed00274880660800df30013d480140800eed034f4c81184b314400240800f4301b42c8050201944007008005d104c77c8038080062b0f1a44802408001b1017894803a08219f1000660801e0823e67000084801a083f0e50003d080783af0000066080091d6f0c3480340800a9f00b9c4818c08007090147cc80ce03cdd8001013d9b800aa080028703cab4803408003df012c0c805c0801181014cec801051a644000808023f300a42c80820205b000aa0b82d403d00800607016f74801a08000a314f078800c0800989004cd080d0088c5030000f0821c08006cda1c958800e0804d2900dd748006080b11f006590800a028adc000c6674f400245781fc00060800af38927708008080026b090b80802808001cd2cc07080240802ecd000828803838fbb80096090585900001c80040803215019af482a832158c03400800cb901e564802c,
  0x80280d00114080200800eb10011008010080458f0023a0800c03a6080014174e60007008001330678c0806e97c52c015c01f5640010086f2ab00005480060801fe100120080440816a6b00086880f604cef401d20806c67000a088096080346d02b1948006080042702d2d0805c0309b8004698facc003c039a8c000c07db14008a0830db500013881640801c2b006100800a1d460c00682c6e8401d2080b53f00013880a43f455001f0385a10003e05db9c001808044c90515748022149fa0000604ec0c00440800c950066f4803408bee25000024804e08000ad08002e70dffc9003e037de40094080a0df0008dc80f02b125c007a09251c7000010803611f7440024080127d000f4c801e027320002208024df111bdc804a40a09800ee0800281026034805c08ddc5d000044808e045d68002c0800595004280800401bd68004408010fd09bc3083b4,
  0x800e713b9594800c4ca90c003a648e88005008b816b00008881e00800f950015e881f601b8040018cf0b9400fe091f851000040801e10451c011401b0140064080085d0d536c80742aefbc001e077e9001320550b4005809dca400b00519d4000a080041b7a0208801e24ad64007e08063c1001950803c080064d60c138801e32e86c002c08001c9026fbc800a0302100024085088b00016880140800611004ba0810c431f88013a08097a5009f2c80941f190400cc82de5c03ba08000df017220800e01e7b4003408015c1113c7c801208014cb2804b88026178694006408021dd0c26dc803208016ed0161c0c018428c500036080658d00040c8034080017bd98654803208007513ce2b8803608003b9005d7c808a080532300321882e208002c500edbc81ce0a4bbf3000008802e1575cc00020806ca901911880181d3728001008031b10065b88084,
  0x8002dd04b5c080100800d552479e08002079c34002ac90aa8001608026cb005e44801a081e887000b1880040a5de0000e0806b39000364800c0a05dc0004052e2400a8032a6c00ba080158f01ea20804208001b7024c3c80087bc92c003408000d30b076c800e0800c31001f7880340cfc60007a080244d00a9fc80060977f79000020800cb540c8002a9466fc00ba0c3b000054047858003c08001390151a080060f03a400180c3bd40030083501d0001f4801e08028f7016328803c04cc7001666d986c003e400ee8004e028f04003608a8fdf000040800c170e88006c082d365000b308010080486d02e5f0808c08718430000588060080a98700b0d88196066fe400200802c81002c14804c080446500f2f4800c08031c307038c8068080064d00c7e4804c09080ef00003c803cb99cf4003e08005d143cca0805a02741c004801beec006c,
  0x80285b001768804608440210000fc801208003730800607004219002c0800c7703220080220800301136efc803208071c901620880220429cc0066058a88000808003a91c3268800a08505f7000234801208002f535ac00808413324800da04c66c01f84c2bd40558080431f00c1f480763e5878000c080b413000ba0803ecae7e4002808001f301149c805401a10c001a025ee8018c147760002a674a7c00100943bc000c080003b080023b1ef7bd001e11afa8007a08001a3080075500f2b5001008445cd00015c80180801039004b9c80141a725c008e0803e1d000b1080440800647045328801008000c108001bb1ae4e90054080a17d0006c080301f69e0004a0801529171dac8004031d7c00383c30c400c4100002f15228c804a0b8a7800420800a21023f1482e6080041956ce688132080123700230481e61b27a8037808003c70058f8806e0475b4007e61505000060ca70c0012,
  0x800827077c00804e080276d001054803608023c9001fa88024080024b05fa5080c02209d0013c9672a805c4080079fbe97d0806802cf20001013764000140800655095758802408003d70043d0803c02bef8001e0808a350005b480d20810e890048f880b434ae90001e080c919003304803442e964005c08008bd272bb4801c0800c2f0018b480080805c3300053c801c08004d59d332c801a56b40000d21763fc004274e8e8001c080013d034f20802a08069c10003fc802cad837c000608178df00020880228a066c0008142b4c00240800bfb09096480100808c990015e48050325f9c002834f10400780cb1e4001e08001df0094b080260803d1b015c74800a08009d900d770805a0800257080061700f955004448efa40126112e280414306a0002b8080012505057081ae08003770994d4802c0800133080013d014a2d0040085f1050001bc80068730f000143224c80090,
  0x8000fb1c08a880b008082810006c88052084e2ef00012c80320851b0006c042fc800243e0ab000220807d45013e3c807a08004556c2398831ea8427c014a080a7230005f880049ec6a00084080377f0735d8807e04be4c0078080833f002cc4800e08473c3000250804e0801795003de4801c08001af00de6c8008acdc7400220800061077748804e0800115080018501944d005415d38c009208002e34d4400841808000c70adb50801e48aaf4000608000df0800101093529003008000c539187880080661e800c69869d400640812b87001fd4810e01b2580158085e3cd0000f8800c113ce0005403837800100d999800b40800209062670800e59190400040801ecb0cc12c80120800a1300c9188014080025900e240807808191150007d0802808700000660811a1f0026c480780830c0700005480124cb1200014059b28001c1b89400054080337303c5e8805c08055f3005de08030,
  0x8000fb080010d0102a900ec0801fe701db90809a575a0c008c37b904008e08281ab000078808c089054d000050800a274494001407d014003608004a9010b28808862c6b80002080046381212c80b2cc051000e013f090009c84c99803dc01e360005c720718002208001fd00e1e48024916eb40036024c30000608058a9001b6c800214fda0005812edf0006202c0540096834ec0005e08009ad02f2bc804e08003df1342c8800809c508004c074dc0002420a82803ba05e82400260a7498000c0fc0e00018084efd100011080900683500058085f20001e08004cfa3dcac800822f2c4006024c22400720800da37dd590804c08000c50ff49880380803497073b68804001b1c800440807bf10005e0811e92f36401764b71a8000a080b0e100042c8032083091d000100803402bc380030,
  0x1bef8007e080229f12ff34800411174400a42fff240060080049d5e210c80460c0c000032080079f142e148012662be8003c0803833008f00802a5430dc0040028224007a080692f0003e8803c01acc0000408041770022f8802603e2fc04865574e000900801a4d01a5c0801008000291852e081d0bdba80004001f200000c1a7b88001408001e70c1ac080181bb770002201a85c008608c60490000408012221d5c002a0803653000b38808e086216d0000248018129cb400360802ce1006870805c08005c90e88688078120fb80028312348003c08004c1007fe08056080025f005e24807005be0c01c8cca5b4007e6dc2d801dc083c9e50005f0810e080026b05b7d48094080030508f394800e1d48f00034080258d001c088014080332f001760802408d3a650000288046ca93740098080229d001a4480a6080321700213081a4,
  0x80051b06816c821808017b9006db480582047bc00244f32fc002a08007456f547880020805a17021614801208028ed003110802208a7acd000024801e080099b1667108032080c1e10060748054126f1c0016080044f0323e8809804c37800280831ee5000318805a1df46c001208011a111940080320800c91015b448036080076103439081fe4754e402ec0fb8bc00a208005ab008e38807e02178c005c01e98c001c08006c50537b4804a0800dd302d4188184080134904887080022b5b0c006c041d440232080308500351080e647c62c0028093d4b500000c80380812b5700175c801e08007271b6b3881023958ac00640807957001bfc800208097b1006388801c18a680006608006ad2cedf483b40c91ec023a080a2af002088808408007d3058c508026266b0400047297d4000808003fb018bb48046238020004e50a2c40024082f11f00018c80140800f290012f4801e,
  0x33e7c0552224f88002c04f270000408023ad01e138800819d9a8006c058d000018047690001c080010d612ee8801416d410009408009f56ba3d8802448e70000860f7f4c0010080006d0302c4801803c9b40038088fc0b00003480240800d8d00268480ae08007b506cdd0800a1ac1cc004209bc5800260440e4000c08000c721fb74803c52fa4401440805e1300059c87b00844177000044806a2638e0007e080254f000b4c808009d2bc000a07cf500008080908b001f408012082fc95000754808213621800380805e9f0082b8804012cb88005c080cea5003c50800a03906c000208a0a83000058803a080010706c87c804e080059f0039188020109208008e76e5c4000610c860003608039a700222c8008080247f058bec805208028f7067ec080f80801d4b008ed085261728e4003c01a27400a40456ec0088,
  0x9011a9000058800a227ae4001e082bf150006a88072080038b0ed27c800609558fd00001880187efac8003c0800b7b0bb59080060565d40018080022d008514800c0837493000294800208034370198c8801639e6340042080006d96016881a44ffec000de0c1dc4003e0805bb10131d880400800025080002f5b9db9003e9a557400360829b0f000220801e080881f0019e48046022c08004a04323400d208003c7949ae080dc08017b90086b88164096c61500002084920801f9701c4a4800608154fd0009b08048080041b0072a0801008044db01344080183044d000060314dc00420807d75001500804232984400e4080570700174c803c0802c59002c04803e08002930080c08030051aa00028097830009c080121f001758806c080392f007500802023a7c00004befcc80018019f38004408005cf5924008048080028101b9b0802a0891c40018080017f0166e4819c42dbb40264,
  0x2b63c0034938f640014476ecc001202c0180010100000d0800067823699000670d8d4002c121fdc0024030c64000a0800cc701bfa8803c03aa70002c10d22800607d75f8001c8475c0005406bbf80038080204d0045c8807e0801345003f8c801ec35470009c01b5f8005489fb10016e61556c0084a697fc020ad0c7180064583110003808061870213e0817a085cc1700029c800a080136900ac98801842106800660801c81052d4c8114080024b00a104800e0801f5101e0e8802e080035936e73c802a08051f501b858808410632000120804a0f00077480301a1d1400200807a93009dfc804608003fb084750801208030df006144806c112b6c0018080582d000edc80200589fc002e080067900aa2881b6080065508008150023c500602ee774015e0e836000ba0800b3f17299c83540a0a6c003c0802441000eb4802a,
  0x8b6a97000020802e0801f49000954806e080090700cc6880600898abf00002880de10bd6c02325c50c800c835e56802b8081cb070001b8814e250d1c009c080085142615c80a40815a1f00010c80f013eb2c003a080007f0800481063b89005008016ed007c588012040e5c001c17358c001a030fc80030080089f02b5288076080c34f00963c8062348cb8004c080103d0ed0c0801e08005ad0325ec806008992b100003c8018531dec000608010212d3408804e0483fc0122a448d800880800a6f025ab8807408008f5658f1084300835c8300009081b8085756b0001a0801601f53c02e2080092500e31080122c4804001808020c3015b7c801e76d8e0001e03c2f40006bbef180032080062f00328c8016080011b08001cf03aab90032421a0c0016153e58002c08028c1000e20809c081fd2d000088801e41ab14004e08019fd003a3080700801f91000bd08006080002b83b74c8044,
  0x690f40003408002a524745880360ec844000e0800b5d0f69d0804c5dbb08001408688f10001108024020ff80028080018d0167888044037f70002a945d7c0040080eef10004bc80085ccadc0094080074b013bb4806e0800607005398801208023c900b5ac80061c3b8800306a4978006a1e4f8c002409768c0006ba6030003e077b3400164976e80026a98aac0016a7b650000e01d05c00cc080011504cf94801ec92b40006608266590000bc812c0890ad900004485a418401402a80808bd50002d48054080091d02c674801c9207fc0002080019916f8e0802e04ae74002a0615300002344a5c0016080001f080024b188c41001208002a50413dc80f0080061100276c801a7bd918000a0802ab909291c800c08038b7005514802c736b8c00281926b4001e0800e9b002808801802d498000e080ad53002cb48006,
  0x80015b1522b8801e272a6400280c027c001e0800da310d490801e050f3400120800a6106aef080bc350128001e0e0384006a08071690002288060022c68002c070ff0003608030d107d59481e6080ac150012f8805e080b249000a5c80240334ec003009a89c0098080f02f000bec864e0abb539000008800c08076b70019f08004025ea800ba0800e8709405c804e7e83b8005408001f3022f50803201a8040010acf23c003c08049e103e934803e0800a673b20b880340800d2b009810801208d80d700003c804e08000e935d390800208001e705e7548028a6fe3c00180800355207864803c0819f030009b4807208023f300e6d08036080b1f500036c804408006fd1346ec801c0802351003954801a08024a1001d5080300802755000ad08034068b98000e08027ef038a148060080a4f300587c8006049ac0016608002dd01245c80f00800c9d01ac04814a04d40003f608004d5009c3c82ea,
  0x99409c003608085a30025e8801808008150025d8802a0351f40022383850002408000ef0190f8803c080ada10006f0800823c8c00006083e6230005bc8036183e3800280800c91821418806e0808be1002704801e0387e000703e0e80056a080949700083481440b60ac001a0800a21189110800c08003ad00bac8805808000710750a88008082cdd3000b08801608055510004748036100001d080002b364f81003209c9c400724d9d08002202fc7c001e0801d9f0167b880440802239049750801670ed44000c25a42400080801591000bfc806c08011592e5cd480960805ea50002a881380a077800de0c83bb9000004809c45f59c036a5d0f6002d808476590000b080069325fc001e0c16a8000a2e23fc002437b44400300802e5b00069c800204a1980046080356501cbfc80ec0287e4001208002f907b6e0800a0800a6f691e9c80cc823cec006e,
  0x12337c00665cb7d8001c080002f08001070f0db1000c095748000e152374002a080756b002d2880040800125a8a08082768ebabc000893d484001c08000073277ec813e080c4f7003510815808c3559000020806413b5b800240218d00014090d18002a191d7402620368d0038c44af3800068e92dc00300828dd5000224800654fd40000c08009ad01a51880042816a000d208033830324cc801a0803c1700417880d031c7b8001e09492c00240804f6700336c801808090370040d4800e0802d710317088058080213500133880500804fa90033b8804608000a708000e301d22d004403a41400402832e4004419b96400ac084cd57000054801a08b22000400556200138165810018208005a770d1a4821408023b1005dcc82585a252c001e092f880080081b953000988800494671000a8082f1d100018081c40801843054b98805a,
  0xd4b4fc0126235b08002808203810000a88060080014b16cd2880240807877000600809008019a303a9e0806608010bb1706c4803c2d120c00cc08008690109ec80feb16ad800880800a9f0020b8804a0801f4b0011d481567d3cc8001c0e3e80003c0816c39001d58802a080012517f3f4801e08262a900052880800809f7d0013e880540804997038cb080b22e352400f804a32400161800005d1667080960800293236d2480b601c5b802bcbd5ac000b60228c4007e08004eb046b68806c085cc5900020080040800137086c58801e08060400062f5a700024039a380024080052709402080680a34193000010810c062f8800b602313400640d125c007208022db003f60801e404604006e0b0a98000c50a730010c01c9980056080786d010fe481d201e9d80032ac2f4c03700800095029ff480180823d0d00042c8008073a740078,
  0x8000bf08000e97f0ed10022080a2290033e480740859ac0006080f637000208803426c7f0005602cd6400040db95400141332640016aa82d8002408001b115504080680800b510255b0807e0802d3b00260c800c0809d6100a714801e03056000e801a1f001be100c3401bc024d84018008060cd000cac800408001a53bada4800c08016970236ac805601bdf0000a08005b3873bc480d4080016f3012c480b2085c7c70000f080c808004a308005ab0064a1023a05fd340018080038b00a90c80d002cd8400420800f7f29ef98800c5b2c00000c0801c8116b678801408003f5729940800c0803b89017f08800ab03eec004e080062b075a6880060803e1d00168c805619394000a83a15f0002a0837ddd000094803c0817eff00037c815008013ff134a34805408016a9013624805809a2e3700000c8006080c613000420810e12decc0002080006708001333aa20100360259dc007c0802ce10313d4817c,
  0x8001610db7b48018080e2c90010dc8016071a48002a36e01c000c02a00c00502c05fc00040805fc5002964802a080024b0800463009ab101080ec6a0002c0800dcd00e8b882340914e9f000020804e048a1c0004be72d4005607751000160803983012a448020087240900010c811260ef40000616959c0042054e70000c081b5c3001398808a08005150048e48008404af40046289338001808009f50348a8806e0d76240070031464002408004eb04d454800e080095f04dae8806a0800af107dd0c803c08dd7400320801a8700098884ba173004007a4dbd00000a068e74002a0830eb3000318807208037f1002e14807e1e220800080383a80016086f2450000fc80143b6d74003c081780700074c801008092b9004a4c8048b8887c0012b084e8004808000e908001850479b900a2080a72300140482ac0801139003a74800c08038e1024414804a,
  0x80c1db006bbc803a080028300619880600800511003bb880504c652800d2080baa10012048082082351b0001508402080560b01190480261a0020002a1ffe8c00220a70b80054035e20001a08108f500018480060800b9b0042e080220f4a1c00180a2342f00000c803e0801d6900889080280382200026022c840036022ca8002a0dcc54000a0800f07001140805403a698006e0801bd100193484e605437000e4197fa8019808c24800f4080bc770081908114080b1050029e880320afccc009601e4a80010081d081001638807e081fa03000bf4800e1297a0002e0f765c000c070674001208000b32688d88002a4896c000c8b59bc00ee08008530480908024080077901039880a208008272af15c8032080002b08000c70a56e1011a08019a3042484808810b83400060803dbb003b70806c080d84d000b28800c08061c7026760804420ac280552,
  0x80d58b0064ec80360999f0002a0800233056ab480080803109016d8481c80806f83000454800a080060d003828801a0446bc001c0800aa902427c808c284e54002a09a85000060800c611902bc807610b498001a08bafc007ebb4a68001c08009490055b0800612534c003c080538f037734807e0316500032081cedd0003d480ca0802e7902dee8810e9bd0b40114080004905c21480f2a78e10026208032d102c48480c20801d530017a8803a0800fbb00cb948062089bfcb000050807c080013309d72882c08753d80154084279f0001b0802c047db8001e0802e03084adc8082080536301567880480805ae500676880543512a0006846d63000122164ac005808077a7005274801a080028d1aaea8800a04bf0c0006022e48000e0d49b4004c0800259008d5481b80802add091ec480a008010c91b1764805008058bd01c6c4800a58179001f410d308001e,
  0x800dfd037604801c09ac20d00000c803c080023306e91c8020078c1c000a0694b0005a5ad944000e080003b08000491a69c106d608022ed018564801a2919e00034080040702e8a880380800dd500261880540902f410000208010080118d001d40802008004bd00eb008004152148006e4bbc74005417233c005a0801e250142408016080707900038480320800eb7007b7080460801d230dc71c8078c5afe4004408099470019cc805a023048012c1af560000c0803a1f001fb880640804121000b40800c0cf408002605871400340807db700023480120503700068373a80018608001fd00d41480a60854da9000078801e0800377017afc80620819ad500018880acbc1330006e080c853000c1c803608009255624d8801c08000f10ac590809e0c30140046080015b00bce880ae08071630005348090080033b00f714840223fe08000808dcfbb000068800c08001eb0177e081d408098fb002bb8802e,
  0x8006a364082c8054499cf400601bc62c0042032a28002a6cb0d404420800269008fd080d29ad784004850769c015e080565d0022a08022080108709ee74808c08008e9c94414800c1b628c0066695da0007e0801f7500151c808e914088000c08000430e51d0803c261f48001a03f62c00040804289017ab4802006798400180439dc003408002c5007f44800e19a3a8000405b440009608017ff0121a480a20800359024450865c080005302f2e8805e08002650994a4805c01bdc4004206a5e0000c080219506f488807e2b4714001e08000a307f730805a37caec0036080043f791830806a08397b700006c815819e7fc004e080220901e7d0804808000c106b00080348542f80008103f28001c1b00300012080a41d007194801e2b59900002060c3400120337b8004855caf8000a080832900030c80c8,
  0xd30acc00545dce8c001c08227990001d4801e03e460008008198eb000460801c036d68002a080009d02817c80aa080206306a400803608041ef0008a4805a08001bb0db8e08112220a04003608003f5192cf081c2267dec001a080d855001c78802a0800ec3006af480580800b89002dfc80321a4350001e4a59f4008e080136d001068802604bbb4009c080ca7f0033c480ae05ef5800420812ed700182c805a08039e501f3c082ec0bd8b8027c20c6100024095251500001880060830af300012c801e0dfb600014080128f00bc4880480800503142f1880306d2d880084354740005801a4f00008082180004208024df00387480060821bc3000cd080460806db1002724804a080521900079080be0809ca300b5bc8006082d701000078802a6475ec002001cf6400828d6330007e01d0c400140801025012d0480540804b3b0027f480d01bb3c40098,
  0x34e30000208112e500071c8048b1ee7c0010066924000e080368b008860800a08015f70402b4802a0802333047688807e02edc4006c080030100af2c82dc4a0a24001239a8d801c808000b5080023b018be9009c080013901d88080300801b230868e0801a0224e400069024a0003083af80004202e1b4003a25e40800141f0e20000a122634006c246d140008087d9db0000bc801608001071cfae880260804223004a84806608023bf006d60800c08013bb170c1880761778ac010409148d100001480be0800fbb480378800e91ef04005a084ae4b000178801e0577ac00180802e3f049844802e022200007e1cf2b400509dd88401ae0290b802823cda7c01b0184c5c004208088370001e08002080edd9001a5c800c080189b00202c80300217ac001cd9cefc0122784858000a1561d4001808020ab004ecc8074,
  0x9ec73c0050081984100012480220804219000390802ab28b1c001e08087dd005be0801e080107b007c74800c08014590699848080080221b0007e4800a08007d3009b28801e180000b3181d4801e07a1c0002a080265309d4348096080a0ab002340818e08002bd0058fc819c082baf500009c80a20801997010de88132080002b0b025c81bc080044f0132fc82f4080025f051f54803c06c1740008083e7d9000574800404869c00c84c1f8c002a446e30000601d344005a2530f0000c0843c0900018880060834dcb000094803608005fb10a8a080420223dc00346895d4002a11892000267e654400120d49f001300800101080011507b451028a02ae8400760a70d0000e2a642400180800515673a6c80180800eb14bdc5480fc05e19c00d8080002905f17c80d005ab4c000c10e21c00140800e270028b4802865af540026080232900251081f0080079d0030f08270,
  0x8003df00866480082ae5f4001e080f80b000118803c7ff030006408007c9004038809614283c00320800d0100d95885981c4da8003008005a70cfdc8809608032e90021fc8018091cec0012080024b0174d8803c0801bf7001170802402b308001809093b700001880320bd8deb000004808e02f8380008084fc8000c082c00900017080060802d6508ffd48064241ecc00360800455057ed0801a11644400ac0803161016a648026086c143000028804008021f1009d68803255cab4007c0808fad0003e480a42dd43c005a08052970005e0803a02fea4004a019a380288080049305c8b8850a08044bf00e824801e08006bb054d48804e08003f50800653003bed004001bf5400685956ac00280837a9500057c80bad89888009cc79c50006e20ac74001c5887ec003c02ee84001852a87400200804091000a0c805a9f5c20000a09b094003c,
  0x801cf9002cc0804c02284800428fa084000c0805afb0053c4805003680c00302982f4061c0a53fc900000c801208002594e03308026080134922ad44801e081e38f0000c8807608b85e3000024802c08000ef07f99c802a03a01000d6085ba3f0001bc800208000fb19bc20800a0800455067764805a0af668003c080006d9e80e0803c080006b08000ef0444a9006e08004bd9431e4807208001850800335028589002e080cdc00540800e87018dec802c0239e40028058ca4000c08003970350ac8008080017f0a60ac807e0804e05004708806c0800277026cc08214080017f03f798803209f6f40030080bd59002294802e08000b50420a88038087db0f0000f8804c081f6970015908002085d64d000074813207836802b24dc98c02a00802abb00193c80221da8a0000e72ccdc001036e49c0018080062f424d048072437eb0002a019ca40006080b04b0002d080a40861d7100003880b40259c00076,
  0x8003970385908102023774006a0801d75004758801220d24c004208015b500153080660802fc300189c802c15deec00040f22bc009208100030007608030080090503c4c0804608007c901806c803e0803419004028810e08003d10800581003c45023e101160002c0805b190018f88028080065b011c28808a1af7fc00020800e9b23e9a080423ece1c00220803d2d02b6088056080055d119ecc80220e12b8003220e91c05700802683021a248042080b6db004ba0807001a5800006080060d01431c80060801a690157f88006080047f02628c8008080b40d0009ac807c02b6bc0002080149f000fd080400804fa9000b10801e0a19f4004a10c400019003e0a00012080083fa1e6a48002080c829004fb8800a0803ba702634c80440858963000064807626991000480834adb0001e080cc104928002c7ce37003ac4b2958001a080160f001534802e080004f08000830b2909001408017f50202608030,
  0x801445195df8805c0800869066670802a08007ed0028cc802a0865269000038803a02ffdc00ba0316e0000e0c66dff0000048016085c0800140e7eb0001811ae00001e0800977006ee480160805b01008fe88048080006d6c508880147d8be000584a6550000808004ff011e60804208025f90012ec8042072bc800c00808b91000dd88258080edf1001e8882560804dcf001be4807a1d7f9802940801ae31feee08076080a6f7000b0481100bc7dc5000004800a08003ad01a700804220469c001807c05c00060627c0003e080e0350002e480540ad30c00060839d5b00073080720409c4001e08006d32a4df0801c0800c310022f88066dbc3b400060800a1f0866a0800c030d9800380807d770053c880701e5d48029408001018ca2d080c20819dab0008a4809a0261a803fc080044900882080200ad020003c080069d069938800c080038f087310800605e06c002a,
  0xb359c001606ef40001437dd58007e2f596400600f3cf4000a08c40d3000048800808000651f6898802e080008902d2f48104080170902ad8480040809d5b0032f48050080083f00a63480240806cb30005ec809a08064490075f082b2ab5eec02b20803cbf0004988066023acc010a080081518a718805a08002f904c9b4802a07a68000060808d370099bc800c02e61c001e08a7a00090080011b158900800a4d12c40056081607f00014080480804c55006f108088061c2000420802fd104df048024080016108001a5010a05002001a00c0048041fd4001008073210004ec805a01fd10004a080089f0051dc80543f1dcc01420866e050000f08480080aa3b006510800208006f7003f2c83b2312f1800261a635c000c065cfc0034c6adac000c080803f002b8c800e2000c8000c1bc01000a201b41c0016345180001408003c7142d1880b8,
  0x80004f08001c14e72f5013c080018d65f7548302086b4710000388004080151f14850080080801d35070210804008000df155eb08042080926b00047480080801cb7001e44802e080582d000a80807408afb1100002880300ac4b8f00000880be4205dc0060080727f0009e4801808014b1004134803608008f5025f2080061c0c74003808003cb0a027c80c6080161301e24880c008126f7000658803c09859b3000020803a0826cbd00009c81322c3c2800de08026dd015f548008023ecc001e08003d18a1180809010f7e0002808005279c19b0823aceb05c04802164a400500db9f40030080181d000ac480640afa040048905694001a08adf3f00005080789f06a00048080203304a4b080307de150005a08007733c8e6c807208000df0800239066cc900580800eb16d5cd8801408000c5023440804293f8a4009a71713800da3c314c002208017a50abff080246c1d58003cc3b31000140800a9315b468801e,
  0x99cb8009c0318e000340802a6d000ac8802008007eb002b58801c080013338b08080184cf71000120801a6b12cf0c80124fd9b8002611eabc002408005e7007b948004033f240054080003d08001372535250014080317f0008e480d2080bb690002188024080080500aa3085400801f39002d10800616d8cc007c082557f0004148024080019108d24c800c08000df01bf6c805c0803a150071ec801603a4e8003801e2f80028083910f00007880d208015110fe9348080c851440024080a70f0005a4813008007db07e69c802c3c363400102b0614003806fa9400461f897800300806b57003888809c1199d0000282adac002a0806d610009b88010023478002c0ba700006a334ddc007208002bd007cf8803c0b9bb00008080044f05c6c0808203d82400020803be30144b88016080330706addc8042080014b080025108491900fe0803b9b024e44821a0810d53000a0880aa,
  0x1eebf403ac040c8c001208026590233e88036080217d0036fc806e08019330a4f008010b85420000808124ab001f30806408b72800020a300c001e080be27000a28809402baa00078d1acf000020801aab03c62c80580a24a3d00000c808403eb5c00986531940006080230b099a78803408002658f9c10800808070330106c0808e080a5dd000a8c80200869c3700004c80160845c830000d8809c0877800002080015d0d4b6c800a08000710800259110a49008c01b23000fc0b0eeeb000008804c0804f070387c0801858ec3000b008075e50005508046080022d0549fc80780800107080013d0e5ca505de380df8007e080007109d7a480065e90100018670c4000240803109005ba8800a3d9d1c0012080002f054fc080480924f87000030801e080155f24105c80306030b400808632c40012a69030003c0802ec3001598806a7afde401b208001d3242ec08046080036d08004c100b8bd000e,
  0xcbfbe3000004804236401800540816493000710804602ef8c002a080003b0b301080721628f40014b78f9c001c02f5ec009601a82000080711b0009608000899b01f4801c103fbc00b008c7b5b00001c800a082cf11000a08804a02a86c00060800b1b004e28805808029ab00067882cc080004f080015b14c47100cc0800dd300cb68824c08001c90195a0815c34598800d8080b87500041880ee7dd1d400120801c130ee81880260d042400a067491c004208051710008288024080007f0b94608044141c58000a0839a61000054801e0269e800480800871003c78800214a55c000c43b01c000a08016c3004e18809602a92400b008008e1001fcc801e080316703c500801609092e3000054800c0807901019914802c15698c000a08001f7594030802001e3700004080089f00d57880a4080349d02cbc080280800295039bd0807250cf4c00bc1650440228,
  0x800c7306a4d0805a0800d03003654801a080019108002f90095490018456a48004ec1bed4001c0804d0f0267e4800e080061f1205a8803c08003a1156b90801c08000f102fb98802a0800727009b7c807a080db55004bb081b4140988045008152050000a88026186b6c0024080035f00d4a480060800859012f8880124545f4002e0393a8000225cd6c005e2f02680018079008002ca41700000c0808a0b000248826801e708009804dcc800a837dea800040800607049e908038027a60002a053dec00a60f5580000e0df3ac002402c6ec001632523000300800f29000f3080960809eb3000354805c217c940018067a2c0058080030109d3d4804e0801d41008f70804e36bd54002c0884b3300001c838208032150007f8844c08030ef000820802268af84001202a94800240809445000930800c085cfd1000078803208f264006c,
  0x210c80036080006508002590975c5000c045e5c003a080000d73548080500450a0004808000e308001af09cd11003cab38f8002a5c125c0060873d1c002a080064d00aa508048080d951004ae0800c6cbcd8001c0800dff014130800c082298b0000a880743f3b3000460c1aac006c080015d4d3544812246922804322e4e54001c0801e01149b14802606910000180e3d700028cd8a80003e0812c1f00037480540800c7700236c80040801c8b04196480300802ec105a654813a0800bf50dcd80838e080357d001584801e5679d80006083a0c70000b4802c02f0d400420800c6102e040803444a0d8001a0c0d0c000608022ed0196d88004080452b0003f08084052c380012080179f0112bc803e080125f01c9a881fc08024190374d0805a384ccc00066be89000080818c7f001ee0801e080262901e19480ca08022250c8df0800e159a9c0070079a7c0372,
  0x800ab502d370801c05dee8001e080178d0014ac8014080082789011c802a0803335001cc080300811e15000d60801e0800d1307f7bc804c08032c906d2fc80263df3400048529690004c08008c3010ba88018080102501ec48809e13b7cc001608042dd0010808008a7ad30002e08528c7000114802008002930172b480180286c401a2080003b08003130d3261018e080c1e700562c814a080254b00c710837812544001d808455630002d08002595c640006592600003c08010e705d178803408004bd002ee08096080ea6d006cfc804e0800af1003678801a83fe54007603a428001ecc3894003e0f4a80001e08000bf02f1ec8064b54454004e529aa00002080358d006c1c804c0803be30005dc807a080016706f970802a080071337b58480d2109388001e141b2c002e285b4003240812365000af8833c4a130000d20801a17000c2480aa080fc61002c98803a2a876c000e,
  0x800e3500a0bc80064261800078081b42500009080ce022a4400220a2b1000980e308000a20802dc5005b9c80b414b8d400465ffc28002408009fd0d6800802a08016bd02970c807208007c300b598802408006831a6580800808001df1a7e90802a2a461c003008068ed007334817401d5c4002808001a508001f305de1d02840800bfb007004805408001250ad954c2e0054234001a54aba0000a08002090e667c80542acc6c00120805381000600800212682400a80802ccf00627480120e4f9800760800a31001a6480a45fd13c006a22b4800084080009d16f7888030092016900001880180f04f8003812b2e800423af22c012a05b6200668080c95f0045d0802ecb7954000c03a6ec001e08000df122820803e089fd4f00004c802e0802363000978807208014bd0bf1b4804e08001252a1548800c0920d00006080a43b00dcec8056080030100d5288024,
  0x80028d00c444806e670ad80010308928008039ed08011808006fb00619882de1d710400420829b190001d8804208cc0c00100800287008214805a08596590002d080320800f170a3d5480188f6a04001e081f26d0001008072060de4004612d410001a41449c00280800d8100858c802c08011ef0072a480c008022bd025594817e0800a8102065883300c742800429eed7c000e0803eff0030b8801e1095c4005e08002cf011640806208037a3010c84806445d6d40008080e0b7000ca4804608000e3063f78802c08003e5040cc0812004df800202916164001e08074e70009c08024084f823000078804a081bb5d000164809c0b24bc0102702cf80004080025904a5208002195d9400900800bf5033b2c80220845d19000318805a08086b300801c800603727800a40800f9500f1d0804c6c6b8800fe0400f404025e692801b40807fb50014d08012,
  0x803f91026a5c800408078e5018234802c01f24400240a645c01ea0809e9500190881620a2a5c0420084c1ef0000848018080317f00c2f481680804dd700123c80480802221001554802a0fa860000250123c0018019d3c008408067bd003764807203cac0006008002a546cd0080360cc38d300000480040e6d6c003e344770002a0227140058080addb0005dc802c674fd400064b9088000a08001bb364f5c806208005db08f470802a0b665c009a08079cf0003a880509232e800720aa45c01600a4b8c00f2080803f0108a082080805a6700705080d408035170428a8804c080042708ead0803e23473c00be081fab70001c88282080800301035c802c08000a360e7ec80241bac5400060895699000028800a0805cc90006cc803208004a3175930805a1589840016087b46f00003082d007ff5000080801bd10979a080483ae55000520800a210aadb4812c,
  0x21764002898e64403ba0806b4100237082ac14f3280060080d1710023e88038080183b008bd88118043698027008018e5020d4880140805671014390803a080a5d900c744800608004bd04e21080383adf2000180805aa9001d50803c3c5798004208121af0001dc80040fc144003203be88000432388000321d426c005a1f8f58004e080010d9e1d6c804611454001ac02a388005a080094300453483a6055098009808005ad0a2268818404fd1000020ea2ec001c08028670045cc804808012790d52ac80360bb36800203d40c800c00800a9375b2b880e482a7d001840800c31340cc88020080c9d90002a88004080033d009ea0807208003fd02b3ec80140804f6700043480a00805d55006594801408010f300694c80160800c4109f600800802a9b0000cbed278006c20b900009c0890865000038800a080050ba7d66c802611e2680012,
  0x80cab50045d4807e01a9380108080138b022708802e080ebab000f54806c317214001e8b9f0800660801a890008c480540802d1f010404800c0800bf5032334801e083e5eb0004b0804ac375c400540820e33000074800a0c65400024b24c28001e080ad81004a0480b0080642b00a99c80580247bc006686f2e00014080102500c00880ac0673200048080177716cef0807e37134c004e3437b8009c0800a9f002e808080080559700ce80847a727ec4008225aef8004827b98800aa1b538c005421c41c000413107c000608003cb004608802408000f1032fa08026080221b000d6481e408002dd1ee37c810a08005770132e88168080236b0011188010080046300a1e88008256b980058080043f0047b88002083f2f900007c800c07bf44000a6ad388000621fb4c002a080327b0030a8807e0800ae503540c800e080479900bf2080287971f0009e,
  0x93a3ac0040080094d041904803808022e100be6c80040800c4139f21c808408017c9041a3c804e93d9980014080160f0121c0800608010f1003ae4801ccd64040032081fed10009b880ba76b2e4005a091405500001080de0801ad5044ffc801608129b50002e8801e681fe40044027d94001e080003d067b38806c0875d090000b0811808000bf01fc8082a80a80500496021ef400962c35980044080009d04c130c00a29e2e400b60807121002dd08076070f4400680800b151228e4801e396698005801d47800660807c9300492c8026081c1710010d08034080079d0028988014081d7bb000680803a08018771fa514809208007793caf18800608332d50005bc802408012fd000ba480460802c2f025e18803c08000e9080045502ad51000e093a6b10000348072099e500006080120d00536c804208001e72d640080120a5a4c008402022400d6080042500a9f88056080332f0008d4811a37a968047a,
  0x3bea4c00085f49440006af1e60001608000e503906c80660fd4e8007a0800e8f001024802401c96c004608071d10049208012081920100014480660807bf1000690800e08001af154aec816c2073cc011c080385f044dc4823a0800a5707c0f082c8080011b00cd808140080141b002c0080c60b3f6c00100526bc00020507d0001c08000956fa18880020acbac000c9903c400101d43e40072d006f8000c08000d307c7a0812c385a88009e08000bf080013901f0e5003a0ebde8000e080901700019480100800665189f84803208036d10756e8803c08001371778c0800a08010a300198c808408005ad02217c8030080074f14706c802608005992a3808802808004d5045d688048a6a29801165f767c00e2080060d003d9880742632c000460802653033c0c80bc08008e91b9854855c0804fb700038481c2080044342cc00805c0808e8d00239880640bc580002608051df0002e48018,
  0x1ca608033a080006702b5fc812205a320008204b9240584081951700018480160800241042fd880380804f75006478806cafa660000c08110c9001b58801c3aca70001e0336cc002c0a9abc0016199b3000063000003c2a7f4800c080f2f90002dc8002061d38003009ee797000008801c0338100018067c20005408022f7013d8880249d0dd00006080bbb1000294803c0818af9001eb480b60367c001b6833254018a03c9c0016806a6b0003208270eb00022c807e047590002a08405ad00005c800608006cd035a50802a0804369002ddc8058080caed003cfc803c01e114005c2fa3dc046208020c30097d880166f42b4009616dd60001808a00db000030800c039378017a0802ccf06f4bc802c07f26400ac0807cf70008048012081dd9b0000908042ce667c003c08000b50164c480d42d8aac01ba080f7bb0001c880de,
  0x80008908003cb06b8b9003c080e003003790800601caa400404abd4c001a08007c3055150800c080013902a1e880640801139097ef081340802e57000698807c08003ad017d3080b00809941006410800c08018d70015b880c6ac426c002805bcbc001e080032b0442208048080bf930002d0810e231edc001802bcd40044080927100fe0c800c3041a4000a080228700d230807e08001eb00f0b4810e08003590064c88026080a7b90004e48066ccfa600282019d8c00de08037490011e084ec1181080004104c4000240751380024080de290011d080300808a5b0001b08014080006d06e4588054081efdf0009808048080011b08003fd052ed1004e9b6d8c0012080122300b270804e669d64002a0803acd0314c0800401d688001e0800dd30015b4801e69b340001e0800f0b070d34801a5d223000160801583037a1c809c56c1cc001e08bf4350000908036080144d012654803e09e6080078,
  0x1ac50011808207cd0007e082ba20524c0102037f180052080025f0266c4801808000fb08001c106d585000606a7e8002603cfbc0010080040926b7c4800808008f903ee34802a080507102966880761d8df40192067de8003808196ab001b08803c0b3d8000fa0e912400a4080227f029264834c0265ec008408020e70bf7fc80301105a4006810978c001c08002a5007a1c800211cc38000c08a23d10000208036049dd401540800851035e14825a08287150002a8804e1913540018082955b00061c804208007e1a02538802e7e42b4004e080025f4c4970827e08018b90008fc80b808002330bb41c801e020dd8009c0800727013dd0803e080153d000b9c801ea76c38001008e9c8009202176c002e080341303eb98802008017091610c880660828f4f0002ec80420800871449198819c080081506c030810a08002a104f954802e08001a308001b10257a1046e03db0c000e,
  0xa3044007e08004490139b0813a0c24003000004800c0808fad00022c819608049630007f882ee08001cd08002f5023ba5016208008e900772881269b171400b40807dbd01169481a4080410b001fd4800e08000ad02e8a08010a6a88000b008f0a1f0000208006080336b06fa5480187142b4001008176450015548020080268f09401c80c40801b2f000b64800e080ad3f001060806a08227170010ec800608003777278008054116bf8003808042430010a8800a02dabc00140800be90c550c80062eeaa00048084342f000070803008003cb009650808a08021c70014bc801827448c01aa1a4ad8011e08013f304f56c81c206211800180854f530002b880380832909000068802e08018711765ec80d41b0af40346080012508001910172c9011608000950dc274800c02407c004607bc780068084957d00006880366e822c004c08016250b7fe48012087c8b9000060803e31276c0004080045d2194d480425d7e780044,
  0x37f8d8001242881400120800805007620801227680400980889640130080469d000354805615ab80064008037f301950080fe08001fd02f0a4803681bc68007e08000a7080019102d64d0040166194000e088c9d700010080160a5b64000808013c3015fdc801c0d7d840054086094d000054801408009d900862c80122f74d8001c08043f1008ca08048163e300014080085d014738806c08003733588b080180803551002fe0804c0f7ff8000c08008c327081080c8080ecbf0003e0800a0c3d44001a07fb28010e2aff4c01685d48bc04e675b32000340803d3703415880240803f0b024630802a04920c00a2080011508001cd0505f9004206faa400aa1502c00166083d5df000084800e080bee7004fe880c008250b1000518804c080792500a8c080200fa300003a0804973000d5c80087cbd24004c08008cb122ebc8014523cdc0010080667d00495c8048,
  0x8e8c0300001c801e41457801b008000970195c8818a0d2b34023008459fb0000d4807e052a0800162dccfc004e080008308000f1abc48100c008001157d2e00805008006a10036e0804c03fa6801040800463004e40802e091614001808002bd07b7d480060896a63000018801816750800140801ecb002b10802a726d84008401d824001e0800d55040e28801608012310018848024081b6400501887ec0004d6b1ec00ae08038d7001d4080600b550000502310a00010080003b06f54088e8080015b0368d0803e085e4c90000448042300c70001e0f6e0c002a08001fd0132e0804608002ab572c04800840ec94000c18cf7c000408003e50079bc80120c5400005608011c50f54bc8022516ab0000c08049450006788050b7b73800180800517002fc880109a0f980032037084000408005e702b11c80360802f2901cf5080801141d00004,
  0x2a96e4008a04f170000c0800c07428f888012915e94006802b93400760800649a87cf8806c08002d729de40801e0800ce51bca14802008000fb02d424800a08028490020d080360803aa905d1d48014ab6eb400400801181099924803e0800e5730796080360356a4004008076690009fc8024ad859c00360786000066080cf8900030c80180f8cac00903491f400900393e400da080169700bb308582080044902202480044ead6400780800d795a591c825e080050b00b298809e0216440028080011901c6a480142cba540016081f6ed0000788036bc628c004e0800511008fd0801488fd18001208004270078148012382d000040080136d1291808038094337b00001080100802033000b70800806eda0003c026ab8004608025ab00060c80080197440070080189b04b9b480d29f0dc8015e081754900074c804c0800e17020124801e025c080032,
  0x4f1544001e08001b70161a0806008008bd061260805008007510454c081740aabd8000a195c2400020800ae553ddc0801e873a0400220e8740000c0825bdd000078803c0803c350013b08050156850028e131584046e28e1180070080065b02d168803001fc08001e01f5b400560233300010080060d0bdab080365f663400246e418c001e080007f1ea32080441c1bd8005408001c952561080060cc407b000004801e2b9ee8000aac2234004a027bc00076056f0400120f1bf00072ae6dbc009c0e9b44001a038f60002408000bf0800293018a8900640ef5b0000c03e3e8001208005bf0f218480366234a80284ae26e007203d8f20002a0806fa3001f24801202dbd8004606cdbc004404a3e400180807d4d0002148010019adc001e93ba480054cdf3e0007e,
  0x8011e7001c7880603e715800b4c15c400432083c9c004c0800e95020fc482b408002b305ef9c803a337c68002a01dc040032080293f0016d0804008039410067b08006116124000c08022f7007d348014070ffc000609ee280082080187d00582c805c082371900008c813608433fd0000f0802a08a63c003c08000b3080028709021d0012080308500384080320402f4000a6944e8002a08041770029ac80d2136a70001208027b3012714800c08014710f87548060051114001e53e7e8004a0d29d400ba0805e9f0011908084b0c2280004080007f100c80803c8e30f801020d48d4006e0f5dc8008217ab6404f2275f4000b601e2bc003c261a9c008a66a6d801ea0800a9700195c810e08024af0634f8801a083404b00032c8012080015105380080161fc6a400060800c73140a7880080800107080059f00e489001e0803a5100119c8010,
  0x8b44c30000188002340d3c0016167f28003c0801ab90054c08024098703f00001880986741e800ee094b58900002486bc0801f97001cdc803a080004305b680802a0805e270166148074080926b00232c8010080247f0654cc80740c5bfc003a08068c5001b7880540a49a000020817ae500172480120801faf0083a8801008203a1000af880605226a800180800ae50018a88006080008b05f904800808002c502df7c800c6a2d9c000a08002836a81e0801e23c57400860801867018c08820a200000b30622c8030080076d00f58480240800611cbc48c80e208008830052f881680804025000438848c3a8b700038026480002a0800ffb02e99c80a00a9134000608b652d0000608002228a6c005e268560007e0806f610006cc807a080004308000f10ebf11001c08001b11e48a8801237a184000e44a478002a08004cf016ba480cc0801a3f002c5c800a4af958000e0d420400101193ac004a,
  0x825955000570800e0804b65000904802a08047a502eb808040080006706e70080120800d550eca3c80260812d510001908022080d8670013bc801a080058100a2f880a0025c38006e098d64b000014805e04bcc0018e33e1dc002e080041b0258d88006080013d08004bd029245004219ed0800200801b47002768801cb00040007a08069a300d3ac804e04b190005a1da5ec015c43a87c00065f2b28000a081293b0000e4811c080d9a5000124803408000252cdef4802a0800bb7372ed0802410fb18000c722310015238cc5c005e080a74d00597080de080020b04cecc81ee080121f001d98804c19be4000260800a310b50dc81ea080952d0004e080840924d1d0000188134080927500a7f0810c0800b116c4b4881560d90ec008a0e6118002c08026d508a1008018268a50003428dd1800806fff580042080298301105480900800c5f0040dc8142080d67b008340806808472150003508004,
  0x2c6b5c003202b1f8002a083de4300043c805806489c00024b4e4000360801e3d013d5480820783f001322e6344038c1a184400c008076df0002a4807826c36c000a1c7f7000747d7aa80256613a4c00aa0838c77000548804c080927d002c708012081059d0002f48084af761c00442066a40042080065b0118a880100804b1f00db488012080118309e6ac80440801807000f648072080013301aa98802e02655c004e01dbb000a205ab7c002c08771fd00013480040834d4d00009c8048040ac40020080052927e894809401c94401cab3f840021402ef6800129791340092185170003c52e9f8001c0802dc5001260800608005db002874802a08007eb0fdd4080c2080976f00020c84663af4d0000201c41400520800dff007308801e1374e400560245e0002a08018b3001b74800c0717c40082,
  0x824425000588800e08047510018ac804002a5dc00240a290c000c080014b03a2b4807809ef3400c22833280102080d45f00081480580802507010eb4806e0800bfb0046788066d37e6400120831a2f000208803408002b300fd808012080346900e6dc800c0800577154e0c80e6080110b0412d880300809445000de8800a1e61bc006608006650afcc8814608092d7000a6c85d60b7b0000100800d2d0193e0802a080a321001284804e08051d300207080360801e1300bde4800806c8a40030080049d008b1c80160819def00043880c6dafff4002408004090e93c4801e3baf18029007dfc80018020cf8001008008e9007c388030080085155b6d8801805bd58001a33522400787efadc01a88accb400320800ac10e1e0080161e4d0400681290c4001608000bf704388802c080004f08000c5041d8100220801c8d0022a480240800175110d0c80d2080bb9700723080060cd80c000c,
  0x80f1a500210c80b40802eb700189c803608006f100558080085f6a50002a090bbc004c02484c008c10de0c00160e0dc000b608079250105d4814802a234000602bba800425ceac4005a0811ccf0006008038bad3d00046086774700003c803608005d5009e8880f608263cf00102c826c0800e272a90f48018019fcc0006306998005a8cfa640076080081512f2888060080e6390005e8807e080a98b0004ec8072a9f1e8006e0c4ec4000608271b7000190807608000bf0e718c800207738000300809c0100e4a08004bacd0800140fdc100048140ea000240800101a647f88148040788002c08001bb0867b084f208028d50025cc80e85466cc003e08004ff645b0080060952fc002a080413b005e60800c082bdc90001d88046071cac00560a4f21d00001080a00b56b00054081c9330017b8800808005ab33e528800c080201b000f408034,
  0x785fac0006237c48083a0a4229f00000c806209ea8f50000108006075c2c005e0800a3100ab78800808042890183f8806c08030cb037160805e573abc003c080138b0fcf24801232fd48002089783800120806cf5001acc80480bfbfc000c0801feb007de4805a4bc628005e08014a1066cb4802a080c2b30043f880120801c9902d78c800e080997d000fb880060803e2300f1dc80060882bcb0000208010080028308002f50297c1003e080553900052c807ed09ce8001608005270039e4802074f59c003008177d300206c801e08003a10148c080169ce91c001a08003cb10f2a080725c190401480b124c02d81157bc04260f5b900066788fe4002acf169000061a561c001e08002a5667bc8800a08001370800185011cc5006208039a1030cd080465af6fc003c0806b87004884801e04b6f0003208dcc0100004c80f0066c340064080038f1bff3c8042080153d008be08006,
  0x8099f1006e808064bee558002408000fb0181b080262f7a94003a080035b080037300c5d1005a08013d50f70bc803c080864d00d3a4800208808ed00008080ba2acbcc00182426e40048033b0c002408174a1000104802201efc0001808016390091b0813208008ad67b2348014c078c4002829e89c00503072a4001c22208400060800139087030805408006d3003ee8804808041590092e881aa020bd401a60353980264088947d000110823808002c5080035500f9c1001e17400c0098088d6b300004c804c080090701c1c4803e08001391b82c080120966f4004e07f180000c0804adb0004d8801c0251d0005401ebe8000808002a1005848802a0807255003394802e08009a32357e880188547a8006013e258000204b9ec00180800b2d00199c8012044c80018404a17800963afee4000e070510004e08019db12958c806a019ec00036,
  0xb69f2800bc07bf200072080e8db00335c80240800053243614800a5078a0002a0810873000f9c803e08031ed0009d08004080160900f01880d249671c0038b38b2c0024080008304962480340809809006f2480120800d810f1fe0800c0800805003fd8808408249f1000cc080d8080314b00fc30800e847e940054053e0400340801b2f013254800e0803191081488807c080128f0017d0828208017270f6aa4849208008f52877d8802c05215000400808759000630803e082c4350003ac801628e258002a0800925d23294800608024df10d178802070c838000a08011e7027054802a08024670e4ba080120ae354001a080436900c128802242585c003e0800b3f001ad88072080260f0037ac80840f69dc00fa0805a9d000ac88050080002b0753c880a8347548002eba35dc00920813091001478831e28edac0432082e92100017881000806ac1003378803c08000ad015d20803c08002e70ba7088014,
  0x80094903a7dc801273e750004a080132d005dc4806408035710061a48030045dbc001e1402f8000854c3c8003611002c005804dae40008595d0c0054081564700025c807808010c902a22c807e0810d93000598800a0801f01001164801408021a1002e84800c0807c93001b1c802a1ba1600064080023b6e42e8845808056830102f8807c08000b50f2790805408001c902f028809e080077900422c810212564801aa4d0b54004e08080f5000248803cada9a0007808004c103d9908046080bb6d0009cc802a0800907bb2ff08072496644003e081c43300091080ac08d030f0000188002086b84001c072174004e20aa80001e083f7c00ae729eb80018170bc800488833f80026080374500a004801002828403925a645801805b4f4804020bf87c000a0821703000180802a080a29b00c42c800808094970001b480060802ec1000830801c,
  0x80088300cc8080340c6a9800aa08c26b300008c816806ed5c00164b71b8006e20fd4c00660806929003820802808071fb000990809c081a17d00115880300c421800063b76fc010808000bf042ccc808c08dad5b00004c80ea019f900228092340700002080b20a752c0146100001d9a3750800a0801d99000f6c8060069804004a3c91e8024008e618011e05b6bc00541f125c001208002e301500080560800c6d07e22480ac1a6544003e465f800066080312d000e0c802878fb64003806daec00220801d3f020610800e0806ac9000c348004080413b008b1480200837b9b00016c802e0854e830000f080440803daf012d88804808002c5012b3881082c84d8043604f5e4006c0800089080016102f88d00a808005d109fef482e8080002b100344806c0800dc9015dec80143285ac004e080821500a2c880180801b7300113880060823d91000a0c801608048ef0050a08096,
  0x8325c70001688026021734003c1c77f400367d712800100801df51b0078806e080006708000e9046e8d01260800683003cd0852808c066d000020820408014e700e7288004146010008a08000b533e8d4801e080031d57e7c0805a0800883001af48032cbcca800045a67e000540800bcb004728800e09fcec002e081001b00150080140812d19000998806643f01c009490353400603aa9040012080034705040080f2088bf9d0000ec802261b978001e080029305d924800c185484000c91137c0042080cd930072a8802008001fd007508801e0803b710010548016169740000204d19400f008001eb04dfa480d6043a70014a08011c5182d54802c08009ef0095bc8250080023b5bc79481fe08092c5005d7880a808171610029e8812c264780001a08039eb06e41c80660806065000280801e080dd5f004fc48004080024b015a74802650f57000d80296c000540f3248018c,
  0x2963c002e08000bf216d80806c08035a1000d68813a04ac0c009c0801345000ff48150080032b0e9b5480d80800151098fbc80be16c0b00122080061f0810748144080295d053f8c802e080095510975880c008002a5022a2881a01e611800de2192ec00340864b40006454e18000c0e2e000008080116300559080060c75a4000639f3c800340803a870290d0800c081a5330003d8804208021c1000d5c80540819469001cbc81147bd19400620807e9b000340801645f5c406bc08017cb01ed1c80060801c8b001bd080a87c28c0002851f0f00002923d940018080c1490005cc8046080051b00e310803c019e48004eb1a0d400480802f45000594806003b22c00146a0f04000a0800139080035f0654f1005a086bde300003c800e073fc000040a7448002ab8a04c005478f1bc00720578b800980802ff5057e18809a0806a4b00027c8006,
  0x8006fd002bb082d05f56b002e40800e710c282881cc04bab00012b63634001aa061d800100802ccb000588802c073700000c081d8e70005c88040054288001208018eb0e39dc80a869ede4001e08003770435a880020855c4000c08048790003a480420d52c8000c080296901ca00801c095ad8001228122c000e080136d22b1e8802e8d93cc0048083f04007a083c6fb00059880b208b70400da0918cbb000010841e1c316403e6080198104e45880580816da10003a8801a0802eb702a6a480a608167270016f8800c1572c0000c080dd800ba41dcb4001416c13c004e087d291000070804c080fe93000e58803608006a3004aac800e033bb0000c3b5b88001c01a280001a0801ba70066ec8034082586500012c80140801393245dec801808059d100655c805a0b3348003a033a740020080015d0450ac813606e058006e,
  0x87dfd5000094802208f024100006080326b4de400520339780002081470500133c8028633ad40030bfedac0008179e6c000a0807169002400802408001510150a8801e04c80c001a08008514765a880180800649684f88800408001b1038850802a0800c73058494803061659c007e0800685026ee080240801ab9001068801209a29c00920b3d100046080006d085fbc80aa1d0e10003a0818bad00063c81d40fbe8c02820e2b900048064440014a080092301f854831a6225e8002a9d2c7c001208000890cd300800c067fe800360803c0100a5f4805e0809931001ec080360803661001b848042080139f005d308068080187d0d88008030300ca0003a9f5f64005002a14c002482f1b4003a218b500008d573c0001c0800ed1007ab880b408001f31733a0802c080300d005828803a0800b65004d94804e0836f370002b8804a0d8db402aa,
  0x90b2c300004c802204afd0005c139b9801a2038e5c02e208008db1a739080a20f3c0c00083e71b4001c0816cc00022ba660000c08001f70092c880121479a4000c0800f2541e0cc80240808b130004fc80a035ba3400208ed88400160ab7c80044080e2030016308004b6f86800543c85e001e602700c00860809b93003e3881a802f6b8011a01e864002c08006793e5c0c80a63fd3e000083a7d100060019c70009c0c2408000402dd50003c32e878000e081a1c500013480120800dab0428d8801c219660002c0821149000c68805a0802c0f0169ac801660541800680218c8006a0ee26c004e9898980020055d780006029d740054080373f00895c804e08007bb001f8880c608009f700463c80be08000c108002810a6ef10170cdce7002fa0812e9f0001548456080055d004c908036,
  0x46984001e0879b0700006880040802b7b006b1080680802737006d40805a77a46c000a13e528007e08000b5080013d015f6d05d816e47c0010023fdc002c6a470400587407540050080095f00280c80b2080013d225f6080e4080013700c228800c080004308000ad398641003e08033cb005d748012080086900802080961db514002a26d6e00052695dcc0120080f60500051c80d402c15c000404341c002473221c0006044778014008078fb006838803c0803f590076c0806c0484d80318119978003a31b00c00140800b890116548006080146b06733080f408000c7069408802008010512475e8808a0800bcb019d248034080160714bb6c801408023dd0e71e482ca0800259080035b009e9100240800b230095d880480e6288000a0801d1b03cabc8012080465d0005a0801801cad0002408000e50142f880180807255005628804e08007cd0048b480500800a617d070480ee08037df009f608116,
  0x8263b1000160800a019e5400080227cc003a091167f000048803c0333f0003203098c05f2b95938000e0803c2900041c8082080577700cc18805008010391d5b08804205439400340801979000c9c80500800cc701d44480fa08003f50d3d5880480838f8d0006788008a50698006032b05800d2080efe9000ae4800a080006d031f5080de08001a305904c8002080130d011b10801e080026b4e182c802a152ce00058080041907c7708008093620005e08026d501659c803898614c00a2081aef3000110802808000f10190208078084bcef000090817401c4e80308080280d0124a8819010eca80174080110516b4b0803c0839e2100028880d216ef6c0026080c011001b08803c080d44b0005508054080082788db48806c0802a5f0014b0800c0800355011908800408003b30efc70806e1c7534003c08007bb00245c80780808c9f004cdc80c437496400425ed3a00062147b9c0024,
  0x802dd302e6b0865c080044509d64880120801c8b00164c818c247eec001c03f24c00420804adb0009c0801448006800421fa8ac0076684a080030083808300007880129ae8340006080233500085880780802e3f01eb88802c0842300048024f40000a4f6f8c001e08076030002d0805c0803f4105efb880d8abbf48002e080150502756480300867517000114800c3704dc0030080891b000b94809608010a3209e98808c2a827000a2287bf4004c0250bc001448ad8c003a08a558001808008a507a3b881861b3da4007a0800c31415c8880060cc4340046080108506c570809e3ae2bc0132095b9001f2085010500012481d2056c580038030568002e080011b10bc9c803c08007131b321c80321a2c0000dc08003b9003e5880fe23b35400d0080013905ad4480068f74e000200d75a00064080262700aa28823c,
  0x803161056f1c80860802a970831e884bc08000fb040a508046042e4c004e082b20b000198802a080245f066cfc80240de15c001489e8c400220802f4d034a40806c081d8610000a8807a039f74002e09ce28025208003fd0b71148060080421902ad14811614b168002e09a0a1f00000c800e026cb000342ed9e8002008135530000b8802a0803d210071b4800a080004f08003550ea78100a40d53f800b4463b50054008569650000b08066031ad4000440d94c002a08000df014118800e11917c0018080c047002f5c800a08060e9005628807444152000280809cbf00063080560a760c01ec03682c003a0820d67000078802c08016af00fec080462e27d40032082c5eb00085080122265940046080018504bc60809808004ff00535080040650e80060098436700001880300a23a8006209446c000a080094d063510803c0823cf5000078801e049f5c0066,
  0xbdb9c800180800be900fe68807201bca40010080183b00fedc80020806b000126fdf7c006608000fb08002690dcf010004c9316800b00805273002fa880120801247002104800a6b1720002406a1e8003680e9bc000e0804b6503e75080600800eed6a2950806a0802309020e5c80fe0a57000028080008b711b7080a40807a2d0119c8802a08011ab0602e480187f553c00280522cc001e080c06d00163880863a684c010c080467900576c824e944d28048608239110001fc80f408204a700057c800c08000fb043e6c800608001c9017e808018080220302bad0800808015050313c080a008004a308004e1004201002008055ed0004c08004080138b0e11c8802c080663b004ea080ca0800d6901722c80320800dd3065668803c08045a3015790805e7126d4000e080293f00ee28804e26463400220836107000588800612b0c4003218eae80040040818001209bbe8100000c8012080024b10680080c6,
  0x802e6f0012c0803c3e70d8000c0257d00014d8f9e80046080871d0002c4814c0807ced00316c804262822000e4080151f0db8388028080683f0155e8804a080e3230006948046080103f4c83d8804808000df080013d0b4fd900440802e0302c8f0801eb4dae4000602961800165688e4001876731c006c0818f6b000c3c809c04739401442fd78c033c08016a9000c6c848803073c004608021af0ff3c080cc24091800080ff278000a1fd8ec00140802f410023ec8024089051700001c80060b2cb6f000008800402ef8000240802f27003888806c08000a324d260806e1bea4c001e0800049156bd8804201b93400100802a550b5ddc800808006a1016e7480240849f6f00021480900800b510021bc810c6daa9c04800800c252235cc82be0db1f800560815c0d002b34800426595c002c054064002409c9abf00001c80ba080082700ac3080400832d590000908014,
  0x9d08bc002406e14c00dc26a84c001a08005db0061b8805408142330001f0804006da70009c02bd8800e07e9f08001c600720014c0800de5036a28865e04251c000c06d7dc001e080022d02806880320c12ee3000004800ad6a640001a2bf034001608002e70613e0808c081bc3b000128804e08000ef08001a506f2850018083e2a300004c80420807321009da8803008006c50b2d4880dc031b60005a0b658c00c2080cee3005f3880060800c733a278480640810f690002dc801e9777d8002a080a493001554802a0800b7b0081f080300801091000ff08096b9d624010e238098000c080363102001080443d0b080018080042508007090052290060087118002a034084013e0802e3305a3e88168080019100e99883a00802a010a8e2880364dc49c00560800fb3005fc081bc0b2cc9900000880e408053450005008022b5c35c000e100ba0006a021f240006,
  0x691a0009a080431f00141c802065f144004ec8f39000344e6768000c2f1630003808054190004a0804808032a7025df08046085b9a30001a48014080034700e1148066021290016609f9fc00860b1e0801a20800d7900857480ba080085137b30080e6aff5340022138ed0009c082ddf90000a884821931a4002e0d4ce8001808003fb36925880122c426400d4a8167c0006031570004218c14c001095757c0050093a1c000408044090003cc800e160088004008069e500046880620975259000014809083fc3c021070901c034e08000e508000ef0df359001045b1a8001a0809f0500ace4802803744c0050b277bc00780800cb34786dc8022184ad000080401c001180806ff1015390800c080a07900dcf8803669e16c000208002c5026a98800a080585501eb7c815608000bf06c4c880484fc2780026,
  0x800397acc61481a608001010c921880fc0806c0501ce5080101000047080004f2780d1001e0807217004e0c800208002ab04aa50800a07f9ec004808046450006b4804408073ab00533c802880ac0c004808171bb00063c801208001f3a65a8081ce975684039c01f7c401280806ca9001294804008393e90000548066080003b050910803e08cf2400340801b73002ebc80240c45cc002a0801a351955108002b29bdc001e08847f900013080960813f0d00013483780802b6f032bfc8016080045501438880380802ba5002f08807608008330a5144802a0c67c8001808c847700004880241ef5a000089c9310000c08b44570000288072080094f863d3480c408002a10ccaec82d8858bd400100803d79019c8c80ea0289980150050178004e08058f9000fcc801408028d50015ac800c100001778325c800402fbec00380aae1c00108ac21c006c047e5c028417ab6c01ba080003d055ec08050,
  0x268578000c08125f5000ff0801408004ff007aa8800c163210002e080017f20775c80a2080031d04d850801208afc27000024803608004fd057ae0807408000bf080044305c7e9000a080025f018b04800c15fcfc0026080f067004b80804c8c19480248080edf5000598807c1707600296085034100021481620806f4d0005908028080016f08001b7154ce1002a081c3390005dc810e0af5f0000c217cc8003022f8a800320dcb04001e080146b0b99d8807014cd4800600800a81096a38802408dbde7000030801a0805c390049ac801e0260c0006608028c1004bf480c608021c10011a881302919a800720807f8d0123e4802c0833a3300083c80240805171001814804c161184007808018f50048fc802c76549c0160080080501550481400820bc900008c813098aad4012216fdc000d62000340002080101f1cb1f08046054bdc0062080df1f0014c0807808001b1d57b10817408062510174f8800a,
  0x801cf313913480323aec28002208007c300213c800608000494331888008040af800060801849101644800c13a59c005807af6400f6080b40b0008b8849208003d709e754845c13c464001e0819f850000f080080800d3d0100008006080ba2500181c8024081bf3d00024480122fa7a80016304ecc000e06fd4000421dedcc00121e7fb80004080038b044d30809808002b308003a100f221000608121c1001aa48046082caad000168807a08019a308296480309e3144005408013f30d432c80465b5840009008221e90003608048081052f0002d0805c02921800a602354400140804c15002c3c801002535c007401bc7400c608125c900107080cc13b15801e008027ef00324881ea080065500d74c81be02b29800c0028e3801980b04c27000008806003d558000403789000480a73a0005401a4d8008a08385750002f4803c08013d500ba848042,
  0x803127004728802008160550002988004abf5d00068089549b0000408012082344300006481600810d81003ccc8122083278000c607d000040045a80003e26f1c4012a6c0330024008009a90bec5080c6080023b00c12c80320721400046080b50f00135c800c14e92c001e0800709002ca08038080027701f4f08028080035f08fca08002a3c9ac000608031db00e5d08084085f5130000c8808a0cd364001e081c0e10000b8803c090a6d70000408064080006724cac8806e080ed5b000274805e4793a004f808011ab019b3080080804d1b0264a080340801885033b88805608e18dd000064801c080c8cf00035480200801139003c14802a080075156d680815008000673047e0803c0b46e8001816e598013808018e5009e788172081e4c00560800f59501068805a03154c007808b54c000a080008b08000b501d881000e118444003a057c90008008b572300005080161a24dc000c,
  0x552ca8009e1c39dc0058b3e7ac00c20aa5515000008800a0b3dcc001208008531f2ed08048093480004e0801b2304086c820a080010197047082a877eb80013e15a25c01ba0758d000200805149001390802408023630975b8801c0800233008c10802008029230155908004080018d08002590646c9001a081c4a50003ac804e060d18019e0812d870000f480344142940012080266f0050d08008080003b6d98e0800a0aa94c006cbd42fc00a20800c6d24531080bc0817e4f00015884ba08039a10013bc8188090c631000014800c3acedc000a080151f00775880060805395004e3c808408008331287fc808608005cb011348805402edc000100801253392fa0800608005570df584802a10aac0000c98c0e80072094a06500000c80200829a29000334801801b06400045a663c0072080082100298880440800b1b031420801c0d4e08023685a294006410003a1023cac804e,
  0x8195590001088180031a58017c0800683028060800408007b5260da88020b69c18005e08069b300033c807e080038b8e28a08008034a50004c13b978004808c0103000078805c08005110f14b083640c00a8019408006470068c080120800c770051ec8012086d25b0000288022029814001e5d10f80032c0dfcc002801ca040006080191b099f48800e0805a77000d948012162e1800ac028f2000060809749009b64803208012c10012708028060ae0002603d0e400700801387003e1c80a2092cc59000030823c0805c87017ab88490080247900e0b8814c174ec00028080152b22b6308080080033d019390800608000e3080013d02a825002a0812aff00019081a84e6cc0000e1a0a6400164886b8004e080013708002a5012f250042080052791ae08801a080af5d0023b48012d7af80007808003770f10f08016084e46300003c80804c4ee400222b0560002008001af08001e70211a10094,
  0x8135e5000e8c81f6386928002c0800a491405c0804c7325880042080011b080029503096d00fe1dec48006a0801fe71566848062918bf0000c03ac2800160800a1f08a594803e0802527014810802294fd1c000c0804be9000ec480301275840060c56a3c001a0801421092ea0801c080577d0003a8800c0800035080003d7ec39100620ccd3400480802ce3002fbc805e1000053569c40808c080033d01a138851c4cc97000e8080158f022320814608061c900c88c808e08068590002b8802a080f233001d64801adb0a1000cc08085e100c08882b20973b400040781bc000608003130076e080260ad3d4000a113d00001230bf4c0026080d1b1001c30805e68c574002445d9ec003e080022d5ffe10801c08000470800059aff609005608010f1014b8480600802807018c0480acaacc94000c022a34001a1a21d800280800083457248801e0800b8d02871c81ac84a5ac00a6,
  0xa0eff300000c800213dd2000600579e0018a080064795a66c815c080010706efac80c64697b8011c0c4a3000643516a8001802a1f800560804ce100d43c80900800bdd002ec48006020b00004e7a1004004e080029503d978805e0d4e74024e0801127001cf08090063670002e08cbf63000024801a041b40005401f648004c0800cb5018d80805a08001bb0d19ac8048031b24004215ade800140801a3f000ad08036091791300004c804e0800e3b02343881f22d95b404502edc14004c080025f08af9c801e080b9f9000390802a023d840030053604009c08012fd00f8c4803c1b6024009c08002d7125afc8036050aa8005008560a70002388024080011b1b724080460802441006dec8066080009d190cc8803e07e2e401aa03f45800520683dc0014020f0c0006081370f0003408016050c94005c0809d5500223c84ec,
  0x804c21000534824e080039708644080880819f250003908044080acd90017688034156b400024aa8368001e080109d00d9bc800801ec4c000a08e7edb0000188072080188507c1c4804e09f678006e2d805c001c0801c190013d48018080119b0029ac8062143110000c08005990028a880460cdfec003e1d19d0001c1138c80132c02ae400aa08001f70800517008a81006008010690013c0807806b650027c080296902ce48832a02f56c02e80804111001a8c800a08013070d6860802c3c3248003408002ef0079e0800808001755386108010030810000635c94c001e08000e502adc8806c080597b000db08086293584002815ff8400429346b0001e197ebc00d893f54c0042080ce8f0029408008080356504e4108126056e04001e08010b100d32880accbd5d0020402a73800b60809505003c4480b20800a9707c5d8801e092122f00003c800c,
  0xb3b20001a097a1eb00001c802801cb6c0032020c9800365dffc400b20815f53000348808a02e434000c0973740002080a4c30001d8806423e770003c080178d28b6d8801a0c38c95000004801608230d1000078803c0800047710ca0803e08293400ba0228b0002211a024006e080033b348d90800608f7a3b00002c80345be30c0054019e540018095dcc002c080580f000f34805832cbd400d2336378000c0806f85002c4080780800dfd0b8e9083482e4f400128b62c7000480817c950004608004da7558002c27c80000a6098980500000c803008002bd0197ac802472b64c004208667d90000a8809601ba8c0026080191b007c9083360803c43005704800a088f0050000308038080023300a960801c0f8928000c080017b00af50803001b69000020804115001c34806c02e5ac003601d87800601374980406,
  0x8133f70007208318b694900062073c2402ec087d1d300003c800839b7ec0010081e9f500132c8006080052f002e688104080341306dab08018080148d0030e080cc03a67800247bb0c0004008005a70420c0800c1e4a880012086c095000054802a070cb0002c34a408003c0c08600036a5b96c0048082c7f50002e4800408016f7047f34801e05b0200008080358f005b1080120800119080044f02713d002a08022db11b2e8801008013d900f7c8801e08020290054fc806e0800277025460800c08384430003e8805a08021f104b94c800a08000e3410a00801424dd0800180800029080006d05daa9003a087a5c007a03bb4006180800b3f001b5080be0825d650009cc800608001070133f8802608009eb01c0c4807c0d0dac00080801dd701174c80820807cdb000c3080020801a2f0030a4809c08008ef2e211c801e158698004208000df016204808208016c30014d0802c0803f7d000388800c04fc400070,
  0x60a3c009a080013944fd00800c08030e5080688814048546800f0080489b0008488064080024100b7c0800e34b9dc001c06e304003c080247f0009cc8032097d79100001080ee4b3c3c008606e6a80130024ac800865181a400460808dd900585080200800265015d90805809f840002401a808001403f65000b8023a600096080e53700020480a20806f65000270813436dd08049208000b52a9aac8024080260b009b44800c0803161000c4480580806640036084f223000048800c069f3000120837a1d00039c80965c9a0001200804f19000b408030027ea0000208001cd1a4a3c802808004d51c01c4802601ba40000a031b54001a48fb380022337f2c008c0800c2f3789148040080251900bab4802a056958001e467e7400360808db50002a0805a0803055001b54809845da6c00340f069c0026080003d37bec88214,
  0x80dc990001688050b79c38002a07a77c0076081fd4b00025880540470d000060804a890003fc8050080006708000b340f18d002ad28ff00006879184000408156230003e480666f5250002c080a65d00da78805e02b5b4019a080296505ea98800a31011c004808002cf00decc801e21d7580038080351703da6880cc2bf6a0032408002d701c0b881b40800a3d0cc0f08018060240002c08972800ac026550000603591c000e8e5ad8004c0e7db000bc0804fbb0031b88004080094d006510805008000f10180d0807e03fddc005a087aa31000100800404fab8007e083d3f7000204807808005ab0482ac82ac08006232e875c8012102ed00018080089b02c460803811a8f0003c1cef08001802bf180010191bf8005a080011b3cd14c803218b4100018265be0007e02083c0004082f86300044480560208f0037e,
  0x80060719e4ac800a080170f2bf9808072080cca3001b9c815e0225e00060d8aae000c0080035b00a760835e98910c002c0801f4b001cb4802e080618b00711080540800fd31403b8803c0803c97008310836008b6bb70000908096080cd5700042c80a88dcd2c000e0800fe9001708803ccd64c0009a0801f9d00312c800cadb3bc00144238440082080064d44eb48801e021444006c1898c400020803ec501e3708054469aa8001002a37800022b7e340060080039703eb6c800c02a7c4000408007554169c48006088158000e04887400062e15d00012088d1910000ec807e9894d00060088331d00005080dc080187f03bad883cc080008308002e30ccae1021e0ab0ec005408198af00010c805e01d4000074328558002808000673f9e28c15e08a584100001c8150080018502657c8072030ba8001804fdd8008293831c004209bd30000c,
  0x800445005a2480740817d190019b481d404cb5c023a250688001008f7b1d000048800e65349400de01e5000216096b14002408008cb4ca64480041641fc00080648140046080107b00d7888032028a4400160803e09014ad8803608021fb005ebc805605d64000540806faf015f3880ca0327e400020800095080031d0b2401005208007730127ec80ce0801e4f0ebb408028080043f01239080664d5dc4003c05f19c00600815493000cb480542c607c02c60800199a12d48806c77cea0004008004250e8e60828e080003b07e1a482a202e480000a2b5744005a0800095019f388038080007f08002f901df6900060810bc003a08001df02fc58801a077e7c001611032801d60236cc0012142078003c019f60002eb997b4000e1937d800161becac00a2c5e038004e080092502ff948044081c1b700018480ae5848180012,
  0x80092f1f71d8800208082150001c4801608002d70136f88008043948004808003b900645882ee08003f10333f480e413597c0034adb26c006267b8d8002e61ab7400980801c7300175c803c08000ad0bfa04807c080003d080006506cf550006c689a000660802ab900b66480b66b8f1800a808f25803a2080571f001664804e08098b9006478803a67170c006008053e9000f0c80540599c40050080148d003eb4807c47a42c012204f300034608003df003b4c80080bbc539000004800c0662ec00540b8c3c004249f2a000349b0ad8002402475000180800517097440802a080017f0ce3f480a80800e59003e0480d418f67c00d6021288003292991400ac08002e3227bbc803208007730b17d880700800161037d8882e408003f5030080801c080040f5778a88012058d1c00360800287b0965880440809f7d001310804008001df10a1908036080240500d6bc8024,
  0x747c4037e3415100180092ad00058080009d01bc60802a080288100cb4c8014179c8c002e0800337009d388024680b8000120800de70041f4801208004eb0db768809808027b301347880f622906400420827a57000098803c38fc6000180a1350000408056f300eb388014085da7b0002c0800a08002d754eea48008081fda50012348058a0c2fc00f6080006102d600801e5cbd4c00ea019e90002a08002cf8d7c8c80722289d8001808086990005e8801808042550078d880d2a08ce4052e04ccf80132082f5bb000084800e032138000c08001f7038a40800c7e1618000a08002a5177084802a07e0c0001201c13400740800fb306800c8010080747b00230482225b95f0007a080074526d05c80661c55300012082302900007c80f02d63d4002e081990002a0867b350000b4809e080353b0004a08054181628000c0f1a20004c,
  0x8000bf029184802c0f5a2c00420801ebb0495b08010cbe6b0001ad6098400760813e97000390802a31ffec000c0d1a6c007e314718000c0806b3900a5f080320a184b300001480220800b57049a8880743072800118080283d0a74908036d5f0540012080002f057240806c57f738000277f464003a81a0b005ca080443f02073c808a08041b700589880300803a6300fb8881080d7c28004e0800821536fc480020802ccb0393e8806c05ef60003c080076d9a94f8806c1539b0000616670c00ee08031b100097880de6135fc000e08076db01799080060822dcf00089c80301cf09402a0d79dec001e271cd800060801da7005ec48016043590001e08061ff00026480200802e5b00932c801810e85400462b07b8006608000b5017cdc802a0ac098009824fe08005e183d2c005408103f900231c802a0bbef00212,
  0x4fddd000126e7a6c006c441094006611ad28005e08000df080024b01ef850008080156500561480600800a49002f8c802471c8940012080078d0042d0821c080092f0b45a8811408021e500149080040805ffb004338807e59046c00b0020014018c20527403f459f01c009608001330dcb00800849d27000580800e6b097ec0800608015c52b710c8024080029300989480120bd288000c0800287015db080260456bc003c6bec9400600bc59c0036086196700004080e8077790000e0c59c530000048040342e4c004a120c400094080095908d3d8813409500bb000010802e080038fa1a87c803208017f50ac8d08012089420d00001c803404361401b2080102500908085fab1979401da5e799800280d8b8800240800d69012240801408012470022a8804c08002bdcb4d8080180a34700056100006516b724801e0cb0d800100aa3e8004e,
  0x98907c005409a835700000c81520800bfb0185f085bc080016f5ba748821e08b4ed500002c803408017bf00de9c80080806b5f00c34c8024080491900093480220800b11835128803808b0b8002a0800761205ae4805a086ba0000c6e6098001c08003c730d590802623a87400045eb57c0084095078b00000c80322e0ab0000401bd0800600b5f3800560807ead0008d4805e171a200038080e95100023080041e7668003608041ab0009e480864250f00034080034771dbb8825e0833175000474831e0804a8700921082b801c860001a01eb54000c03085c001c85661400c001ab740044080289f001d24804e3165e8002408135310001108004025bd8002c34e730000c08017d5054748802e57ec340018080422f00dc5c801a08013690955d8800a03618c00140800bdd30ca64801808011150fec9c80123cb5780034080045d1224c08008,
  0x15588c001e0800d8b182c408044053908000a080008901a7fc80aa5badb0002a88648c0058080025f015fcc812c086c68f00003c808009718c003c080946900070c807208019450011c880107789f8001a14a49401e608003d1021f9880d00801159001758836208004cd00997c8054080118d0a4a1c805e2ac870000c08005fb0982f8803218fd34001005bc5c000e0800a3d079cd8805a080040f010334806008001eb021dcc800a08006410c3a50806608001e70964bc816a0801fff00337080a608030bf012264800e0855a0b00003880ba4fa77c0016083ab250003d880144aab6000a608002ef03b9f4808c067ccc00786afe3400100809c7f00153c8006080002fad8860806808018df010bb0804008859db000030800618120c0012080127901332081b80800e9b00a630800c0408980006093eac9000014802208049b500e958800e043b04001e98e61000282e452000a2,
  0x83edb300016882006071a80046262e8400260802d4d09ad3080ac08020a1058f68803c258840028a1e9bec02be064b10002e4ebf4c000208009e300e450800a080158f0019ec801a08000a383e4c88084af20800040082301b000900808a1459d400069196200042081a50100009c802c0800a7b006c2c801e653c780016095e5c0008080e96300121480700800dff07487480fe01f150023807674001502834a0000202551c009a081755d001f98802608001f702805483a80b9e5402d40275dc000c0808ecf000c0c800e08003d700d150800c082cc5d0003e8800a93984c006e09462b7000028800a9a0e84004e08023f30022c880380804ded0008f8800a08011471599b4808601ddc8005eb8d004006c96ae24003e5405f8000a1d4f9c009208012d10af3a080c476f4e8017c727b20000a17951400a8,
  0x4d1b401140cb0ac0288138aa4003e066008003003fb48005e0801fff004a7c82640906cc00380812adb0000dc806c0800f5b1c183c800608018370058108078033c4000040805399001368805c080001d08000c7807a01002a28349c003408b62910000548014477364003c08041b700202c800a08018e500495080ae35618400367ca9b8000860eb18003a4f137c007408008c323543c806c08131710032fc80300804f2503409481da043190031e0a76e402fe429be80024cc5d90005008020470ae950802e0800a7525eedc80140825bd30000dc8028ce3ed4007a080015104bba88064b6a8400056406bd4006407440c000c08010c9002a6c804815045c0024034ee4000e01c1c00034264a9800ba08005290056f4800e0802ce90271d880180680c800240857e9b000170802244d4440068080013d02285c812a,
  0x803457000618808608006a340c7248046080f7ff00063080c60760bc00b60584c8013608391c100063c859408083b100024c8060080068300ce94800c081557d00012c803e197a500034080477100082880620800199125e348046084bb990001088014044770006009f1bdb000010803c162158000a0800cf10686f480c208001f700d900803c080258d08468880100814def000f488032080044501a8b48006056a8800226239f4001a083187d000580809c081dcd50002f8814208069c500e304812808001cf080049d00c6f5023e08052c300391880500813913002048800606fd9400880d403400142528d4022208011a5008a7080ee094d69b000024803608016d3000b8880600803be1004a28802a10e99c01b208ab00d000070801008107ab0000f08012082bc2100009c8018080018d1ddb1cc06e080306700d3c0805a08066d10026248006081fd6b000200811e080ba2b000954801408004e10149e48010080042504572c81ee0252e00082,
  0x3c658005a08c0aeb00007c80061d0858005e8f6d840074297d0401740800bcf00ad9c8012080fd970022d8802a08056710003bc8094080094f001fa4805a091a28002616e49400be18fb70002a08382490000b4805c16769c0010094300900002480a20800065077e20846208521e1000084824606d110000805f98000ca1cf104001454d2ac0012026620004e082c6c000a083f9590000f0802a66057c001294ced800260bddfc005208002dd0ee098803201ac84008a08013df23bff08084080074bbd6a78805e083d1390001bc811601e8e003845c3c18038a04e53c004c189504001a08000714fb3e8800408005ab070bf0803008056ff02ec5080060818e030003cc80600801795000f6c802c0836de100004c804801e794001c084280f00050480240803a5b0009e480140805a2f007c048064082f4d700041480240800a9313c89c801e,
  0x80101f1c7dc0801408000e908009e30101a9012a02624400980802405001acc8030c4049c0070080243d06d164803c08209cf00021c817c080002f080043f0957a500ae0630b8006c08005b325abd0805801d10000962178fc00de080a5c500d428811001b398019e080a6cd000cc481c80301cc01aa1837880012080061f027cc4804008001cf08004ff00ab6d007e08004e100c768800e0811b2d00046c804e0801445175e80800a08003132f67b4801833c1d400546508440018202a94003c14073c000608003a910dd6080d2081614500027c80d215415800206c897800f408057c500057081d008042c5000cb08004080003b3db3a8802a036ce40060080546d002ae480960e8f08013808000a3080013d4caf29004401aef0005808001cd00c66081b8080f233002b3080cc080ada5004e5881d808b18cf0000a8801a07aa1c00760812e390006d8800c86e110000c08013d5000b28806c080000d080026bc60c0100a4,
  0x800971064514803c08002b3007ae4802a0a29657000008803008001b10a3868810eaaa3d40028080396b0080ac803c08004070a5924809608046a9001158805c0800049046ca080840800b890032d88004080f1750036308336a50a1400fe080023921609880040800985004860802446324800a801e288007462a92000cc03e7f8008403a18000245ec4c800a808001cd046358835e0f882c002c0819c4006c080028d26a44c801c087ee6b0000b480360800b1b001998801a03172c008212c1e0002606b654000c0b327c005470bfc40046080013d080055d01e8890006090f24002c080646700040480fa31cfb0001808002233ef7008036080f11b00072c807a08027350057a0806c0806703000d28828c0c46b000560800f0700625c804e5887580024a472e000041badb800ae0806c2900744c8048080518900069c8054903c6c00241ffe84007e,
  0x7a910c003208003d73ad170805e08000b308000f1026335008c036ea4001004a9c400621aaf28004cb6c7c0000e127f54013605f5980474c90210010201df4c005a5d5a4800201156a80070081cc0d0000a882b82ae298002001b3f8000a0da8bc001208021c100555080260802ce3007ffc801804625c000683ccf80052084e82300003c801e491718008608003b3324bcc807804ce5c004216f41800181dce88000408006a301f470800e05d5ec00a80f87640030024a84009607d4f8005210ee4c003e0808f4b001b688472080022d090024801208003b31409708024045f18001a1822fc0046080003d0abc4883ce20d2a40024da4e2c004008008290359ac8012080bb43001d408038661c1000401d013000240803e0f028248803221f59c0040080832101272c8008,
  0xa86e400062000003c765a0c008080011b3f3bf0800c08022a30020f88084080363b00305080460800c830025ec80ec080016f286214805208001190d0908800210f774002e0805617005058800e0808cdd0007cc80241feecc002a080274d000af0807067edb0003802e600041a080489b00890c804608009d90044408290038da0002e2ddb9c0036080020b22d1d8807e04bc6c005a0801fe10cb5988084083d5530004208008080149f00947080160c5784000206bba00058080a71500897080e408019450363a880502658b8012608000df00fe5c8040080077300708c8018831444000807383400469e9c100002048cac00940800ceb0032dc802a08001fd07ee70801408023c90808a8822e080158f18eda480840804f810005bc802e0800dcd12dff8800603363c000e05b120002a0932295000014808208002399ba9d880201957e80046080099b00285c803005f8d40054,
  0x800e17010758801e0d31f40014051b0c00dc03f05401801ae284003208006c5009b1880e226b29c046e086748018c4ee250001a2319dc001e0807d1d00082080163abb04008a08000c103a0208020d3c36000120804bcb00959c80360801e2504ae308078027fe0002808135d7000210802c0800c6d008a8880d608000490e145c81a6080023b00e5008006080048b00f67c805a08004490337c08016af7334006621a698001408001df0b8d608024025cd800120801af302ea6c801608001cf0090d880080e67b8003c083b1c7000400803408005038ef4b880b60539b400880bc10c0246080493d00a7d0803e17e7cc0258080071301333c828608210730006d8811a30cf3c002601cdc8006602b78c000a09a038002c08011a70548e0801e0801c73025174802208014b70091e0800e08319090000ac804230b9800022080b08d00015c8048,
  0x800407003830802208001a50593c48056080026b0f928081f0109e6004ec01f24802de08004430bda948006289600000c080bdb30019b88082085a8470001bc80600f5dcc005408001fd0800551008ed50044b69b94002a11fa2000344d75580008c8f038000a04611c002a0801f4b063cc0804208de90500003c804e08008a52cc820804a080079da072dc8042080fa3f0014f8802a1a048c000a08165410001e08026022d84002a080c24b001b80807808043330038908052080c1bd0001d4803802c20c01da0cc27804e008000f13ef8288192080371b00c4c4802a08066010017308028080026507f5c08012030d5c00f04ad654001a2e04f800049e37000006234c240002080107903cd70800a08002c509c48c806840345c00360b09600048085750014408016b5059f78804e0800c5f002f7480100800653080078d0029ad00180801639005dcc801208006850409988018,
  0x800fbb00bd0c8164080553d00233c84360802ecd0042008018080260b012c3080a2647ba4008a16ddd8004808043570123d88012085b33900015c800202dac00012035a94002e15fb400452259a74004e640d000012080078b0047cc800c087c6f700002c801c0800779030bc4800829e20400240ab7b400640800115026bbc80300808819003e64800808017b30375dc8016080004308000590410d100129f531c000e0800eef001e708030080044f07e5f080160809d5500018c808c30f54401840800c9502b89c838a0801a21096990842e03fc740018ca69dc000c0809517005b248010080118d004b3c80320595d8000c0800943019d3080242f9be8004c045b100006080c8b7004e0c80326b51c0008a080051b00e2ac802804dfdc0006080341b06fc3080320801999048e0c8072053e48000c0800a3900181080340802e37000a0880020849c5d00003480b4476fb40096,
  0x8012790042cc8020081320b00019c8042080035f16a060807e24f35c00828b3320002484ae18004a07c79c001e08000590384b88078080622701541880100801ddb0055c88066034c1400440803659008084801e080c3e3003ae88036088f71d00001c801c0801709007674810a3f1730003c021aa80006295124019e07e730011e036c84003c094014001208001f30800283008899008c0814fef0002c080fa066fb404e0080058115ed84805c05848c0010080026b014874803e0800b2d045da880905697b800d60cde0c001a02a5d8005a0809f6d00046c80107bedb400125b0bc00020080036d014c8080640804609000618802a080109d0020ac805cd5b3fc001001e4ec00aa01fa68001c08001e717b500807e2f1ce4002c0818377001e04800c08022ed001e1480120906f57000010801808002ef009f40808e053a54006208014712d30a08016,
  0x8004c792fbb080120800161062f34802608022390010c0802e0b3dfc000608003f508bf3880c802f558000a08052810094d4806e9fe638005e080014b010044801a0906ded000028801608019b100be5c803003807c00fc080247d0037d48012300000387b040c01e2ca9fc002a08003b90d005080de08000c71276bc806008014b7209d24805a54f600003e0802a010047b4804e043aa8003066bf68015408029e900522080fc08015c50e19d8803603eb1402d608009f7d1a51082000800095187330812c0804243000bf8803020fa5800520804e3500c38480320801c9900c1f080a0880410000218a19c002208058bd001818800208002b303037c80d258cfa000167adeac0008080a70f00094c805a029ef0004e2f1fbc000a080089f215040805c1f30d8008e09c650500000c8066104e2001bc08292090000d880ceb05714003a23d888008a89a9cc04b0,
  0x8053ef004038801e080004f121a4c807208000bf03e0e8801a080045515d664802808100c3000d5c801208007ed035a6080200800515015220800c0800e570aba88806639e0fc00900804859017e3c8174087505f0000648078b78c8400820801fb50012c080f2080184324d064807009e550100000c803c08002770282fc803c5a7b54001a023b180160081ce190001f8804408068ed0003708058097da0021e05259403060801c4504cf78803abb75d400300801ebb04e6248048080085d0037bc800208000170bf990800a5b4e2c00240594840026541148000a0228cc002a047220013e09e5ec00060828bc50002288008053c380012080901700b144806630dfd800a0080023901e7c880de15d53c00448a10fc004e081014b000988803008b1b8d00009883e40804e95005110838203d4340050080a0e50001fc800c0801597062a2c802e01e078005c085f06b0001008028,
  0xc9b0c40050080033d1a871480ac0803c8900af8c80a80806695002a54805608001e701a9f8806a1adb6400e4080092b034a4c86ce08008f90082a080a80804f19002870805a0bb22d3000004801608015970c9db0802a01d6ac0012080282108149880320800c07050c6c800c0a559c000c1ee88401504be70400280801c9904ef84801e9755b8002a0800313010ac48012080006b0c15c0801e083e9e90003fc800e08009eb00bf78801208002ef34ab9c800a080038b00add0802a080675b0002348062b57c68004608007c30ef3dc819208065110070c8802608027350615ac803a080959b00034881b07f1cb8041c0850c2700007080ee0abd5c01561b9318002608029bf04e2bc801c08477c700030c8008046cac001808044db00041c804e0925b80046080019100c33c803e50836000d208037a90372ac80420800db7015d78800c08001156504a08048a51b70001c0803e770421f8800c08019ed00a800806c,
  0x80cae50086e88048080017f04c158802a08000e30d7e2c8048082f6650001448186080079d01b858822e0800dbd00375c810251cc7805541e0e00006c40ab58005209aa88f00000c800616564800020803c35003824803c08005f30255ac800c1a3f3c002e08024d70138a8804e0800dd500372c800e02fe30000608017410009d48042080eaeb0001c0801801cd500034080021d04a8f8800808000c7021f28800a1cb05400060ccf180042084b11900003c8020021644002a5783e003582c9070001808a7800062098a07b00001c80fa08010f1011e98842e5f07c4003a1503d800260235ac009c0801a030152248036083096d0004b8804609e5fb100000c80980846e7d00008c803a080ddbf001e1880200801bbf12c2f8804008001010f1b48800e0a924400060a33f0000660fd240036081cfb5000088806a054b640036081a02d000648803208831230000ec8004,
  0x809271000184806a0809aff0078008036080076100abe4804490b5e4005274e99800360210cc0014291e6c0042034f70006cabac2800be0235bc00140810111000934801c08029d700bc3482960520f002400800b2d0078708366043b1c0060037f9c001008018a700918c800c0806f6501ae44805001acbc001c0800f4700533480320805689003070800c0811fe300389880240aa470002804be40002c0802e25059018806437812000425093040006292d10003270048c000a08023090033488018080a4ed000ee881140800071080008911754100308104e000240469c8006608018d7001644801e080289700c5d0801e035a84001408003294c20d4805847130c000c03e3dc002604cbc8002222ae74003c0800e4b00c98480500809b45008e6480100420b400420804c67002178801e080043f315084803608178d500015080b4,
  0x9061710000288048080d9f7000278804e0c20ec00040d35b4004e0804b310004f880260811f4b0002bc818408020ab019b3c80b6053228003ac3b6c40032080a693001c90806003e83001ea0804b4301a21480a40808ec70046c4807c08007451574f482ba08004a308004b1003909001608188b900084c800c0804339049a1c80120803a31006c60800808087a90043d0801e0800cbb1b268c80a201ea1000100801471015390801e31514400ae0221e8006e021544011808363af0001bc82ba04c56800040801ba700bf1080620800db77f280c802e036570001e080201b03963c8056037238003601d5040022080bcb90013f88362074fe40196224898014a0874b8700002480ba080083f0041a080441b4a080010358878000e080017f08002a507223d001e08001610800503024aa100243b54d8004e0800e212a3e4480060206300054084825900005880840801697001600803a0802a9d0340d4805c,
  0x800305006c84812e40274002800801d41014f4082b402e918001e1ff8a4005808049e5000894801e0d263000081621a000040800a9f0e50088030080116301753880660426cc009e080006508000a309f8b1001e0825121000b3c800c080868700095c804e6574c000be5378dc020009243ed00001c801201a56000060804de100154c8042967bd0000a080badd00042c8018080006d08002a1043f75001e448830007e09ad04006e0802e07003bf8800608046d300184c802808257f5000a14806c0800c0700143480b609078a5000028802298778c001a0800557003ca0805e18c3cc005a080134907b270804208013af08a53484aa0aa74803a82800003d56cb880021b1c54002a04c990001005c2b000980954291000020805231bbac003831c2ac002a2b02b8001e081dbfd000274803008078e500026c8054080669700433c804608092a1000408802608137510005448012,
  0x8000c508001f30187e100840a7838001e0801c8100ae6c8078220e9c0002080353b0018c8801e0801ee3002624811808012cd00183c80060801ac90cfd50801208064db004e6c803e04d170003408013ed38ef388204387d2000200828b170000a080a008001af0aabe080140803bc30015b8805441fab0004225c5c400480e38fc00461cf8f00060498030000e48b65c004c0800df300180c81643225f4011476cc1c01f61f34a002ee4e15e40008b4a7bc00181c16cc0036080b4bf006008800636cf34000a08002a5080050b0058f900500800089077798801e61201c004c081283900182480540a37fd700000c810a080068500a258810808184eb000dd8801008004cd013b788014085b6ab000050801e150914006cb62bd4006608030d100b590807605f64c00a20802c39099660805a08005d501737c803c080006b05a7bc8084080a3b70007ec806608001b70348608042,
  0x7323cc004a6d5898012408046b100363080ba029e1400260a03a07000010801e022e4c00780805b4b0012dc806a070fb000060822cff000564801e065ec800660561fc005a0800199080042d018d69003e24577c00240810f750001f483ae08d389d00003883580800b89044448803808055a90003288010405c180096d7742c000208005111fa938803a02c40c00720801edd0711c08042436e6c0018080631d00036c80326694180036080b9cb004dec800a16b0780018100002f2c50c880a8228738000e080492b00bd0480461bd380009615c54c004208070910002d0800208045ad0455a4800a024618006006fd080020080031313bfc8801e082961d0000dc802805058c00500803055000ab48004080b179000204803c080d5b900051c800608005030d2f0081161ea57c02f4080279b0005a481f02c595c005002ffe400304362ec0016,
  0x1ffa48005a080103d2487ec802210050000b408002390409f8800e08151450018dc80067960f00088883fe0000608016f70bd27c80f80803dc100047c8084080765500a294842c1fbb44001e080184d00bee880160848e9b00021c80360231f0002421e8c8008c08000d305ff5080160800cb3133974800c08018430663fc8008037814005247d79800fe0b4f4c023208000ef05bab88188031658001c08004b1006f908018b7d200003c080011b0577c88014082ecdb0003a0801c0800e092ba44880da9e9cec005803f8ac000c080a09d000474806c0800c250c7bcc800c9139bc005c09700c007808043bd00037483c00800fbb00f454800cd9a164001008028bb08271c80620cbb780046080e97b001a4c80060808477000300803c080701f009378822a0829519000124803c21c43c001e0891333000080801e01b1cc009a080062b004e90800604e8c4003c,
  0x80006d0d965c80360801df9003a388012080032920f124802a0800ae5001500801e0bebfc008c080020b0f437c805e08001bb1fdbb083fe080004f08000fb184a0d000408032cb08564480fe9141b000220804b13023a8480240800dbd28965c800230ade000820808047000ce48008080b32d000994809a080068300235881c20801f0100501c808ca4c0e4014206ef8800326ae124001e088be80042c480c400040801ecb01124480240804067000c6c80140e36fc005408016eb0023ec8042082ee67000370802807e3600008080bb6900013080360809a0f00097c800c0803c8500047c80a0085831500006c80120801357385f38803e3900ac00be0815b0b0001b08320080a5fb0002908028080024b08002f50368a100146d4de8004e080cb3b00064480420801c4f05bf488016080008b1edb9c8066080018d080035900a921006204568c00dc0800955016ddc815208000e5b07e008154043b18005a0800737524034800c0500dc004a,
  0x80184900396c802c08006fb10e8cc80946de36c00200800371014dec8012080469d0010d08052080dabd005e8c808c0808fb70048c480040e3c34002408006a10044948072080094f00402080200800065045560803408001bb0720488044080008b08004450601d1005208012b5000e348030064b5400aa0462f800040800823058650801223219400ecd4b84400ae08119750002388336438434024044b7cc01ec09ca8400340803143006f3c801802b5cc002c0a7fcc000c9ddf6c00ba29448800220f3d74007e080033d039af8800e08001d30ef11c8046257f7000cc0ae708007e02f5a4001e0800779012540803608609f7000054803610bfd8003255cf0c001c08007eb0471e4800c10f05c002a0829e00030080266501b600801242912c00680800e9b00dccc8270086d45100016c807e0801633001730806c1ad068002e5512a4000c,
  0x132aa8002408032ed0062b080181109c00042080023b2138b4803601f330000a081a0e100108c807a3c8518001c084812100009080240800287006078801a0803af30024ec80b8af9044000e0807b2b00bb78808a0800425019a8c801c08010c90080c4800e08010791feda08016083fdd30000e4809e3f2bd8030a2496cc018e080014b0c83f8811e27542401220801087008ab880b808002a5080079f0087d9016a080217d002684802a0803b5f0006b08006266044006008087f700d744801008000b508001e71842b5006c0c93e4002c0804b7701abf4805856dbdc0018080164503597c80542f11440002080002f08001b70577d900720856b1b0000a4803c49de940058080025fbf3fdc801e595200005c0801b23035108802e0a45ec008c085b03d0002bc80ca080139f028bc08218082b8dd0000d084d208125ad000174829412eb74003e0803925013b088024080004f04fd80801c6b182800200b9c08000a,
  0x2ea1cc00980b0b54007c08104530054e483185483640018081172f000504804a0774500054268bc800061256cc003c04459400d60805a4d0023b880660800a3101077c80061944c0000805891000285974e0000e754afc0076080511102f8c8802c08636f700008080d008000c109f1e0803206284c027c0882733000074803402225401e0bab094014008000ef039b5c82b0080a6e70030b4807a085698100011880300836dc70001e8802e08007370404c4804a081ab8b000428801808010a3002ca8803c080260f000cb080c4080048b369eb8801e0811abb00192c80181091c4000608008ad25257080780800139016860806e0552f4001608003b9057378800c09b5800074088f6f90000588040c0a488001408001cd0267d0801608050b700044480543417fc025802121c0056080002b6a1d408064094ba8054c080000b080003d62b1a1008a732b94004a,
  0x80d94f0013508042080007f08001df053b2d0024080083f01a3c4800c01d88c005c080032900c2bc809c080440b000c948048084220b00027480120228f80004080087120d420808006d4600028498c90005a1358f401400bf3fc0012080029300be78800c0801d87060820832a0834b1300047c8058067d0400540975fc002473ac1c002a08021b300208880120800115080012508c065003608017e90094f8800608000590800083251fad00900804b250031d480720a70b8003c037080002408017bf00a788800608016c30043bc807a0800d01005158801c08012fd0168008162080023308dc3c808c12d5d4037e080011b00e968803c0800f4f5496d080100800281008fd08014084836b00027880581a668800260800d87006a7c801c1366740006080033d44e09880cc080006b08000830450f1004a85c16c002408000651ee71c80e8a0718400f8060764009002c78c000a081d9e9000fc0805008002bd005b60800a,
  0x80a4c500e43480120800bb920a2e0802e080009d08003a90380dd0008cc788c010c08287c9000924811008573a30001ac82742822c4001e46ed0800da07e8d4002e0800971003858805a08192590007d480081bcf34002e08004e1009cd880183ccdf8002048f4a800420e1d0c003c08003df0102ac8072082195f0000f8803c0204a0008a080f86500128c809c09c3a4020e06f468016e2fb1c4007a05b868002aa121a401d28740b00206384a84000402067c00205d9a3c004e5815c0001008004a9018660805c0c6db8000c080020b009af0808ad1608c005a7b1268003c1f0e5000580803c85006a208018080357105abd0800c08052150181f880540811c1d001fb080fe080c385005f8481c811a97401c20800c410446e0802a0822045000d0c80120841d530001a8802277a51c001208000612b81808096080022d0223448012,
  0x80e0b70030908072842e2c000c0800de502726481520823b4900067080340b14380024488460004408a3880006081108700022c8046080036d02ad80801e0801549004944800e1761e801540801993001c8081f8c845d000420806f9b003f3c805c08004eb04892c803c65defc002a08006f70094d8801e72160c004e08001011083d080049b3a78002408097b10023a0803208000d301250c803070bd3c0010082656d0000e480420838a8f000078805469c1b000720807f330023f480140ab9c400060f9aa80012a2ae1400ac0d4334019a25931802882a8098001e0802ab901f4a4802a0800a6f446248803c09a45a7000010802e3a776c0072080aa150009f08096095b7400060830ffb00016880a8080151107d688804802221801b608000b58b0d34800e033f70002e2731bc008408033cb00f654811c07a09c00760a8ac80062,
  0x64ca000221be6c4004201c788006008000470800313061d29026c0233c0027008152000b8080009d08001cd056b51000c08000b30a95d88054080bd950010b080540aacb800862e102c003c08325c70000d4823a0800f43060a10825608005db0bd72c800e080628d0166a880104d659800440199a0002e08040b100699c800608019cf06e6b8800c01dbe0003e2c632c001844b264005a0800e71033d4080709f1aa002be3631a4019a08060370006d0806a080021d080035f01b445023c080d495000cbc8018080325d001c6c804c57e61c003652f77000268bfa2c001c08000ad02385c810408092030118b4803c0a684c019c59ba34000c5f14a400d808001070350ac80360800dd3034740800806dc700010080012500e310800e0803517002194803c0801e2b00169c80282d332400b0080018501505c8054055c3c00421bd22003e212f7a400f6,
  0x6814ec00f008065a50006cc802a0317e8003e0803bff02581c800608005d50348a0807808000df3fb650801c080239500a728800268a4ac003008038d500208c807008074150030fc80180800e71008f948012080028d05c52080140825b01000088801c0800089504600803c166818002c080032900b690806a08c334059a08003f1015ac880240803be103732080080800035080038b11a5b10006081d8390005e4807202266000100800167bdc840801a946f9c003aa106b8006e029024005a83d638007008000a708001850163c901f808004096a9608806c080019101182080200486a00024080582d002648801205a5e4005e2a3678008009de68008a080023b008554801e08001cf02ca08801e08018d90011cc804208002cf007268801804f058009a0a1f7d900000c802065e5d4001c28c164002603a0c00018098ef3b000010804e08019a900f43c800a0e3ca00008080014b3cdbb08018,
  0x1b6944006c4fcec4000c0800c0b0079f48004080dda100642c80681ffcf400ca080051101d35881260815a4b0001d480b00afb2c0490319fbc001e03c90000480801b3704d670806e02137c000a0f618000309602a0002408019450176b880061218e40018080195100171c800e08022670aa980801608010850eb2e4806c080233502b53c803870c84c00460800e5900138080080805f7b001030805a080a4b900041c801c0800851621bdc80980814345000c8c801e01d738002a0802b550014448082080015db3e2c0800e068a5c02cac1f790014a08017c9003fec83c6082db230006d081c8081eadb000220801c07a47800060c29640006c058b0006202ec4c00ca080055d46da788036080159b232cbc80ae06d530000c28a6880036080008906c4148002167128000a080089f001be4801e080020b384618800808161e7000e18800408000ef03f0008012,
  0x100002f0800035630fc1004a085b92b00027480103132cc000c6e1d7400020800dfd00a9d0802a2bc5ac002e03b4c0006e0eebec01ea08003fb083a90802005c4d0000c01fd98009408000490800065b6799100080d57000390110aa0008209575fb000024802a25e438004a08128110001348028080a1ad000174801a0b2e1000300244d0004e035ffc000a08000f10493e08020080217315a4e08012043d8c008e08005f316bf608114294a980414da439000780800557016ce0801e08017230f971480501275f40012099ca000460807f150003fc80360803e8704d8f8805005ea180166922e9c0038082b74004008001a504890c81b817da6c00b208000c10800251020329001432cd500012080112d143ac4805a0527980010080191b0011e880180429180056084154300005c807c08134270023c4802c08021f5001f3480600800e7d1ddf2c8084,
  0x3faa400300803cc7020904802a0818b53000b58807e105ef4000c080169f04f0ec8014080649300026c80b408002810396d4801e8cab6801920800371007cf4800a080bf710007b080380800e3b0d54c08028a19c7000ae0800c770371c4801a04c120004c22f608010a20605c02380801c4f12b64c803802761c005e0804c07020b68821e19f99c01b616aab00006080f74f0013ac8010080162503698480f8080015b080025102d7050088080139d01a724801e08054eb000768802c6f46100022062e7400300353f4002c08012c1178dbc80104dd7440020037a74001608007e1037008803c080024b050b5080060800fa301460480180808a410016ec800803052c00ac9813e40036093de0002c0aa79ab0000088028092507d00001880d20810dd1001434806e0806b23002e2884e47bb310010808015b5003ae080aa17c60c001604dee0000c0808f5900aab88024,
  0x80003b08000ad39e401005a08028610336e480da87963800282a64c80018080377505ff58810408032350004d080d008001a508002e70467d1000c051eb8004201f8cc00500dcb4c00e87bddc4063e03393800a208103db00010480ac08760ab00018c800808000fb01be54801c08000955d0aa4803e098705b0000288022022d640062038d80003c08018df009bd8800a080990d0004d48074081013b00013c8106a1d600002a093cdbd0000248024080472301887c8020028924000a080230310527080080801cf3002900804609312c000c0644c4003608001af08001c100ae91001a080033500fd84801e080021d00e380800c4d1fc8004c049fb0003218388402f4d16bc4008a6393b0004608177a7002244802008006791d834c802203bee000b4bfb3f801760804fd90012ec853408108c7003c1c8024091a8c001e08002511c67e080160800053031c1480240a4f1c0018,
  0x800aa900ce588042080137b03204c80202adeec002a0f7ea000460800dc9003864800c08005d5224b2c803c99cedc002408000a308004e101d39500500802755010414801801d03c0096080013d00e90080c4cfe388011608047dd00052485fa080c49d0001d88040080125f015a3880021b9de4002806e88c00081321040034198abc00c61df2800062219814008e080175d001320808c0805213001138800c0806fbb00293080402d2130001ad0001c00100800bdd00425480300803ad501abec8018080a421007674805a0800c911bdbd880140818f950015108010080311900093080380802231003e2080b208000f1020e4480300800d2108954480120818daf0003a8801847116800de06c42c01700801e2f00571480a2080002f33e8588438080130d04e92881e602ce3400040620c4006e02a0680028080085304b558802606328c0028080041953754c801a08140750015888034,
  0x8001d352f018801c0801183041a00802c53690800100802ba301c72880aabd63ac001208003c700431080220397d4001208fb3800084576d80052cb1b64000e0800c610d78d8803a55b2c400381b56240022b1afb000200803dc1038c908024082626d000758804611079c001e0800f2900942080142ab13800785e7e2800340741600024044ec8000608024dd00383480ba080d199005118806e083ba13000514803a5e73e80086178b8c000601a5d00022080e0030008c480300800935009eac8032020288000c0800d1f0046d080ac1fba68001e080c8030005c4808601a4b001d8080003d080009d17a841060208021c10347cc80f408904c00082d3d7c008a02c69000400805ca70006f080020809ded00018480be8857b0000e0800f472d4bec803408000fb08001c90c08dd00c608006477afe20802c13095800120800727bd58e48016,
  0x80065501100480380dc384000c08097d9000404802e080266f0007c88090024cd80242cadec400f404fc44001e0800053165660801a2bc76c00c6080025f5a78e0802208013eb00156c80d20800653002838802637751c008a0806f3d0007e8805a08075fb007acc805430166c003c0b5d44001051204c004808001b1b2ec248036084f15d0001988026080095f5a584c829a1e21f802200802f8306e838806c080580f00627080620801d5d049f1c82e819e6c400520800e3508bbd880140800c1100df10800a01fe9c00240809bbd006b94802008a592300001c801001efe400d20f1cb0001aa576dc000a094b3c1000018803c0800a57b9e5f08006080006b0743c4805a59817000780808f69006ea08044aa28f800640801e1300aef0801a0802303014ad48006a90d30002a1cd6240172049578024210dccc036a035880020c01b1880018,
  0x8068ed00032c803608016eb1eaac08052019c440008081505f001354800c0808a49001a54801608001370199c88014080010d0a77a0802a01ada400640dc0d4000e9e5ce800601b1058000a0800f5953b5cc804e080ce51000e588164082e9b500013080a2081ccd900010482740938e3300000c80ce0802635002e28826a5ae84c02100211c40016023e0800780839eb10000a8805a08256130001148030080115f1a17ec804a0de7d0003a0801f7504449c8060080163d05e6748036080267b0ccff080200dcf30000a77bfbc00363e54d0002a083f2a100003c80140b6fe4000a1c6740001e1f4c1c0008080c4cf0004cc80040802b55000c2480a8080050328d124802a0826d670000a88026095b507000014804e080023b2d5a20827c06c7880072083e7c0028065f3401740c22a400840800329008ed48120080151f00c4a4817608002bd00b7f8800608331930000648040,
  0x8004494a80b0813eca2d4400440800b3f0292c4803c01cf94000c04e3f400481303cc006c08073030003d4802a0800377009760805a01f5940024080acab007bec80d6080015b018258814c0808f53001b2081c0080002508005bf0ecbe100140800b2900759880ee08002ef01a70c8036d9d79000320e1f5c0036080044f04fee08018227ff000160854059000054803608137c900076880860800b9b00c46c803008001a508001f7009fed001c2c06340014143a4c001e13ed300004080c3bf000138800606b04c0020056f2c007851cd7c003408004254b60fc8020c3f3a4006403e394002624173001cc0e893802b8b12c2800e0038b180060080f1ed001028800a0a4544001e1ef8880050024e48001008010c127a8d883aa45f05c004608008f501f21880621d00ec003a080080f069360800e5a016c000c,
]

theorem S0 : RSFrame.seg 52065145000000 52065145997212 0x410400000110500114000114100000414410014410104104000000110004010004104000504004010414510004414404514114504144150555514555544544155145145555155555555145555555145545155554155155145445545155145505555555145155141545555145545544555555555155545555155555545155545555545155555555155155555155545555555554555145155545555555545155545555545545455155155555555545545555555145555155555555545145555555155545555155155555155555555555555545555545155515555155155145505555555545155555545555555555545145555555555555545555555155155555555554555555555555555545515555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065144991808 0x0 D0 7594 = true := by decide +kernel

theorem F : RSFrame.finOK 52065145000000 52065146000000 52065145997212 0x410400000110500114000114100000414410014410104104000000110004010004104000504004010414510004414404514114504144150555514555544544155145145555155555555145555555145545155554155155145445545155145505555555145155141545555145545544555555555155545555155555545155545555545155555555155155555155545555555554555145155545555555545155545555545545455155155555555545545555555145555155555555545145555555155545555155155555155555555555555545555545155515555155155145505555555545155555545555555555545145555555555555545555555155155555555554555555555555555545515555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065145 * 1000000 ≤ n → n < 52065146 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065145000000 52065144991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065145 <= b) (hhi : b < 52065146) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065145 52065146 RSData.cov b hb hlo hhi
