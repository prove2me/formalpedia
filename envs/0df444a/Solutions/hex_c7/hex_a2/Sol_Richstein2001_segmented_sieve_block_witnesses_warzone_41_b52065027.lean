-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065027
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:15:49.770906+00:00
-- url     : https://prove2.me/submissions/93d0a965-1086-4d0c-acba-465748007ade

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065027. Every even n in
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
  0x79e4880048217fd8001c080032b0b79308030b513d0004a08083b9001244806c06d6dc004802b8dc0010b78c7c0072752190002426c9280110737b4800040821d4900012080260806f7d00028c80129f6d700004024bb800060800449007314800e01e700006c0444c80238080da59000168867a05a7c4004c7119cc00fe086ad000280805713007fe0800e04be3c003a695cd0006e080db73001414803a08000ef08002b30900010038b26450004c080004f16e0188012095dfed00000c803c10c3d4000c080052fd206cc8026080045d009aa8800408008699f27308008080189b01676080120a81b40046080a279001cb0801a05bbec001e080986b00184080041b8ec8001808029650638e8801a0528ec001e082077d0001d880420c1f640028041094000608000b5068808806c083966d00012080380800eb90daef0963c,
  0x7745400120803b7b017d488006b23884005a098ce800b00807393014d08814a18c92c002e94ebe8001e080055d84d17c805a03b8f8006621963c0042080112d2cac48805408003731c4c4080140800599082fe8809407edb000300800b3f055fb0820408017bf01e408804a08001b71a252c840c09b70a500000c803c0800bb70791ac8062051b6000120801d9f03a9e4800a080007119c788802008020ff0044788088080051104c1e880140800dfd02a7d0800a08040430003cc802008031db023b0480360bdaf00012096764002a0bf048007c080201d0057c080200800a311478008028aff23000ae34da6c014608000b508000c106632901180800a7f005f28804a03913c000ada259000302b0470003e45a87c003a08003b9ac4160803e2ee09406343c195c0008080634f00a1cc8054050bfc005e054ca8011a0807dad00119480080352840066,
  0x800a7500246c8006080015d08002330b083900442ed8a0011498bb28001c08004550af38081ce618414010208002650434a081b00801e71016c80801808010fd0b92508074535af800542e3540001808001b107d7b0806c0a10180016080acf100057c834403958c01380323840148080023300a2fc80a402bed40012080038f01bb9880160816c37001884801a08043b5000d18801e08005d101ee148042080132d3dcdf880a69993b4006808068e1010f64800a0800cbb122d78806c05fb500096a4c0ac006c28ccec000c084024300005480300833c40008080309100197c80c01da16400c6128be8005a0ca43c0696c02198016205b2f4000a1405e00054080006d0800119047599005008005ad0265788012080059500adfc800a8100600018080076d58e3908042a777a40068036cd40040080990d002fdc800c5e9df4002a080e609003510802a,
  0x293dd8002401ab8000d4191f980042080468d001eac801e0802c770bb088802a08008c305b25c80366bdef80028256f38000eadc27c009c0800025079ce4810c0800515080058f003fb502ba08006d9039b9880fa08015c102d03c80a40800e7d1c1f5c805a08019db00a1c8802415be900004080151f03e628801234bf3c0038032d7c00de08003f50a08e88012080a89700d844800a79542000780d371000060808acb0019748008080663b0142248030081048d00035c808a11c36002e608003df00989481b20800b51197b9080100800d3f01bf30801208086d100a734805a08001cf011fb880020b09b40004089ba1f00009c804e0396f0023c4413b80244080f7bd002af081c8063d800002080335f08260c8012063628008a04384c000c09971230000148016080982f00330080600803e650018c080844e4a58000214380c002a08003f10fcbe080ba8512f4007c,
  0x2878800240804f910070b080140800c0700dcd880041acbe0004a096f4c0096081e355000520804c08002770627188078088140f0000d880321d3c6c016c37836c00140802069000e3c8066087d8e5000068809a0801f7501aa9c815808011a1002714828202230003004d7700002808000c103b2b080061bee74002a08003b9477930800c2c06e8005c08130b7001a80801e05b9ac0022026d00002c019b58004e0801843004f4c813e35ce700016080042507272c8054c8aaa4002408013ed32ce2c80440800a6f0363c4804c0887aab0000e480b0157ffc00460800e1d00e808802a7fa124004808001b103006c809c080002508000b333bcc501380802c350091a4824008145f3001d7c800e0d6f4000e40800fbb0231b880be080720700198c805a0b89980048080025101da1880441e497001660806cc7001a4c80f0082ff93000864801408141d30001fc814e08018d90018c080fc,
  0x8121210002bc808a0800cf700350080640843b53000498802a11d29400960313f8001e0802345073884818e0800a3913cba08334080055701f1e880e608005ad0c8984800c08001d303b894803c080d9910036c48016080003d0800295044551001408012790203f8801c0e14b0001808013ff000de0804a0313fc0082080043f44908880d806625804104bb1b80078080359b003838800aac095c0008080f1e70001e48016557e380056080296902213c800cb4793c00120b61700058109fe000360800641004c5c80020803ec900ca10804c0811d25000ac88152080ec2100040c817208246770006f0800e08024dd0006bc8028096c98100000c80020817c6b00016080c40802af100b0b88020080050b019628800a085f2a500006c80444063fc01a408002e30bc2648388080446500054c80f607d6b800127f53e4003e080325d01989880b408005650115d0802208004c701efe48006086119b0001e0804408032f900068880a0,
  0x358ac00c6080044f004178810808045110008388018289c2800102b05d800060808837001194801208003772913a88054cd7f7000020815d9d0000f480ba0803d910010b880400918d23000018803c080028700ad40803608001b700e7e481be789e78041a046574001c0801c450057b4803c080095f0169448006089268000c042f9000083b3ec0007c19483800420800a990062dc8018080045d01242c800c0800a6386123480f830cfac000a3d0ed80006080028300b63480200805a3b0045ec803a080089f07414880c20813b950000ec808a080006161bca0807608048130004d4806e759ed800a272ef5c02a0080927d00031c81740a8ff400580802f6f0198248024080683901b714800c08017231ce774802006c31c00160801e8f0b8a70812608002e39fd82480e00801ca500418480460803b710005e8801a100002527cfc48004080a4ed0009cc8024080431f0202bc80181dc3340008,
  0x802da900466881822a7fdc002e0806689001f98801e0e736c0030521f7c008c57749c021a0f717001bc0f772800aa173254001017a00c001e1349580030080025f0114a8800c0801b2304e1b080c8219940007c08cc2800141f186000221cd55c0038166b5c000608027b30326e0803c19abb8003403e70000205ee1c000240284380028080009d0d19e882580800de739da2881ec32322000f6080337900606c801434e97400d20800185072f28802a0802033045cf4805408011590aff84804e55f1b001e60d274c00f01902a4004008007cd0020ac806e081de19000358801099454800382e5998002e08003ad08007c30055150104080134f00dbec8040080023b7979f4805a32efe0001212a344003c0800eef4deecc81d40800cf7003714802c0808ce30056d4805a08003fd03997080a80821125000f808186,
  0x80044f0346f0834c0804d83002928802a0d7c94001e0800ce5002f58802c080051b015e90804e08017e9000efc801e8aec0801540801159006ab080500a7f50001e3c153400780803ebf001c6c804ea51a18007c080102511d570806c080de41004f68801a185f0c0040080220f02115c800c1e88d400060803ffd0099c0804ec6c084003e08002e30237f8802a08003d7080052700417504440803d6f05ef84804608002a5049bc08078080f5030001b0801a085a25f0001f4801e08045e30074e080b808018df000c90825408001b70aa488812c0d6510004053f970007e0256d4000e08b5b8003a2cebfc0008080092f0089bc8018080027701caa480c4156d8c004e0800e2f12e88080601ff74000300802ce90693608026ba38bc002802916c002c08059db0080bc80100807e2900030c803208019a305e35880b21b29c4000681ea7800549435300020080025100d07080ac,
  0x8047b100dc54804608000950faf20800804af30007e08001fd08540c80462972e80066c089c400724b2958003802622800122ef844002408000e5192d9c804008005fb28a97c802c08000bf0442948124633ec4009e0952e1b000020804e032c4400d218aba000122255b40018082a2810005e480b20800577828f4880320800851a5265c8046043e1800f00800b2300c4688026c75634007e1a46b000642d6ac800a4509c80002a0802273100144801e08006fd132950801e083049300008c80764b673800ba082808b00006c80780803ca70050ac81d608ca2a700005881660801d750019d480ba60c708005008b4a0d000098801608000e90b601c800e080049dc511708054439ad800220800ffb0090fc82d208129e5000e0080c407e1f8001e080107318ed5480320801a87003a488040080006d043218805a08005930077ac80080203bc00304ca9140072,
  0x10d2ec00fe080bb3d00038081b420eb7800120801ebb007b3c8014086d35b00005c802e08005e735ec50801a08c78c0022c0be68000c08001f307cce080260805e390022e480420800c5b470ff08040080be250006f080b4081764b0004f880240803a79000f6081680342f0004408041ef000448809c197dd0001608007eb03dd4c8098080775d000d5480de1ce35804b059777800900a2568006410a3d0001408001751c3328804c042510009e0800eb93d7af480ba08005090038808052205cec00180a73eb100000c803608000b503f3c0800e08016c3024b24801208008531e370080520801df9028cd4801e080010f08001a309d561008c01c26800120800757004894808e08105e90016c8804e08000d30ee32c8138080bd41007104801a226a0807a20839d6d00009c8008081e7510001cc804013ebac004e0801f9d04075880200803ed700f908803c083cad50000e080100800dbd246e40800208d280b0000348048,
  0x80472f000c2480144838cc000c62387c00600817803001414801e0800a75091690803a0804fd90002dc805a0636a8000c080042d9075908068081ec7f000080800496af6800420801a2300167480a808b2e5900002482a00800053096594845e3ea308000a08003c706dcd4800208007cd002390803a0800a991df88c803808003fb005ca4800408169c006c080f87700468c80300ef96401380800709002094801e080cfc5006cc0802c080430f003b48800608086a50009ec80700800ed50128c4801487932c007e032e280048aa5258001c0827b210003f0802c0280e8001e72535c004208013c30392988090080036d02f7c8819808021c7001108842c08002a1045fd080100641d00060439ef0000e080219500ea348004c5c364000e033fb000dc0800bb900c138804808009a90075d88012082d79300018c800208081af0050c080a8080163915cdf0800c7e4a3800400800cb330d488816e,
  0x800bdd00ef78803a04cbe400a802cb5c005603c4780060220bc8001601cf8c005c08926400ba0802e3300a690853e09822c008a01d88001760af66c001c08025810008f4811a0801f4b0e6ad88024080014b1b44a0800847611000460800a6f01038c80140d45b40084055d5c00046b4dd400260802d07002ec0806a11eddc00a2503fe8002641fa4c000a08004a3008e38803e0808dd900139c80589dd36400200dd9b40090124f5400220579a800a42ea170000641e64c00220c222000140804339006b78818c08fee330000208498224a5001da08007c3001e2c80180807e710087f480124ea7c8000a082b337000834800208008f515193080342020f8004e080136900153c80c82dcc6401f26cf598000a08023f3084fe4806608000ef36c0a8800608012730c813c800608002a10091e0808a,
  0x8028db0078f080081fa5c0002a763f0400ac080fe41000d7480961a62680002080a153005914801e0811bd50046a8807c080c23f0014108072499554006608016f9125400808a30873c007a0802e0700ae68812a0806fcb00df44821843e7dc0034279e94000c082f2ed000054818c093f0c00920854743000088815a0802eb7000a8c806e080083f3f20c88096080349d009ac4807c08112270001ec805a08735fd00003080180800b1b0ffc6080d209642c009887f49c00a20575c800120802eeb04de04801c397ddc00560802ec300250080040801517000f48800ec6f1ac00161a00d000da0806ac9003734844201c758002a0802a8301deec813408022db000e3c800a5409180030041e3800300801777081f18800e08030bf038a5c801034a6c402a808006d30ca894802a7f36b80058084588003c080079f0ec6a0800e080052f0120a4808e077ef80008,
  0x800f6b01a35880ae080015100c4d480ec080a79500029c801e0800827029ac880423fd3c401ba07de2001aa01a81402ca0801e4901e91880da0803ff100440c806c08000f1080013707f5ed002e1ce8700032a81b34007e083c737000050804e61dac4001e080012531130880040800119445fb080300811ef30011d080680800fd3232e2080040933d800501a12f8000a31b33c006608023510f8778803c1d8620003c0802f27059808802c080410b01861084e002ced001380800dfd0087e0822e09e4dc0094039f6c002008005770752cc800a2fba28004e0801145014514806895954c00040a0f740006080013d08005ad013b490018144a08006608003771645a480a8080e5670042b4805404a3dc001a0801bd10018a0807e080082101249c80062bfe0800480800b5d3266c8801c0ba450003c030b88010e080015d1b9fcc8008031a2c008208009f5148f38800c,
  0x9c44000460800aab318b648018b35ecc000c01e1ec004a08010fd004648801e31c424002a631e8800ae0ae88c003c0860c1700013480100819db90000b4800c0800f0d052d4c81860854d2d00021081100814c810001f080a64260e4022a169eb00004aace980002020e5400661c6c28002e08017f3006714800203266800308d5e48002408069f7014110802808004cd242f40804a0802cad000de480540801b470311a4805a1591300274042978034a08096ef0010fc802e08008050358f8803c080041bb37c00800c080333502f058808c080009703abb0801c08ef05d000018800608005fb04a12480180801993000ccc80180816f9d00036c80420805f5d0027a881920804fff00b16c806e080065301c5e8807608016150011048050080247f0030648028082b24000e0804dfb002290804208006df07da7c80f008044ad001dbc8016080017b027f608008080306702d790808e080127d098cc48036,
  0x46f3d40018080038f01850481405e3cf4036a03be500090c5fa9000320985f4001c566634002a081069300246080500800e5d003100800a044e8c00240a55f0b00000c8014083b7d700004480060800c830019708010080ee21001d108044059d9802640801b3b00190081b07f53e0011a081ef83000194810e0963d5f000010802883d30000d218b2a400060800bb90804308054080689900469880909974b8002a51999c00120800371012c908048080005309d080800208079a301675480c619ebf0000c08a2a8002a17fb7c004c17eddc001e0ebf50008a0800d3d01812c816401b2a40162080eec90002f080fc0802353011af8803405b350002a0832a9d00008480360800043193050806008007eb01803080e04c0eb00154080037301d898800e080127100214c80121461f8004008006836ce4d88114045420033c080576d001bd88014,
  0x801fd300d78c80cc47ca8c01180806c5b00a77c807e456ac800480800907062a18806e0800167b170cc803a0803833005c5880cc0801bd9005160801462ba780012701f44002e08715df0000a880201fd8a8001e08020c501159481eaa8b62804860f6ec4001a080260b07aa6880180800abd02d2488022c407940020080e05300317c8046092592d000018808c5a3590009a0826eed0002ac803608096310032108032080229d000a0c800609fe0000720806dc100043480420a6e38009a145ddc005c0fbfbc003011a694002407168400d203ad6000640728880032032ca4000a08000d3173e2080180800d0305a93080080800bc30425e0802808002230192308014020a58005808014b70d34588084068010023a40d3dc0296261b3000120800aed1dc324801c08015f700249c804a08027190d262080060ab2140054080835100b314801c,
  0x56eca0001008004550a47c0800e070294002e34ace8001e10dc9402545d0c94001809ea8c000408000a31b2034807e0802821023790803e080010100dcdc81fc01c35c050421d3d4008452970400140806fa3001c7c8006080f5510006b8801202b61c002408ff8c00900843d35000304803408048cd00120c80201afabc003a587550005008670d50000508082080083301629c8062083076700006881723b6db4013a585b900070039c3000500f2d7000962273a40030080e6e90004f480583e58b400f208a35a30000d0845608072b30006ac800a080311903ee5080200837c5b00007080304d7a9000280f72c000027b083c00248be304000407565400780b18ac001205ac7800a83211f8001e080015b0549fc800e0807939002830805e0957b400060800bf50024488078038e3800ce,
  0x814ab30033648024080aa5d000c1c806408099fb003714805408004256baedc80a80a9a34100000c800c4bebec00920801b2504940880340800191b5fbf084920804505001074809208003a9d187c880061216340022095fcd700001880540818fb90001b080129371dc0014080323501cb4c800a08002bd039b70804aafbcec004208000e3071c78c01631af04004806f0e4001e08008e102e980800608044290003fc8068125e9c00c60804bbf037c48809c08007130022a0802a24656c0004080871f0112d480780800c6d00f5c480120870f7f00003080c60344f4004a08002b37e1cf0804c81b7a8002a08007e1cfafa482122bc1c0039a0825d6f00008480b404b0fc0254080004703d004800c171fa4004601db680044082619d0002308018083c6cd000220803c0800d8d007a488022080d6c30003b48032100004305f98080340800fd9060d38800e0f767c0010080026b01269c802a0800151092c888014,
  0x601438021c59de6000421958d402a00807d8d000fbc801c0800949a8807c80483fe69400120817d49001b30800c08237ef0000a8808008185170003e8802804e8b8001408000b308005ad0402e10046080038f357c6c80129408f00042080682d0118ec805408af039000024801866b1cc001e01e40800143080f0000a0522840006080006d08002cf027691001e0800e6b003abc80180804d05000534806608032cf01e4f880600800119014d488020080043f9b2808805208012b90518f4805a0821d33000e408032081bc130000c4807e942fa0003c16e248010c115dd0000e08069e5005a9480880800989046464803c4341fc005a6abf1800061e8484001807ec24000e080a2430009a08100080fa13000ae080021ba5bc00d65fc1f0003c7faf2800140808eb10015b08088081a26f0003c080960e3274001e0800a755d3888806c29dc0000020b56e40090,
  0x80009504cd8881020262bc01441937ac016e0801697009660810e08022670724ec800208a34000160ea15c0044080404301a89c802a030e48000604dd1c003c080042d067ed480340e847c002c08014210042ec8078295d6c01780805db90210848008347cec001e33ebe80010040c080056080769f00035c805ec2a3c0002c662698002e269a0c01d60803e0f01eca0810e10db040210080279d00778c804806ab5c008a10b50000880813435000cf0802a08001c908005fb00bc35017a080e2430002e88066080002f08000950efa25002c2cac8c0024080138b000d84800a08000d30fbce880128a3c6c002001ad4c00660b96c800a07435f8004e083c1e100003c801802244c001a5e71080124a1745000140800fd100e2e880586778980018079578001208036ad0763d4804208000e5080058f0249c1001e08007510049148056,
  0x234af8005c1f07e000280801591026d3080180c41a00024079f08002c0839bef000040801e0292dc00460800eb1035a18801a94ec9400721c3f600022080549101bd7480480b8f1400bc0877e21000034818408004a30077c481940800737003a0481980b074c005a08003d716b100808a0802af101b6d48378019e44001e08011a70079c080ca080010f04d814802a7b9e8800060800101126b1c80241bc00c0038067c3c00283ef544000c0823fd1000d74810e0828f79000210809c7b4998005008a15cd0000e880100801e3d17bcc8801e10acf4004a0253e80006080dea70001848028080049d7f0e0c80182932bc0020080fdeb0002bc802a36aa18009c080041b0111d0818a08012c101268481920377e8005670f10c001605b7a0002a08405b90000e4816208004b106e5f880060811ba5004a04805499e874003208013ed2b16b08034,
  0x8000ad4e906c803c0426e40018080183b03966c80961af49000080f8a800010080222b0062a080740803ebf00288880640e901000b00802b4b012070821a07dd24008c07892c0060058f64001c116d9c0024080259307cbe485ba030dd0009077f7d0000c08003a10b67888036084e24001e081bf91001370802402f878001c30ce70003c0800347a79b9880480801d41017c28802a0801115001074803c09c8dc003808009eb00f69480280806e17019674807a087b18002208023510007ec80260828e130000588088080049d58e168805408000ef18d4a080020823ced00016c8022143cb8000c08017d501dc40807a080349100112c815a080015108f928828a0803565007564828010e2f400a20af1400078080025102a3f080e0269b90006c08007cd15cd788006c682c4009c08002bd0093f4801e080014b57bc68803008156950021888064080098983f3d0803c,
  0x8001d3080051100d72d003a3dc110012c080396b0007f880a8293568004a08860e300005c821a08006cd024360802a08000df1f0314829a78aea8003e080164f003aac801222a368000601a6ec005805f16c0050040b44000616b53000f013d27000960802e97075964829a080080503dff0804008eb30001a080044f00a9e480402c0c940050080555b00124c804c081ed130001ec805408135310005ac805c034ea4000a6b58f000181edc8000320af10c00f60801d3f003f708048080033d020860809608b4ad500004480a80803a130171ec80160800a99003df8808a01cfd400feaa7fe802ec0809e8f00f390800608027370ab594805a0801247003a50804812bc40003622bd74017a0800bf52ae8e082b2080357b02316c80261c95d0000404b2e8003808002691487788084080dc9d0002f080600807a5f000bf08096080c00500013480420800167043340802e,
  0x89ea28006e363fec00305b84fc001e0800d87002170800a082e9570004ec8002033b48002a09c404006cb95e8c010c025a1c00f002925c00542db8bc001a0800139b6c7b880302b43d80006080163d027f44803a0806e770078188038080188503efc880702049780162080eb09000534829c0809ba7007b4482640add8c02ee0800a3d99bed8800a080015d03d4c4800e084688b000038801e080551b015224802808032f900a464801802fe74001e080003b1fef60800808000bf1391b080400800469bc1f9080740801fb50094e88054049400004c08005ad00c73880201841a800120a8b9c00400c6e6400240809cbb0021fc805a0800d01056ce8800e4a9f6c007698fb800078080179f02dc90805c08baaf1000098807e184b7402ec0800107186264800c0801cb703267c805a6a4f280008c31e98000a0234540024080220f00f51c8044,
  0x8003e50072d0800608148d30009c4805a0806367002ad0801c02fa48001e0804a030050f480240807063012edc801e080ed65000948801e07cdc400240ed06c002c08077f3003154802e08021b305a780805c0216c800be01a8bc029039a38400f00802ccb009c6485e0030b1c00245dd344001a4f29b0001c080e23d003198804202ceec000208da9000784a4ca0000408020c3006d98801e043824003201fb980004080004f0a4250802c08013d5009578803408037ab00e0d0801a2db414002208004b1005508802408031a9000ff0802608320e700005c802a08005a700a1908016080470f003d5c80145a019400282f889c009205a358013c0800d790027908150080020b024bd080a4081dabb0002d88006c7ad44000c79d8ac0052080010dbeed20817a0800ae701761c83960800af3033180800808024d900cbf080fa0824f85000bac804208004a30042d880a8,
  0x800ae728946c804c0800a75002a3c804208da7cb000078802a34026c0030042cfc000208007090031908016089e09f00005480420800313742f2080d208001b10087b481f4080e401004894802859595c008408035dd007d34803e0802947004400803c3214d800e408000e9029440801208001d306485c800c080dd9b000a1c80460809bc5000648801a13bd7c0022080063d002b808012080074f015414806e066f8001ae08000a707af1c800208002ab41dee0802e08004b1032c04806e08011ab007078804c08001d351b4f0810e33980402ca01abe0002a0800647004d1c85c001a3cc000ad5edd80002cd363c0004223e9c00180800313014874803c154eb4003203a2e0001c0800d13049db8801408000532c1140802a080b64000ccad0540018d7d484010e0467d8001047eb48007e01f374001e0800a3d019410800e080ebed001c6480ba165da00018,
  0x82ff950000ec80b458402c002a080040708edf0815c166f28009a028b84005a080246b0f495081ac08001e70f0c0884600802dc7004a88800c0814ef70001808012080002b06e0648054062b440012019bf000020801c8d0a1e04800a081458b001128801208004690c4f8c800649a53800e608114c50003c48040190fa40024577a04006e0801d4b0e9348801608003fd112434804e0892b93000030800e34fba4004e037708005a05ff3c0282020ba0000c080cca7001828801208021e5044774805808001150574a4802c08035b70048dc80126c6f5800460801fa50418ec82a808178f1002714835a080055700ed588022080fbb700011480060800ae5af2198802a0b14d40020080017b01f78c807e0800071d7c1988004080057711f04080140885fe10000b8809a83c49c004808001370191f4804808010210089c4800c083c5ef000054802c12520400182f0c2c0052080032b080035b008a01000e,
  0x8000c508001d30216b101c601d9dc01fe05a94801b20afc7c0118039a2c00360816f610000a8800c08d73090000308008080041914e0a0802e080657d001f448032080048106f8e0801808012c1161bf08030772e500090081f58f0000d0805a667e74007c0e5aac00020801dd700e9c0801e3715cc009a08926a700003080360800c8909048c801e0803b89003648800608831cd0000e480067c2bd0003c079068008417bb3001c406db88006c0333d0002a080458f03991c876008008050a7e74800608031db0362d0801e12c2ac005408009075dc264800c0baeac001a080199900bc2080360800b2933107c803a080006b0d740080381dc930000608012b500245c8022175ec00024085b2310000d880180b00580002080ebb100017c801e08ca219000028805e080083f188ed4800e080279b000a9080540802221041458803a08024dd06723c8018080139f00b4cc801827ddc40014,
  0xab027c000c080146f10c8cc809608044090034f8805a080062b00a35c81944a16d400181199e40070080122b26e56c8008080a8c7008ecc801e08000c72350d08016080026900954c80b60fac8802aa080099b28338c802608195830011d8803408274e5000210810408007e10f62d882e2080263b0005d48042080038b0081a0801608019db0581c48032097db00022080cd3d0007d4803c08001150f723c8014080d823005b848028080ad5d000234804208035090009d8801e08000530345e480120812961000198801a080121f0ac56480ea080dac30019d0802208021c700b1548006080031d1bc660806608003b301ee4c82a2080576d000470804ebfd97c004608002cf773388800c08006d3d4d93080300800239036f3080480800709017b208014167378005e066f0c003808011a100137c806a0bfbf8006608006bb1513a4805a6e8de801f41de270018408000e308000f1019849002608151c3000f7c80a2081181f000398803c0208000078,
  0x8003f50042e080460823b8d00030c80c2043a90002296087c000c989f7c009608ed28004a08ac15d00001c81ea08012d1004c208380080063d09c220823208001c905be9c800819e434003403014400b0090209500001c801e0800ae5325df8802a0f071c0072cc46f0004e401be4001c080249b04662c800e0801b730021808022038e74007e5cc340000608015d70033cc805a90b280003c0813feb000168806c0802345000ab0805025dc500046084edc0032081a7010014e081b0080b9f90080c0812001cd0002b2080186701068480040801a050535ec806608073f30004f8803c1066b00050080028199eed080f40800935006f7882be08009f5075c9c80145166d4002201afa000260804de10003a480480801223098f0c801e0d7468004204b6a400460823bf1000f78800e08000bf097214809a08025cd001d5880061e0e1c00ae348900005a,
  0x8a613900003c8324080082900f59482e8028c74002c08111df0004b4801e080358f004570803c0802ee7003e788024767470004208761c00220800dc90f4968800208003fb0043e480160800c5b2cf7d88002080044901f5ec80220801d87002d9080362b6dac00080819ba3000f64801e080008b2186a8800c08000a70425c0801608001370428ac80c865225c008208000c50478808248080146f000c1083ca0800eb71233b4800e0815e3b0001c080e20804f0700cb7c8078080052f03ae2480241427dc001a038270005802f5200084d90878000e02ef240024090b14007c0814c630001d4800808041f9021af480b408185870000f481021cfe80005406566800249b5cd0000a080006b08000a307a365002a080529d016818805c693950002e08000659bb7ac809820c11c005208001bb082ec0803c573c7800560801655000f8c802208000490ccfa880ba02ff940036042bb800ec,
  0x95e8c004a080f47f000188800417c2e000a2104a84002408000470d2ce4803208013430315b080041107a8002c080683b02065080180808ecf0036e0802408000b308003470211b90004080a09d006a5080060431dc0054028cec00660807211006e7080bc08183bb00029880ba0901ac00dc080e8330002dc80382e49fc019008008dd2ae9348026080ddc500097080a0081e4a300105080c811a20003dc08702b30001688018245c5800180800043358ff8804808006d3010ba8807a0800527297454823208018e5000c00803203a684013008514bd0001bc801416e76400220800ae501c4708002038a8c005a680578000608003b300968c801c3aba44008c08003a90800551008e350022080181d006d68801267884c001208002c504cf508048080132710a220803042da4000b6043094002a08467db00008080060801e2b15e86480b42dee1c00043781a4013e080009504b6188366,
  0x1eaf800080801a230196d88012080014b013a748030081947d000a1c805208000610a8390815c0c9b28001a080044f036374800605d0e8000a05166c00c883d254001c0b415c00060959d0000808b7263000020804208057130010e48186080017b79855080480802c3901d74081cc080297502e24883ba080025fc99e948032024370000a9d3074003204386800dc14496000060802f4d0016bc8008060f4c001e175ad8005a082752300050c8018d6fc4c002e414528000c08005ab093f30804a3b0d34002e08000ad036d8080ea07b48c008605002000283bd4b0010432a9f80096080904f007afc80040942fc00422858d0004808004cd08004cf003c01003e1c97d4006608001757b9368807c05724000c20806c8f000cdc8174094a2c045c0805d190002bc804697d5b000181a6160007e081cdcb0000b48054,
  0x8000b33100e0801e080092500572480362d9228000e080037300f0bc803a080050b07a8c8800c0801db70170d080920801bd7002c6c81300a6bb4300000c806c1a2b240030024534010a0800a970bff0081200824e0b0002c08346080eec900558c812c080074b06e85c800c08016551ca934808008017e100260c80520801e2b03ae60800208090af00039480400800b9b041934806608000890368d08012080a1a500051c801a01c5280028080032b08005cb009259000e066734000c08005290097f4800c080011901beb480160802263055350802408000bf01a658802cb3b3900186c2b5ec00e26ea3c0003e3f296c004c4708140036080195100b640801441fd08004e0800517082d848136080010d18411083f015afb0007206240c011a0800611006fd8803c14706000ae16f53c001ec8bcf800140c3b60000c0800f6b00edf8807802910800520805873001254814c4beb34000a,
  0x80033503632c802ab6ff00006c080abf5001a38803408000e90800137033e41003c08a650d0000188008080260f00c4a8802802239800928c996c007c080040f031dc483d432ae6c00c40800f0b49eda48174080069da19dfc81260564d801ac0800517017f90804c08008f5729768805a080065b003834805008010fd023e6c8046080009d04d8688014379910004c0800a1f0032e88018580248003e30de8c0012080510d009bd8805e02d9fc0024080003b08002dd0c3e1d000e0821f19000448800c3ae010001c1445e8001a0a13a4002a08004d5007df080c008007c3014570802e080300106987c807a0816a09000140804e0816a150000a480340754a403e60800a9901ea3083cc0bef280004a56c30002408cd4800500384c8000c08004ebd10cb0805a2434f4002e0c1440000e080026b27eef48030080ba0700026c8016080296f00d2a8805611626c00720801709000e988034,
  0x801d3501fa048026080096b0366f88070080cf070001688266b65ec401f004167c05660412c00034257fb8000e08025f90018ac80180802fdb0019ac802e0800b1508ae7080420802773001cbc801408030550004f4806c08191ff000284800c08080cb0028f48028080158300f26480303563f40008296684000a0800107080028d0c51c1000c0801c330016c8800c0ad1900038050d200048080063d027a9080160800c5f1acf7c800e05feb800ac15f27000a8061e60001ebf4aa4003608009c7002088805c0801885003040800608004250190b4804802101400ee8a4a58013a3bdfdc023ad7c92002b808000c50b3470817420694801c8232948000c08019c7033860800a08007f7018bdc808410c73400569d2208002e16d21400060801a4d170430804808000c103f120800c08005fb021b5880540575a0000e0857e870002cc80281cd4840050,
  0x15303804d80e8ff800660801b7f0230c480e6cfca300100080085d00729080240946c8002609d2a4003a18d87800320800049080009d2523450004080154900342c800e2474c000840eb078006c093820003408568f700016880320800a8100265c803c0800a990d39dc80460814aef000e10805a080a1ad00605480440828a11000e8c8052080017f1383f0806208f9ef500005c8004083256700057c80320801a7b048b008084080220f03092880044598d0003c30e02800480800097064668802a023ebc04e2080030505443080a8100004706ce8083a660c39c001a0801229001400802208000ef08001bb029cf5006c7d054400200af48c0004080262700b0c4800c0808735000dd4802a08004c703e1f08030080007108001a5041191003c02a738004408017c900f970807870676000ac084d281000168801401bee0001861f4500024080199701e89880520803a03005004800603b4d8002a,
  0x546c70004e0804cfd006ee480841426f40012080010f013198801008c2b97000018806e08000a70639ec80180a7d5c001c0282e4001401b1fc002a0801b37000b48803437b1e0007e080016700fa14808028f26400183f81040012b7bdd0006cb202e8004c6cbd60000808029c3011810802a030044006a05b51801c267ed8c004a08020ab022130806c4ceb78044803ade8003cb08950025808008e903bdc0803608002b30696fc808008016db12d96480580801b2f095e2c801a083ed0d000070809c80ff48003608cf0e500001c8006294dc000281d295000080802443001060809008021d7000ec080460939f7b00000c804e08001df0090d8802a0a4e77900000c803208003fb0045e08222026744002206b2f8004864960800240800aed064c8080080807415001f1080280818e6f000a20801a0806ae701028c80c60800905b14ee080e4,
  0x2346c00125d92880036080063d04dba4809c0800f4d028dac80120802ea50251a0801808056390043b08026080a7ed00017c803694d618001e080095f0143748046086bb13000030808a43b5dc003c08003cb178b8480261ebd88035a365f54019e233f1801aa7dce4c01960a64b8003092818800b608035330004f4806425b1bc009cb7fffc00180800335b3610c800801cbac005ab8eb68003a080a07500c7ec806e08053810009888018080055d00b288800a0800139030f9c801204ca70009e08005cf0fc724801608000df9bb75880080801d711044888012080035b01525480be3483d80048081651300025880fc92607002d06c9ed00606256284001431ef4c007223d388001e080f42b0037348016080009725fe9080320800d850045ec800a08003f102032880540802605000e70800e23a5ec001e08000bf08000c7094dd900166f64a4000e,
  0x80694f00688080a20800a1f0076fc80ea080011b080013d0ae2c9005e080016108002a502d53500c2048fe8002a0800a7f00ef6c809a08003f5013da0800207a134018a08003b984a60881d086246800060809caf0001b4801208000ef017158801c335b8000542d4c3800b008002412776a8805808009430d5528810a0242ec022608020a10143b880540800049080038b0348c100a401bbd800760802593000ce4803e08001cf00d150802acde2b4003a0806779003fa8803c18cc30004208008bf06fd4480d402a74c003c217bf40004440814001208001070126008012080018508001bb133fbd01525ba8e802760800bcb01049c81da0804b6d000358802a080ae49001bf4801c03dd7c01680883ecf000054802004157c005a35052800960802c8106242c81e6083591100005080162d795c000608001bb04c6688024100350000608002ef0e400c802a03783000600800745008f108036080259f008dfc803c,
  0x49a4b0003c08001b70293f88054128fb0005e02973c00060800527029358801a080023b9aca3c8096080093500437880220462cc002c0a133c000a0862df10000a8806237a35c00522560500078080019112c600800808011a1001c70800a0800d130f4614803e08009f702bbe0802841c370001a09d93c002e0805c4b01f98080240801f4b00a2a88408080174100fcd882b20800d8b297c54817408008a500941480140800359c3f7048018738c44000620a448000694f8f400229602b80080080b32d0003888060089b3e700009880180802e3f003398803c080144d0ca4c08016080061100bd3c800608022090048a8805c0a3150001c081459d000618801e9b8d7c005008000e301df748018080284906083c804e63b030000c0802b6d0450f8805404b3b000361228cc00580800427099a5c803e08000f104d1b88058165648005c0800161025e5080880800fd901bde08050,
  0x6ace001fa08068c50002cc81ae01e33000b008012230a5f50801676b2ac00e60426b8001c08009a30d32c0802003e480001e0768ec0030147364001c081841300069c802c08026690a6aec800a080020b08004eb00a44100cecac7140022024de0001a082c9b70004ac80720803517000698804c3e2b9000720800593006594812c5b9b8400ce08002ef8d351885403f24f8001c024ea0006e3973e4000c080015b0943fc805a08007bb006da8806a08005bf2cea1c805c08007cd005bf48034085873300005481140800989012dec803208004d50346a8800c08001cf08003730235a1000408003ad09637880740800cf70046f0802208001df01f8b48050081e1bb00019480280a4cad500000c800601e0f000900800bb700507080181940a0000e027124016606b50802b230fb4c05ee5bbdf8000eb936fc001208024c5019f28801808047a5000e08800a081cab30003548032,
  0xaa1d500014081b29f001aa8804c081405d000b7080a408020ed0039b880c008001bb00953881263fff7c018c085bae7000244841e07ae3800080c73e800520802da1064d1c809e37cf4800283d9218005a08007cd12ecac8012080013d2ed5b080020800335004c6c802a3d7168002e0805107000d5c805a08002ef03eaa8800208006a300315480460483a80014080049d48b6308070080566b01f8308030080003d243210803c08006fb75e868803208406bd0002a4803a080069d005280802c08008f9023f1880ba0801f39133184802a0808771004be0812c32a8a8000a0800d3f003bf4802408030bf0648248060044ea400920ace680028051c48000c08000a3027de0806c0802f7d00b568805a0406140032534850005a0803a6d006b4480463914d0011c080279506c2088004080164f011070802406c07800e00813e010013b880360809b95001a6c804802d7dc00460800bcf0019e08360,
  0x3b59400d217cd08001008005db0553c880129bb71c00a8cd89e4003c021bc400440646fc00160802597047bf8805a0803173020cc48002080060706d9f0804c080008b20eb188066080022302c4fc801828857c0014872bc40036636a48004865c7c8001ec97a84000c0d9bdc004e05dc280012c5e60c029808036bb005a9c839601f9c8029408085f9000960803c1ace0800260800d1f021eb4802a080280701cb38805a690e9c00540802c390c374c8022080163d089118800e218a64004e02f3f000481c4320004c0800949032808803226f3b40036034958005201adcc002c08788e100009480100808ecf0003e480a815b9dc00200806607005c54801008370f900012c80cc08504d7000144800611f148008618cf1c000a080481d001b188036130854003e080006506a900807c17a5b800cc,
  0x2af83800540800527062780802208001c108002cf0592ed000602bbf00014080f2ef000308804808001e7461338809a080044300354c8050296a7c001297918000e89bb710001a08005d103b344808201a748000e08d40400e20df098004803acf8006c080003b250ad0819a05bd9c0064080008b03f00c814c18394c00ac1041b400365a5ef800d462ae30005a087e51b00017c81c038a0fc01e20bd808003408107630003f0805a08004c10ada5480300800a6301b3b48014080a76f00017c802208c1cf10000308012080b13100024c80021ca1e80090086971f0000f8800608014e300221c804e08000c707c8e0800c0c68d80042082e4cb00008c80300821d9700022480ba080e83d000f10804257574c00280800c0701a2d4817c0802d1d02c18c822611c8f801f2080074bb5e2c480f608012df006438824e080024b148fe4800a08002f508003d1004f09003239f8d40054,
  0xcf8270006a192cfc00a80504b4006c08034ff00657c8194080233302d73c803022945c000660bf00001606999c0078080025708002650491c5009e02bc4800d825b89800580e0b9800200f20480006602f5c005801b75c00609a4064003802437400220bdc480060080df3700070880720809cc1001674806c080055d00b37c80140800a5700721c804277b570033a08731b90000248168080057707893c80381e1aa4004e5333e000220c879c003c01da6c02040808ac10017f481ce080000708000e93138010014183058001814fe28001808cb0d10000588028455dd8000e01b4dc002aa139c8003a024b4c0062080151f00208080480802eeb003410801c06a068000e0802a83004ab4804608042cb00f03080ba4b1a04007a187ee80154080102100750080ec08010a50022b8840c0800acf003b7081f4,
  0x8062510040b080120898ec00382429b400180803259000fc4801e080136d026950804808003fdcf4d608046080013d60c96c8026bc4da8000c0800c91088e5080162f1204003803476c022c08ecbc017c0806bbd0010e4800a095baf70000308008080062f8ad8e0806c0800265039788825c0262b00128082272d000640806c086ce810000e88040081495f003108802408024c508f22080360800a7f371d6c80080804bdd01e1f480120803aa5002680803408013370028c8800e098efc010c0802f27004c4484b8bcbde4000408005a70daae480d815930c002c0803325012884801208079930022c08006aa6a64001865ec54000a0827721000270805608005ab11a8a4800a080010708006d900e071000608123d9002a24801808025b10160ec8024024f84004a080421f037f588064862290003c08007bb001f98802a080004f037f148032080762100cda081260dc62401aa08002b301ec8083640800713021c488014,
  0x801f4b006b34801201a4d8005621c47c001e080027701ac508046081390d00098480fc08045d9006414811a08068ed0002e8805c08012372a80c0807663a26c018608015c500463881b608091ed00021c813e0cb9a0002a080016f66923480020801b7f016ac88012080565d01d72c8012080236b0893c08010314d60001a08005bf01d63c812605f4e000960800e8f0014d4807802520400460a6668012c037b60000e0839d5b0005a4800608024cb0706d880240809505001270804e08016d90e15548048100f7c001e08000c72fe298803608206470003a4807e1c39a00016be6cbc0042222b10039808000fb0800295043001009a0800455022eb480563d5e2000b82ec290000c2d6af800f64d565c0008bc879c003608e4e8d000010805a0802a8b0007dc800a0801ae301249880500802065033d18821408082df002d60817008035dd009640813c08003cb003bb8800208003d700472c800a,
  0x3ccfc004a1f8578006c080058f00e0b0803c080f1a5000c08800406f87000e00e54b000360800815019c24803a0b5770005c0800c11254128807008022250006d8804e0b94cc001a0801a89001738801608010a30b6724801e080618700b7c0809e021d3c004c080a8550058a483f8106ef400dc08055850204cc801e080002b083298808c07913000160800419033e94803e0aeef800107753f800e008049ab00fdb880721430ec007c04b84c00da082fbc70003e88036444a04006c0816cc70017cc80dc0803db50005c4815e02d2e00010424b00001e0f53dc00320382a0003408016750305e88096082ab030000b4804a0802543001c8883300804e79000e3880041124d00008080077313afc0800c5b63a800880805eaf005a788066080d2f1000dec80f8080188f014a8c80de860fe00010080006702880080500396e000a237f7e40130,
  0x132524004e08002f90af87080300370d000d808000c752e460808a08706f300005c812a0800acf018b28800e0810d210052f480f6144290002830af2000660800a81995ba4802a0e91000096078624001a080023900fe6080120800c91003314804c0801bd1002c34821c081d8a90015fc81dc08000890b75fc810c051fe400c2465c880030052e680016082dfc700024c80660801aab01aa00800e36cf34000a3f7770002008000e31ae0f0804804870000f633b2b400de080acf70034a880a203f11c00a0098fac000808002bd3be124802203108000320aedcc00360801541041ad0805e08432b9000054807e0800283080067f0059e900840809161000e1080b40801733123888808008003ad01e77885c20800a6300a38c805a438f30000c080019906b958803808e418000a080033500684c808c08d5d2d000014803028ea1c00283cef6400c20801c731b099880a6,
  0x2459e80170080083f01e48880040807ce50026d0805a080560b00096c800608003fb9d0ad0805c01b80800642e5e7003500844f1700005081904d1570007211145c004408d49fb00001c8052080037100bbe08054234138001408089b3007d308048080303702c9c0801299b404000673ead0002e08c130f00003c804e042918006e305504009a08006b90954d8803e063184002208061c90149e8809c048b1000080803bff018280804e0c9c34012a25653001e204c57c009a093545b000018809c08052810005a080900ad1c0001e0822409000b4c808a4ad4b004100800b2d9f15b08088084a4190000c080240803a31014d1880240800053080015b0bdc91000e0de9ac00224566f000f602850c001e0800c5f63e1a8800e0cae3400420bb1080018080044f00dd4880525d483c000203713000840800bb90323c880421d8bd4000c,
  0x5a932400200b2294005408031a90006d48024033ee4006c087f4a100001c80280a794c005a0cc078001e01f1dc00260800101070d00800a08000c5105c0c801e0800ae502ffd0802602bb3400060cc4d8001c08016e117f220805c0a7d5610000088012080009d08001f704d6750088083f49300048c80140800b9b10df0c825c0cd6bc003e080138b0223b8805a01d75c00240e2d24003c08032c900132480181734c4010e08005950882f885fa2c861c003a082650d0009f0800c08024af09a0c8802c0715400034888ee8000e0432f4007c08016b5003b64800c1218e400126194e800242a48c0004a081acb700016c801801e91c0058080007f025044801208005d506b7a8801e662d840042080125f1c7aa880080de7280084230170001057e8b0006e080011b00e90c8028080028708cfdc80a41940a4019803d69c00fa,
  0x800c310bd60080360acb76500000c80262a5618001c09afb0001e08002d708002ef00b61d00b604c77800421e55ac00460807dcb0150488054080759100081080141a6038000a25f7dc0066086222700013883305d1d5803cc2b91d00002b8deac000a054ca80014089770001e08003f10cc2d4801ecb0918005a02453c001c082803d00023480140803bcb0014d4801011e61400200417bc0040031c140006080023b0080e8804a0809cd700e7c48060080546b000884803a3b3b50003e0800e3533296c803c034c240012983158005a08d70e700004c807808738c000a2373600042083e5eb00027c808608105f1003bf08018086e60005a0800f3100296c802e08016e5028e3080de20619c0206085c80300015882e0080a5a9004e78821608271c900078c82840800dff1810c4802e0803f7d0094c88042080143b013764801a0800c2f100f408016,
  0x8006a114945080460503dc00360805e07000d08801e33c72c0036080135724bb508012080024b103524800e08026d5004670801016c830001e08007f7003b4c81520494b000d83c31c000100475e000140802ce105c96880180800ab509f9c880047c65c0000c0808ec700cfa8803608145d900048c802477a27c000e080da8d000ef8842c08004c10e188080d0081846f001c2081da080029301967481e008096cb005b8c8014080023301c25c801208d4aeb000020801c0801f01010608803008005d10a4c5880320801d3900524c80061a4bf80004088c6ed000030804a080017b42d49c800a08004eb0800595004759002a080061f01beac802601a0a8006c01adb0003aa25b44001a131dc8011e03e27400360265e0001ab8531c04740f93bc000a659af000a402364800640800151a480e0805008d0ffd0000408058080006749e51081c402750800360800a9f00640c808e,
  0xcb898027e0800aa907419480120800ad902b5f8800a080da09003edc80862e32c80006080047f003db4802408051970297c48022089c571000030803603e15400bc081c7030001cc805208005db006d9883fe05976400a808006cd16372c802e08008a50c5a00811a08003b3005244803008004eb081174802a08011a1095da8802a099ad4100000c804805f61c00560809faf0061a8800c08007f700229080280801693095b208030080047f00f3c0803e0802eb10246ac807e0824b8d00062880061dc45c007808b6fc00221090f8000e73d5f400f608052c300080080540891ff70000f88010531d68001a080d0bd0030a48144080243d000724816208003f50d5748822c9ac7a0005a0800517104f948006329be0000e0b8a821000004801e5bab280252080062f008eac801657f408017046d8a801b6118dfc0016052b0000120808551001a04805a080a561008b38802a02def40002,
  0x8001d3007d3c800a080095f23e56080302a0480006e0801093005e64800a0800fa100b490801803d560002a03165c009601b3600038080152b0239b0806c080332f07dfa8814249d61c02840800565003784816e08001a300ea10800c080e4f500059880ba204f3400340fbd9c005a08001a5015e2880080822e9100008880660c54f4030008004a904af84805a03b9d8002808011d1000d3880140800469b9d68080160b99c400300804f63015f24802008001010224848052075c300030080002b09e07080480808fab0019e080426162e4003c052b6c003e080012508001b702a4b900040800f47083520802c0803cc70055d881a40800ae5059300818a02cfac00060802b3d0105608002080a22f003ee4802a326998005208152b700035480361e4248004808001196f06a882940805da9001a408206801f44000a080033b028c2080020941cfb0000148058040cbc002c02f6b40046,
  0x8008ad00509c802e08018d7006798800c4b56a0001aad693c002e080017b103050802cc8f408002806022800180d2f18000608074e700af44803c04cd34005c1619440018806f54001808019db0ca2348142082947700007881a608404170003f482b20800c8300cb6880122be47c0016080023b0bf6b880669dcf4402480800d3d2782048280bd6894003e037640000a836e2c002a0801f0d0114d8806008001eb08004c702239900142cdfb000e808005f3018f60805c080a6f10001a8807e083b3b90000ac80062c94e000240347380016a18b0c0008080943f0003ac8034023acc00120801d7502193080300866059000210803c42c108002c08085a30007a080fc0bdef801483b4168010a04eed402a408192bb000ccc81f41101bc016c08003010213b480020800d872176b880160807a05000234807a134a5800be46e5640074,
  0x8018ad15fb1c84262000007c32748801469d310000c0802c87001508807c3aa28000380b197000122090ec00064eeba000a2965a1400960802d610603b0804008001a509d2f083f00803d7b0037b0809c04e4980032043e5c000c075ea4001e19f460006677ad84001ec1d378001e080033595c204801025a034002a0804643014208804408005b301fc608022376dac007e0800cf108c760822a95fd14001e2bc6100028080001314874080200612800054233b78001008003df2d0c788032ba6a64003c044d340028a748ac00360827bbd0007e080de0e49e4008c08226df000154808e08018c1000bd0803e038cb40004205f5c005c0e75a4011808017cb002094811625dae800e826fd18012e019ebc00dcdbadac006e0d0fa8043002e728003008013f908bb188002,
  0x80eac50001ec803c11b3d4003208a12870000e0800c08011ab00af4880400721f8002a9da10c003e080043f93a26880e20800f471246bc807e112458004208005dbb5e834803e038ed8011a080099b00496c809608024fb0d05888132095df07000014815c05858c01620a7a88000601a6fc0034091f8a300003c802a0800071030ff08060080285b0042f0801e0800a5701455c800288469000160315e4000c081069f00321c82c608005fb002560805e04bccc007801a49c001e06a488003609c357900000c8014ac85ec000a02ccd00048080049d00a80080ea08003df10490483860800b893099e080b202f16c0036080a7d100ad108030080006b1266f08032486f5c007808089f500904c80c00803b8100091480060800d017c1170800a08002a115198c80026c5ea8000a54f90c000e08029ab00209880640800b9b001b00804416cf18000c0292a0002e,
  0x2c17d4003c0800065025aac801a0801c3d003128802401a950001602beb4000c080095500753c807208000350565c88086080534100310c80f00803aeb00716c80ac0642cc05ae75d13800ba0311cc00760399a8004e32bdc40026080281b044e0081320362240022080b05100a4e88020028d98000a08688d900003c80a80ae6fc0024080184d2480ac80560800223211240801608027c504f29c803c0800151080028701d2450026080038f040c9080480865a8500004080100804b77002220801e0800ae501824c805c3747f4000a080521f00511880d2759d74002014ff84003c080ad6500346480600800eed003a6480640800049d2752481f402d0f4021c080042daed7d4804601f2a8006008ab9c100001884e20803b110038bc8012053420001c08001f700b1a8802a3577d400020802033005290801c094f38004408047b10052d08018080033b0eaf20803c08196550002988076,
  0x81333d00071c804608052bb0003488320080f1e7006428808e3c7284001a083bbcf000518800a113484009c282b1c000e034b80005e080f7810003e484b6024fd8012e080083fa16a1c807808357df00008c8012080411501dc78801e118b6400160804c8d031380801808016db0014708038082dd8b0000a0802a084e85f00004c8066024340000a08018e50230ac800e080017b02ffb0803c25fd68002208446d500006c80a2dbc6f0000603e364006ec73558005408001af011600806c0ae00800103e1e2800ea02ddec01ce2c9e98022201ded403320800f4f00d85080220802cb7000c0c801202fc88008a0800185067bcc8002785f5000540807835002b1880600801d89001bf8800c08003558e985080760933b4006ed3fa6800540800d13010d808180080047f00d8808040080083f00fc008026114b440012080009526e6d080220800125026ff48024,
  0x81f0bb00012c800e080049d005ff88004080184300198080ec679438001208287c01f24854e000ca06b58c006e080006b0d29708048076c6000220809a0f00e3dc8066080079f00fff0800c03067800aa084b57500016c813608f7a8004803baa800080217d80010414f4800f09ece680024087550f0000908050459530001803af0000b408003f501ae488066080666100026c8028080040f0240cc801201c1e8001808000c101e5b880260956ded000014804608277370002d081e00dcb90015e08219fb00058c801610ed080156081c6ed00015c836c080002908000e97fa5bd001408002770926bc805201c0380048080d235001788806c0800d55070fb0808c29099800063488740034080b92f000b7c800e0808587004168801e25609400f6080055d009e2080041a5308001a1285cc0012368a40009c0301b80018080392f01fd78802a,
  0x272d0004e01eb34000202eaf0000a08313c90001748032cf35f80054080085d3640d080241f881800720788ec001009f56f100000c80420800409064e60803608005c963f564808c02b9f4014a080043f03f06885b008008ef001ab8804e0822bd9001164801863a49400300800acf087a14809009012c000e5fa4c0004c0800b5d003e88802cda4430003608077ad0190848064060dbc00d8055c74004a07ec2800760a6554004a0808af5001268805a88ce4c00362600a8002e0801efd00b4cc8030080063d00bd3c80240809bdd00024c814001b19400ae080374500263880b401d69000826c24b4003071a17400200691b4002e45f690007a0b8e340016063e100276744b94010a0cfd3002c204d2440042019cf8005c089012b000110804c08080e1001368800208001670800223026b9d0028,
  0xd426c000165ac594000880ffa4002a0800b6501de7080d6495024003808079cf00233c805e081c1b30008b880447cb010007802f6e00184b83968006812aa1804e6024164002215cf7800065333f400c208202c7000098802e237ad4005a14c62800660810f6100209480080625dc005a08063c5009e68808208002e70324e48020170e1c007c08016390ae1a480562c7fe000160809d270004a4802008004cf08004e100a46d000408006230026f4801ab8aa980078163d78005808000171da3d8806e059fb4005215f1380008021a78003c0801391003f50805808003d154a56080e00b0ce00022026a6c06240800277bc2e9c80723e3010005607d44c000a0826fe90000f080900807b9b00111080bcc74768004e080a55b001cfc80e44330040084406c6c001c080007103b16c801803c624002a,
  0x2694c00200811e3d00019c805a08002ef099f40805a080232f00590c801008000ad08003fb01854d00360800abd36e2808072080028d00d6a4805407152c006c03906c00360560d0005634d104005e0801381110b3880080801da70082e881565121dc00460282000012080b59900066c807a022be8011e26a0fc011a08005f30253f884da22155c001a451eb0001c080002b89ca18803e035df400040927ba700000c8014083f7a90000ac806c08018e50035cc81d20802441001e9081b00828da10006908020080187d156b5080100800b1b01af1080689858e0006008001990924e0803c0d9268001808006fb0030f88078081635b0002488052080463d01cbcc804e0c5268002007bf6800280800af166c888801404c6f0014a0831faf0001c480d0080085100402c81d60800071080008ba3f3d1003408004450af8188054083a38d0002a0800c0800029289f38800808004eb016f28802a08008150746e48012,
  0x1981680150080259301a2f8804a4a468c005a0800161db0b3080129d53dc001c08016db12ac44805c0992b400306deba400880802ac5007824801e0f94b00068316a20002e080093564548c8014080477d01aa94800420dbac0020037dd4003c080204d005294800408007551c674c808c057d6c001004cd4c028408018ad000d948078080268f00ed7481500fe20401c059ecec0302084c04b0001c08070080008308004fd0320a10050036c40001e2b217c001208000979e0320800a0802d3b0475ec804a0cabb8001c08000110e3d00804408009ad00c51880062a6a3c00360296000010080684b0071a080622ff074001601c770001808015d7046bc0804808094e1008430801408004ff00a7f8807c0800a392b3110822e10000e3011a8481dc0800151014d44803c5ad5140010091b0c00da082aacf000070836608092ad001b8c8114987aac0004,
  0x6e435c0004080006b0e8ee4803c6ef994000c3fe88c0014084bc7d0003ac801608001990b59f8808008069d300f75880180801a2d001708803a08006fb04c32c80c65a142800320801b7f0054c4801c01acdc004808317ed0005dc802a0800fb309c408804202d8640074168e0c00460806d00054090db8d00001880360809a5500098480c008019ab0aacdc8008080159b136ebc80e80800a7b005b5c86bc05da1c001e080ec1b002f98800c0800071076cf080a8080003d08001a50f74c1007289744c004202327800a2080017b011b848004034a64001412913c002405873c00460800d87017430803001b09000361c7d3c00420800f43024e408014086489700023880720815b330004dc801c0800407b50824802a0806a3d0151388002026374005808e4ca7000024801e024fa8002a143b14004408081bb00726480dc035f94010e02db88017a08008e1001b6c849e,
  0x12d8bc004c0974ac002a08008f57c567881400809e5300d4f880287c9f9800ae083a4f9000174800809f454001e5663c0006a01dab400560879ae30000408012083119f00064c800c057af4004c1ac30400323729680090081d86d000248804c080009508001df0476d104e20390bc001c0800ceb01ad848150432c0c01460c2b78012c0801e4f093a3080344fc7b8000c08002c5005b5080f6081d6470000b4800201bf2000700800b65007380801e08013df00717c800e0801583073bc8803408000c108000e301af4100540800e4b008208802c0800e950c374080900801df9012be080100800bc32dc780802a2830d400440d58840054034564008801a844003e75ba70015608005297a000c816008017a50376ec8176080017f0c4438823414de5000f04124f0019862b6a0001c21811800b4080747b006f008020080008308000950607c1000408001af33df6880aa,
  0x8016b5000cf480ba08003b900a91880c40800b9b0020d080540800d8b00f768805409e7c0001408086e9000548804c080be8d000c00804e9c03fc00fc0ade74008c08b652d000034805808187370005048006069138001a022fac0088216a7400666f15480002080148d0017e4800425fd04003e080068303a7008016088edef00008480421ada50007208184df0002c480020800035415778803023c8a8001c72a6500078309120001204cfd4001e0800329017580802a080008b0e784c8020084887b0000d480341f9074003c3cbc04008a4a57e8001207830c00cc0c7d4c005a08001335de26880541e31e00108069ab0002a0511d4004208001e7150c488084095a9000560805b8701432c80540ae6f4019608014a1058fb0811c90c8a802c4080413301d33081d808000431260008060080008908000c502a3c1000601f47c0008,
  0x6019500032080154901abdc8028080010d080031d020a85002c03455c01900800283013df4808c1193cc01360801e95102ae080d402735800160d6eb400440445ac001208005950077e08034b02188001e0800a99006b1c81ee08006d900b9e080280805e75009990818077de7002a808080950001c0801808039eb006790806a0800841001bcc8098080a86d0044fc80ac08006070039b4800819326400460800dc9160f08800c09bb8000300805dd30005a0805c08272830000e8801c080055d1f707082120a26855000014801e08000e9080017f04c311002a08025f700199c80241816fc002409027db00001c8076080024b0dbc0080920bfda40342080035f02c198827c33aba0000608001b10666a48064086498500009c8032c8b438000a080f0f1000cfc802c08008ad4ddee480041f1ebc00800eab14000a080224f00762080d4c2a598008e0291540018100bcc001a08003f50564088036,
  0x800239a4df488008043e5800a8029d38000a08001013df91480480805bc9000ffc802616b5480048080158f3291f8802408009050ec1a0804c0800607680118802608002410155fc802a14d9e800100801bd7002aa880e408000e30800293020a0100f6080775f0005ac83427446f00074b4ba28000607376c001e547ae000303000002c45880c01008008a50058e08008080298f001210801622dab40050084863b000044803008032cf006ddc806c77f2f4000c080101f0625c4812ab06b20006e2b16b4020a2338f0016019377000505d7670002e3ea24c00080882c400a0080059301cb6c804808b2cc00440835c090004dc805e0845af90003f081461c1f6c011823b9bc014a08005297665c0800e310f0c00e2d1fd600084076818027e11b7740006062ab00006080011900ffdc804808031db0009f480060c82d8004c,
  0x8184130005a8804008003e533fa38804a3e0c14003a138990000204d5cc00303c968c0012086fbe10000e88004080025f3eeda0803c08004bd0082f8801e070e6c0116080019114320080c0032180005208006a100bc9480c20800821008f188628020598015c0a3bf000626199b4001c58260c005c0800a6f017444801208004b10031a880100800071601488801a082017100008c805259d1800008180001d0cf850805e2f67e400260806d2b000ad8802808049ab0025388008209108008e08003fdaaf4e4807a080826f00d528800408001df08005fb00e191003808a001300008080ee0a356c000608000970189a8808c0800853ce5e80804855f87001262da7b400587be3ac0168b15afc0048550ee4008c30a8dc000a116fb8001a1cdbe400460806c2b004c6880aa06cdf4002a0f89000030080ae8f000e60830a051d5c0222,
  0x800679188f64804237426800b407152000020803901004c34821a5e6fc80500084a4290002f8813e17c194014208046090009d880a40219e000180928fb9000010800c08033c1002788803a747fcc005008082c700061c809c22c424001c0800cf7008b148006110ec8005608002f500fca48004037a7c001a2021e00010080109300ac8080b4080024b242868800c09db00009c08001f3007428802a080626501881c800e0843877000038801e0801387002b648018bf7064000416cb9c000225a560001c08003971509a880ec2ecfd0003c082725700014888860800d0f002454806831670c00125b2aa8000c0806ccb001e408004080213515739880020802cff00a8d4803433bc1c00060801d1b011c408060025b000072081adf500009c801480a5a4001608001510800293035779002601b53c000401e4bc0026633968000a14c814000e,
  0x1805dc005008004bd003de48070064e3c002c66dad4002a08004190222e0800a0929dc002a08010f310f8a88012080d98b001554804a0810d230023808040080002f300000802a080298700407480120800df3027978800c915ff0001e0812fe900021c8078074a540090080217304dc9480ce08f43150000288046019b540012082ae5d0001f88056080015d08f6b4802e0c8af0000c03f708005c0803aeb005900801c3cd848002a08024cd007d4c80e00802bf3003cc4804608003130120788002033a540822100004709d060803a0807e05007b8480020800989004868806602c144007808234d1000874802210306800d4115e400028080024153fbb0803008001b1056d308006069b6400780a548c00080d095400640b435400381de33400280c075c0038101f9c001e0800d4f09b2908004080025f013e78801896d6c800200803ec50404088046,
  0x3353c00100821d0f0004a4807208007b5135ca8801408002a50480e0804e07e16c000408001d301bec4801e074580006808016db010390802e080040f0067a4804ab47b40002a5fe18c0004115f2c030c04989c00180803bd7000ef48048080d2890005dc80de28155002b80802cef020be081ce0835ee10007bc80a808000c5027b04801a08063d9009d40804c0800af1031a88817a68307c001a0f688000360802fdd061c5480280bb8540002309bc000480cd45000121dbb04001e080024b058b10800c05033800a21cf7ec00060847c7d0000c88018080224b070888800a08029ab00075c804ecf7968005c08492310001d0804008012af006210801a08001af00d184803a08014b70145f8806e08000e308001250a9cdd001e086e100132080d2e30001ac812601ece000600484a000b82c55f0035c0803aa500b58882f408117710001d08010080177b16a3108012,
  0xc9dcb400b8080232f05f5bc80680802531009f7c817408003fd045f94807c08002830be68c800c1e7404002a082c6c5000060809c08023bf0034c8804208016f700381c801a080042d4b27b081b00806f650025f0801e080280d0073ac80160800269080055100f88900300805125006228801208010690055148048c83a3c0008b137e40046086448007240727400c60802d4d001ff8812e08f6157000034804010452c0018036fb400aa090ba8004ecbfa340040024d8c021608293b7000060803208d128d00001c804c08029a70a401c800808055f300119c806025ba1c01542a561c000c08021f10177b4801208011d729c55080ead8438c0170080495500049c80be0800acf002580803e69736c0034080004708000490378e5001a0803e7703ae58801e0506cc02aa0808bdb00d0f88200083439f0000b880ee4a343c00560e5370009608c630100002c8052a78c8000180804177004e908062,
  0x80055d0038288060080044f0fcd388036180000d41df54809e08026ad03c230807217e40c023490becc01ea0800859001ad080ce7d02fc00247fc2f4000408923930001148054080a74d00582c801a3dded8003c0733900118120f6002ee08000e903b00480740805fd50094ac8028080fa510005dc80620800a390079e88018d23e38001c080004304b9608002092c9c008a08116450001b88084a26100008e07e384004201fc2000620c194c70000048036047ab0000a0804bad00276c806c08000670e552480b608001c9149978806a0803a27005cdc808408002cf006324806e08010514e17e0805e08b1ac3000054801e08984010000488026075494004c0805c2f000eac80420246c000180412b0002008018d70066d0803c033518002a0800d4f0020748184085439b0001a480b608006d93fa330807e080005312aa4482a00800301004e3481a404f9ac00760842421000060801a,
  0x67b8c000402031c001401c6dc0160029ebc0044053e84004c0a9cec00320a602d30000088070080218506da88801805236801f401bef001540803bc302317880d8080065b026e08801ec4b6fc003e08001e7d016c0806c03a1d800cc080041903065080240803680018080026b082b088010086096b00025880480837b2b000108808a01ad9c016a080018d009bc0804c081b7ed000378806802a1b802460c5fb6b00000480d003efdc00800800cb955c06c80e40537a400fc066f440058080017b0250ec802a0811cf50009d880440800be10014608060660fa000400802e03029ca0809214c59c014428b6a4014e08000490ad388803c080002b0800071c7c1a1003e0803ba701418c800a08003cb0602d08012080335b00b72480a208007cf046ab8807e0256d400e6036560000408058bd0128888008080056500e4f8805a084b86f0000748076b332380048,
  0x294d6c02d608095bd00d84081f82626300058080e07b007020801a081e241000d9c804c040b6c000608006df11a738800c5f5890003008009434b04b08054080bc030006a88012081680d0000cc8062212140000436c768001e3d30bc002c080b4e300335c801022827c007808004e1b2f284806202c7d00028020400038652ed0c00c60800d3f00e4b8807008019fd0017b880420c1854008a0800259113610802063cc70005a0826063000ab480162871f0013e35bfec00180ab9fc00260800d130b8888800c080244d009440806a07d154003e0801fe10b7fd0806c6291e8001c0800e5d2222a0833e080642b0021bc808e08029830977e8800808001610d2ff8807e0802da107bcac801e1b53800010020ee0000e0802e5b00087480be080246b063048805408027e30008a0804808000c102cb50806cd5151800d85ef758024e3b37640018,
  0xc9e68009c01c31001a2409b0c01b650fa000162402fe4005aa94478001a080dac300150480342f28fc00140816a23001abc803a080007f082d70803e17a89c000c01c96400181214a400040f6eac00bccfe144000a038388006e04a704004e080006d03488085fe0800e8f0025d4802008037c90265dc8024080602301efdc800a10e7f8000e0982c1d00001c80100802f0b0857648036080004f9c15c0801a33bcec001e03c910001e038e6400040830fa1000144800e089c8350000b0811808032ed007a40801a080067f030314801008058f900a9ec80260800d79004220802a08005cf00602c80280801b650111fc800c080102500450c800c40893c00d229e248000617db9400080b4f5c0022582738004408004250422c0812c08001cd01a10882880800d0300f2388070080042d04cf68803008375e5000138802a0bd81c002c,
  0x800607addb04802008000672070c4800a08001cf02b980800c081fc27001308806c6312300008080017508002ab01a481001602a4a4003c030264008c02290c005804f8b4014c043db4003a08a219700004880de3397bc008a08020b1017bf8802a08002e3080033d00ede5000e08017ff09a118802808fb539000018804a0805b4900115c803c08009c70153bc80d60800be900714081ec1506d800860660ac000c01985c001e08180d70002f8803008013d5005c7880840429a0002a0807e7300c1c480426b4d1801d808010870050288408747738002a502074009215fa900040080036d113a30800808001b701d18080640d2fa8000c02dc6000147604c8006c080046900c4a0807ebf6dd4000408028d90007ec80060801c73001350801a08015912a741480ae080013d11c000800c08009fd30c75880d208000950226b4807c9654b40012080038f00619880b00800829004dd880f0,
  0x80bee70022708040091e3000d203225c001a08001330693588072080010d080030103053d0004080003b08000f1a1b6ed00240800959013c14801407fafc000a080154916fae8800608018f500e9c48036080260b006c30802a08000e50151bc806c061c5c0006026d48003608007450045548048080370700065481d008002879c96ec820215fc7800060471b4001808000595523e48072083efe30000a880120804855028f1480f01ad98402580802ff500254480267040f8007e4b2374006c08008ad6b35348010d8ee5c000208005bf1700c0807008059570002a08026024a7c00340a97dc001a01c7f8007208165e5002f7480160f319800c809ecd800b208018ad00510c802a080211302052080300804a230159c08026081447f000c1c80de09d59802b208031b1068fa4806a08010fd3442808362080056504c6048030080050b1cf3e4801c080559700f8ac802c2ff374005a08220df000b088022,
  0x14e85400085c483c008a080857b000398819e0800f0703dd5c802e769800008c0800115016418819808010c1143e1881242e4cd0005403d4b8000e080c2930007ac801008093ef00150c803219986800b203b37c003805872c035e0800359077088801e0afe9c00142d3994000a0800cb94b9f6080145d41980016080417b03b9dc806c08000ad0ef4848020080150b13d62c8042022610005eb8af7c002a080011b1776608092080235111f4f480d608002cf02f910807843ede001221dc95c00220800f5b001038800c731040008408004e104579880080a3a48002a0254ec002e08003051fa958804a03071c0208c8232c01be1445a8000c0808207011e4080520805f35000ccc80a80875ed70001a480aa0a09880016080329f03ba6c837a08017bf00203880786887f8002e275bd4002c0800737006434806023bae40042,
  0x8346c900022c803a080023b008c28826a080263f0e0c9481140800bcf85fadc82c60777a000045304d80032080345700068c800a080ee0f0007e0805008000c70289c0804808000df080048b027dd1001e0809e8100166c80549523dc001008003970fd76480360f0840003641a1d4002a0800049080028d042181002c080098f16b3888012083c67100005c801e080a76f0003c881d26c9144001806ff8400e40800e2f0693fc80a40800eb700482c80e461024400660809127000a10808a08031ff00130c801212efa8002806100800180800a4900343880060801fe7000d5c8062080254300062880a619de8c013e08004bd22e300802a30849c006c053634009202bc1000b40a09e4f0000088064081f54700108082b40802f5706d8088028077448000e0a900c00280929c401940c6a6c0040080006d0800071077fad0032025b500012080003b09c7848016080004f08000ef2cee01005a08ea7c0048,
  0x1c60c001008030230258b4802616a8c0000a56079c00840800aab02e11c80803daeac05c21beca000500a4200004c061f3800aeb93e8c003e080061f415f10804601e63c0012080080f72a0e080121b948c00080f13cc0040080366b00117c808408001b710c9d480c80800823005eb48042080bb09004f10817e08002810c30fc810a0807e610092008060bebac0001c40dd18000608164a7000d44802a08000b3014d48805a0805d6d01566c800e623a58002e080322900099c80660801511015c30801a032cd40042091c70d000038802e0800059090dbc806803deec005823fd6c0020044974006a0800bf500aa28800e06305c00e2080018510fba880f89064b8011e07758c00ec08024c50adf0c800a08c37000080819cb500010080420a0024004c082249b000654805c024d6c004c1114d400ce04f2f8004e,
  0x1e54f000c008023350d75508018080016f08001d300db010038260ed000340800d8d0103c8805c553a9000c42d62e8011008002590e0cf880064d7bcc003c0e2264008258554000320800377004a0c802808086c300611480b615c8e000a201b9bc029208176450004388368080395b002398806408058df000360801e07bedc003c0800f0d00f48c8120080048100d0d480a81495bc0060080006d0800617046cd5001e083cb110000608032447124001c08522890000cc8008080059f00c10c800c08017f50025dc804c080aa1700033c803844f2240018041194001eaa2f18007ec5f37400240800bc31da934806492582400ae0801ae30bafc0847c080067900b9a880640800be100228080300804ded015ea0800208005cf08006df0038fd00301090dc000c08024d90008e48016d74bb8002c0f9520002a9af5c4000c080db91000f7480124b9b500040080184302ecb08032,
  0x800d13005028800837a1880004061c2000505de780007e0800a672d47bc802a5519f0001c080f24100031880740327700010074a90008a02a5ac00560a6999b00001085b80801b7f000d4080d22aa75c0024483854000601f658000c0800de5741d908102873ebc000403024c00320809931002840804c026868000c08a2a5b00009080300800371058e30802c081213f000238806008001b102091880ee080014b080019900d88500241bf2ac0018080023915468c8074082747300005c80360a0320700001080040809de70006a8801a02c2dc008408220c3000d84801c0804cfd001ecc80061721e80036080046308008c3003b65007e592080000608092bf00e6dc808408000a703039c80a208003730894488170689b4805ac0e87f00030080254b000c10802e3d670400502b8adc001608024af0012488096ac551c0090080006141d24c800e7e0b000028,
  0xf2d8400029435b8004669e8440266080438d00ce20827c081b69700147881620519f4018025a644001e0270f800040919e0002a08003fb38ca248102080dbaf000138802608015c105b694804e03686000040806f61001038802a080016f080089b00d65d004e049d880084080008955da60802408d20df0000788014080065500235080780800277047e00800408c718006c0801bf705aae080060802947033c54800c30d11c008a080116f0040f88050082993b000b78800a080152b0090fc80420ccbd00012386d840012080006d0415c880ae56ffdc00cc5237dc0014080f607004a2c80160800463034620819acc1a14036a163b480018080010f0936a8800eaac084006c606314004603298800140800481025e40824c1205c801c6080f06700042c803cad26bc00a80802d3b03dd4c808409a5c2700000c803e08001eb01d050803c636f380010,
  0x68cf6802340814cf50000e082860800373189f848020082a4a3000094800ad9c500000202e9c400060804a0f0408d0803c03e69800b2022d4c004a0818095000380800667a6bc00460ccac80014080815f00544080408796c000b6b7637c005e080ce7b008808804204814400080ce47c00a60800dab003168801808003b302e6388014080398300332082040e231803900935acd00002880220802fdb011a2483f00acd2b100000c801208009fd014730802c0801613003cb880100c58c800189e0a180024047b80001408003c70180888016080045500bd0c804802c784008a70426800426f29c400142c6d7400062d4850000a082aa9100024c8092033658008408013df001370803c0802ec1000748800c0b7500008806fbd000180800bdd97b0c0803c0804a410072a8802403cf00002a2ccb2c00440805c6f0045c48094,
  0x8001bb04479c8002507c8804ea080006b03db548156c6a63800360508440006088344f0000f080320e1c940030080775f00020c800608370c7000100804e08036d104c3e480b2b08b000210082588f0000608020089b5f90000a080180806283000bf0803602fd4c009a08001f727ad7081020800d550169a4800c0b7a8c000208030a3002510804208078770002e48082080090507b6d88012daf1cc005c10e6f4002a0809ebf002fd88052044e74057208006d91554d08100080018508002650203d1006208004cd005e648012080ac4f000c58801808000a3080015119164900360801e4f000dcc80241425dc004e207d88004608008a502ae1c804404ec640070080134502e1dc80121a6c10009e04599400ca305160003c08027af0cedd8805c080013931b35080ac0468180060080446f000618800c08011590825c0804821a8f00032b1b914007e115850023ed0cac40146,
  0x812a5b000ec88124080232900267080020801ff3001c6c806408009070019a480200800d2b02e21c801001af040044022e44015408005150058ec80740802bf900932c813019e3cc002a08009c77936c880e4080033d0147f08336081a2310001a4801e021c78000808062dd000838803c0803cdd00196080480363d0004806cc40008e55cdc400081073ec000a037f8000120813373002274802c080213500167c801e13c438004e08010fd0012a4840c080551b001344803808005cb9b1e848012080556f000680800a41304c00560804d2f00e540800c3803d800cc08000c76b3710800426d4f800b009f818019849b7e800de080b4c100880c813c0801b3b0ede04802a9eded0001e080db310008dc809208017230020f080280816fd90000c080480806c77009e70800c02f688004e41aa8c001e5d3540002c0a1ad890000088024194920010602d84c0024,
  0x80009d3bffa0806e31484c006c01d704030ab108b8007203570c007e0801445100ae88074080024102baf0803a08091c100f1ec801e080004f08000e5041761000610c314010a082809d0002c08030374de00010080003b283740800608063eb00d86c807e08001b108002e701e7f9404a0803ae10390a480820804b25002220805604129400461910b8002601ac240144b29b04005a07fae000243abed800100807d770070c8804208013d513d2ec8036086668b000138801e08001f300e154801ec7e7b000e6080a7b10011ec82b21026e0052605d2f40006bc6d48001408019a302d3e0809a08024cd0020dc8062080dd570002f88004130aa00114081e3b9000bb880800803b03003a8880b802bd88001a0ae5cc000453de1c000808005db014884800a0245b80008080064700be88802a1be144007208005952443a0803c06eb58002e0809b95000dd480da,
  0x5165c0004023d24003c033b7c00200873673000104801c07ab44000e09f0fd5000008802450d4c000160800709023ba4802a0800c414098c08020059480001809635000460800fbb02262c80321e80e0007c0800035078e28806c0800cc7014eb080f8080049303286080ac08003730065b880120802ba904005c801a7ceb3002940dca18006a03b4fc003008092c5002a9c8036080060d01db088120082d8650001688090080021d3eaf48803c074b5003620800f1728913c806c0803d3f000c34803668bfa8003c0837e41000070803a01dc040008080de3b0003ec800408007e10193ec806268a88000042cd6d80108080008908000b356464900980804393006e78802a0804dcf00112c807008023830008dc803849f21404420800647007170802c08007b5013b388006081093d003aac801203dbb80016bc71a4003e0802c2f0b776080100807091000240807815de300018,
  0x46aa8007808008590aa4b8807e1c5a340064080c6cd0005dc8012080092bd90dd080180800071080062303d621000808002e7038bd08036080035f059774802e3009a8002a02520c00080803b39000e74807208b009b0000408076080058f080acc804e08002f50214f8803e08329c00be022bc0019a27916401c0035e4401d6069e60027a33bacc020c5b5d5400060627b8007c08028f7007950800208018fd003214805876640400480df58400180801ef7012ce480180a41e400560801aff006e808010c3e6a0002608002ef0086e480660800407090da8800a080008908000fb0273e50090083576d0002f480140802b4b000694800a100006722eb58800e0818595002284801e08008e9004b80800ad5cb9400d423035c000a080050b92eb9080f22f59e400be080080501ed50809e059dbc00fc1514e402ce394680053c08000b50800641024d890018080116f036d78801e,
  0x80015d026f0c80464db4580018080050908006ad005779001245ff6c0012080011b080013d0929a1009008002d705994080805cc6c0074a26720c005a5020e8001658f14c00200339d4004c57b76c00020891043000050805a2e62ec00b84d928c007840a76c001808002ab0069cc800c098e2c0002b9ecd0002e08002f50336fc802a08042070005a0800c0ea648001e0423cc0006080010f4a820080b4080ca4b0001388002080006d3fd57c801e0871191000118801e08001d305521c800a6b15e8007201ed2c00ce649498000449de8000301d232000200802f7d0038208004080045d004f68800e08002a1027034804602e830006ec0975404de080099b003798833e08058c700636480400807fc30002ac801223a528002c12ea20004e02327c002a0849ab70002f0800a0ad76c0122080028101d69880103575280068,
  0x800f0d05634080660800e5702db7c80860801025003ff880d80808ddf0050c880a00804fdb000708824c08009850098a0804a3a90840016551e20006c0801b2300580880268fea44001c101d6c002a08006fd4c30b0802a1b26940044041b54009403fce400020803bf502dde88012ac6a8c002a1139b00064080042501b378801408081a7000a008082080007f0fac4480544e6144002658f3d80030080e9170002a8800a08023a707b8f48014a6f5f4010805a82c028e07ccc0053457f9b800d207351400400800c9100a4ac80260800419d9f888801c08002ab02157080200800265080028100caf100a022f2f0004208005ab4ec33c800e08000df036250803c08297a10007e880526debac003602b3c8006e28e25c0016128b80002a0805a9502ee9c808a080040f0e49a88018082e62d0005b88038080736100a6b8803a334ddc007a083555b0001908096,
  0xb26aac0018080020b00c45c853a0c84d8007802e0680032244474004e081542b0010d880b4080031d0800a210049410010080277702f16080543b992800148c70b0009601dcd4002a0802e37005870801c0802b4b030a6880aa187274001e01b958000c080b885001a908022080012502fdcc8006080056502efe0800e4340140286080082315be68805c3e69c0001011b56000ec876cc8013c0801e2f008f70808611b7e4003a08116ad000270801a080beb5000fa480885b830c00240800fd300b7fc803e08005a70227488100080127d000c7881a608fc3c006c080059900de7c805a0803d7b0004f080464a8b5400020ee5200030ac9d8000221c4c34001e11310000603a68c00048080183b06b49081342d8a6800ae629674043008888d100009c801a03ccf800363000040010080bf89000d5c802a96ece8009c,
  0x1e8264002201b2a0008016dc2000120801bd100896c8082080025f08003fb010f69000e0801357000e14801834a674003c0d2964002208006d90021908032081ed67000bd4802a08019790637488024034a3000121305dc0016081fb7d0001e08002080001f18000250b5e9500e415895c000a244c8001680348f0028a86338c026209c01800080f8f680010080085101a4d8800809200800968112dc0172158778003c0801af300c57081b808000e508008f900fca100160802ae30ba8ac80184fbfcc0020099396d000014805a0800119031790805a0806b5701534c8054081fc49000cdc801008081b30124bc80083006f40064080241700ca8c802a080031d0e39b88072160a4c005601cb3800548026f002980802d4d001bc08024180000bb090e880320801e1702ec3c803a08262000aa0802fdd02acbc80340804ce7002eec8012089a47b0000c0800206ff8c0040,
  0x80be8d0001b8803408000c10798008008080042500497080040800191080040f0332590038077d58001c080536300d740800c080042d020f58820608086d70127c480480804ccd00071c84f802720c005a08010c100144880960863d250000c4803a373908003c0ab2700012088494002a028c080014080038b050c30810c0800599021b58807893e808003213918c0004080249b009324803c080008317673c807a0203b000460800f59054fe4802c0800ed50053a481000800025065cdc80445d554c003a0800313145b90804808018d1000c608048080275f00b49086ea0a1f6bb00000c80380803a6703acb48028622f14001408015d7013114803a08001fd080028d0650a100ec0338f800120801c5506a2c480120802353006e00808208153490001a48020080097101b8bc8024080993d0001e4802a0894b4d0000a0801e080078d00238c80520801d350372c08060080e789000480803897f5b0007808027b90e24e08006809d140078,
  0x805a1300993c800c030354003608021c7005d6080140803b9b01bc2880580804c5503c1988062080014b08001eb077aed02e25da18000280800f950257d0802a08000650670d480140e9ee40034d26534005c08060f500d4fc805a6c71600010033540000c0806fd70002e8807a080b6ef000194807e080157d027a8881080804e3501af78823a0801f011248a4823e0802fdb032e98801a129014004c080008b17d0548054080097133441c803c3ef67c0018080ed7900054c8048080431f002184800278c038002e4ad48c000c743484002a0801aa7000e408038080109117749080c408058a30004f8801a0800095080098f01b095018a0808d0b00030081be10967c017a080015d042f70800c080dc750005c8808e0fcccc0012080067927da5880b608070c70007f4800a1d41c800de0800b9b3347c480c20209980022070b9c01c4ae334c013e0924b0007030f150006c0806731011f888008,
  0x289c800260238cc00429d1b7800160808231000fb4802a08169e70007c8805a15720c0098080089b0175f4802e087074b000078800c086d00002618f7f40012c08210002408f0d800223479f400b6080aa150002a8813ec598940064080011908002ab00e9f5011001f14400ea081a4fd0002e08010080080505334080720853e6100026482600b32b400481b247c00880800059080025f0c579d006208021970aa138836a0c1fa4008c087b23b00002c80100228cc002441352c0032080025f01268080040800a63086f28801413e13000b81c026002100800b11015540804408df88002e098ae73000024801a080052961f8c8803c3dfbd0001c081076900508880920811fcf0000d4804e0ea3c80060080ad65005a68818a0c96b400d20f6e4000320806fcb0068cc82680aca38300000c813a12baf800d0081e04d0006188008086bf1b0000b88082,
  0x800071253ab880180817ad30021d880325d2344005257f2d0001208008cb0f31a48020080007f0735f4801208ffe7d000038801e05a1640028065e74005a046ba80050082332d0008c8803a0806e770199ec803e025a180064081d953000090800808025e10374608066081169f0004cc85d0047cfc028204a1d0006a0859df500008480a208001151a77c8800e9de7cc000402bb6c001808593d70000548066080151f005d78806e080078d2f453c80588820e400263fe9e0000c08013d90023388030080103f00cd28800a30c8ac00540800ce50da10c80120802593006e888008179d28001c080146b06078080020800a677711cc80160b86b0003e08068b100023c803a0838e99000120801e080cfd1006594803e080064d1a0f7880248c3a2000dc311f28003608001bb023e8c807428148c023e0804327009528807ecc969c04d6080720701a4d080b806ad40000c,
  0x21144800400803ab7006af8803c01b000001e03a8e4000e6f4d78002ec12114001826454c003892859400582d5e8c002609d3f0052201e02c03f60800529003080807208273e3000a4c80760800025069c30802a08002a10a6d7c80600800e57002c1c8002081c26d000208803408bb30000c8832d8000801a73800129e9c2400820800e174ab3208054080009d0800161134119002c098dde90000208010081779d0009c080ce8c2f94001c08003477c73f480360803277002b80808a0b54dc00300800b6501f164802c5f6f9c004c0824adf000354802a1b3d98002607d1d40042086db4900005880e2081674100272480e608003d1063a8881deadec5c05705baf04002c083d25300005c800a0814c75002be080b4080db910001f8800e08005fb02da4c80345500140012080078d033c3080aa08175510011a48082195138003e08093430010cc803a,
  0x8016692aeeac80ea08187af000830800c5e88d800ae0803c5b00110c82b6682050069c01d5f80042634b24005a08005e7006cc0806c080011b010878801e080ae9b000354800e990130003c40f6a8000c07c7000040081de130001808006080038b025df4802608023330016888006ac3774006608006a14918d0801208010a50020ec80420800c8301386880720801ab105ca2c802a08010f102a670800408032990007c8804409bce0000608002393d40a4802e0913fad0000188038080163916c6788084b7ad00009c04bb080006080b15b0049b480ba08022a30167d8803a0a7b92f00000c80362d4c98010a1303f40282082f64100019080729dcce401b6a09a00039a080026508002e7020e45011608167ef000b60801c080009702adc880500280780004080013901fd40803822277000181f8fe0001c0c35e800488e88b800240b7390005a0498cc0032,
  0x74c180240080410b00ce48811402c900000a08002d75b731c80380800aa90022c4803c05b1e40048c153740076080023b0f76988086081300f0000ec80545980cc00401bfe4c00380805e31003ca480a0273e94002a08019510024908030081702d002310808c032e1800340800a57019050805a06d86c003e08021f1045a4085d071a3e0001e0dc244000a0801b5512f1b0802613f1d40066080013908001a500bf6900b447e6900030d4bb70004c076308006c0bf70000321e6e74000a08f808005a08418c00aa137f8000106251a00024025098000e08cc50900001c804808001eb01967c80480808c4002808015b5284124808a080150501a0b880020d3754001c08003050152ac808a0b14f8000e0f64e400301adc2c00220801c3d079ae8803c0800c4104b030803808000bf059d80803408009490687a8801a,
  0x8a00c801381c644800f42a7da0021618222c003c08138c7000dec80480803ebd00f3fc807209a63f30000188032085eb8300016c800a0800233205c5080329c65d4003641518000280800b3f68e71080361bd91400020801e2f032a40803a0f65dc00440800eb905a9c48490080fa5b000cb481880807d3f002224800c12f49c000a080089b063a08801ac3e6ec0028080085d002f4c802c4f59ec002a022f18003604e22400ae08163d90003b081e00800a7b3edc50819021bd90006c0800869009b2880120dd22c00360805e39000d088014080ecdd001300803001d920000408053ab0166f88080084f58500012880346d50300072080022d08552480742287e401900800fe9551ebc800e832ce8002808008510658088278085ed6b000028800412d260005042cbc0001c76015801a41212c00008086dd000280800355c577e0805c,
  0x8002dd78834c80ba08003fb0122a082e2083ccf700024c806e084a5e1000040800c081c687000398809474a48000840871b3900007880020822883000764801e02f6d8001e022e8c006c0db934001e0670480046082027f0001a48014080067f1ce38c802a25df20015a0800d810ac254837a08001c9064928800a028a94003e04157800048b63e0001a0801ecb00094c808e08001cd01ef30807a0815799000be480820b8ed8025e15c71400c808029c30007e480120800fe902b928800408969a7000060806c0b5e78000208490a300018480420802849000e808006080011500d144806a01cf20004e050db40092778a20003a14ca84000c11256c001a08007e10afbe0805a0807f190041b480160899c610000c0806c08004d50038b880303a585801e260598c02740802ac50014948032035d880004080011909e13080021a7284015c02bb04007e,
  0x859908000c081ba00032079cac0028c1857c00088bf8dc0096461ab001a8080079d02cd608104080038f523a38801c65dba0000e0807f5b00073c802e0c96a800440803491000620810608058c701b8dc81ac0889a7d00004481500800a3d08ef84802239139800023c92cc001601e468006605d8dc006c3384b40008080ca7500094c815603e81800e80800b8d6b04788062082202100036480fc0239bc00181d407402fa0800ed10b4938803a22a79c000201d060002a08dd317000034803419f2cc0024080023b0075e4800e08a848b00004080d613d6640018080227f0b7bf48006081b2270002b880ba0968d310000248044224e6404ae14730000aa08013f300e2f4802255ed38004e08002b3b64e3480060480c000246497e8000e0802b330423148022080040747956880380b09499000008800c08937a9000050805e,
  0x80128f193e048214083e33900003c813818ad4c000c9b6634009e080089f108370801e0899aa3000074801208001df089cb080040800e1d0ca15880c82435c8021a0800dd3663f5481d6082a5b9000178829208001010231cc800c097bf1b00000c807408009a9004e8c805a08013eb0103a0802a080013900d96c80360805527013c60800408003e5016ed8801a0802821020bdc806a01ca700008080928d0013408006110824000a080062f96afe080a8080b5af002550808c080013d0630b8802409a9575000010802a0809ef9000f14804008015f700b1cc8026080008908003b301a4710046080134f04a4cc81b60800cbb2ebfa880cc08069a30002408170082e60f00016080ee0808891006144808014554c005e080a3490019988170080421f0047688028028a28005463b070001a080006704f6648036088603f0000d0814408004e10071f8812c2a781001f80806409011380802e080698300273c800205afa0005876e690001e2b64dc001e,
  0x800287035a00801ec155c400440291940016181bf0003e01ae04006cccdeec01143c5b240018c73414001e042de8000a1fc44c0024080158f00dbe4805608b9b2b000020800402cef8003c080c6dd0017a0800208011a50053fc803a07b828007208003a93f7bfc80320800493069ee0800a058c2c010e03e43000de08006850094bc822411a0ec000a09e8b21000018807a04ac6c001208048a1000b80802a0250ac00182a51f40006028670001c08112f9001728806eb8f46c006c0800abd0092a480ac033d5c04c208165e50025f8803e1cf024000caf4b940018081d369000464800a080047f3cc1b08036080049da069bc8038a4854c00480800043039314801808001fd01cc6c80040800b290017948014080119b0038148022022d40001e08013bb00e91c8024473064002a0451c800680801c45131ea880ae,
  0x803419003f7c806608002c501331080dc0800337a16fb88060080b201002238844a52962c048c080148d0024fc80424806a800180801fbb02d0d880140800bb98443d080120800dbd00125c80160800b5d008b208038081c091000310803c08012b5016ec8805e2f1b94001a08218c50004a880240800757980180805808006f1083430800808009250067c0803a080010d080018d0ce76d004a0857ce90001e8801008016390ef77880540b415000200800cbb169c308096063a84003c080074f01a1d4802e086cc0d0000f08018080018541e68080aa0a9c0c007228c86800220e7f9c006e080102b007b38802e0a0b8402129631a800040806ee30025208020080029504276080225ac7bc003203a26800180802b690017188024082ab9b0002c080780808735000a30800a080006b08005cf03df450072080051764b4088042080016f020b8c81dc0802c870463dc81a8080079f005e5c844c08008691608c480040b8eb4005a0857829000228803c,
  0x800a8b0bc0108198080073700c6c081ee0802635000d4c800a3152d0001e664f44005a0803d1f036c6080e008078590006a08034081d7a1000078802608022a303a4848060d186e4019e08006070935f084261e5794001608001af00cd08802008001cd0e0348800a0802e39004be4801210000110800049a4cd01005a0a67a0900000c801408032f90004ac803a033450000e0800af14f3ccc8010080d855000474803c0341ac00120800101035b68800608087bb00045c806c0801813001344800cdacb74006c01a0c400080811cf90002bc802808053db001c5c81040873c27000064805e0804f63001e60808cb89498001c0801ca300765080980800c11002060805e4f62b4007e08000f1013098802c0800a5701a5d0806014b3f0001c0ac7b8008c080980b002240802e0222fc00666429180026080179b159e0c80040dfe9c0084090521d0000248030080008b02049c800c080043f076e24803074400c0014,
  0x8034a50272a8804c080469d011340816404d0f800b2080010149e804803808000b308000c16d3edd001e0cd058001c08e61610000308032080035b0321948012080019172d058802a6faef40010080044f1d0a84801e08043070049388006a0b65400145b774400400803ffd00132c8018080a85f004f8c80423b2f500018697560003c080232706f918804408000356987a080f070af8000361de4a400280800b7b0017dc808c0806ac9010a6c826a080066500749885a62503340010838c8c0030332364001e08003ad0be3b08006bd3c84000e1575b8006633d33c000408186cb0000fc8036080011b03fca8800c08fac8b000030807e05a99c00540800a5703f74480560800709008200808e0482ac003e0804e91000d788004080007f336f60802a080067f06999c8026083f3c10002c0800602e1d4004e01d108000a080020900ec4c809e04eef8002a022c340082,
  0x814699000174805a0800115010cf880720d55c4002009aefa9000014800a08009c702e0e0800208000671759ac803a08373db00052880984aff0801e608ccaeb00002c807002efa40014080078b0236548052080067f002a00800256985400600822ed700008c808e080135d00a7a0801208000711e08ac809808aec010000bc8208080356506452480de080066503270080aa0a153c0046080014b3c792080e402ba88009c087383b00006080200806ee9018ce080fc0805b1900fd28806c0801c090009108040261750002651fae400de08040910028e8807c03dfb000240800419c17868806c08001bb0157b080a80801e490088e08032151db4003c5f9704002a08003e5080041b0097d10070080c0110003f08050031cf0003c0800f31016928803a07b95405b4080844f003ae48058080d04f001e3c80ae0a083000082c1e00001208026f500aa14802a080319900398880580800e570211388030080003d1d49488050,
  0x80f8a1003cb480de0800053040d28805606d76c004208357710000e8801c2b5e4000260d459400185c5e5c001808167690001ac806a5ff1c000180800fd9000ed080600800eef030f9080ce0803b110315c4808408016e1182104851a02f2f800b00878115000038806c08a7da3000040806c065c4800181151780028049c98000e0b9e0400100800b6f07053c800827c634004e080ae130002808028088dff10000f08054787998001e16782c00240daa840012517560000e031564001e0240f800a80800bcb299848803008039a1040138800408004a9023070807a080017f2a283c808208000e908000ef495949001e025e8400aa0801ec5068ba8801c08065a501947081f4080079d015268800a11fbbc00f80c7de402a002ce04031e080b2810011f88028589f0800080a1fadf000008801e08003d7023e5480ca0408a800123116940024,
  0x13014801560802f110246948174b18abc00e4080036d0078dc8022080004708000dfb7763900440439a0001603b904000e080260500315880461dda2c00480945fc000e02186000042ab028001e093d25500000c8014c42f4c002e0800b470091f880560819f4f00116c81d82e3734001e080001d080003d11400102b235a864002a080a5fb0005b88024080006b090600811c851b4800b27fb21c045c0801349002a0c800208178f10015b88012081205b0037f4803c08041f300cbec803c08008bfca1ef480460806a870068b880180801a23138618800c080107900fcc08026080058106e1ec800630510800180800c2f064f48800a092f77b00002480123e0d00000210d6d4003a02a37800320800065a22e34802a0817e450005b080300849715000050804e03e36c000ccac36c00be01dc4000860821c6d000d0480c6082bb6b0001a8806a080006720586c80320a2499b0000108106,
  0x8004550623f4801808006d34c5ef4804a0801a350084b88054080427d034ff0800602eb34006a024990006c080059f0141788038077398005a081079900039480a208000df0185b08004099c0f7000018803c25ad90003c2b4fb8022408118610000d08084083470300008884aa04b8cc00f06a6d84005e0818e4b0000a880480206880042080b5df0013ec800e37c5b8001008005c93d0608800c08010e700c2d08024cc28c800180816d390004c8806e65f08c003c08012bf170abc807013467c0018080094358719c80720800653004cb080960fff9c0002080017f5f33608010157980004808035e70005d080142985c800460801619142d1c8012080002506e8988054217e9000740494f8003008055b70003388040080055119c308802a22bdec00240800ae5015c8481804aa2c400fe12ec300082080251301b2f4805a146b98004a0804aef00272c825e,
  0x42ca1404a00809ef500c22c801c08781fd00003c8020228604002408017230124c48052080003b08002c509e8e1005008000ad2a6980804808d730002a080148d0270dc80128b06a8001c3698400078080007f05e0b0803ec8c30c000c0b1d1c00b208038ff02146880780800cb3003558804e080112711c8bc801e0801b41001590806c08001b10195188006080510d009144802c22f57c00340802581008f34800c08045ef003a148038053f7400420818b99000920804e0216ac003410d49c009c0800959098814802a080394d00ba308008080044f003ac080642d3f48001e33f48c001e08001390800373047401004401c7a800c008000c701f92881205bd63801322e28bc01b40f326400b645b98003e8080051198ceb0800208128dd002aac804c08000ef014b2c801808009a31a5a94809c039c9c004a08009230061b8800403ae90000208043e7010f048004080d03d0006848024,
  0x801af3036728801e0c50fc001c080015d016134804a080049303dd00801e2f8274001c080c86b003f6c806e16ff10001e31635400160800907004188800e027f8c026201daa800ae039f0c015205afc800ae19c754014a4861a800ba0260d4000c0a4d8c001601aac0006c264078013414e880007c043cf80006080135d2d16bc80085c29f400280800f9502c244800208001d3019e38805208007271d5464808c08119cb00061c808204d898001208004c108005fb0031ed45c6036ef8003408004d5966cc0807a030514003c080159b1ce5cc804c2f6964000e08002dd39ec60801c0800e59587b68806c02b530008c578af8002e080075500315c8014081454900079c80240801c8101d18c8076080642b002c40816e4286ac00aaa80dd00058098fa000260bd7f40036050a68003a0817f3500011482b8,
  0x490dec000421879c001405fe8400b801df94000208000ef00efc0801cae1e7800020897b3b0000bc802e03e148003008040b100307880203634b8006608aa58100003480347c530c00380800e35011fe4816208032b30009e0806c446e8800e25b0f8c02be81be3802341765e000243a8018006203e65400060800455005df880ee080071f00438c80aa080022d09d4f8804808016eb01d06880042dda40007e080653900eea48044080c757002d348016080016100a71080680850bbb000040806413e4c8001a8c10d40004d9b9fc000e0985039000020801608011f50e8be4801a080017f0ca1c080b40805071002468801c08023ad0f066081ce9d78bc022408128e3000614801e468f800046030954000e0800061046888802ec4f1dc000208042dd0124a8805e68a0540026023ef00030080002508002a106be91005e03a1940026,
  0x8058a9008de0801e2a1264016608003b9007e78806601f6bc015e2eb8f0005e38208c000e4723580004023b50006e08011c3064afc801c08001c914fd0c80441be35400220800b2d07af108060080094f012810805c08001011399588090476848001e0801c9901217c803608001a35f99508232080010f06c00c80ea089bc802ba165ed4007e08003c700fab882085ffc8800ae080004924513c810421d984002a0ca1e0001e0800b47006104801208009c7030e0080280816bf1001fb080482503200036082ece500032480540808dc500536480086658b400480817cdb00025c802e080017501b750805002e43000522a8514000e08178c9000fd080043e39280054b3910002400804c6700a9808138080028d0a2f30806e09040d500001483fa5e9a4001ce080074b2f853c802c1d2744004e9ca510000a080d75700054c805a01aad80002,
  0x839433000444809c0217a40002a40128001608000ef08001af049d350062080122b10286880220803bb901e5ac81ac0834e4100010c801002037c001a7c0f28004c080004f080007102db410140082452f00014080de02228c0048054ae4000a31aee000142c64e8002208019a90236c48018080003508002a11ac94d005005bb6400520800b570c6d8081d020366004960e6a6c00b4080184901d4b480a20800ab50042a8801808017f5007f98802c0800727044a80802a0806e150002cc800a0801877023b98802c2e1cc000280876ca9000150800e0d3bac002a113300003a53ec14000c08359ff00024c800602bea8003008003290107b8801a081a2af000f4c80464053d800560800c9104dc748126080088307081081c62973fc0098056a2c0012899d5000ac08000656439088162263cf4012c0238ec0050080756b00296c8060080013303b18c80183a831c0006,
  0x8000ef059c108006080aa4d0002348018081dd6b0000e4801e070ea80186080690d02051481be08000a3b39ef080340857e33000258805439e58000ba080160705580c851c0800dff084474803208006a3572a5080e808005a70686a0800e0865fed000124801e08000b50508b880a0080016100b8088008038318003008012b3022df8807c0a836000140801afb001f88808a0804ce1003d2480700806ee9001164801e01d8c800260b4dcc001601fa7000122a59ac0012080747b004b7880360800aed008ea4808c11d0bc007608004430230e880260803e0f0062fc80b83108540042080793f0081d88014a5f190034004419000140801597024e1880120802af100c904802a4fc3d00150163510006a08000e908001a5021c6d0018080006d06db9c802406e5bc00140801e89003394801e243d40003c08182b70009b8806417850000c202fd1c00702f538c0336090b70001e,
  0x6a8600036080e9830008dc806e0aa34bd00000880a00800c83018f18822e07c494003808a59c00fc2fe7d4004e98b378004602019c00c00800d8b3e5c748018086b2c006c08045af045b7c803e08044bd000458805a08030fd009f04805e080358f07d1a880840800cb3007170808a0802ba300411c80240800251006834802c083a9d90002fc802a03b998004e09bc67900001c809a028a5800f8085f6ad0000c8824c0918567000010804c080366b000a08808c01c82002e20800d8700129481c204515800580da9580036045d8c001abacbd800187084b8003c0815fd30000e080460800a670629f4800608000c119af28802a08015bb01e63c806c11565c004408005990087f4804201c670000a086e4110000cc80907a7ec400180800709066984803c084d9230003b4801e08e9af1000048805adbee740014080319f0006c48010089d66d00006c80320801d410011788004,
  0x1d42000d60833259000504815208002590409f080e408004eb06c27882980199680162080063d21beec800e02b02800760455c4000e0e62100024081adeb0000c8801c08001eb441bd080180888e710000c0801e080cee70001d4804eaaa61800200bb3b8001c07d3700026080046308b2ec8046452f5801100802351000d4881bc4c9a8000ae3314b4005a0806b2d000c70804c62791800780800bb701f0f880ae13c29c00927ab88801980801a8900c2f880a808003d7004ee88198080564b014e78811a05cf6c005e08001a500b418806009f94800486ccc48000c064fe0001808001c1034650800cb7f4f8008408e946d00003080201a98d0001808885c1000020808e0ce61c000c095effb00000c80c008b60e300006c804408062db001fb4800a0802e1f0a6c5080a8080004312de008036093414100000c80060805957001ab880a2080065300a6ec8012,
  0x805e1300058c803a084b35300009081d608016e105b394800408342f70000cc814008018c103aba483a020808c00fead8480002202495400380889b03000094803608107a50002e080340f6a6800bc02a880000622b3ec00720806377000dd0806a55e93c004a0802593001168800a082c8b50000548018080de970003e480480d419c0086022a0800a0080172709577880023ac1cc0018080006d1fb6a480220cc1b0003c0c97c8027c71c520028403a0d800283c1668001e2e9d7c000ec354500076080003d08000971bcf25016808003f50bc91c81a4080079f080085f001f2d0018082388700017480ce086f7c70000a0809002e780009497d0b800a249a3dc001206f390002608dbc49000014800c0802ff901e5ec801008001012dfeac805c0803199000d3480120e31d00024080006d0293488006080db3100413c80ae08001e7019b20802e0c67140032,
  0x800067031ca88016aa7cfc001e04578000540901785000018801403ac10002225368c00aa049358003c088dc8b0000208340080a603000420800e0877ed30000a48078080bef900a1ec8250080003b05b5cc8002021830012a15156c001205f6280270082ad3300019880f808023030014c8802808220a5000078802c0803c6500a4808022080139300b06480ae08310550000608008087d009000050800c0800b6f562dd880100800161011da8800e0800e95006fec80122b2028005408026cb00d87080be08245bf00048c802606fa8800a80240680226d28a840062020218004c0805b970041d0817c081320b00045882da058d1c00266bed48001c022ec00134087ca41000128809a08009050d5c6c801e08020ed00871880a20841dd700032480c2080d393001be080480d1a10001601b36c0026a084580022080046302f5148018039744000e0a9cd80012,
  0x25cbc004208008bd831ee8815e07befc012a0340c80282064aac010e080045d032b0882b8081ec9b000258802c08004631b9cb0801808003fb1c0720800a3a3d1c00242f01540014080095f012e5c804e118fc0007041c220002c16c028001e080037198bff48016085f7dd0001e0801208002a5094c4480180801c7300096c8002080202d0025d8818601af7400400800853007c44801411e53400062e73480006054ca4006c08023ef060d7c802408000ef080033d016a2500e408db22d00004481e60761c804b40802011062460805a082d55d0009e4803e0843d890001d0800408003df05ad68807a0814c110005b4802a098d103000020804c08178bb001578803e080025f074644800a0801849000ac8805c080259d082d00801208123df00161c8052042468003c0800923001ec080f8080759100a2d0805808602830000608018c18ff0001201aa54000e083b783000170802e08017f520072480b6,
  0x883140002ab7060010008001390724208096080040f67076483d408b9ac014a03347800400803509000648804e0880503000024800c02310c006208024d900238080d20800529037f3481180bb50c009c08006b900fc24805c099d540018080834d00061c801e08006f108a29080227941b4000208006c59c38088040a3f3f800383133780018029b4800b20800755426dec801a3bcbf000e80800959067980806e08011c501507c85d408481c0084081263b004224802608003131826988006080139d000ee4800601a650000a01fa640006081ab0002c08d5b3b0000388072662ad4000a08011fb001da080900825ef1000600802408078830034c880b00209a8000a080137b028aac8060b8d7240080080065500334c80100802735010a4c801a08000b3080028d08c69100640c2e980044042e2000421763ec012a0800ddb073f38803e081ea1f00041c8040,
  0x1d0a54003c0803bd100054c80088b5ddc006608072fd0039408028080011b77b590802608036bb001c9c801605053800067ae194000802e5dc000c13d404001e061198000c098330001608465310003e4805a329370029c01ade800a0080bb430004688134080044504abf0801c0392580006080090700341480180801c55007944805a080064d0ec1d8802a228e04000e0800c950200c8807ec683ec00760801de10094b083560801f51001ba4803a0804ccd00f4b080c8080099b4b5f0080540800a8500ea68800a0d5744000e080059f006508807e188f5c005808018f51fb78c82fa080035b100fc880a42108c0004060954000240810fa30001f8802c64d060000a4ae80c002407947c008c112564002a080083f00c5a8802a155e3400600391e400420808db5000c40807c04c3080002028fb40046080001f15fb58802a,
  0x3c4e00042095e5c000e08000b5435880803a0800b29001c8c806208053e9014fc8800c03f170008e0bbb54002c22daac002e0cb6a000080800517007af0801e09feec0024080115f00124c805e08002ab0056d0806e0267f400e8079f1401d04e6e1406940b5b54007a10000bf1457c8801c9caf500060084382f000210808601996c002a0801f7b0013f080040804d650021d8800e0b6d44003008019db00490c803a080cdd9000af88018080044f26e938800c86ccd000083f7c0000ee08000e9136884800808dd6c0004080b07b00669c8008080849100085c8012177098000408549af0001b0800887eec0001c08001a5080033504252900200800ed501349880780864f6100002880461096a400da0804aed006cf8814e080283d000804801a18d4c800fc08016eb0027b080fa65679c026a13c7b80020080d4b100561884440800407393bc08016,
  0x1be0140010c15a140050029a8c000a0800469006e70800204d7c4002207468800120809bb7000d8c806201c34000f40800745002358830608000df0e3bec804a0800151085e888048026e48003c0f619000a6080166f2e95b480e01ae694042c94321c0142080024b086b088060027d080002624df4000a38b2f0004405ae3800122d7b8c001621cac800320800dff0064648064080002f0800049b298b50014bb5cec0046080002508005031897c9002008000d3151bf8804e080215b0a9754809405ab940212319a90008208129b50001d4800608008db004200803609a033500000c804a08001c119130080760cbc64004e0800209011838809c080074f002ac0801a429244003a1276080002080038f0a436c8034080009508003d701fb9d02240801127049bec80ee0a32a802580800a93007ea880140857ee30000b080180801849001a0080160514bc005a,
  0x8009a3002760801e080116f01d2a4800e080c3e300036880600800029080063d0597b90058083350f000108800e080004908000a324c68d0028161de400261113e0002207436400140872af3000074812a08002d700cf60824203c014004e0800f4f00d100804c9d93f800382185b801080803307001c88802824e808006c4bedc0000661dfc4002a080121f00ea60820008005092f83a080b206c3cc0098035e5400481fbbcc00302d0b8c0070080022d033e34802c0800233006e24807c04aa3c0146246160007c160728036e0800c8908c8ac80d6080006b0310e0812201e34400040800425007fa4803e080028101d3a88070138138001a0800aab01529c80b8080047f1eef94801a080010700ec6080220c09e400240810e4700171c81766d5e78009c03623000880a99e000e408032f903bd188026080089f002864801c080ddf50006fc805c08002e74094e4800c,
  0x80205f001a94803e02eeb0000a080302900ce9480267e947000a00800dab648810800c080387104ad788042364494005a4534e00072040c74003c03acec0006080006d216588808008006230111f880840804625002cb080540801bc5002a988024080393d00064080400e1fc000445196f8002a04451c01c20801aab041c20846008982af00006080240515b800360802b6f009324805a091cd830000188006980a6c003208052e5000b68803a30a5cc003e080010d018a8880b80800095a24ea8801403fdc0007856963000420805b97006acc8016083c64900036080120271140020084cb9700004c801e01e880000a092057d00002480a8080083301b6fc80200808dcb0002fc802855e6240062a0f20800de0800737005a34821c0658cc014ac1894000a0080085100210080f0085c8450000608038080058f023e90848405c3b8000608005ab0c37bc801e,
  0x8020110132e4801e08075d100e070800c20a378000c082667b0000c080020806887001d1480040800eb7004f5c806604ff380026080378d0017b48024c023a40022887a30001824f960009c1990c80098080015b0791f8804e080763f0025248042082739d00008880040804b0d0312f0801a0802ff503725c800a0501a800140804897024020806a080033d084954802a0b95980038080110b000ea880282469a800380286e8011829701800080806da50079e880a608000e570347c8042080008908000e30580f9006caccb60003c058788000208003b3053c748118081f907000bc48036080f9fd000888819a08554990000ec814e0800fb500850881a01c14080016083d9f900003c804abedfa800120801c99146c3c81ce02238801aa08016bd00add48004087546f000144809608018ad005f708008021da000e2082301b0002048024080153d004b0c8032100015b1a71d0800608c16db00001480ac,
  0x8080210009548020028dbc00ee0801dd7015dc8803e083553700004c80063ccbc0003a3aa40c000ca6a07c003e0805579001e0880700e7a38001a08948ad000104801e0d07c8002a055904008e05eba801320800b8910638c870808004d52e3074810e08004c1090678805c0816ef100053080342f8608003c0b7a5000080800049080007f3bfcc1007801f570000c111b18000442b79000067693ec00500806e9f0013dc80720808461004ea080180814f0007e732ebc001e08007134567e8800a08000970255cc8006080006b025f68806e08af8c00280803a6700044480184d751c003e0800af102c9c0801e080019900a7bc801842a15c007e08182cf001298804808002a10476c88210026bd800281f7b380492080068516ba5c8044080e6bd000f04801808a63a900004c8070080107935643c80e4905eec003209d3c3500001080160810da700069c80cc,
  0xb8345800440800683020c908012530174001e0801f5100f05080120802bfd00065c8010093cb400141b28b400a608008bf001ba88072b11cbc0224080134309c4fc806604a260007208003350059fc80e8068a9c0018289ddc002607f270006070ac90018008339530003b0822e08030e5000dac8124080189d009ef48132080699700bad8802c068db000060803f790102148016da4198003008b538500001880361bf1a400a2080337f043938838a080422300de6c80624ea730001808003cb01ac80805804155000320f229c00180801ce1000b8c805808001c100915c8012080002b0797e880020873a2f0000bc806016b56c00c008018ad000fdc80280814ad3000294802c0801d7b10225480300c0efc0012080016108001a500da49026e05d84c009607f230000c08006170103f8800e0802285000a5480a208ed979000028804e1c2acc00660299500016,
  0x29fd800060800b2900b66c803a2482f8001a08016c300340c80760800b65008c88813e01edd4007235bf680488075cf80012bf7ca400463667380006081473d00105c8032080035b0539c880400197b800440613000064080460100502881f2649b6c01b80828d3500098c802a019e10001e080049d08005ab0083cd0004080154907277480260b4400002a08024d9006d7c80540803a3104d05480ca080006b080025f029e51003208005651432b480720ee8c8001c080493d010890803c0810f07000df8812c0849ff90000608032082f38f0001b480421940c8002404a35000040800d8d15c978806604b7bc01580c52cf900000481ea080085102ce08801a0371cc01900806ee301791c8156080166f000a98824c3fde0001260801b41068424800e03f8c800ac080397d00ec40800e08000df0293a48006064bb8005401c37000a00809a130002708006080151f00c8648036,
  0x880ff5000108800608011a7223efc809c080049300336c80140804e170008e4804004113c0014019c4c000c03280c001c0a0622500000c80380841f8f000124801e080009d08002870a84e9003008003d706e73880300803edb013bc88468080183b0018f881ce08103e10011e48016319bf000080636a00030080016f386840806a0264cc001a080014b1ab6e8800a08028d900b2d48014081f90d00024482e208003c773e68880b410000ef02aaf080520800ffd00756c801e0568b0000c04da1800ba542f1c00540805c0f00351c803206b4c800100804efb000318801e0800043080021d2b45d5001e0815fa3002040804208002f5117654803c19ae8c000802287c000a0317a00012080202900387c80480800b8d0596ac804e085993b0000f0802a08006b9002a9c806e0800d8100256082743222d8000e0267d400420801a170dd2e880462203bc01f81ea14c000e41ff80000c0df1380018,
  0x806c0500141083f8082825f0006a0807c2f1fa8007a1b374c003a080006506df80808a080b07d00bcac80f2080443b021298804c0eb8f0003808016bd000e80802208066c502091c800e0802f270548608060083f3cb0000e08046bf745c001e080007f070ba880501e14f8004617f07c002c09eaec000665ef480016c7b03c01b00801db7001cec807e0f408000fe080160f00cb54800a080570500345080660fc444001a0800de529cc50806611c20c000c0808777001c5480360e2420001687300c055208000610800151084b1100200c0bf0005408000f101dd88802a01ff54003c03136c001c08063ef0023948060080157d2f3ff480620d3fa000160e805c003208009a901dcb0802408c708001e08003ad0cc04c8048be667c004e04baa0009402833801ec08232000260812deb0001ac801e0b55a09000008802a0801993008f848016,
  0x80545f001d8c800c08000e3012e6c803a080210d00682880200801b370085e880122c6524002a0806b9f000b90802201e18c023008023f3005eac822c0800af35dbde480200243140010080097740db14824008a21c01d4157bcc002a076038002c774c200006688c0c003008adfc001c1e0f3c002008000bf169cc480240802b3d009cd48040080178d01c4f480322911f00058080002b080004706d921008a0800b57008244803c0838273000084821204b650006402ea8801e6654abc004a0e9e8800480805a4d007e68815408064090004b08122188404002a43e1e800280800bc300b59880c6090d44004a2b3ca8003c1f52f001ae1b16bc011c080047f00311c800a080099b41ac48800e0806ee9000c14802e1b71d000140537b8007008002695db71880780800f290016f8803e9becb4003c08044bd02d8b4804e080031301f0b8828c,
  0xb07a0001204fdec0028083bdb300009c80480800eb70032f4806016eaa4001801cfec000e080198100a63080640369780020080090700d9588078081e30d0000c8802a0a697c003ad8bdf0002c0800101026f18808208c112f000024809004fbe4003c08085b70004448036082cd230005d0800245b584003c080a91b00d3ac800a566e200036080010103c1d4801a022b80009652468c0046080033d005fe8807808008f9060828806e12b9bc00a6213bd0014438b038025e080257300380483ea080059916cae880bc0803173017b6080641aaf1800080802a6d00938881322e39040072080612d00c10080660800bc31a449c803a31a1c000500347200036080152b011f14801008026b3000c24804204bf9000060526d400200458d400061afdc800460d011c003208016550065c8800c0800049033770c16c085788d00031880c2,
  0x804d51001fc080300805ad30005e0803408006a10e5f98801208078790005c4807808093dd00fad4800608008e9080094f001ea9001808008dd007578800208219eb00131c8040081a561000894800ed552e8007e145f7c0022080007f08001253dcb4900562027d400603dbadc00240800fd129660c80a2080110b0077f0813c3e3ce800841d1e1000ae64cfd4009c823674001e296d0000980800649c82f1080a803e080004e080150b03da8c820a27e4d000e40823edb00018882a0490318000a08024c50113648018080224b0085a4804e241f38001416844000b4276718004e08013eb00b374800c82e454003008004eb012764809608017b9000988805889e758000c080470f002df08002082d0310000a480a60800049095a00800c080033b012d68802a027aa4004e48cdf8008408009a300b610800c0401e802847d6a10006408000f102b6988606080ba7d0001a4800e,
  0x806aa30002f480122f409000362f094c006008003d7003cb480120860be3000060804802dff0002601c9fc000a0844b00086080675100194c80069c60680052080006b08b344806808006bb007dbc807207a24004bc1d517801da080052758fccc8010080896300a80c803e08016930bfbd8800a080307d0380c4808a08000fb0c4950806e1f133c01183a30a401924c8de000085d02f0008a0800bdd149e9c806610000a3017cf080047850e800120286ec002a08007ed0169b0803c0801499005b38801e023cc4004e0800259049620807809f5d000ce0800647006104802e2dbd48001408008cb0022708030ace6b0006a0803f67019a04801e0800593038fa080540860d870000d880b001a2d8006005f4c801cc08003d100660080320804f63001fdc854a317d48000612c114005608001c10e1730803c080ca730008488046080062f033b948086,
  0xd363400360540200006085fd5f0000bc806440917c003208088370010d8804c0806703018150800e1cb464002808000a31d84c4807e082c8c3000168835c0800397009a108046964ac400020829ca1000160803a0800223681bf4806e08038dd000cd0800c26655800060814a1d002b6480240b79f09000004804e080023b080037100d059011a23a43c01180966bcd00000c80540807ead00d80c803e36bc8000ca080da5f00018c807e08007b50076b081ec01de9800e411bd10006601b2c4007a215c90003008097a5000eb0802a26635c000a0838f8d000288803e046b1c0054084f60d0001fc803401faf4008008005c90052ac8108080085d014d4480d008006ad0178a480e4298f4400566e12d800720a4b9400cc08000597b5ecc8118090654013e0800061191130807aa4e1bc002e0801cb5000c60820c0806ca100227880a214530400400726540018,
  0x19d31c008401d40c002a049e600002086459700004480400809e27000c9c80749e2804001ecaea48002408062210142d080300b0870001612861c004e1f1f88009608002bdc39e04800201ba58070c080078b002dc0800808009ef0026b0802a198dc4001808000c708000df8823950022080a939001de88012080004f080024109395500621804000088080ae9b00a35080060807e2f0080ac800e0d0a68009403dce00042833cac002436332400080ef264005239dc20008c08269390001a8803a0819a0b0001bc801e0800fd34875a8818206bb6c00ae401fd8000c08006df012260801008001e70daac08020080060d016e80804c042d98001802fa48004e080063d0074f4803608006cd1822b08006080146b01ee4c802055e904003c05640400b20800329027fd880301867c802ee08195df0011648258096da4010a0eebf8001e,
  0x8087b3003ad4803001bffc00746809cc000a080048b0048f080a870e5a00030080010f0164408032137fcc002208013c303481880420823b150005dc87c40912d4005201d62800142c0740000402b788004e5b5d14006208008530167d8801c080041908005f3003c61001a080062b046c3c80a60800c0b372c608120080100302da20802c080026503f92880244a99c000220803979003a74803e02ec0000300800bcf002320802aa5efcc001808039e5016b74800405928c003eb45828006a08005ab004ac4813408006ad0257548034c04af4002a0800653162de0803e2c369c0042080037100f460803a080079d06209480320800029099e4880ae08008dd00a64c80fa080234500247881e037a658026c6808a0002e08015c10066b480b60221c8017205265c002a085d32b000060804208b77a300006c805008ff22300002c8024981efc0006080751f019d988076,
  0x802033071574804a06a760001808014e30714108030065630005e570b4c0006080008b08001155f4df900121803cc003c080300100f27c809808004cf030674801e080005308003d10d28c100580c0750020035b79000a208881cf0001248058081562300038480780cc72c001e0cd5f0003608375d900036c80f60800e352045b88008180578008408001a5bd7900810208dd0c0208033c6c00e6080099b0bd8e080640b9c28003608000650263348002028828000a08025f70019bc80f83e59c40030128a2c00900c4394001c08080c9004f2c802a080014b08001a50146e9001e08054b3002304807e08b920037208014b101682482062a6110000a0800b6f17802c8036080008b08002a106237100740803b030004888054910120001e0800f59003a548064092a15900000c810408002e783933c808a08006fb38008080f008007d3208ca08096081a61d000f44807e0809247000308801038a9d80006,
  0x8213790001a08204081bd8004c03dec0004e08000d3080015d019375000c080d53100054c801a080071310f748800491995000060800683007314800845071c000a0801345027360804a0807a1b00428c801078c6540090080013301fb54801e052d70001225dba4000c02109c001a08012730039a0804810e0500028080e3690003c08008080033701985080b40803aa9000928800c0800a814faab0800a0800805c41544800c080130d0ad58c801209b0a00048629910004203ab54000608003710069c080060800821032fdc807252221000725b3c44001e020310003605910c010a08b0c0500007082ac0801ab1003d88817e08059db0009e480120800b7b003f78804449a57002e2080111500484c809a0800773026838809c664200001a0810bd7000754805e0805a2f029af0802ab2cd34003e0af840001008008db021d20808c09a048002a0684ac0040,
  0x80165516a34c8024080f13d00512480060ab018003018ba18000e0f5bfc0010080043f0098f480202ede340046081437b001b3080b6adaddc002408c80400100bbfa40030247c2c009217cf480016c216cc005a0805fe3000e88805408049370038d080b00cfcb00004151a8800421cf764003208148a3000280800c16694800460805b19000774807a0801b4700114882040800cfb009a60810e0800f25019a8c8426136568019681f6e4000603e340001401c028002e08238e500021c807a0801f4b001948800c347810003a08024290007ec800c0a30a4003c84cffc00680b020400a613575000322aafac00c608279e50000e0801008010c11528808036902dcc0042080027700a3b080380805e270005e0804601a88c00183f1b84000608000e94deb788062081d00300009483c606a5580414,
  0x80003d09b340800e028d14008406d8dc00300bc94f1000004801e224680008808172e7002a908002bf3bdc010808000e9025ffc812a05aaf800aa080070903d01c8034054c6c00064419c00116080017f08001df032c75008e0801471007d288062081254b0015bc800a0800493003720803c0514f80014080010104ca8080180fa9f000340800de7007fc880240802d710ae42080d208000a305229c801e08002651f6bc080200804f750041808078046ed003580802f6f02d36080a20608c4016a080baa1000238815c0800d2b1f4ff0814e080112d00303c802c0807ba10011248018082a0bb00022480de0801a05019cf08072080018d08001b103aa9d001002bd34005010e4f4000609d58000341059d80024080257300075080928e6f4c00040a1b68100000c80540904ec000c08d60e100005480180803b9f005cf4801808037c9070c2c803c081097900068480f2046658078a0800be1161d3c8054,
  0x80008302d900801803a7d0001232aa1400c01b7374003001eec4005a0802615058728807808942ef000078800c0efa900044080ebdf0002a88066080093506ed94822e080041907b7a0802208012b908ca0c802c82291400520cc060002608004a304a57c8124cf1aac01ca0afdc8000c08008cb1929e0803a19a8bc000c9304a400fc01b4440038082162f00025c8046021ba0002c08001eb02ad588010b10bb8009808b1c8003c04ccc0005202160c006008b4c6d000054804808d424900003c810408003cb06b83c805e08007cf041bc880d2080031d2c96ac81f80800d2d119a9c8090080021d009414802008001cf0095bc8090080b79500083c80420d80b0004208084950011e4804808014450119d480160801c4f01a73083da024a7c0028080f07900012c80500a909c005e66a650006c02f95800022505040082080040902c6d08018,
  0x75109c0042080016151dd3082580d94e001bc0800ffd0013e880ba08128bf0009c4840817a60400886b90ac0014147e6c00781a201c00100a0bfab00000c800e08001b700a6c0803c08018df001268803408066890009608030,
]

theorem S0 : RSFrame.seg 52065027000000 52065027997550 0x410400000110500114410114104414414510014514104114510400510404114104104004504104400104510014500504010114404110010110414500104400010510514014114110414004500510504510500514414404114414014510104504514510510410510414514500100504504110514114104414110510504514410510410514414414114000114510414114514004504414514504514514400514414504514504014514514514514114514514514514514410114514104514514504414504514414504514414514514514510514414510514514404114514514514510514510114514514514514114510514514510514514014114514514514514504510514510414514514414414004514514504510514114514510514514104410514514514514514514514514514514504514514555554514515554515514515514514555555515555554514515554515514515414514555555515555555555555555555555555555554555555555555555555555555551515555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065026991808 0x0 D0 7560 = true := by decide +kernel

theorem F : RSFrame.finOK 52065027000000 52065028000000 52065027997550 0x410400000110500114410114104414414510014514104114510400510404114104104004504104400104510014500504010114404110010110414500104400010510514014114110414004500510504510500514414404114414014510104504514510510410510414514500100504504110514114104414110510504514410510410514414414114000114510414114514004504414514504514514400514414504514504014514514514514114514514514514514410114514104514514504414504514414504514414514514514510514414510514514404114514514514510514510114514514514514114510514514510514514014114514514514514504510514510414514514414414004514514504510514114514510514514104410514514514514514514514514514514504514514555554514515554515514515514514555555515555554514515554515514515414514555555515555555555555555555555555555554555555555555555555555555551515555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065027 * 1000000 ≤ n → n < 52065028 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065027000000 52065026991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065027 <= b) (hhi : b < 52065028) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065027 52065028 RSData.cov b hb hlo hhi
