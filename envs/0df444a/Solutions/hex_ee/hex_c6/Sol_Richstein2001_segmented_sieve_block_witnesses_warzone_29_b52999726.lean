-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999726
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:43:31.748776+00:00
-- url     : https://prove2.me/submissions/f4e5a115-832d-4ce3-b949-b12c786efa6c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999726. Every even n in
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
  0x8000df7e148c8064ab369c00420806785000360801e0800a750057fc80aa462d1000ca1177a4000c08025cf065304800c08055070256bc80500cb8975000004800608021d7080f2080226871a4003c080e879000444810e0805c2900334880364a6e2c000e0f9a40001e28dd940078080a7150001fc80641d1234047a08009358c5c38824ebc725c007e39c8c00006080289700305c8018080708d008504803c080be1500358c80280622a4000608000251729b0800e26d8cc00042e3a7c005a1c4388005a08008a50178ec800208009f7042fe0801808034010045d0801c08012cd010968809e0b98fc000c01d84c001c3c74f4001e0d2690002c078e980082080006108000fb45b55d004426035c001c080c70d0034bc80aa5800002971788c02a01fb04000cb9091400b46f260c00ba080016702fdc880465b5cfc0096080010f159f009604,
  0x34908019e81f9cc001e08002f50531c08020037280000c1ac5a80006022ce4005415a85c008a08001b134a6208064080492b00b92880080804549029318802e080006708003d7080a25000e08001f3009bb0800608024f5028e8c801ea15b68004601bcb401a4080473900054c81e80506fc00780805cbd000374806c2e2a84001e0800a8b1389e0800a060c0c051c044f94003e9442d8001808016cf0024c88024035de0007cb947f8000e0800e6b001624801001c914004a0803f59003808801886c4980060087718002208097eb0025a480061c0518001e1c6b6c0006d9ba5000180800017367aa0801a04820c0136080002b098400c122080010d17dc9480220800f6738a258801a0ef35c01480802ba50c990c84107a2f34013e0800329022538804e08001993897ec803608025810764f0801208fa4590000648004093f5400bc,
  0x806e3301348c80d208003a903838080422563cc00ac09677400c608003b92cd0a8804a0848ad30000f4802208002590dbfc0802a080b9510065f48002066a2800100800e710012d8801e086668300008480420800b3f04c3f8805403c8a0005a369e7c00360800aab0033c08008072bf0001e0800a7b00a49c80b224f6f002b401cc2800de08149c006c04fd44010e08053b900bf688018083ed9d00005881c008008bf0ee60881dc0804a8f01d5908018028ae000340fe388005008004690187a8804608630e3000024807e080002908003970b7b110054080059509e3588054080026502a900802c0800905001e6880de08004c700790c801008003556660fc808aa91e98000c07ba20000e355c4c001808002f9074d7c80400804061019e6c805a0801615000c6082b403f6f8012c0804bb3017c208040080011900daa08024076308001a09f258f00001480160801337039bb8810e0981a1500000c8372,
  0x82af010001b881ce087d7d900002c804c08008ef24d044846e0802add000948802a080020961ce54808a0802605074af080020815fd3000d4c80be0320100032081638b00031480282f4a5c0032603488006408000530e3250801208002d740f3a4800c08024cb04aba480123b9010002a080008b163c5c801808075eb00f0cc800e1cc510003c03ce68002e92283c0074098e6d500001c802e080856300d9f8805008035b7045a88801217ee74000c13b794002808008f920e89c819a980968014409ccb00006080024b02ce34806408000a308000c5089815000c080061f0eb044805a71f91000b60389d4014a10339000ae080033713d3d482587e565400ac08011a52fd03c808608009e303fee080580837f810001b08006080048b06158480840801f01006b1c801e05d660003602e0ec00180805cf900561c801a3318b000640800c316e3178802c08001610ac9f0809a0807f4b005ed4832c,
  0x2e9d1002b208002cfc7d5d480140541cc003a10ec90000208005290036648010039c2400020800e2f003088800c08021a101aad0804c080019910b82880260a66fc0004080c73900035480b60a46f8003c080017f00cbe080300800dbd013300806c0801c99018268801c0805e75009270805606b834042a5c6bb001620658a400500805a67002b64805408009050018a4800a08000e9c57030806e08116e70005cc809a030e40003808daba9000070800c0800b2d9fbe88806608003550333dc80640800b89151194831e080048b01e078808053f8e800060331f400105730b400185b281c0042080033b0128b8800e0803ec5001514803c8cbc240006cb6f38000c9487900048080021d080062f0073c1007e0843f8d0000dc801c08005932633f480aa081b11f000aa8800a0812125000d74803c0802969005dcc80360cce40006008009559c1b008020080050b0edbc08106080018502a78c8116,
  0x80006d14a0e4805a087eacf00009081a614a6ec00183c640c0004b61834009608003130049808050206ae0019803f43002ac0800c2f0299088046214c140302081825f001418804e029a94000a1572d8006219012c0052080259d005850803e7ffb7400460ba7080006085e90100003c800e536a80002208026810bf82c8002042f68003408402f1000150808a0802a830007bc801e372a8001341a9ba800dc0800ec32b99208068080028701249080b207380c003c08007c300dee4805c0800b9300f28c81de08000b57e75c08032080855d000334803c08018850027c4803412176400b40acf77d00000c800808005097137ac80360852e47000128809c0e39e001e0083392f0000a0827a078bdc006202c9a8006a0800191052fec803cc809ac0018080eb3900039c8014080045501b46c80760800833716f88803e08298f300011c80340804f090036cc81c2,
  0x800469193ee48012041238007408013670052a08114169f1800e83cd2d8018813bd58008a080032b01792c802838d99c003c08194e90008dc811008492b5000344812c1706a4003a08000a30d16d080fc08006fd02fdd8801e30864c000e0800af300940080160802a2f0014dc804e08000d308001bb1c0b790014080025901b290803c08093b300d1c8800a03d6d4000e27dd980034080003b092a0080546a6548006e08022db00298480180801093020f848070080aa590002f4805a080472f00fb2880e008003473aec68831c35a9c0036208f54d90000148004082e01b00060c80324d89d00010080080f0a0b90802a08038d5008e7480120800191a5bbf8800c1d8f200030080006b060180802c252728001209aebc000c08016d900cdf4800608001df1176a0806c08121b7000ae8801808000b5029b488006550f9c00a60812adb000180801237893c001208275b100007880260ae6340004,
  0xe57ac00420801159046ea88026219f4c00067b8020000c08017e9015ab880040800a13040c80802608000e3012b5c800608006ad247f58800a08229c10010ec8032091bb000340800aab00a39880a49e0300018608077e1001cc4800408025270038dc80ae08000d311ab108066642aa400363e31a801cebd5c04015608022e504077080486e9b8000380800b6f0baef080303e2eb0034008008150b883080540800649091008802c5d5b70003c08013df001028803c08006c501ef4080ea20b2bc007008018070387b4803008022b701515c8182082c8e70008788066080835d0002bc8004081a98f0005ac80300df7f400260782f80012111644000603e4880082b847fc001a08d2c000a80800f3100143080ae0829b1500010c82da08000e908001fd02cbe10006092dfa50000248014416474001085df4c00362d0a200174508ae800aa78d96c00dc,
  0x8001c1080029500d78900620800d857a4e24800c080263b04a00c801008025b101bb34803008020510159cc806002db94001809d7f400a204a088002c0ae08000640d5f78006008392801c20812f310009248002a45990003c0801565201158c04c0200a000860800841019da480120819f6d000af0806608014b7002aa485c4032174000a080bcf300085880200800c95046028801649eb1c00c0080006b0d31648006882ed000140804c070005c8802a2e60cc002a0805da30059008004a38768002a03fe940036052ba800384435b8009a080021d00a3bc801e08008f5315108801e0c6c0c00e608006f740ccd0856e30072c000e061388000a8a815400140c68c13000004800407ec6c002608001c925a8788046080642b000b04802609e97af000010804608022a3001b0c83f2080042d075e80804808016bd0bee1080280801bbf023460800c08003df0440888006,
  0x8046d300752080400800d79005160801e08014e706276c80da080358d0214d080ee080b49500200483c05e99a40258080029502ac6c8042080fdb70016e08014080189b1d0e88800608000c5143d048018080164f002e9480240803991047f2c80461a49d800626a89dc002a91b7700018080902500236080880b8650000c0800db71aa3a880c02f33880014253c900018492b60001e29405c001e08010c1172eb8800c0969b00018083d2230000e0801e0572d4008a089e785000070801e423644002a08000a7254ec08036080f20f00016c80466b7e88003e12f37c000a080016f071868801e08085fd00c2c4804e6877e000141fa2d80744080a8c10015b08016084f07300021c800208002cf097a808076080060d0ec9dc80780c330c009e391388001609f54c000e58f36000180803925014590802a080006b08000890293250036080dd1700187080601efaf00004,
  0xd69174002a23fc68006c080018d00a6408054076f58022208003d1059614826a0839aff000200802e08050ef00228c80505ed77c003c023e6c005406b9d400ac0801b4102d474801808cd7ff00006c803008647890000cc806e6547a001200806bbf00eba0804e0324940016048468003e0824d2b000904807608013df16a85080720e7aec005a2d6498001e0979d400300800c5b11865c81ce082e3ed000060809008003711ac94081280804b49038570813c084362b00007880140eb370002808065a100f78080320800d2110d6b4803402172c00d2d2d5f001e60ac7a4300000c800e0836ea1000068803008043570013d8801c73a430008608003c700a82c80fc0804ccd000c4c8162080028108006230101790096080064100862c804808337df00053c8004080039703a35c8042345a80001408012c11be7988018080048b0af0a8807c0e823000e00803cf1016e1080ee0c905400da,
  0x80cff1000d348040099b04001a0800fad01277880b20800af1006e0480e010d01400060809d27000698801e1d91bc00420a52793000008801e080148d000d9c8064080005309c54c801e08018eb0014b880180800b51008478806608270eb00056480080c47c0b00000480ac080158f008b74807a08114f50005e0826a76a0fc0154080b31d0014dc820a0800e35204ff081fe080a3e10081cc802a0802441003e40801401c108001c8e57e0001e080a057000864800c080ba65003564800e04b8f0007204796c001c08004ff20e3ec814a08032ad0819c080020593d400420800dbd64b2a8801015184800448083d00030080079f003430805e027a44001a8320c0001e080afcf005e9c808408a68c0154082313d00006c82b808305030000e480d803129c0012080df87000210802a083f7cf00006c801e062100005a9be9ec0014085c0b300019c806c08194c30000a480120800043080025103c0c9001e,
  0x203ac009208010fd002158808275dd1c01be0ac5f800300834a810007d8804c062040009e0800f430012bc81680800e59021eb4843602cad8001e0803fad0206ac80de0880b6900003080787b4ce000020240c4007805edb4002832808c000e293000004208000610263bc80460804be500261080367359e4002a03cff000020800185029c2c801008649570000248038080448f00383c80ee08000e32cb2c080120802a9d00099c8008081a8850021948010105ffc008008a3ed30000d482825adca8001002f148003e02efc40100031e5406080800359008294802445faac0004081863d000f0c800807727c003a0801e7109c078805a078a7400020800029102a70800a8ccbd40018080033719b3cc80320406b8005e0800d8b00c9e48054080222508dad4800208029c3002560804e080078b0077a480be0801b9d0be7b8801208003350721148104,
  0x800f43303e7086500804255001af08222080055d00e36c802209268a1000018801a0c9374005a080dd0f000280800408003fba590788024080003509a650800c3454c8008c085f00000c080013700cba880049619e000240800cb519f45880060854940078033aa400860805455008a10809608de01100003480120bf440006a0800fef01e5f4800c33750c0002054070003408035bd003be880900f3c1800669c5e14004e080009712ff60816a080e6630020e4800a346548006c08269ed000720802c02aba8003a16137c026459e08c053408002d7138f0c805001fe7400105a1eb4003c081853b0000b480142c56dc007008005657b669c800808003f50069dc80460800f6b066738802609c1c4000a14b128006608008bd00945c80020d27e8001e0f19ac005a380318003a08027ef00189c802c5b76540036608050000a,
  0x70cf800020800f95478634805e080f863000288806008006c53307f880180805fe3000e2880c8080079f070268802e50466c00601397dc002a0800eed0b72e8801a0495ec0060b8cd5c001c08150c10000e4803e0a8280024008002b301270080962c1dfc042c2015ec000608000f1c2c5f080b4023f48009c2d86b0000c0974f8008e0800805003c9c804e059d0000782b14f0000629022c00840800d8d00111c80120800b8d0150488042585f6c0054080159b3189fc80660824e110001e0807208000a31128fc80440819b9d0001ac8166080033711c9e881800493f8009c79c6b0003209147e700001480e8080085901beac8008080089f60a52c80047125cc00380800d3d00141480360809917001ad8802e07ee64003c080268f06ef64800208109db0004f0802e08012af3ec604804a080042715bc80807e0bfb3a700000480220800067362c40803e080a5cb0002a4809a,
  0x48598005a0809b59000404805e0802ddf0008b880ba022c8c003637051802fa08001c906651c80440804609000a948018067924000c081005100014c804008038e3013fa48006080020b04c668801e08000a7795dd480600981fc03500802047007624820e3dc3b00056080008b21fee481082789e4005e1825f8002c03d9600016080107b00203480a408afbc500005c80040804357006774802a04ef90004e08034ff0008dc802a30ebe0002608cd93900002c801e1e3d78002a0801b2502fffc80780805b25007f7c80f404debc015808002a110fad480d806d35400040818b4d001df480241f9734002c08024cb024cdc8052031c8000120803e630006e480060834b7700057080a4080358f0004b88376c384fc03bc0804031007334801e1568080024a254e00018080b8af001a3080541215f80040040488001202c9ac00360843b7d0005588030,
  0x8000970800281033f25000c185c7c00145e3b5c002a0c67c00006082e88f0003c4805a0801525073d00802811a6f002e803bee0001a08009f708bf0480702971ec004408003f500c73c80ae08d5c8001c0803fbf01c2f082603193f0006a08080210009b4804e1f4880006e02bdbc0006080148d002038801608005cf05e86c802008003778e0114807e0520f0002808000f105f6a08002124ae4003c3e4cac00a2080013948722080160816897000174818e080154329bac8802809e6e800563535c400a01c425c010a080019916c2e880be1d84c401040800e1d01c36c8054087c67b0000bc80dc080bb270001ec812621b208019a106fdc00122cf600001608003b300426c801a080089f06cfa0807c01c2d80044080006d41c4e081c2081188100215c801cad0f1c00200b005400460803d6f007d288008ac43a80046080433900c90c801a,
  0x910c800aa080082704a5248160080e3270010d4804e08000953acb1880c80803d7b001e28802208e85ef00006c801208002517086c0802a080010f03764480aa0d99880024080af750009b0807008000830800101026eb1014c596008018072e5b8024408008c3021db0809c08053f300be3880186acc98001805de880002080139f00f97c804208000532dce90806611098c00660bb1f80024080030192ce30802a03422c017e02eb0000f6020ae400cc59c1fc01320800a6f002b9880a28b398c01d4080015b080016703aaad002a080064d0077b8801aa92f14005e078d080020c103e8001e08041bd00142c804e0d35d0008408349c90000588036080eabb00334c8022080199907e438801a5858ec001803ca7c00100800925600da4806e534e98001e0478cc009cda411c013e05dd48012a080122b03d73481ce462618001a080065b00a43c8028,
  0x8021e90b984880820819d9b0001a4801e08008bf00dea8800c2baa900002081c1c000407f7040018082101900009c8534c8e79400301d90f4017aaf9218003e117904017e080121d35196080b40800fd10243a8804eb7dee400b601abf0003008067c1007810806c85c208003a080643900669c801a080245f0e82d080180802e7f045ca0801e0afc3c009c30a7bc0036079780000c0800f0d0b0e78804e080a56100043c80240c4dd49000004807208073bd0079a0814e086b0f90000e48062080022d00ab40805a080207d004a9c802208090fd000d08804ab9a3c40208042dd402ead32bf0002e090a86100003c80b6147818001e08016f7004a6c8010681c9c001a023e28008208175a3000da4804227e0700062080c23f00578c802a06add8008e023d3c001a0800a39adc128802805cd4800a4321850004e31f3940136,
  0xfefa0003c0823e670000a8801808000651c93988006594fb40074080285100111480f409bc16f00000c84f80469ec0084729a44001264e240000ecdc4d40024088d2400120834a230005f880180800443196508807014c2f80074081ee5300014080300801ea10009e0804610f0ec005a8b06e001ec022308000c08006d902b710801aa983f4002a080364f0014c8800c080281b0146b0800c0800eed00351880301957b8001e153dfc002a080011501422880940836eb700006080140802309071f38804608049df003e7c800808a1101000064802a44e118003a082d69d00083480ae0804859002d1880c20d8c8c002a16e8600334207858000808032ad00326880a608006070eee3c81a0080246b01444c802a0800b29008df8806008069470022488090561268001001b2580002133364001608099c700e11880926fc96400400800cf7060bc48026,
  0x5ff7000300801387000ff0805c0cd58800880213d80180b10ca80228452d7802d608144730039e480c208027af00b94880600800265027e9880660a7444005813e8f4001405f794008e080077900685881520800b8d007e0480460da4a800c0080289f0009a88038082235b000238800608137530007048010082e8b900012c80364f2d5000183f3f00005008002dd004ee0808408068450029188246080092f5cc19480580800295c9471c817607b01002880493a00214081df450000a8809608004a90036e4804a0806901012e188028080c6dd004f08803c0800737013b308036c1f82400385a490400040273fc0026100004306f040806408002dd373188800c08003f5022f20806e0f631c00480803173000d0480220805315006930803e039bfc00161a3d78004e3b14ec0044080f1a50027ac81f8430fc400d09b0d0c01585f74840022,
  0x8003d1013674803808044090055ac806c08006d90432d482280ede8c04140b5334031208020b914fd388004082e3b1000300803608002e302f37c808a080008909ee80801808cfbd10000308036047ed4003204ac800022080002905901c801e02b8000002087a1c00280801fff056244805a080067f01ff9880260803fbf045644801e0800a990146308016080452b02e9bc80265db3c800dc023ac0001a0814cff000d0480460803605028080804227033c002408001250800281051325006c069f6c0006080d7d10008d0801a0b113405ee08012af026cc0825e25f144001c19d3640006080011b0234c08086080a0b50066ec800a080023b08005930139e1007a0807be9000a04810809ff94006a0f4458001208156f50003e4800c08002c501cdac801a5e44080030082b2d100005880340375f0001229b3d40006027ea0005028f4c00024024fb8000c0800dc74f30608028,
  0x80178d1a2e4480346d44cc00060842e7100004880360804e170013448014080136d168274800a04b3f0000c03ab7800060805e69021d2c8018080bd1d005d3c80740837fa300017c807808418cd0000648016080264b035838802449d0d0000c0800083080011b76e0a9001e080085100d41c80020f8a68000c4cc000003a0800b6f29343c8002857918008802b0980030080b173004e78805a086d5c700002480ea0802e9d00561081b0080010708003970119d1005008358af0005b0805e080061702753480020800f07636af08070080049d031d10816e080667d005cdc845c080083306db9c802401dc7c002c1138dc005e0963000002210bec008a086b5310000888072081a005000094801e4b98c8003008007cd008db8801209e17c002a066710005e080535d02b0ec800608001df080023b00e359005c08016d901f3f0801e0bcf7400344105a4014603ee40008e08a538f00006c807a0bc8d00022,
  0x8038b703b72880420801079467e0482dc05e99c00b208002597389a8800e08038530042dc80180a02ec009a0801dd7094158804e09edcc00301879bc0024080025102058c80240801ca5024cfc804808001614fec6c8056082753f000080804c09a728006c080058f005670801a08010bb0467ec800608031f7006d90801808001016c3be0802a098f7f70000148034112c140056080309101ed28806408063f5000450803270dc9c00dcd52bbc00c80817ffb001244819608007373c0228827c0800161080025f017521000c081b6d300028880240805a8500f0c080920815cad000cc480460803d91009090809c080060701fab880080801c3302e558800c0800de7051ef080a20800f0b00199c8016080002b0771c0801e09c59f100000c80120801fa50064e080e608069710083bc801029f3dc01a05fff9c01140807bfd0042a480400800ed50166a480a44d20ac00f001cb8c00d80d24e404500800977aeb33c814a0804819015f80802a,
  0x906d5300001880060801d890e2cd4803c0800acf0074f4808a10ef30001a0806a3d000afc8012082221900032882dc5ae68002d06b5ea000760841a610002c4800c0a5cfa300000c801808d30c00025ea3a8000408014e703d1a08014380218000a0800b2d06243c8026080062f00cbf8807e08012fd001184802402791c003002576c02e201d8d0010e0524cc00040801fb506713480429067080018202a58000608005c9084ef4801e0800e4b012930802a0869f40026405bf000042554380030d00b7800320801ef704b724800a0805b3d0033f0801208020b903d3ec8008080770300a18c80040808a4f00180c804868d27c003608013f937e648800c080003d08001332925c100500800b1b04b6e0803a8d834c001a7f8b78004c080ea190010e0808008034550004a080160800277019bcc800c080038b06c2f48006085373d0000308056080a8290019fc802808050a100228c8596,
  0x80023b1fe8c481ec024edc012203c98801623f6acc0150080023901d2f4814e084d08001a08091f10001f4800406a3bc000606efa00044731f98000408003b925bff080380817b87000b608052081566100021c809e45694003727aa4cc000c08006550038fc80484452a4003608002690256b88010032838006c068550000c088908000e265cc4000a59d678001ac4ed1c0022035eb00072086a08700006c807808382eb00066c80420e365800420803c1f0017c480367f8cd800664a66040048301b0c007e080102b52a25080c20802c930008a48256080013702634080fe2727dc002805b14c00c63b6da8001a34ef14004003893404b01296cc001a110320000c08000d37c46d8801208001193c6fdc80ba0802ac50044508006092a135000014802a09f4c290000108006398044002e,
  0x8006f7066198806e081436900134c801802267c008a08257a7001078800627e2340006485db000581a71e0013808008a50c5bb0832408003d1020d4880060800e710155ac801a2b8838006c063c10008253cdcc002002f83c00160fc420000602e95c001440fb040096080022d04000080181147d00034080307d0107b8802c08005d10ba67080182994a0010e0804339052f0c8006080333500b0a8843ead42bc01982c957c000a0800443277ea880202137b8007e2b91fc00460800f31008610801e090635100003c8008080089f00d69482680ac464007e08001b702ed8880801007f8005aa458340060080078b024ea48042080274d079ae080760c2a0c006014190c001ab57fc000520801087005994801e0217e0004408087a90007a8802a122774003056b3dc0028080ba25001d4c802a0801d99008280807e,
  0x2201d0007208004070872c4803216d198000a0807ebb0030b4801a08019a3037c40805a0800e7d039a9c8042080071f550a788052085e840038039254000c0f2134002a09c5b0f000008802e01ddfc0036620f40000c0803fad02fe38800808065c5000ad880240823b490000b0802a13a5c400220522a80230bc01080022bc89a4031808448eb00003c840e0806377003e28800661a7cc009602bb9000fe080599f00031c802a0856c59000140807008004272ac720804e08024dd0c1d048008080cc430002a4802408209a500019c8022080909500c768800e01df5c000608643db00008080660436fc003634f13800549173e0000608021e9001364803a0f8fa0003c1590d80014081f979001580800c020248003c04c870003608062dd000254804802469400844edf4c0006085fb3f000160802808160550001508056080174100100c802e,
  0x803afd000498800c08007f701806080620804c2d03da84809c08953c028608001010af0c8822a08042cb002c5c801c080549100b75480060800095455400800c0801aab001068801408602ad000140804e10f09c00060813f990000e880464787940042144948004a9cf1c40058d4a80400620800089032000803a0807a9b00267c80146496940084080085d0057bc8598080062ba4ec2c80a808001cf00f12c80300625a4006e0800d0f381520801e08100150004dc8004023e5c00201548140004080006508004550332650002081aaf7000910806c080f155000178800c08002830064a0803a094c94700000c806054e604001e17c4f0009c5ce60800a4080033b0bc51080640b89f800aa0801d9f00d5a4809a1472a0001408011ef0a2da8800408004a3050a3080300800e17151ad0802a085bcc005003cd040376080085900ea9081c8080173311862081980806a6700051081a00800d030aa8908010,
  0x88133d000074825e0802a2f007f78815a091391700003c802a0801c450788d08008258be0003c1ab148001e0817b6700017c80400807dd50008dc804ab6675800a2cd22ec003a08006fd23fb208002081fff300026c8016084b70f000330806c080142103298880128701ec002a82b720002c08001d308002f90097d9001004b43800c208470e1000274807e23e2b800ae080049d00c61c80ee080254f000cf0829409104d7000018848823864800340800ffd110eb080180800ad90052e080840800551519ac880024ada8400160800047099558805a02460c00140804f75002b7c802e07aa30000208002e7013fe4805808116b90008ac80140a2afd7000014807208000bf08000c70e89d1006c08021f1011fd880420803d7902412480420802d61021b50800a08029d701b7bc813a4388a800dc0800683084f9081940a8a881000008801e02045c00e20800d7900d4b880ce04a12c002e0ad070013e04d8bc001e,
  0x91624001208015c520180880120800c8900be64804608416ed000078804e080056519605c80029a7f18005e08263cf0001d4806c080138b00411c807a11d9a0001c033fd80012207b64002a0865993000030805a0803b59001e24801490f56c00789e2c2400305e5e8400b8082754500009c80120800c9d001470805c0dcfb8001c0800b1114d6c0804eb2c26c00e406f4740410080ac9d00016480ba1aa368021a080058f01aa84813429b97c008a1ffdc800600813b2f0019a880222f7a5c002a04a4c0000208027c101c67c80e82215d4001444b5040046083b41900010880a80801b6b00121880060803d03026db48006080224f0007b080380361a0002a1728c4000c08a49170000448018bcb994004c080032b080051100612d0068037664003c0800a3905865480ac080cc4d00029482460802dc500240080b00355a0010603e97c0170,
  0x8001eb080069d0101b10088080022302a300801238f58c00560800e6b005e70803c1a21a8011802c4d8020408001f308002a504f3810084080a3f10032b8803010eac80062080c6eb003644800c08003710b138c8064080004704d1fc802c05b0940022081509b000138803c08009c73154e080d8080034700def0801430f898026a080052908005ad0048f5032847186400320810e0700320080c601b08c000670490800220809f2f000a44800201ca20000c08021e50011988084cb5100019e37f454002231f980000208079f7002d1c804022e984006008006fd00adf4802425ca4c003209e57000180dd02000460f0cfc00260803d7500866880160801e4f001e6c808a25471800f0108af8000601d904001a08002b30087b880580800425c65028808a080051b018c54810e02f2380086242f3c025e0800cc7007a8082a690e204015408018df130c148038,
  0x8006470073e0803010000950769808062080fc6d000ca4804204e4e8007e1b513400360800e1d005ad0800624eadc002208001a3176e808012080150536a41c804408000e502b0ac800a0800e95001a40804a29b7bc00ee056c10017c0801d090306e8827602968c03b2080045d014a18801a01e41c002404098400040800a9900d1648018041004001a0e3e600024080040907cb28804e0800c0b2135e4802208007ed327e88801e080110b0021cc802608028f7015b308034054108002a08000c70e7dd4814a0801597006ba0801a02ea2c0076340b00007a0802773000dac80522ad45800ec365b300136080116900ac8c802c83e57c004608001cd00e1c0801e0800455004f2c801208026dd00db6081f408000c50800503047a69024c08003730043a0818c0821607000458810201f3e4001c080131900d764804452223c000408011630027b4806608031c7003e7080440abe803000008800c,
  0x4c720001808038c9006b5080180800191176500802a0ffba400041e7f5c000e1ce338007018a8a8028e0801ddb000f248300086a29700006c802a080089f02233881ac0803f5f0124a081b4088c04500010880ec0806ee90004a080180800869032030800c0801ae3001798801ca543e0000c0331f8001408000892a9fe08048084f10001e080a6ff000b6c8016084ab790000a880560801e3d00080c801e025d00006c01acf80018080392900a4a88048021d48001e095974004608000970191a0800e33394c001e0801f8503f478800408062fb000840802a74e29c0006085866d0001e080445197b801180802b4f000d6883d8067e4803cc028ce000140832b2500006880ba01e17c00120a2860002808001c90db210802a04de2c002c083b1fd0007048012541d00005808001390d8270806808000ad2f3d8080241c26b800340a42b00078,
  0x1623c0002050c380000608005bf004b1480220801ac90a73d0801a08281c300006480a2616d480064158fd0007e06117c041008005930031e481c883ed540090080072705ecb4805a08043f900473081c60691d4000205a9e0000a0835807000144805608023b10017208076081106b000324801408260cb000b9c802e08002cf016e30809ebaa6f400646dcf44009e069190001c1723c8001e0800cb5014574800e080151f00286080a00520e000081df51000b8080006746fce0810a08d081900008c805e08011c500a1d0827c16195802340805f27000f90821240b764006c31c294003c021b2c00760800da306da1080085ae180004c9ec658002c030ad000700800241040dd080120802add0016ec80b444adec009c0635f400260805d13007160801e1207f400b4080160900958c80060800841003130800a08000fb020034803e,
  0x15a4f40050046e64010008072070075b48062065b700178080eb850002a081a0081e15d0003a0800630f7640058083069d000624801a958db00036080162500154c80105e2dbc00e0080051113cc6c805e03a1e8002a08005b3684744805408004a300449480066b5f20004e04b48c0006820698004a0800b5d2424ec801eaf2938001c085873f0002d080aaa216240046080002b0b8fb08030082956f000cf0800e060fac00460800617002628805c97d93001ae08020ed00800482480e2b7c03ee0824997000318802608001bb018854817a94c34800040800bcb00174080380d04300054085e3430001e8800a08000e304f62c8018080059f0c363c801e149a18001e3c552c001e08000fb0eae1080180800c91003d8080020338cc005a0801159002ae8802e08006f7026a0c803008030c701d7b480860800397065000802a15ddfc0024d29bb40052,
  0x8082df0004d480a48a063401b6082a4870002f881ba1804a40050080030520ce54801c0800949005e7480180ec27400120800427003b58801408008bf003e00804801fb10001c0c8da800960800047080016108e7ad003205b408001e083b03f000484803c36add4002a08f4e0003040d3c00190d5c120007408dc579000038816c080538702f16082be01f884000e05ba380010080010f036f4880320800cbb0126f48046080014b01a6b8806e02815c0006080016708001a3016c11001c6ab3d8007808c434b000018814c0800edb13e07082700806e930012d08100080dfa30002d080c00801127001e3080ba813564000608007ed0170108026080a2af001c64806008006f74bb6ec80361c6aa800ba01e28c0040080109d00174c805610b338007030cf78004e02c9f4001e0805ba300042080200801c2704d1208078b93b1002440c82f800d4080630d001d0080a6,
  0x831e1f0003ec80280d3f1400180804f4900135c80b60800ceb021160801208001c972fb0c801e07a18000660ffc1c0016080051515abd8803e06046c002208017e9003e88806e47d404010e08048a1019d50825202638c04b60361400004164a48000c080008b0cbee08018d7937000180802ddf059f408012080009d0175d480960828dff0004b080120211d40048080013d0a6914803e080ee73000f40812008005e704448080e408016c301e8a8800a04d9c4000c0806b4100c42c80140828c79000424803c1915cc005808136f1000f2480067f1fd0001e0802291003fe48024144984005c1b2a8c003448ed0c0024080044f0ae7a4803021666c00d2080002b08000b5071f410018061fb0004817808000140567f8002203a554026c080582b00934c80c058b664004e106be002a408009ad4b9138803c6ba7e0003808025bd00fb90803a,
  0x63bc300040180000b08000951cd19105465956ec0008c28f4c003c082687f000074800a172d2800380e3a68004221fe74003008049e500563c802e080205f0c25688006080022d080026b035455000e0a134810000108004080b8190051d8804408004550143c080180e107000f49995b80098080124101a518809608000f107d3848012080c0bb0003b8803c6129b0000c40463801240829db900015080c010245000bc2b0e88001e0802b3300149c802401cf3c006ac6198000420b5b6c00207ac26c003c645ed400100800b11751074802408013f9000d1480242b95e4004a1faf00020e08070190006cc85ca089ef09000030803c0800b9b0140e8804282faf4000602f56800c208000c70ddd8c802a0ac670000c0818ba10001e880282c2cc800c87042b8005a01c96400345c391c0062081a0e10017c8803a0786cc002c,
  0x800ab5006804800e026f00002e085117300008480060801de10460c88002787e7400481fd1ec00e40864dd500002c80060815ba50000d0800a023dcc004208017b305ddf8803c080289f0011a080240800fef0272b8836808003fd3017f882d002dab800ee0ac56c001e08006cd503bb0801208001b70bb2e4803c08015f704542c800c0800223ce62ec8050081f0d50002bc803c080035f00669481200807507000a1c802a08002f90a40b0801c0211680002081ea6f00094c803c0315ec006402de4c006208032a703b27080520800e2f18c3248054a5cd740008841634005a0800acf01a1208084378578002402d23000342f9c8800260809deb0001f4803c080041b058d54800415419400249480cc005c08004a90186ec800a0800b7b003438805008039b300a958808e0800dab01bb4c82360802f7d063920810608001c100f59480f60800949042d68803c46c1d000aa04867c0066,
  0x8006410029f880100831aa70003d880140803e3304d2d0801e26eb7c00662753a8000408005bf0063c0802c0257f8020e23af24031208004ff0048a882dc12a8f000660907b370000248038275a4c000c08068ff007b74800acee698001208002f9080032b005e75024c022d4c001a080570b00489880240234b00018138f2000240800d3f0f390880120800119033334800a08000c1162360807a080010f08007cf016c25000a0807a9f007c388014080358f01b67080040803217059c588008021628018c0fd6c0002808ca30011a04329c0002080032b2becf8804215d86400b4081178b00101c80047096d400bc06fd4c00548da04c024a3e69d0000c035dd80062382bc4003608018d70338788274080023385122081345138a8017e08ba94002643eef00022834bdc001e0a5b100008154a60012c08e8680016,
  0x802051123b8080b808032750017d0800e0778840252080044f0d32508006080281f00136c80a007971c002018fb8c005807bb04001e080933b00022880380816543002638804c0800551a55af080080fd9c000b801fe90006c0800209db8148815801bc98032a08007270b47b4801812e1f4002849215c000608070cf000228802408000b3015ea0800201a6cc00120447c80094080078d02b5908006089a7c500009c803608016931f3488801e08021b3000fe480020837e800640cfb7000ea0801df902021480ec080076d038284819208003c706bf008102082ca8900017c843008005f3006714804e080006114a0008008842b90001e080006b08000ef0b131d00421364f00006403f9400040802a7301deec801847d75c000c08001c90c73bc805a0a0e60004e08000e30c7c44800e080007f0a1d58802e0807217000354802a0801fbb0205f8804e080001d0e4a1480b4737154000e,
  0x800269008c28801e4b45240002084c5850003088024080fcb500065080160c64bc00c2080025f010c0080240800b7b21423881fc08000b3034d408122080059900614c8034080074f1a0d9c80262603780034080021da5f960800c08005ad0256388030080010d1a0928802c08001998fa97080c4080042d00eda8802c08152210002b08334078768023a0800ac100653480aa0803e2f0008808006b3e2dc0076082458003e080008b731374809608000e50800107031ba1001e08094e100e2f4802a0800e4b0ac75081ae0801ab107c74c81700801ce1000c9480040800a6302dcfc801e08001391ac190801a1edebc00720800dd5416968803c0883bb5000040800408029750880c8801a800044001c578c7c004e080025700825080962de7540032a080200084020ca800a2081f9b50008ec83520804799002e50808abf990400260800823016d50801201f0c40016080700000208005b301c754801008006ad00f804812e,
  0x266040062c593e000100856ec7000180800e080457f0005d4801c08005b303807c80260801df9002e60808e8c6cac002633018800284186f8004a0bf62c0076080083304f8a8805a75b0340138080029512e33481e831207c00fa0801c4f002940815e0813a2d0008d4801607d4780012080116f12fcb480086e1a9c001e07cc58003608002f53f8ecc82440f62f400140a99cc0280072714005608019c70010a080703dd4c0006808001df55a93080580800175009cc0806613551c00ba08003290159008008644ef0007294547c000c080bcff009ff480d80815bab0000dc80281be4b4005008bb640082080005915da1080024615ac0046024fc0008408000fb08002a5012079007ecb2794006608001a5038d9080202457100036080163900854c803608097b70002d8800608002d70800469014b3d00361c65e0006c054f880028,
  0x42408003e06d10c001c01a2ec005c080057712737c801c0840e910002dc802a08008db00ac20801e080258d088494808a0803325069b1080440329d8011208018a702eaac8294091584047c08aeecb00002c80120370a0002808001df15eaf08044a8baf800040800067028a408008576110003c080006118c47880300860f5f000158805a08002f901369c8016251fe8006c08016af008460802c08088930002c8800a118b0c0038100010d023e1c800602bb08002274436c0032021eb0014208952b100003c802a0800751007db8803e080673f005c9c80040800a490d9764806008001850378e48036032c880002080334100977c800c080119b001d1480122ba54800940800e2112f420804a81c8bc011e08777970001b080ec080bfcf002888823808005e713dce88386080a81d00068c809c080102100274c802a5fef30002a080028d01a5e4801208072ef00062880be0800da300e5bc800c,
  0x802077051d74801235bd70002a08f19c0026161fb0004208044bf0005d48018174674004022adb4009e080009508002c506bc61004008009710025e08038080ce990045108048778060003408009f7397f98804206ab6c02303749fc011a099d6001ce08005150066ec817a080017500e930801e08070a5002eac8274080014b030174802a086d5a30000a8809c08005d58cee60803208049e702cce4802a080063d028348808e06c7a40066195480002608014e300ac54801c04a9ac001203349800180800185046278803c1134300044080107b05ddb88036063b2400222311c800fc08000e5080010d448e01001408081b3001108801c03f4e0004803255002962643c4014a080299b0445f080f6069e6c015637679801721ec0e400440808341005614806001aeac00400cb184005a080201b023bf8811c0c8860003ab0a8c4002a,
  0x532eb4012208002651c71508060081794b0003d0802408003730172e8800a0f32ac000e0abe821000008806009d678000acb1e9400726ac0800014080564b0023688160080164506817881f21f99440042080374900d6508024181938000e05b66400300800e5900221c801608001bb00b940801e24c0b40036080080500676880aa0802d1d027b44802408770c0030080aa8d001eac800608a59000d21e4fdc001008011454561bc80720800ddb05f6888002080068500733c80960806ac90067e8807c081d1850006c08008311ef001aa080127100e7648048088293700008c808a0803aa90009f880462b527c068608074e70044e08064080028d221bf880de080023b080050300b9dd00500ba3c4004e352160000a0987edd00000c80320a52e83000008805e08006bb006d14804e0805a7700fff0803e58f98400128dc43000f00e989000580502e000504396c00016,
  0x8003d147548080ca08cba4002a51c91800da08000c508002f505d3f500be0800067080015b1631b90044080796700022084980801b25005290802e0d7424001206ff30003808178cd0007c08042040894000a042f18001e0800df30141cc8030080b98d00033c80063a6680004a5322ac002212f828006e77666c0034082914d000114809622816800ec08000a3070ee0808a02acac0024b7490c006a146e50001e1bf24c0044b16c440022021708006008008e1005388801e0a37f4001803270c003c36addc0030081599500065480da046b70032a2276d400640811b55003564801a080181d235ae0800a02427c001203dfc8002a1d4ccc00300803ae5000714802008002e70396dc80040fc084001a2cc7b8001c080166f08b0808002080555100163c80b8a832f4000c0802a0108bfec80842f40b4021c,
  0x247bc4009a080038b008970804a02035400a098b38c00f6137850024c0800d8710c51880200827ba700038880ae848e34001011eddc008a03fe28001e0d12d4006201ac98000c08316a90001d0802e08006df00a4ac805c08005271de9e481020aaf5c3000008807cd91f400140093dc000160806f9d01ca7c800608002ab00b6588026080940900ff4c802e080094306f1e0829c02bd3800120804a5703990480120381e000660a328c001808006d9003ab481181084bc0050048aac005e304848002c36c8800034080285b000b88807414f5f0001e081762f002abc80b8588a74006c08009c7021dbc804808001f708006fb009175004e07a28000260809d3d0038a480544194ec000a3651d8002608026b308ce6c808e0801505019590801802c8e0002a4e46d400320803b8100098880640801a05005fa080b60f9c6400ba,
  0x812e05000f4880e61b56bc0064028284000e039268025e0dc84c00f608bfb3300005082aa086bef10000fc801208059e90071e880080801de100a798800c08ee2c10000508034762b88001a08001b106e11c802a0802149003f2080340805135014e08808408037a30741f0803208293410007fc80b8c0d9a4002a081fed100007882a2080017b3cf304806001b5bc004086ffac019e08013d90020b8802408003a90d86008008080763f0004f0801614a3cc001e08002a1008118801a08009350440d48058031eb401260800dab0a04588110ab9338000657fb5c000ad16f28003608106af00087c80081dae24000c08007b50071b48054023fec002893cb1c002c083782300011c82dc0832acb00020c80be1e9900002c42cc68004208a8dc300007c80641f14b400ae080003d08000596c6001011c08006bb2f6d5880940815ae7001860803008328550000c080020803c53002a44803c,
  0x8435800821760ac003c080553d023304800c095556100000c8032338b10003a0806f3d01a24480080802c2300085c807808005ad8f77948052080032b03c19880060a9245700000c80023f2de8002206a08c001a0800d4f0212508040089eced0000308024718338000802099800886cfa6802580800d0300e7a8801808004ff875a488104080003d0c33408048025210000c081bb59001c888006082417300028c808808144850003cc81bc0800949024564832608023510117b88094084408f000210806e0246d40012084eea1000050807808004bd03c6e0801808009e3001cd0800602b534007860f6bc006c08246f700034480be08011810031e0809004b3000006147e1c0066024b5801440802beb0026a08114080069d69ff788002080564d0009bc803a1800005080015d38c701404a080015b00d4fc8004082dad30005048048030da40032080052f3029b0808208002230502bc806802dde4000a,
  0x801b4106dbf8803a0801609000b948032080249b029300800c15e4b8004e0566fc000c080ed3d0005a480249bdbec00300bba45d000004800a08001670311b88006b83494005a0942d801260800ed50014f483ea1404d802ee08000350655a480082e4024003c0800a6f19069c800401efcc008c080016120162c801201a090002a0594440024080374900b4a4809a08002692b2ae0803c090e227000018802008018eb001c78800671168c00404436f40038080446f041d34803c1d75a4001e080009d1fa7e880584e9078001a080f87b000d048018080092f2ad87c8022089c3cd00006080323a6dec0048039dac00240800ce3022dbc801208050ed00860080340804c61003a98812208000c1012fac801e23c0f800400343f80012080fa0d0002c4801a080008902ac408036ad3c24004e03ae0800300800b290f0c88813c1571a0045e01e1c401fe,
  0x19bbac00440801ff3000cf4801e0805e070002f0802e080202d0102b4801e0800c77148608803c08195d100018080600621c004e8bc1d3003fa4997ac014c029a2c000c8125c400466fe940000c07f2a8000e2f875c002e080064926f6d0802608001f32bbe44801c08005fb0078b4800208001c98aaaf880063734d4003c081162900020c80340800773003174803621b6100008080025f1d03c0801e08d9bfb00001c803a0802ac50ba450800e08135b3002a7c801008018ad006f54800208019a300f010801c08012471aa018800810d60800060801223034b4c80d0080017501026c80020ba238002e2f484c03840807aed00dd7c81f44ac5cc00840800d3d051aac801e51dec8000a0a71e4004223dc90002a08006df036eac803e089a517000020803a0800aed002db480b6080002f075680801008004e100fae0803e04c3c401360801ad7004b7881b8087ef830000288018,
  0x1090240108080046304de9480b8483ad404ac08135070005fc80fc04351c00ac08118c7001a64806608000c50440b8801e8d512400183ceae4000c08000bf3bc7fc801e08001fd087348804a08002650065ec801e082f6db00006880540801f7b000fe0804c0800a8b023e98803cba93300038afd66000040474a80006257484001e083dc790000f0803008078d3002e5081567761cc002006eb1c0088082b2010002dc802c3031f4003008306a90008d4802a08001cf0116388052080074b0046ec82d608000df03bad8840a05f09c002e080095551e028802c300950002841ee00005608007d31286448040080eb0700072c80800312bc0046080001d08000950d4bf9009e1ce4f4006c08000f10173fc802a08035bf0004608022080201b00984c804408024bb006cbc800c07d0ec002e0724200014054128004e0818eab0001fc80220229680014b52b90008e,
  0x156378005a3ffffc01440800f29114b7c82ee18cd8000800800b23001880804c0800e2702d85880d2080427d00045c803e08000df08000e3019bb9400c0800dc91e2ab08076417d14000c0800fa30746c48060538b54001a081f55f000cc88090087808001003e1a800380fd4f800047ddf00000801d030002e93072c00e60721b801121556ac027c2ba574002c36c584006607e938007e38884401920803fe9000e98836408002e730b2e0801e01d394000e025e28000a02f13c001408370d5000184805811fed4000c0800665155ba481fa290bd0002208008e12e5474800890d6b4001c080044303780c80140801639001b1c807c08000e5080018d019405409e0800a6f4aa868805203120c00240800371021ad4808a08024d9001ea88038babd08001c5eeb40002608002690b96cc800a31cc200020080004f036da0802a,
  0x75b8ac000a0800ac101fa70802408009f7022a88802a08302db000054803e08004450266a8806a2bc71c003606b86800aa042704001208002a50091c081ea08000c504bdec851208000b501e6b880960820bf1000c1c8054059bcc006408004550e15ac80ba0c37f8000c1956600048080060700531080181c8de00048080177b2717d080720803383009dec800e0850b5b0000d0806a03f5040068080d40f0003c48024080715f009e2c80e208121d9001c20803608055e7007b54801808063ef022a1c800c080388f0015cc8026080035f04a8a0802808002330814b0803e080139f011f6c800a08060d9001a4080020b3054005237b3a8001a0800eb12c2f54801212e2c0009a04d43c001a6e9eb8005208008ef005514802c080c205000134800412183c001808000f101e93c8030589bfc00320802ccb0099208034a6a4a800bc039800028e02d914001c14ab1c008a,
  0x8006d90032c0809a01a3ac001e10af10000208024dd000dfc800a080014b348348800c081842b00102080380f42d0004c0800853004d8880d208036cd0024e48030080322900089480564991a8001e08000c55a668c8088082def30001d4808608418090000b0804008001670119d0801e0509dc00600800eb701c46482b40805e27017da482d4081003f00039c801807e96c015ea3f3880046081c8530007ec807401e5bc007201f240000409d248002408013af312990802a86e23c005a08006cd01beb8807a0589cc002e83e4e8007a24a874001608a37d10000d880660800dd300a7ac80125fbb1800500800355015ea8801e02131c00480806f850004f4807c10000530d1d3c80329fd7c0013c083d1802fc843a10013637596c00741c24b4004c08267770003fc8048080015101116c800c08006b9b85054800e0802335013d6080667626040018,
  0x8004550237e88064080047f5c3fd0800c034d280014080074f014c30801808011f50047c08030080017b03ed20801c2b8798006c0848ccb000330803c080249b0008b8802a08002811c17cc8008281b2400d8099f7c005e0805dad00f6a8802008007eb046f28807cd9a3d0008a089e26d0000cc833e4979c0002a3fcd6c0564091a740054080336b0029e4802e0800107c8a7e08018080008907f3b08054080094900c9788012080017576e3b48078080c10300099c805a11f580001804b63000428bd6ac0002080049308004bd0078e9006009fb94d0000088016080e003001b6c80140801aff00ebdc803049ec14000c02420c00340dab14003c1fe60c00505e96cc00464584f000560a068400167be328001237b18c00a2085af2b0002d0809808d886b000040815c030bd80076081bcb3000b9480360806f9b00bd3080080fe1a006240815767002438800c,
  0x4865c005e080044915a0c8804a570dac00225abe8000080815faf0005f080780805189009380804e08029e9005fcc801808de65b0000348016080799100db78806c0800355b5d9d0809234affc029e080074bad4c9081260800e17001adc80080802851001f7c80be0805ae500acf88072082bdd7000054822207b750002006493000e80806be1000e4080240801ec5010518824c08002570208e0800e02721400a8736fcc0018080a5a9004094803a08002bdb2b570801a01a44400360868575000070807e080576d002a8c80c0081482b002ddc8004264f54004a080156b0016288042080050914717c800608008c3ddabf88004082461d00030080240807ebb007f08802c084ecd300026080220243fc0090023ed40038438344038a0801b310019888312080023903eb848022d0929000140a42eeb000008804608349af00008480ba0801db7048dc8804812d7b80014975e30008408092c30112788018,
  0x145d2c00341cbd5c00120800727003e288006080e0f9000174802c0803a27002cbc8006080a8d700d718800c0aefb0016c08003b308029880241fd970002c3978e8002e080597b00065480621fa7f80034080001d11193080440801b2f13bc38800c059bf0004008018b30167d080064ed374006608000978c29c8800c0612c00008082a3350003b0800c083ce590001e8803a055efc000808003cb076e9480180802185001bf4806408221db00066c8006c26730015c0800f4f0028f8801e16860c01b00878f110000b4806c08008f90022bc85dc0804ccd02451c80b6054c400090a658e00018054d90005a084daef0002ec800415a9d4006c080002f1b9b1c800e0801e1700124080180c1310000c0d1a88003a06bfdc010a02c71000460800ed506fef480081c5e5c001e8b70080066080a4e10003048028084f26700024c806c08006410035f48008,
  0x80038f2efe2c802208012c10c9420802403a39801c408033fd03f070809a0800617013f4482120800599338348820807c3c80026080a42700374c801e0808a350005208048080048105ff30808a08027e30017cc8172080139d012ac8802608042dd0019b4806408001910ef84480980801c3d000c5c804c43e7a4002a3c589800960800fd1419a9c803c1d982c0050080251304225c8058082d3dd0007a4801a03e0c0001008006df0247208018d3b9f0008c075088000a083aa9b0000e4804a5eb610013c081a0a1001128813419d09001f097aa30007e047124001a0801271099ac0800a8740ec0072100008b053dd8806008010e7029748800e08015bb0021a4807832665c0030080064d0029448076198b10002a059bbc000202d0f80036b09204000c2f0abc00280957cc00080802a9d00187c80a009f94e900000c80aa08001b18158a085886eb79001b6,
  0x7c62d8005008807800640804639000fc08044065b58000408001cd285c90801e08008f57363a480623dff70006c06bcd8006618b9fc004c28d3ac005608004c1008008809c08002bd009b50812c08004bd07983884fe2e8dcc018a080ddbf001e1880608fb278004a03d4fc001c0800035080009d058495000c1b76a4001208006a10094208026084153d0004f48010080017b73382480120801afb1046d080c64651a4001808052eb005cf48152082b8dd0004f080307b18d0001e042e14002a34d1800024491318000c0800257114d60800a08000ef4211348018088b2400620800b4710d9d8804c679c8001b20450a402880800c890014b4828224b4e8001c0801445006db080e6030764008239d50002a22e73d4000a0b17c8001408091f1001480800a69acec000e060710002e082b4b900006c8060080cae50005dc8008,
  0x293c28003208064a3007a8c816e0801709000b98811808290990000a881163470fc00060801ca51826908046080017b04569c8072080217d024f6080960cd644001e028bd8000608013df044cac803801fbc4005a5f357804f0080018d026da880b6080068500391c80280805d6d005c9480260800dd506ce20808e08019ed00a884800e0f90980018049fd8004c0688e000062c6f640048514c740002affc00009c0800a1f0138f8806408185f9001e0080aa0803445003d5480de0907f9f000010801005517001080800a6f08f94080600803dab000c00800e08003a1080069d004a85004e08000253844d8803a080030501a97c8474bcb554015608005d133b940800208011f500397c80160803023033330804a080c31100340480c4080e7d700483c80325c4070001e081caf90004fc800a105e4000500806053000a60801e0673ac00120804813045bc081062345ac00148f711c00b2,
  0x80009507daf080f268a6ac0066080bbc9002860802e080006d080029504ea5d009e08c099b0000888018080008955e6b88030080577d001478800c0a1aa0002a214084006a18bb68028a082c057000b2c82140800557014d248048087dec0006036060000c08006df035fb880c808004d51a37e88034080088302b2308050080009508002570aadd10244a222f801e80ab4603000008801608056ff01f7dc801a08009f5b131b8800c0800f950111e0801c0802a9d0037c880905c0cb800141cd96000060803fad001e8c8036022078002201d034006008012b34396d48030103e2400022d61c0004c08067ab007e1880140800c3112d18081ce080d2a3003f4c825609c978004a08008cb145784801c092deb500002480203b132c0058025af400320802fab00e6d88058028c08000c08006850ae7b0804808003710da1c0802c0800167071128801608082250137f480300eee84003e080016f4361608094,
  0x804253005190804e080028100cec4801a97b56002e8080247901873080061aff5c00a66a3c6800f008001f300c3788014262a50011808001eb8f77808018080079f002c70801a03c17c0034083b7bf00039c806608000c5022a58800e080179521c5cc80160801433004920803c08008532cdaf8808a3f0ccc0038080cbb30021948018080986f002ca48018080d74d0015d4805829807401acafc93c02d00318c400549789640010080771b00057c804a36e540003a3df374036092319c00c208184f90001d880221f8654002408010a3072f3c811a025f08000c02ea10001203ed3c006e9a015000040800133016368802608011a704138c801c080034704fe0c800c14b5fc003c09ae09d00000c800249e5900060080094f08e670803419cf9800da028b2c021c081173700215c80ac09eae4000207fa60005e03261c002a,
  0x80045d00446c802e088a14f0000a8808008105250009f880c00802875012d2880a0080dbc700094880a4080148d01a8d0800408098b10010f8801e08012311524848032085277500003880e42b55c00070080040f008fa08132cd97ac001e080020b0fe340803e08057610004c480160800dc90746b8804408039ef02d9b08090080003b080028d04967100041a31d8001e0804111005d54854c087ce8b00002482c420c0dc005c414b5c001008000b501f464800208009eb02c1d08058081aef100078080080297b00036083db3700031c809c0c2f0c000c08001c10f2a1c8004082fb19000114803c080241903d1f480bc40b4e4004e20d320000c08146690003f880062581340034081c1b700047480620f211000060802d3b006c7c80285186f40014032684001ea62af0000a08d8640036121e3000840800f43014d48802a08008ad001f44804e0803341004998800202b4740460080021d017cf48012,
  0x8003370805308036086654500007c807039033c0066047508001e081326700015c804805f664006e3823f0029e080206900609c803208007510b8310804c08000a708000c52126b900a2084b0a700033c8462080c8ed000570805685c924014203d080015008004eb00d9e0801ab97a2400285ef6a400060802af10249f080020802777000ca4800608014b10d76c080180972d7d0000108006081a16d0003c48024191da4004e08011fb01102080460802a83006564801208016af0078f0807a0806f9d000284802a080155f06cc9880c6080413300655c81183dc3ec0020080010d6204a480060801307010ea0805a21e6fc000a081f585000348810e01f19400de0800b9b01c0808186099d44009e034be8016608008f500230481aa0801d41027a688068286d080084080051b81bb4080c0022cc001380800679004450803a080624b000f0c8008147cec0040032a6c00d8795cfc0044,
  0x271440050188dbc004016878c00180802359002e74802a08054eb001878819a081172f000bd482e82dec7401f808058a90004e480161639c8001a13f72c00340814515000e1c806208001af0c8398801c08171410018f08072091c8c013e080489b004fb0801446b0b800b808011450862c880180804c0d0106c8801a0804d51000e548018dcf79c000a08012bf020250802008019db07247080160804b850096fc80081ce2ec004808098830035b480420352c00130789d2000bc2e385805a406246000fe03287c008e08007b50062e880260801f670098cc8018531c44001e081c493000130802470cb88000c080788b0115308016244e3c000608001af008cb881a60d997c0016a2b040000601aa0c0014361fac006413fe6c003e080011b0800137061fa9001209190b700004480220534600026080f2a700017c80040806b89000e7c806e,
  0x70a8000461fe8ac00440801e6d06236c8004080145900264c804401db3c000a084da7d0001688090db2f5800260800d7923653c80240f9334007c0823a4001e0800fbb2254e080487347f0004a1f477c0118082a3fd000c5484bc084273300003c810823b974001a0804d330018108018203560003a29295c0014080041901aad4804608f73df00001880326a8e2c001e08ce29f000038804203dec400c0080556700222481fc3f7e84003e3e9360000c0fef78000a08007eb91b06c80140808ab3002e3c8034080024154363c800810288c004c098410900000c80020800c73022ee880de081c50b00013c80e4467684008a802ba001380803bcb001310805e04db4401b2080079d01e530814e773e5c00060761b80068080031d301048801c08003370131a0802c7dbc28002208001a300faec805a0800eb10036f08038069260000a,
  0x2a751c014832817c03cc04668c00ea035f28001a080430f002ee4807e0801025078b68800a08003df029874806802a5ec002e080bc41000258803c628a40001461a82800220834c730007ec8014080279b03563c802808001bb08003d101662d000e0802309043f40801e0803a1f0012148034080062b44e65c803e3003a000a8057fd0000a098634002002e1d4003008004c109716c807267713801b4080019901a6d080800804b6d006550814e15c77401d65cc5b8016e0803e09033ae480400bbaf4000c069bdc00260800b51308938808a0800851af16bc805402f264004e2ccf5002e20955d6d000014803608524ad0001c0802801a790004ed62e4c00246ab414001e0801549003d508054064ff8003c048bd0002a084049b00009c806e0801c55035c8080a605229c01d00daf14019002a354008c14bea4016e,
  0x6ad640024048f6c004e07b558001e0800a93002c648020082324b00026c800cad0a44004208005b32d3b5080821156bc0018083c7310000fc808008024190094ac801e080af2b000640801c080095504bdf884380806989002ce881800260b8003237d0ec003008676a3000104805408013f933ae2c80360800eef022fc08018080060702ee1080125ce9dc00040813bbf00039c801208003e5357540803808018a7080090808e089eeb500003c8270b0e04400440800c910061b4805a059ca8006c0eefc00036080a4d50001c4801e081421f001228808a0d2f4400fa08006f785c6b080bc63a268004e12706c002e080254b009ae08018369db00068aeb860002e080017f080026b0821ad00387109b4000608002e707be0880ac080020900d9b08104080032959c55880ac0802f0b01e450824008010790b04f08026c1c034000465ee6c00020800151766bb8809608000e309432480b4,
  0x80009533f080802e080025f04077c800c08007db04b5c4806619e54000380800d2b07f670806c3049780052080004793c09c80500812a5b0027c4800a1f9e6000620802cb30c454c80660295900040b0091000060801639013d1c801e05b608002a175fbc005c6bf01400364205b000168567f4025808003d1426f6c80f0089db4020cb4ca6401f814bb7c031c080607301eb6480120800bdd0071d08014080064106aad8804e03d39c00580807bc70006fc802c0821923000584801008005e719815c8002081ce59001040803c01d7b800820a689c000e0804945004828801c02c430000808005ad0ecc20801c0800df3284928802a5b395c00023cd1f0006c0803b03012818803a42b8440078080079d047f1c801a090ee00054d70428021401bf300012080043faa6c7c8002080517900098880340268800020026440000a,
  0x5a4878004409016dd0000108010080603700333080200800101080020904e07101560bb5b13000004804204ea00001808008f95dcc7080161b56c40012080003d080010f3ab181000c0800257012768805a080669b003c24810808051170137ac805c0800f4f00eca4812608168c5000220805808006ad00d3508014081000700533880ac319ad000122a6fe401b0080bc5d00159c845e0801ae31594908016080014b00e1848062080b657000340804e081e20f00010480041c8b64003210994800049f201000361dd00c0012080003d0817e0811613f2d400704f1064002006997c00160800c7300b6288008080276b00528881d4143c5000360807fed00310c802412127c001802c93c001c080046900492c801a08018fd017c608006028aa4001c029afc00b40801f6701a88c81500800125080035b05dbad05cc0802fcf016124801c08003370337d4800e2d3038001e167b9c003a08052b1005178805c,
  0xb4a72800060f2874002c0868f1b00016c80224af910003c0802fc3004368801e537ffc001238f568000c04c200005001a1a0001227df6c024452a2740350080008919a7dc819602de580074b5720000729909c400220801357056b98801a080156b08fe24801c9abd2c0014080975b00061c801c080045d0800599007d6500cc0802a6b000864800608001915b9c0880260803eef00410c80100c081c000e08005db0e5a2080641bb1a8001a215be4005e094e78001e0444b40002b21498000a0b8bb400120267900042080a85f0073bc80e00802fe7028fcc83e40802033001ab484ea0801c33043fb080123d0464000c34dd240080080268100166c800a2b5480006c0d1a7800ea08002c5080059500ad650020084e433000044800608000c50d4288805a099ece3000014801e0803b39003188800408000430361b08026080016f042c748016,
  0x80b07d002cac80920f8f6000460805a1100051c8254b998dc004ebf11d000340828277000288800e0807e5500344c809a080610f0069188012081e45d000b7c800e081d34b0002d881140806ff10009b080340810259000378803c084c51900003080ce054184030c080116f001fc481c80800bb701fdbc804c55f2e400aa08001d3010720805203228c00442183ec001c084aa400064f2c30000e08a1c0b0000ac802e315a98003205aacc004208000ef4274308076547c44000608008f91af7a8800608045ad003e1c806cb71f8c00740f964401980800f290058c4815c09c2527000014800a01d1f0003003fc90000609b12e900000c804e0abf78000c080166922011081083ee260007a08030a901681481860800dc70b4fa0805e35d51c0050080fd3100025480249667ac00160803821000c9080300800493124cb0804837296000203240e00004,
  0x815c7d0010e880a21f4c0c003018470c0006117278005a1d0da4004c9f7c1400062d834000085a7270000a08008054f0b54814c08013870019dc810e0801877001c48805e080062b00516c819801d0ac00260eb4b0001c09e71800a4080078d7a9050805845ba00002a081a8f700044480386b546c0036080101f036a30801237571c00525bde0801c408d1f69000080804008003b34f080080060801edd008364806c08011c31c197c809209f9565000008830c08d43ab000020804225eebc004e0817c0004c080065b01be58805a0800d4f0032c480780225cc001e0c274800b608019b5000dac800a969b28001e084991300003c804a0803995002b788060080015d00b6a880f0080e6150024b883040809c6700033080a82c1000000e0813d0b00012480a6080d9330006188018033738002408002b3712e608008080232702b810814202952c0084,
  0x408f5000280847a41000480803c08564a30000a8804a01d4a400880800c6d00a65c803658e1f8001408042cb000df0804e080015b16c93480221ba7d0001a08020b90cea04802a192208001c0819d210000f0801808031a9025b00802419b1080054080162517fb50807e08007f701656c83b6089e2670000c880161af97c0074080a53b00dd7482b608d030f00001881560800d557b0f24801a080032909c338800a08025730286a4803c08010c9000ec48050080010f08003d7011fe5006634c6700030080141b0040108016080328d024f9c8012080001d6442e080842d6678000601a1fc002a080188f01fba8800e0802ac50015ec801e50a6a0004008005652269e080680800713017590801eb9d1e40042cebd300054061d48001e03c0f4003a081982b00025881fe022d9404e2047ab8001c08002a1006780800c25bf48004a0bab997000004806c0800edb001a24803a081baaf0004388020,
  0x28b6e8001007d92800180803367082a58803204253c02465ed93800300a9348001e070cb4003c14834c001693c5580024080013703efd080c6040b9c005a0fca50001e0800d2d034e3c80181e342c0024c2778c00324a43e800ac0806c55005460801e027b6400260da3780028082d9370000d88056636acc03120801b37035f98801c08082810053408204226f68021224f01c001082e90c00020b7310002e0801c450027e4802aa1c3400012144b1c00060a3f50008008158c30000b0805201fbcc007e0857ef50002d081d608cbe45000014800a080062b004fb08030086a417000030802008009d901abd080123e774c0088178584001a2bdd880058081254b001008803e33d27c013e0da8000234080031311a53882da0800dd505c0c48020080170f019454801c08001d301b29480ce,
  0x80529d00b57480060808803001c688014592570005404d75800e80806a6700181880cedb5f9c001e071480002208bf5c000808055270003dc80a608025d90016e0807423517800f408012c1026af0824608005db049e6c81c408038ff01a8548114084acb70001248090022b94001201aef0001c1c30c800f20806a8700148c80a008003b90c09cc804aa5e2600018080038b0484d080160803e650139d48030080b1110053c48066080004f181c08801203f8940086820508010c087c30006812b9000040076c80002a0801dc505bfa4801e080009d08005b3023731000e03467c038e0805999000318804208001755fc36480780b958c00f8080f70f001c248040857cc40096080037300b9e8807402ccc000d25f6b04020a08000491f88f880340801b9d000a2080480801a2f010e90801e080654d0068ac801a08027af0416e0802a0812d2500011c80521928e80008,
  0x8700370000248092c767780010085818002a0805cdd0021cc804408029030006f4801c0a50e40014aec6ac00545ffbac02be22c858018c080042d05cc608040081d50d000120808c0844df10003c8801e37244c0024080006103f8a482ac080240b000e0c8198080245f00349c803c1251dc000a036e10007a0827b400220805297004db88018080141b3a5588802409d380001808017f50212d0801e0815ba10018548134082ef330001cc80b8080177701b27c804e0804c21017760808a0801a051de494820a080027703a128804801bd0800362f636400980813e01002b34803002947c009608000a701ad4080180cf770000608022b7015e74800608f0a8003a088e08700006c80ec5d67dc03760357c001fa0803761002b0c8072080d96f000a188010080248503b358802009e108001208002f900fd34801c080055702340c8014d8ba14002ac587300016,
  0x80228501a7c080620804b6500992c809a0800a990b3568812e0804bbb0024c482020804d3300b4d8802a1a5284010e08000670334c8819e039d4400420800f95001d888014080521900041080acd065480024080184322c830800618ffb400864e9b180084080990d00c85080640803805013038800e0807b9b0081f4803a08012710f1b488014566230007e045c340054c804dc000608095bd001a2080060aa83c00d80807a570001f4803c08005b301a37480460800017129c6080200800e8f013fa0804e080148d01741c81440802a2f000de4807e0299000184080094f116bf880142bc0100060080a29b003cd0805e264e4c001809a161f00000c80380800dd3002834805a3e050000d81f0fd00108b83040047a08023a70061ac802e08030d10973b080180a65c0003c080a4d100e688809608000efbcd45c80ba0fa0c8003e08414070001fc800a080044f2ab7d880240800d1f1d0df0805a,
  0x1247e8000cbe401000feb7a1cc0498090f9c700001480160806e45004158804407dd70000a01dd6c005a080069d034a588012092b2b50000248048080d26500021c803c08013df27333c8002080007f0394e88016567b7c004408002e30d23ec80fc08019930061c482c40c5af450000048030080011b4662d480463a29d800120801087114e0480c008007cd0109148026084f7fb0000b8808292508c001e0848caf000048801408054eb002f00806a4e306c0006080159b007260825a0ac82c03c0024424001c027894000e083851b0004b880220800c7307f884803608dde4f0000188044640fa0008a0b095c000402433c004802d414001a22da800034842688000843b59800340849199000060806c08033730084a8806608043e10028d48060080135d00231c802a0801dd70344b8800c01adf00074080017b1a7dd8801e2c2eac009a0850c230001c8815c,
  0x800407736dbc815c08032e900668c83709aeb340038080ab73000464801e082e6b1000128800c08009070029e0800a08007c9036b648008080147100297480220803455000a38807ebef6440038027904000a081351d0004c8801e083f191000114806e0800503031760801ea0abc40042080078d00bc20801808015490057b080107c83f0013808001a515f8a0811a0509940374120dc400240800c9102d11c80a005343c004e08003b305c5e08044080199901704880e40877b630000d0847a0aa4a4003a08000c50337c8802401aa600014080a18d000298802a080b281000d848018080060d04e2a4801c3766a40012058188004e0e0124001808024bb0008948038a351e40018080e84001e092b68900001080760ba93c002a02caf000661d826c00128bbe40004408badc7000028828e0802e3f003be480460802e070aa010801208000e9521e5c801e0800f674358708024,
  0x8082b50004cc805408084f70018148058389d84006c99c15c006008054f70062c480a8080050b04a0dc803c0878dc00061df8b00066080045d9a851c800e080444500dcb8824c08003715404d080a00800b119d3c50820adc962c036c0abc8400020800a3d008140808808021af00f630807e06d35c001a080cf0b0011808018184310004019b6f0001e2af8940074069a24004e21193000100800727003bd0802a080008b17055c802a080026500a7e880443db940002a02f11c00240651d4008204f32001743398e800900800c2f0111a8806e0893c7d000074802463c5a40078080010702d49c8046080017508001f30423d900d4090610006c08010793e89d8815401ea5000d40664a8001008047710024d88014091220003c08067850003f880fa080b819004e6c8144070a4c001288948800140a7c60001c080028d0709f88056,
  0x213cd4002808024790c2e5c80d20e55d80020035af800d2061a8c002e08000b35e5648803ca20090003808006c50c8080838a0806899004fc48154080677900209481e21da700001608774f10000e48006062ef800480802ae300bad8801e099dc0300000c808a080016f080033500fe8900140800bc303cdc080aed2d24400360b82c8001808495970002c880100808ac100094880480800305337cc8809602367c000e1e70f0000408003730e899880e608a01210000a4809a0903feb0000188026080cc0d0021d4803a23d7380006080184927b37c8104080024b0800259029fd501ae022e78006e7212dc02ee027b2003420813c43003544801e08427630001a0801e690614000608018fd0efac8805408001b1014030803cafd2a800226fb25c000602cc88005a17d8040036080092b0031f880121d5e0c003c0a0884001802df6c00360c93f0006e,
  0x833f400240800313290184806e080005313f8b88022080ca9f0005c4836008001c908267484fe11794800860816b7d00040480ba0800b11002f0880181117b8000a080082707239c804e08694c10001f880020802f51002294800a1065c000322da094004e212240001e082929700005c80166172c8000808033fd006488802a080c179000274804c21f96c003e06d96000ba0ebb8c00040812adf002b14805008004bd61b154804c0207b4000e0235d00016080033533432c804208016e5013560801e0800611afd64c800208024a100422080162404a400aa080148d04ca20800408011ef01cb78803c0800dc9008a60807e0803979000e3480140499b401ea1168080272080013332b66c800c080658d0004fc803428d154002608002e30056988094041eb0000e027374000608077350025a880cc08001f700f6d0804c0802077001e788012080a4e100054c8042054b70001a,
  0x8004eb875bd0802803e88000262e8cf4000408007db04065c80060800a7f0349e08008080249b002cf08016081b2110000b480862098580004080028300fcf0805c043dc800780801aa70089f8803a0afd04003c082b085000d1484461dda90001c0800f7f4928e8804e080da5f000c24801e0800ac10046208002080004f0c1cb4802a4cf558001608011a708d3fc801a082027b0000c8805407f0400024297e08004613af4c005008001f700bedc803647b4600058087af39000030801a0e794c00ae2fb0a001060802903003f2480ce080395b01880880ca080062f00a434832c08004a301eb5c82100807af5000efc800a0800eed05ec0881ce1cf65c00080814bb100159480420800e2f11a9c88048081c0910002a8800a0800a811ae014808a3ac3b0003206c6ac002808010b13f395480200800a97092a2c802a18f1a80034080010105c4c0803c3826680026080105106e8dc8010,
  0x90fdff000048818008b31b300001880e401ec30001801ee40002c08003011489d8804005731800120800ce58fd0cc809e0800061080007f40c5e9001e0800a9f005254804683de40007e13131c0576080467f0059e88030080ee810001688008118c7800420817a010010ac8012080a693000c4080060805f2700203c80220703b0002008001850429b0803a31319400080805c4b0096dc805a0801da5008278800c080bc5d005420801e081ae9d000acc806c080011939ec8480c00340fc0214093d69f00000c804a0800d810616d0802810a64000aa083346300052480c404bbc4001a080031d2ef8108054029398027c4799b002aa08043e700063c8050085c7c70000f4802e080ecad0024c0806601b8dc00260801eef03222880640332a0001e0800a315cd1bc80061ac328006c115d400006117ec4005c080258d0580ac80cabea8c8041c1a44d0000a08006f102a1148026,
  0x53444002ac72cc8014a08017f5000e4480160803fdd0127f880060834bfd0005648062080782500e7988024080019906f0b08064080177b10ac2883b408001518718008186085114300006c816e0301f800900805c29002928811a0800e8f17ce8c8056623ab800220800c6d05a7ec8044082cc4100083c804e080064d0b045080180801319003b8080280f39f0000608002939baa1480320df340007297399c003c0addc400ae0d11f800160f7cec000808004ff08005cb002da500480a6e64000c0801837002bc480a82d47cc002a081dd5b00008080120623a400720281f80006080a1750005b48264080907300d144800a0805f9500075082223237fc01f40800d7900209c804801dc54001206cc1000420806943000d3c800a22b678002c0421c0002a0460b4004808061c900c4fc801c080144d031bb480121a688000480800065080016f23f9110050080189d020cb0810c,
  0x80004f49c07480304c99d4006e0800b57627d5882400819a27000098828c08004630df11080da08000df08001fd01c75d007204e5c800280804d81015e58802408321550000608020078e60003c080025f00c23880040d3da000120801d95000ad48030a203b4009809cc9400464d9160009808007138d61d0801808013873bba8081543192a800a40337100010080021d01593080680947b5300002080580802da9000c3080a208005036ea6e4812008046df000a14803c0800e9b52c254804409665c023e080f193000e70839008003350080d0803c0800be900b8f8800608008f909d2248008545c24000c0808ad700042480c0080042502718480760807f630007088030080099b25ccc8801a765b8400062427c8001e354ddc00960801af300d4308012195544001e0804613002dd0811408019a31c4de880600801fa5085c788064080c211002b20800c14869800380857b8100026880ca54ae840014,
  0x8005c9027ce480bc080877f0017fc80540c3e2c0006782da0007808003a101207080ae0d510400767720f80024080080f017a6080b098dd00001c08003350591d880200807187000308801821a808000a16a9dc0060080e2030027b4800e396298016c508a10002638c674007208011a10377608010080169722254080c25704dc00066c589000280805fe70009608062082774b00005c8028073b9c00ae08c4439000030801aaf8a7c00480800fa117733480521f2fa800440893000532284c7c001e08005579ecbe0808c087d93900002880ee0800f7f0127bc805009260b900001c802808007c9002f34800c09320fb00003c8066080890b00256880561460b40106080887b0001e0803e0812f83002a3480c408003df01b444803808087470006dc810c63eae4001408001cf04e2bc801e023e70006008004c791dbf08036abd58c001c1000035a0b4148054,
  0x80a43b00193c801633d968009808003352a03f8809a62bbe4005408008f58d45cc803e08004a306e540805a03ed74000408012793358d48054092be2d00000c80bc01bb5c00fa08001bb0da430804e080232f000bac8072080118d006ab081b80800b891cdc00806408001e792b72883c2082ef3f00007c80900804a8f00c614801e080151700cfb880420800a570b24fc8010080004922b3fc802aa9d0a0003e38717c00222eab2000069a3344003005d1d4003008005a7268374808c156fbc00789cac34006608004c10a2500802e081adc70001d48096080014b0a91b880b41cc35000d40803f7d014938827a1c6464001808080bd007c5c80d80800f29077cc4808628f1d80028097a9b300001880020846efd00008c806c0daaa400640441fc0020080082305d034804e07b96800243d555000361f2194001e0800e5d015e08802a0807bc7001aa4802a036820000a,
  0x804c4b0026008042226a8c008e08002933e90a0807a03f524011e08000df69c7b0804e08074dd000ad4823008012df2103bc820808b19cb000024800e85ede80048783848001e0f0fc400be08002411245c081320801c2700756c805c427a2400b23be5c00012080020b020c64804a1000053282e988064080e3690009c08002080238301849c802808349d3000144802c438f5c00a6da4e28010a08029e30bbc4c81268fbc8800060f9704005e0801da510c920806e08277eb000fac80100800761bd4e6c8090171c9c0018081593b000a2c817c0800b6f03efb481ec08005d18303ec803a11bb9002840817945001418803408008ad03daa08032080068300438480904f99c4006608032ad0009b0804008024b50122d08072082c74002a08001b7058cc8800e09aaa7b00001c801c080071f0533dc80480805cf90298bc802608000894c224880ac0236100012417f3c00a89d902c0014,
  0x8f488800440396d0002a08dcc0100002c8046080871d000570806e313d6c000a0802ff900216080447421f8002401e070004c637908000605517c001e0803541000ff080d41df798002a08e52c00a89a807c0070080011b017b44801a08000490800095783611001641c15400b4080222500170480660800fef05bf5082522e79c4004208001e70336188032402e0c007e08005155a183880460805c2f012ffc804a6e514805920800c73004f74805a135330000c0800da311551880440802e3f0059b0805e04cd1c0006080152900d188802c0800c2f004c30804cacdb68003e1056c40012173608003009d0833000008805401f210003c080078b7fdc188028093888006236e854003029ad0c00180807edf00031480a60801ebb0055f8800208001cd0501f4800a72a290001202f9ac000c0803fbf0022748002049a500138,
  0x7e224019608014e70691688008c06308000408005ab01bd20801e8cf9dc0042080030500bfa080020805ae500c904801c081c2670000e4800e080010d080033b030b19009c1712f0000a080af4f00024c80540443ac006c0800295079c5c804e027d20034a24eb0402500d424400c80801ba700bb24802e05598000ce4dfd3400105f535c0032080606b0051e08094080607300a6c8800c08e9e000720641dc00e024bb1c005a83c5d800100800f43008178804a08019cf000a3480281eb19c0006180000da8f7f880140800fad06355080a62b77e4004a8a1f3001080816a0b0003a0809c08010fd001a08817a9e44fc003a180000b5cd00080364a8824003608003f50c4548801ec4c61400540e4e34003008129470038f4817038ebbc001831141400580801b3b1409c4803e0889e2b000098831c0800a850035d08278080001f0800139bd35810004,
  0x82a03d00078c80f219c1f0006408317801e8081f891000158810c33dce0027e04934c003603f0c8009c080093501a080800417fb080024d3deb000360804417000cfc801e093d68005c3511d000305fb9700030817bd000480839709000080802e1afae400140814f450019cc808e0800e1703d0e080440439580046080298700393c80600a194c0060100b6c020a0804be302ec08842617dabc002c080152b0014fc80640529d4002c0842c6d00004c806a08002ef04d4608098041f500028081b3d9001fe080d24a33dc0068092fec001e08032e9076e108022bb95b4003c784a34000e220c88003a0801ec500837c80aa080005308001cd1e9bf100761b5244000e0804f870009588078019e28003042c818008e41c0640002aff7d802802099e801463b57a401b002e5d40084,
  0x800287032034812801e5440220039e9400500868fa7000034802e08019b10032e8800208007cf005dd4801c102f9c009c09aac0b00000c8272080321703fbb081260801fa500212c800a481050003c0805bf100235880240801307005370800e03cbb4006414ceec00300802f4b06f1d48050518c840046080008903456080020c72afb0000048018437b0c00062d5560029a4c80ec013610680001e0082e6250003c0805cc1cfa8001c297930001265264400420405780030080092346f96881100b2be800e20c02c401b6023328000c08007370a4e20806c0866c4d00004880140800251a981a0801e10d8ac00fa055a70000c08000c709eef88014086290004e32929c003c88d174007e080a10f0002e0801c080009708001c1059bf9006e080badd000f74800ca1dcd400ba080031302e040803404a5c800560790e4007c,
  0x805e07009308805408003b3039190807e714224000a134e8000022671ac0052080187d000a08801a188a44001c080c6cd0018b480181f8234003c09757fb000024802604df08002a0800199197aa480281fd8d400300293c40156082c98100013880320826a970002248006080042d6345f8803c0418a000d80be010012abc6d3c023c2922f4005816a4240024c6498c00060800d4f09e5e0801827a590009c0803c1f0009188038317e78001e31a54c001e44c5f000400cd53001d03d3930001801aec001420805deb004374814a0802a2f00d2488126af2ce400360221100030080005308003cb0af5f1006831f7c00078080046900671080b22608bc0006080002b16bd2080b608023a701dfec801e3c5fc8000c143aa0002808003b9005f10816801bd80005c080038b2b35f880181622f80022,
  0x806b0500226081c00800e8f0019e080ea0278ac022e02139000d40203f8009c371d50001e080128f01933c80160802e790037c880300b3b38003634d3c400980d37b400b801eabc00d8026b1400d21b5b08002c0a18c7d000010803c1dccc8007c08062950017a080262ea6e4005a0800a97010ea0800c0802773001228802a080042d008b3c80a8088553d000134808803098400cc08010bb5155bc80d8080a6d50012cc84bc58ca64008001bab4002208003970a1190805a02814c00420802831001c38800c138e40002c1e4f4800120806661005174800c080035b011adc803a085967100019880023c04cc00060edc88005a0801c73002f6c8018033ac40006080563300188880400866a690001f8804a5b4f7400a608021b300262880563ec6b400a23a790800c4080023b43cda082fa0800c0b06147c851208037f70005088048,
  0x2f588800240801f390bf290808a039cdc003c06254c001608003ad00b44880c608021490016ec834a04dc0803760800b4706cda4800e0801b7f0044f0800a0805f7b000594801e2b94a0007808090730008108006916554000e0808dc50013a880040315c0003e080c61300035c8030081016b00092c80de0803f0d0004d88012081a93f00124c80220807d8f001ec080200d5b00006a11405400123a708801920802419013434807a084effb0001d08024086fd87000038802a071a5c002208067850165f0800602b58400440804a0300217c805e24ffc001a0a9dd8000a608018ad00303c813e55e1f800b06147380244089ff73000030813a080181d0c31b480dcc711fc0014082cbf90001b4805a1397d800700803605044c588008035d8800b208002e72f01fc8036196008003c080035fdaded0809e08255a9000094803008032ed003d04807235a13000d8,
  0x826941000078801207f944000c040254005a1107d8002a082570f00027c86c2080d199002980802e080742d0118ec808c0802b99009e8c806a080188500268880380800061080028d118079001605244c000c08032c900dbcc806c0802b3d001d1c801a055b28000a4e0eac005c08028bb08f854803c083b7d700049c80401a7ec400120587d000c8080027700d1008046080014b0e26a4802a080741b00a260803808004190951508036036e140024080ec4d00085c80300722ec000c03de8c007c080d17d000a2c80c80813cb500140c802202d588005c0805449000500818a0803ed700075c8194080d355001bec81f638bd2800208fedd802ec496740000e20959400300239a40034c0ec64006e14ef000012241c6c00640800053080091d0362c5005646d8e8004656b974000608002a50f693080800800e0900b0508046288edc01aa0800f532ad830808c,
  0x58e4800a2080013735505c837209bc70025808007090067e081f20793ec0050080177b07aa1c800c1e92fc000c08e219f00004c804695a4e0004a0800a499cbf14800c0800125080024b049cb50018094518700002c807203abe00078082044d0002908034080006d066cd880720801b2500933c800e08296dd000cc8801e0749bc0084080083f0097cc80220803c5301938080e6080178d004604801c08048a1000f0c807a0803bc300191880240800ae79bd34081720800d550eefd481e808153a70003bc837c0800029080004f1334f5006e6a22780022080097724b73c80080801f850259fc8012080bd35000640801c4326d8006e37859c0006080560006008004cd02e720801c080132d00b23880726310a4001a0a59500010083410f0001b080e60cee4c00c608008e10055188012094525900001480c0080051b0229c4811808000df3fe55c802a3a3cb0001880b5c0003808086170002f0804e080145900fcd48076,
  0x8000430997c88032081b98f00008c8004097486300000c803276241800061acffc00163b55f00020c9ca3000900925fad000010808208042dd02d114800608000f100efa080080655300048083648d0002c080123454e4001e080266f001ee08046080048b018b9480b608089390006f8805e026e74000c08007d3656814800e71a2d80022088aac0050142b7c001e04f9d8008812ca9800540800617005b208032080481d005b8480060800d550020f08706080f06700045c801a0800d85056bf0802e080fdf3000264800605de58001e028e9c002c0c81655000004808208039ef01b570801a080554f000adc8016080156b00f7508032cd5ebc000c2a7ef4008a0312800016082a947000084801e08003c7276a088054080179f01f2f0800c08001250f7b488002082e30300012480ba08007cf0f0fe0809001b4c0004e0800623027f4c800a0800c610040b0801e0801615000f3c804e,
  0x8009a3001e108094080169f003408800e08497ad000344801c0425c402ae0810ab70001a8800408073e700eaf080660576b40008041d8c0010248004001403e63c001801dc840010080366b01a2a48024080b6e3008f4c804e0d2798000c4be280005408005930042d8802c080044f01ac8080ee0938a7900003c84680800167080041b00c1ed001484809c002e080142f0089708024082004d00007880260802c810148e48006567df0001808005ad00f580800c08000fb08002f9012cc9003c0803ebd00f050800c09b9780096080085303593c80062e1fe00370080e08f005040818602e49400380da404003a5ec1700012080006d1401cc803ed0bb90005a08029f3003bfc802a08475bb0001a8801879eb78004c0800c6d005220801249b7bc00309b049c00c0bdc60c00120f34f800f813e6680024080d28b00430080d0117d2000320a63940652,
  0x8215d10001a4802a080008b03118880069af97400320804cf30032f8806608004091f91cc810210550800840ff050001c034398002448aa70001e080016103c41480d808112f90008ac802a0b0bb00050232ed0002e080004308000e3abcdbd0494080143302176480360805c7500aa20803a0458040044080107b032a8c80220800089021d20801e26c04c004e23fbc8003c17d3900078a727a0001408394801683e5a68001c08009a9015bd0800e18871c001c11ec2c001a0814261002d5880900234c801c8080a625000e6880c008007c96224d880520800e5706051c8006385788011a08a69850000b48008356aa4004c20d48c001e0800bcf0d6ad0801e601eb4004e080004708001c1064159003e082a4c100064c80cc19a00c0460080118d001e5480140800edb00394c800a080135d001cf88072080224f000e1c806208033a3035de080340803d210013c88014,
  0x81d4910005ec800a082050f000f30808a31cfd4002608001c90115d080720d4e3400040800a8100f3e480200802c390204a48022080001f17d4e0803c08022f7006c78807808094970005e8810e23ed4c001a141928003a14dd4400782434a401b801c57402f208001193e6a308008080183701c5208018070c90005417c4c8002408345250001c080301a8ae00042080134302f77c80f002575402460802273047b30801608013f900171c800608001f301b2588048080055102adc8801808000ef02d1f88032502cdc0036274a38020408002950f18e080125b0b3400280803f8b002ab4800c04425c001235f6d0003e08009eb1b18ec805e09e658004a0802afb003404807008111d3000eac815872f01404080800577008c8c80221a3dc000ec08005c900458880281224d800200802db3052e3880b4c8e3f000280802cef004b60806037da60002a,
  0x802a2f06a4dc806c080060d1b0b1c800c2083d400900801b91000e04801a08000ad48ed388018087b4db0000988004091da00054080006d04a868801a084d2c100004c813c26accc0030088ca1d00002480de21f150020c0803161058f18861c0813d2f00336080322c77f400280556ec00240800af3313f5c80020801acf00a1e0801c080010701c6c880560896f3d00010c8028080f02f000ccc80063b89e000360c107400080816440030080121d00f85c800a08024d90013b080500800265008750806c1cde4800240800503237d9080222cdc540182093565b00003881140862b9d00014080400802c09000e408036089ba400de28f39800b60805fa100509c83cc022f7c00d026ace4000608011f5000ee8802c0d6c7000580800be90079e082c445b8c800020802d07022ed4805a0800869280d208028080058102fa3080020800a5728458480103cfa5c00180804903001314805c,
  0x8216ef00022480727817f0002e09108b10000248024080134f36a77c80205115f4002a8b26c800c408005cb080079f003b110026080403f01a6a4800a080015b187fb0803808042dd03efe0804208005290145b480460818a2b0004b0806208444190000a480b80802ce3028b3c802a01b408004408001e701dbc08078080296500373085940af52800ae0805fc50004dc80be080014bb342d0801409c910900000880040455a000de08002a10057e48026a64ff80046080008b08005d101fced00480acd6400120803401006bb880d2247bfc00ba080003b04a6408030080081539d9e08008080c9cb001a90805a0cd94c007008018370014348002080010d08d0388018080082102a42881420800425062f34817c0744dc06de0393d00004040848002608028db0026fc8016081bf7300009080080800557098e40801c080016108001af015379002a0890e8300003c800208087c5001ab0802856b6e00098abd7b00018080138b12a8808052,
  0x7a98d0004805f140001201db94002a080658d016fa880160a83b1700000c807e0800ed13a3f20810a1199740168d893ec022e0ca5e00042080481900d3348010c1895400720a1988003e881c7400644205040048023de4003c7c32cc00300801a510050dc809078c63c00bc08092ab004a1482bc11c6f400200800e75003a0480ba0546c80052080045d00888c8006081e9ef00019880029941d40028080082715a02c80260ab058005e08f8a35000024804208013c304b6a8802408001b11b86d0805602e2ac0064068cf400140879b5900017c80344ebd54028208003fb453fd882100801f7b01684880564ceb3c000c083e640018080380b003fdc80240800089080028701a57d0018080130d001b748022d96ba800600279d80054072ff000500800d010328f0849c08006f10da058800e081e91700019c80460896bfb000030803e,
  0x8440c000a0800c5f47a8a0808a0770c400140829a2b0001f4801c0823d7700048c80903e1054003c080f8cb000ccc802aa3a1c00152080074b02b1e480fc8dac0401445b0c3c00d8080422300dcc480940800dff06da1c800c086d7c30000248080033d84001c045c5401b0039dd4001ea04c88001a080a355001c3c801838d3f4004c0fbf3400e008001c99901f48006081647100013080460801237245124802ad7e650008408178e700253881ec080032b0cf09082d64c3d940008165934005a094a0e90000208004080010708001e70790f90008daa90800220967d4000e11dab8003415b580002602fda400480801cf3037bf480120800dbd003c80803608013eb332fcc80d20eec700322080160700654c801a08003a9829a3880b4631ff00018081da3b000220804c08024b507b8b8803204edf4003a080003d0800095049bf1002a0b322c0026,
  0x8127010015c080380810dd1000190803408058f100046880120800265080037100dd05006c0a78ec0042080283f02e7b8809c02b11000180800b235ad080802c08006f700e758806a1958f400da08004b1050c6081fe0804423003b6c80ba0c7310024401a1480138080017504f0388242047bb400100244a400302c8a7c002410000350f06fc800208001b7049e58800a4f1dfc00660738a801b80819db30000b880420807dfb0060bc802e0800bdd0687a880060801b730e90ac8002080156500cba8801213f81c007205c860001c735e58005002f188001008003592c59088056093874002e89d960006805cf50001c0d60c8002627f84402165f3c2001b6080410900729481c808002a500562480ccb35e2c024c42f4640022033e100006a75a9400481f4bbc00bad0236000200803d9d00046080180802a8300c050813e,
  0xda4780014b9f110019c01c3c80422080476f00244481ec05065c004c0818b53000474800c8ec11c000604548000b008006fb0099e08006113884001c08001c9286344809c1b801c001208012df00a68080444621e8000a3faa3400020814ad30020208094080033b0092b8800c080010701d2208042080035b041a54801e02d8a000b61050f4002808029e90ae6b480aa205f30008a08002bd053cd48036565a300030080022d52c510812c040cb802dc08017b30009a083a20801fa5000ca481b002a43400c6064bb000120801ce10167ec800a08172630008e8803608000c12b9c8c804e142950000608004a904ef3c803638644800ba080378d000bc48014080230909dc3c8004056934000c8f4a1400420800119080019900e8090012080194924869480500801849000ee480400806343018b4c80260800185080025706425900a8080035f00a91880040800f5b0199508048,
  0x802f27003178800c062030001e0801d9900301c80420e82b0000a08008e1007cec8012080aa5d00022880320b31ec009c08063eb0002ec800642e9b0001e9bdee4000a02a6c000727bf5c4005a04c788002c4c1c50018008016090aa3f0816e080c9370003048006080033b00faa8802208001df00a19480500801d9f0007c480180801acf011d7c8190082ea3900033c80c0080045d0095f48222080232900b13082821f3c7400120408a8004a0804ac300061c804e0bce78000a080077305331c805606fff800040802969006ab080441896880018080040f0e07f8803c0801393022d6080720d8c74002e0f2820003c0964c800aa084b87700003480aea506e8023a08086d100219480880f2d8400066d765800540e2080004213761c0020b150a40024080085d096cf48016238cc800260801bd70074ec800a088124b0000488018,
  0x8007550080a08006080860900c3cc80382e1ef400a823071400360807b190093688084080076d001f60803a067a9400380e372c0084735cbc03f60800a2103791885320802b7b003fe480120800a6704a7c080122f5fbc006808117a9000fbc803008016970010e4801e27acf0005a3f103c000a01b798001a02e69c001e082832d00032880962ebc140004504ce400425df9c0000e080b6ed0005bc801005f70c0048080002b080004308d75d00128b5a5000021028a4001c080b069001d94804a2d97000034080107b01bb28800608058730141548096057c600020082b9a90008e0804222443400ba08009fd3006988040048df8002c08003d704e8f0839a434d5400e00800cc701297c838808f91fd000024808a0800c91002f5880f8080024b15a598802808050c9017fb8801e0c2064000209b66800707fa838000c080135d062c4080bc,
  0x8000ef0170dc803808016cf068704802812e88c005003839c00960800989326270800463064800120800425014bec80b60804e5f0007e8806c0800d556b7c20800676f8d4000608008cb074f4880ee0802d3b001aac815c080cfb50039e4802c128f4406b405599c003c029d4c006663ca10001e082247b0001c4801c06552c00500800841002684804e7337c000240800377046268802e08033ad0007bc80a80eb7f400d27a0fb8001a036644001c08003731584248008080299b0010548076080626500b1c080186bb5f0007808007b50149a0809608001df0adb448132080169f0aadf08186080006108003590811ed052201adc000f6808ddc002c0800b8d97a4f4804e06c8e0000a0801a7b009b64802c0c3b3c00120803c890085d08012081056b000b548070080c8ed001b54802abad3680074084a10b0000508016477b7c00300820bc100099c800e1398580004,
  0x820a4100010880d82a9378003617bc140060085518f0000548042080bb43000198801ed23c6c001a02b7780012080a8c00ac080420502a68480545a45fc001a08028d900b68080be06363c02880800199460d04811004ae8400363f2f4801a2080517900de54812808032b3006044806a05ee000108083ca3300063080740805f470003b8817a07357c002a09afc0003a0801c9902220c80da086f4db00002880040809d15000930800608002d7005e748044559b4c000a65acd8001459644000422a6e140004083b70500018c80062e9ba80086a1ee7c05fe5fa360002a080268102706c8026023d80001e0819b0d00010c80060800c735fcf6880240854f190000b0820808008410735608222080071f05d69c800ec80f80001032f820000c08003a14634b8801409956000780800dff003170800a080af750004bc8056183910006a,
  0x560a48007e0768cc000c4397dc005a08039af00216080240cbd4800382e0eb8001e053b0c003c17fe34002e63b4d80068628d48002213053c002402403c00420802e97021138802047e298006a02a63c001808001cf007bcc80a865ff04000e6ab99800580804ac500d15880304dfc8800cc0643e000140ab0f5d00000880540802b6f069fb0802ec31ee400240800dbd65e71c801e03c6900012085e22300009c8072169c08005a18303c021241683000240801afb000e4881148d9ee0000a081041b002c94801a0800071083ba880ee080570b0165fc8126040b9001a60800eef007a748018080078d01026483b808001a503555c802004a46400164f723800381f77c8007252b61c0006a7cc68004008165950000d8802c08406bd0000e080100810d1b00018080561657240016,
  0x35858024001ca380108083e96b000058853a03983c001e035db8004e080043f064354809a0806fd300ff4880260e1b2c00047dcdcc001a08000531004008028080055d00d6b0801e100001d27fdbc8008b0506c0052a88f400018080110b0018f080966d0f8c00121ef240000c66dcc800120800b3f00dc44803c05679c008408015910080c480e00665ec025e0802ea50119d8806003fea800540800815018fe080540800a9902fc18800408f6f91000030800850bae0001c032958002a08322ab00012c80d403637400280843345000354801e0801aab0697e080c00267600038d22ad0007831ed40024611009c008a060d60001c08728b10001c8804208221e900045c8006036b280030a68a6800483cf52800e008040eb005218805e080017501a94c815e467330026408008530023c8801608011ab00267c802a,
  0x8002e303a60083e8395250000208542350000c4805e08008bd3ced9080380801697001d00800420b7b800023333bc00160a6938000608760c30000248048080002f44cb2c8080026c9c00160800259055500805a4c6ecc00120df0680074080025713c6c080c48ad338009808244330000688030081a80d0001b880960803f3d00580c802a32ecd800ba46aa4400de08001b701e3e88034080048b003210801a0800955001ad48004080095f0027b4805005009c006a0810ca3000120800c0208c8029c08331c900025080400800d0300c4b0801a02897c000623939004fc6bf7d8000c08018eb00bc40801205607c01020800dd34049e8802a08015bb05dc3c809808140f3000124804c080fae70056c480140876db700002c801048b424001a10a18000120800a63017d34802a08002418208e880040800c1100a20080b008c380f0000a08034085b93f0000a8804808031450125b88008,
  0xa4366400c808001990f3ddc80c0d68a5400a64122d800f208025930023bc80648b13c4000208e67c700005880280800dcd159a08802c080298f00b470802408000950cda388036080023923e084801608003137c69b080ae02a1740014080378d028e0480cc0800fad016ce4805ab367a0007008000bfcd794080f008000ef08001c120fb21001208427ab000144800608101a50032d0801a5e5c04006c3c937403901b047c0300023b6c001e4af3c800480800df30274e8803a1251b40090857034000c039444000804313c0136083e8bb000150806c068358000808079cd001198805e0813753000ad48020259f0c00dc08004090ff42c809608d58e100001880381e6dd800580800b510813d880360800f6b0052a480120801cf900688880320800af10046dc8058c560f4001e080a5d9003f18806008051df0083e880e4072cc0005c080015b1f0ef8811e3506c401a6,
  0x801591005cbc80280810a7500030c804401d824000a023a6000b00511c00036080049303ca6c80880800dc901452c8006081cba70008e88044080174100853080240a3918002e0802113004f74808024c56c00f40803c01006d2c80061dc2c8006e080811900258480900cbf66b000004813e08006f7181d2081c6c7a01c00e01fa5640006080266f008828801c1769d000c63bfa9c00500f7cc4000a080006d029c7080900800dab002cd080421230cc01ee09aaf91000010823a2a2fe400b208056890099d8806008005290f7098809656fd540018080452b010b54801a2715b8002208006df021fe4803808049ab03a23480343586440036311220019e080058f005c4c802008004250035d4800a0805999000ff08002a6af3c00820803437002688800811ece80028080155f0045d8804a080429d00055c80427beb70001cb3e78801ee0842efb0000c482bc,
  0x958e150000308008085ae450000808012450c040004910af4003c082c5210004d4807809708c00360810573001980800e049ea40070d3029c0042080109102d000803e080060d26459c801008039250038c4803e5798d80004496260007e08005770b6f1c801209c84000c006504000506fa2200102140894002e13c8c0010e080204d0296348288080113916185c824095aa8c02fc292c1c004e08063c1002300800a2873dc000806a15c00461df2b0001e03e244003816694c00280f1bb400800800251007004800c0817ea90015948078080009d60ec54801e05c2d0001c0819c550000a8803001d9e8000e0803c170089fc807e551ae00364080abb9000a68802a08aca6900003c815c0800a3d138fb4804818978c005039a5bc00b408015831ec04480dc180c54013408082f90046f48130aead640134,
  0x80391d009e5c80160800d1f007188800c0800b030033f080060806fd70072248026080010d08002510aea190090055b9800de0cb3a3d000004800a0800ef918c85880aa1778bc00280815aeb0004d4803c0837e13000084800e1752b0005208000ef05184c808008281b700005c81420fcaf8010402a9e002800802983091e60802a157884005a083ae110005b8833e0272ec000c08000a307e67480040937bc006e024da00024d764580004041df0001e03eafc0018080283d00296480080802fc3000f1480580630fc009c19101c003608003fd023340801e0802e33000b34804a08062170187f080581e4ec000320808329000a6480480802a8900209c80b408005c9004264811a08003df03f490806008007c904fb50801c20a7f80018080eb31001368809608023f308d0b4801408006f722af8c8462534610024c8c01f8001c01ffe000540f79c8008c08018c70612e08028,
  0x801d3f01040c800608009770045088010080022d01c6c8801a4a56640012724d60005e080161b000edc800208000e5060be08036081990d00046c80e2396ff0000e3617a4001e09ef7800600ddcc800060801d7b000ba480fa2929f8002c047440004608dfe4003009168c016a89d68001960800c254853648242081eabb00077080d2263d2c01fe324d70005e083248b00009c8012080060707c0b0804e080132d053b1480ba024240002601b7940010080250701c61480aa080f65b004b8080dc321fa8001a07903c004ec5e0a8000a10f6a4004208139910016e0803808008f9011ed08058065dc000120804b4900be1480128a2ef8001e080279d000c9c8038024cec00760803841038520815edada340106a4818802c001e3b8031608108df000dec80ae080040f0041108002080026b637dfc8024080830b0023148078,
  0x807c370166f080340223f8007a6c9e8c006608d6b6100003880421d07f400a88af56c048c636aac01a2c02268006808041e70215c8802eafcc74005a0801d71002d78805467bf90004a01f9f4000a0c8808007ea88db4008002f41c0258047d1c003a080007f678018801e08062d7000654800e56beb000185f9de00004080c9d9008ad880420806a6900057c8006555ee8001a035354001c147d5c005008154430010ac8084193bec0070080022d1910c4804e5b15f8005c737ec00046080098f03534c80da08005cf04948081540800d03423c18833608068b100059480200808735014134804208006170061588058080359b021d9883c609a95a900000c804203f5e800660c57540038030a94000c06737c006c08014a1001034800c0857919000064801e0929961000028808408001c90db0a0800c2448880012,
  0x80010f043c90801808002cf052fc08106179634012c67cbcc00cc0383ac04980800b47b5b864800e539b88002492bdf0003608aa2b50000ac80780e9d4c005493098c00a00803161001efc80c808007b502845c80780812707000a04804601a2e0002c080f74300035880160798fc0006083d2410000f08044074098004c080521b01731080804cbc7000460803d91000a5c803208000e508b3408066176f6c00180800a49026f4480ae8e42d80010090c4800b40800a991495e080600c67e00074080061101551882d40800313004b9082b8080463d0094208020080247f0c31a0800a080398300081c80120febc800323a6b14000416284c00120925f33000018808a08010730bd81c8026080258100474880724c1bf4004c081a5af00177c80ce0800d8108d820801c01a50800b60f131c01201b3b0c007e080444b01e340806a139d94000e,
  0x3826c40058029dcc002025e7ac003c0800a810d253c801208000e5548768808408006fd08ff208012046afc001608891010000f080d490c9b80076080b43500146480bc027e9c0006023a88003c10001a502f5c0809a09d5b400420971880062080016f080074b00a9e500a2080f2bd001a808018080a283000310806091d0b00012080562f01053480340813d570001148038026b2400668f7068002408004c187cb80804605729400208a3cd4005408003b900561480ee771d5003b4080067f0057a880080a97ed7000008805e080013306573c816e08003d70832e0829408000e30e1e58800208000e505300c800c0800b3f01033c8006081485d00017080786227e0002420af28000408003d10096308042081309f00213c801a080091d613f788064912210001418017800540800b2d10bd40801e0816105000494804e0802beb022af880a0424ba80050080448f007088800c,
  0x1cbd0000604919c00400807591002a548056082f2810006b88012080aa1700083c80b40691e400360225e000340ed1080006081cc4900021c801e2d7cb00018080043f06e1c0806018678001da45e9ac01d602af200580080018d2083e0801e117d2c00240801b4f00e4548006043f50008027ead0003008045ef000730805808031ff013080802a0801471281ff4800208018b910e178806a2665d4002a05af00008c0800233472228804812b488003c080002b848da080160841ba3000084806808004a33860ec800c08000fb029aa4802a1000013ad2b38810c081de4b0001e0801808041b701aa308060515a9000a808011ef0161a0800e0800fb529632c8012080004f928ba080d211fb0c002208003a9b5dfe880360a1cef900000c84e6080023b2df6c081563a2ccc0042080000d080006b412351001e080127d00fa8c800e066e380012080f7d3001a14800c73df740024,
  0x25b360009c0805cd100040882fc03d5d0000408e7193000018801e0801f5100be44801a038df8007c638640007a019f7c004c1566fc00540661ec004e03f210003c0802f450026b8803e5d5c5c025e5477c000120f90dc003408011a50029f4803c0800a6f007b0c800e07d660001c0802ccf0126a88002089ccc001c0ddf3400240a6d7c005a797af000fc0800115080031d044fe9015239e86400dc0800139d2839481b0b41cd4000e0761e000300800061055d80800a0803b9b0012b4807a080013903f628811205f16c006e8da858005e354e94049a0ab6080048051b48001604551c001206250800620817143000dac801e7e7b38003402ff4000140803a270095088052039b1c003c01bda401260805d1900057080500831f390001708016080aea70041648048083bf170004148002,
  0x75a990005256ae94003c08014cb00f18c80060896fc5000048800c161070005a03924c00aa01e2f8036a04a1fc00f008106c70009b480080800ab500199c802e6f5f2800aa0f0bec000422c74c003c080088302d8dc803208d110003c2e60b8000608168ad0001e4803c0808995002f5c801e08014e3194e88800c080029380ed00800a025c74003006b3f400aa292bb8036a01ed4400f00587c4000608ad26100004880020800493363ea4801c0825aa70005f48042080c4f70040c88044083d5df00007080480813cdf0001a080c61568a403d66d7d78001ad0249c00a20801df9009c5080824b20ac0038080d3eb0034b4800c085370d00008c801808008dd0044a4802208006fd0252f080780800aa902d900801e42c9fc005c08002ef00786480221ae188009c181f50007208283090000cc80a40800b0300496c8066080059f0040d8801c,
  0x3a690800841b27f0004e080017f04d8d4800c0f7bcc001808015d70c7be4803803447402ee0840bd10000e080e40b39eb1000008817a026264003a08002cf0324f0805c080f071000118800a080a6b50016bc802ab39fd0001208018f51ad204807208001eb046cc8802650f264002a080037102a5d880040800d0300786080600800c5b002ca0803637b87c00840871a4005408007c3126a44801e01ad7800600800cf1004f388014080003bc3776080760811ed900084c800e4b86680010080b1650024788140080204715efd880fc08e580021c01dc18020a4472a400602dcfd4009c080025f027034808a5c8f1802460de26c005e9cdc2000364489d4001208008cb009330806c0800acf0580f8804215957c001809f1c4500000c800c08017f504761c803005b85400660808d29003480800c09ef2800060802ec101236c805a100cf8005c,
  0x80653f001a4c802a23a2d0003e0801d23005af48042080044fad9930806027019000a808036d101ade0801e1a6834008a14dc50000cd162d8001205431c003c25374400120802359020d38805208001af04806c800e1d241800ba0a9cf4008208001390db240800803dfd0002247531400840838f330001d4810e349188014008013ed03b3d88060814e0804500802e97001d78818008016150826d8802e084ba1500042c8006080001f1770008048bf6790006608014e30172bc8056055b68005e11a714008004aa5c003a066468002008017e10017a880242576c0009c18f928000408022a3004200800e083c73d0001ac802e980988007218662400260809af70006b880280845d43000078802a08000e3080026502b8b5003c0d15d4008408053db000c5480c21744d0016844f6e0035401ce580012080463d002c8c805e,
  0x6670e4003a0801a7d058c68800808027170223a8800c080161b000b00800a0838c9f0005f48008133954002a22c59800300801e4d019528800a08dfdc500003c806e0800065046e3880ac029fa00200080d4810003a0801c0802ccb000798801e08059f500dadc8080080046302f38c801c5d7efc005408004a300c78c802608007091d4d4080580efdf0001e02829c016ea25d180068101158003c01de90018a026c940080338b64023e0802da900252080120801b5900d11c80201a6dd4001025173c008c0378d40016080080f03baa88008482df8001e24c58400c008216b30001ac803a080392f00bce88030091c33b000018808c02a5e00214081f83b00007883180c01f8005a0800b6502046c806208005571be090803c0653d80012170a1c00365a614800340805a77000720801a0801a3f000a3c80220803455001cc880500336e80022,
  0x80002b08000a70c93a5001e48b33800100801da5007698803e81a0fc0082080963b0004c8801e0aa213100000c80420800727006d9880b4025ce0001e22b5f4006016b18c0072080004305748081620800e2f0253a4832a098b1c1000018804e0800ef95d4b8482ee02175001b802698000220800bc35b86e4803802510c00040801f9911a984800e0ca9d80006442414005808f454001208000650360d88032b5ff0400188069b400461dce9800620831a5900046480300cdd84000c02f2940048080b9cb004e6480185e18f4002808011a101440c807408f584f00001c801e0801319151fd880180e62d800400800d8d001b7880a80800fa100160880e004ce980220076ff805c40d239000120800859004f1480b601c46000420e95fc003008099cb005c1480e801dde4002c4cb16c000484d74c00020287f80036,
  0x40a87001fc080085900502880e40805551003c90800e6edcec0012bed4d00016080be090013bc806043f17c001e8c428800506a12180694023ac0007e363b640024080020b010dac8024080028380cab4805c0ae52c0012082d2f5000208802214dc9c005007d1ec001c080017f0d75d48008087e22d00008c80c0080a6ab000cac8048534034010004e5ac00120806557006a98802067acc8001205299400b4d9933c000c0803607005ec4800a080074b216600802a100001f6b5854802a0818985000d08801807b618000c0800aab053430802c080065301a0a8806406a410002c0cd7c8017e0cd80c001e2d1c2000720801e130015fc81bc021d4400b608029a70043a8833613ddec014a080044f05315880060cc764007e09e330001808100b7003be08004571788007408001b701a33080040802d490036788002,
  0x8000df2e1dc0802c080116f1f16d882d60800175070ff4807c05b2e4001857d9bc0038082aaa9000074802402212400460801c990562b0803008002bd14ff10800c0807beb00da5880060802ea305d714800e08007510064d0804003ed30003c2c2bd80014174550002808009d900a5c08114b7358800f8146a38006c08139d50014f080760800b890243b4811c29377400600807a0500be34812419026c00e008030c70006bc809a0572d00072080025f17b89c81e208009c701cfb88130031fc80098080be8b0014c8803c0a28000054183248004c084f80b0003c08018081c01900189080b401f00800140a130000d60fadf4004ab71f4001240802e57033b2881087fecd8015e08006490a9cc481b40800cb30358748074947bf40028080546b003d2c80260806b570055c0800c08010910e40988016080290500060c803e0800727aaf600800607a6d400a2,
  0x80001dabedcc8038088708900005c80040811261004d04807e0800df30a6d28800e3407bc001c08002950fe1b4802c06a77400be08ca51f000030800808000477acb4080280801ac90075f0805a02c364031e045600019e0800dab0188648102103bc00014080004908003d1126c2900a8080030500f4888012892ffc0060aba3dc006a0bb17000148abe48002a08013f9000b2480480769c4004c1438a400fc08036bb002b8c82b80925413000024801812fccc0002048d1000300bf3f000242d7a180006080108531d84c80400800be1057cb48018080074504f74c800208001b704b238807c08002d70085b0803816b88000120804289025f2480100803c0d005934800208002b304b3e880a808040f700f63880dc080004f080005914bfb10038080010137414080460802d3b0047dc8026080026b0063e8816e04a41402dc08083d70001f48046080014b09d6988044028240002806417000d8,
  0x23a40000c7012a80060080341300ac58813e05b5dc0330083053b00019c80827e8a48000e0804f19010474800455554c002a180000b7847d080300ee290004408004a9009178802814b0680098aec2080240086c4801c64306440030080008308019c8012080438d00da88807a0803c6b0028b4803c760f0c0022085d9730000d88042081eff700012c8018080392901e2c4807e0800f0d0336a8815e720c7c008a080285b05c6c880240f24a00010b0ec80000e0802417000ea4805e08128ff000798818874646800fa080413b001be48002084320015408054610060d882e403b69000240800dcd07061880cc08226250001308052ac8984001e033510007e03933c006208dcd0002808227e3000120805a0801ef70105fc8054080feb300233480060800bb9001b4880a204cf2c015201a7d0007e08017e1005f74808a0802203009700800a,
  0x80072701098c8008060c04000625287800280b3c88002410c4d0005a1a9e74000e0800d4f4367c0801c27d3380006081040b003594805408033ad02a14480800867dff0000dc822e09f225700000880904b159802c808560802660800f6b4023a481cc080013308004e1026f1d000c08000e90800151036d45003c0800241059f4c803608003f5043cc8800e1ae0e400043553bc005002833c00640872c4300006c801e080047f00792080b60800f290347bc80400801b4005608002512ef028803a0802e6f051b34814ac92d00000206fa4c00ba08050c900e858800408000d3017280806208017e903f20c804619377000080800ae50208a080a80a1e70000c08005952645f8800c082ac7d0003a0801c0207d80084082296f0011a081282ff1d0016e081af9b0004cc801c02bcbc004205c5c8002408f002b000030807e041c1c00540808a5f00e49c80140800d3f463c848012,
  0x8cd1cb00006c801e0800d8d0063c0804407d2e8003c0f8740003c082b82f0003388006120fa4000408006a300597c805008000c119e1e4801c08004a900a794802a0813ee500028880b609c3140010080008b022c2c817a308cb8002c01bd90001608003590d5f6c80080800b03005d94804e080605f0068d8801c08001c11ca5e08020147620004ecb6d5c006a08000430fae90807e08002f95da23c8156080fbf30003a8802a08031ff000f8480388c4704003008a11c008210dd60031808080e700a410800208004e100443c80100aabd5300000c80680800dfd0197d4800a287d4800e608009fd004dcc80780488bc00a803532c004e0800295014740809c029488014a4dbd840012080044900731080120224d4005a0800259007cd8809008128cf002098801e3a3804002e1ff2c00062329d14002a081de850000c8804601a07c00a82cd75c0084,
  0x2e638003c5140e0002c08097a5000c98800a082d6c10001ec8024327024001e7743f000020800bcb2376ac808e0810ccd0038d08024080007f3f8e9880d4157ca0003608006c5130534855608000119185e8811a081406f000174804e08001c1080040f011059025a459c9400a008000a308000e50b9b8d002008002cf4d1c4c80120811a3d0025a0801e080aae9003664800a0805b01003450801a11626c002e033300001417307800124934fc00480963a4001005535c000c082d04000267c0d8002e055f14001421c974004e9377c800181577a80034080036d00dd1080bc08001df0ab68880de08008bd006d0c801e0801d7500b9c0801e80f86c002401ac8400a8035374001e04471004c622b12c037a08b143700005080044881d8002c0801af313e5908040080687100b61080060801df5002bbc800245efc0000408029a101cf68801e,
  0x8018d106c004805408910c700001c80601ebb5400300f921400b208001af080036d00ade901620f5cdc01f493d2c4004c0800481097d4c8036080970d00055880b055e7b800f4086f28d00003082c40804a5d008f8881e20ba334009a080142f06baf08002109154000a080030502c538808c107fc0001608006d902e08c802008001c11c4f148022036b100018025f20000819c210000453ff5800180800779002ce880144e0cb000180801f51002a4080fc0800f4f02ec78806001a108002a98be2c003c0800a1f01dddc801e080023b00998080580803c1100b8b0804a0800c07002014802208000c701eb28808c3168a0053e080085d02bfd48096440fe80122080004f0444448036080175d00c5d8806008012970264088120091648018a02091c001432f39c0006080040700a7c08024083c73900029880640801b2f0051f0805008005ad004250803a19be940042,
  0x3b6618010208010bb03341c823a4f9ae0004c0867dab00004880ea43feb4019a08090230004c080180817c57001ff080580bf9a0003002c58000060efeec0044514454003a08001f701c098802c08002830061a0804c27b988003008017090023e881c4273260005e21d88401be209608001c080004308001eb08f79100180f0900004e0802e2d017214805c080143300284c80a02c2e84001403d7a4003008097d900ace480360f9478014482b8f00208040b6002e80ef310000c080010f1670e8802c100002b080006d39bc610016603024002650168800240527200018037cf0026e0562d401b605fd7800d8080de9d004cf8800e08713c001e080076d015aa0801808008511f3df0803407d8f8009c112dd0000208035bf055c54801215ace8002a0802ff50029fc802a0902a0f0000408088080003b0b26b0800e,
  0x81e77f0002c480120803bb70088e08026057efc0060080205f00712480be0800e2f0010f880cc058a40003808017770d6270800a36420c00380800a670c9a54801e080084101d3308022080037301b84c807408024dd02ae5480840802e93005c84800604c3f0004c03a6c801b808020c5001208807e2268d400c005a7840196b3bb60001801c650002a1c1ab40032102c380018066fc8003c053b70004c0768480114080028108002830179d1008008033f1006eb081c60801693001224828808024cb00cc9c8050081283900058c80300eb95400b407906c001e0806719002c508024080e73d0074d8804008018b9007ab8801e2fc1cc007808024170011c480200828ad500008c8046026f7000f02469900032080038f236a7c801204e9980022080014b0578f4802608086f50002f8810c0808617009540816a098e96b00001480400803b4501b0b4806c0b24dc009e,
  0x80c29f0029048054087d55b0000548042080006b59c220803c08002872cb1b880140800035080062b05ce4100300802a13037ae080042080f800080819259000b1880040815b33000fc080ce0ae70400820802303000d20801e4c22dc001218ec400126080395b02e6d48060193d4c013208001fd08005cf0118b101262bb534039808390d70005bc802a080c065003700801c037ff8000208090fd0030ac80340800c831052948048089afeb000084816217074800380800a7b00a418804e0803ca700198480240db064000c0afa14001e080013702cba08160048d2000a2436dac002603e75000063e4f4c0052028320002c06a028009a194d240018080064d0190bc80020802a6d0009a080d0085b00017a08a5ac0068082a1870000a4804e080044f08007e1003761000602c794000c8d1ef4003408002f56295a480c80804fa5006d5480d00ef04c03360800c250fdc08823a,
  0x800815074ad4800a080bafd0042f08026081eba70015dc801c1671b400d4080378d00412c8058795dec000e0800d0f001d6880540800e75262d9080240805e49001f78807204501400220810c190033c0805074f5a000700800dff02d9c08014067a18002e0804d270282e481ca16704801d80801a03019668810408026d50ab13083f4c5fec80056084a0c007c080069dbaa14c800608822470001388036027ad40038080476f03d604801008ade9300008480320878780076464c34003001fb6c004a02b988007eb95294001e0803a670407e0805408077e9003518805e10515c0006072f3000080237e0011e0800a3db4cf24805a08039bf060ed0810e0802831008c7c81d01435e4006c08932c500008c8082080159704d41880501800005c4da888250080075505875881640882ccd0000b080d808156fb000c20815c081eea7000818809c091623f0000108024082654f0005a8802e,
  0x886c2400040806ac101191c809008007eb6298a4804810000172e12ec801e9c65d0000e0812347000134803601bf8800489453b8001c080085900ad408006038e5c004a08071330014e080060eeb5c00120365f0003c110368003c080013708001eb08f801005a0bf4723000004803408002a54e4ee480c608196bb0009a88042080109d0043ec82160d0a8803e40888e8f000120839c39484800020800a7508732c8078080458f0020b480360b19880004081a1a90000c08026080166900dcb4802a0800a675b4ae0801c083799f000078803e0b9164004e2d0b900058080038f02a660800ec1e424000c1205540006080089b0218e0801c0d6098000e080087105c07480060c590000242b2bc8002e086de400486ce994000208004a3052048802808c83800920800bb704bc44800c080006b0342d4801e939200007e14f82400360925a8011a,
  0x965fa00044086f080006080d45900470c807c02a54c005c08016ed078d0c805a080062f270a8881060802239009a14818ec45e00004608005777ab7dc858208004ff0406508036080080500b9ac80740825d930000dc803c0a8afc00580a6a3400560e879800369bd7940022067698001ed0ab440006090870000e02e0e400ba0307400054ca2ab8005a08898f900010c802437c9dc00600801c8d060a9c803c09d67c002808016c3049d94801e608b980026080274d0069ec801e01d57000dc080a1350015d880b02d30c8001655a67c000e036f70001c15166800801187a8001c08022b7005400809c080183703226880c20809a9d00112c8018da0fe4003a84c42000fc08005d12029c883eaa5108c03620806cf5001310800a080125f006aa480b4a6b06c00680815f230000a4804c081ec4f0006cc8014,
  0x5244d4006009574401aa080076d00a9d0813c0a3db8036e081aa0700010c821c081c2830003a4802a081d801000cd0803008002392aba10802e080021d0300cc803090c654006608022ed000c4880ae049a0400240d27d4003c13f0a4006c0327fc003e3c9ab80012082c5cf0000bc803408510400085cffa4002431a75c001677bde800020814b4b001c54806c08002ab050f14807008027b300b36480120832129000348803c0800305361b90803e0803f3d000ca483580803cdd0004148410087418300005c807c0722ac003ca22fac0030080758b00074480020ef2f0005808eda0001e0800edb008124802608007c9001d18800c40c7c0000c080069d002a6880641bd3e00060026fa0000608002e7012e7c81ca08000e911d980808e0800acfa8cbc4808c0f325c0064221f94007208001670166e080505c81000006080032b007edc806a,
  0xe92d4020404b564029402e2fc000e38d0f8000a372eac001a4462900022519c9c002608000e3b893a0804e34f2c40012506f60000c5e7a68001e140b540076094fe0005a0803341067554800e0802c57010cf0807e08003770045d480ba080758900ff208004021378001a080f8d100019481500801115001874801e72be8800581e844800788a7e780002084a0710002448082080222506bee0805c0844580124073260036e198b0c0274344f04013e0800fd9004f20801886775000021b27ec004281ff8800181e905800120ea49c000c1eaa6c001e080540d00b600805822fc50012e711adc003a0800071318180806e55c3e4001204f880009021a06000240f3b38000a0801421005ab48048163dc4004809d8fc003c0802d650164948044,
  0x99e300022080002554420c80321336180046080132d000d8c822a2cbce8003c73207000060800a9700562480580805d0500033c801a41812000341e84a800720800fa34437b4806008006fb16efcc808a0373800038080b46b00be30802208008f500653480840809199011f948032080134504dc6080480800ac1036130800c02eac8009a153b4c0098081c9ab001b9485c201dcd0006001ee10003e080008903a5648016550c9800320c22dc002425e89c0084a57924002408243a3000be481001a65ec00080df98400100834e1f000804802a5fcaa800440a7c20001617352c00860800089080017f113af9002401d4200030516880004002b500001a03d22c004001d6f4001408006a302590c802486feb400540802fa505b774801206a450007008b21f300009081dc080b8c700585880ca0800bcb07407c8090,
  0x2b4b4c0132085aef90000288148303168000c075120000e392cfc0040093c25b00000c801e08002835a5148800c086ead10000f08012a4a354000e081e5cb000a108028080095f51d9e080020800f4d00315480306ce53c0024d49e24009ca5217c003c0808eab006274802835ee9c00500832cc00220800e8761b5d084941a15f8012a080221b003bac80320a4db000ea0800cbb27ab2c809608012410010d0800656152c003608008270124b8802e01b4bc008408009850026ac81caa4ec40007208004071b8bdc803a08031ff0012488032080036d00d1748022080085f025ec08012acfadc00205cc32c005e0800b99005ee0802a55ca1c007208004e1035b98801a0809efb00024485d47b042c009c0800bb92b296c80781575cc000e08019ab001148808405a2c000180800641040550801e090454000a1973400068236b900030,
  0x87a528001e081ce7f0016e480040800ae501392c806c0802363000894804e08000b508001852c1781003008048a1002520806e02b84400401d2b84000c0800af3005b14800809c4240088082118700039c80561904e0004211b55c002208020ed000768806c82a7c001dc080990d00b948809c0d2fb00064b53f680008051728001c08000430549c0803c080017b08001bb0250f900660523bc01aa0800dff2a6e2880b607ed9c00a80800dfd023ca482c208017b32709d88116569fbc001e0fc500002408016190cd68880220802c59000eac8006274158002008008dd00264880280800ac14d9478800e0800bfb00518c80640e9a5400380808eff00166c80481a0614000a5ef3e0005a45e9340060080b9f900017480e09556940082024b88004e08035b7002f94818ed4185002c22cf24402a20d3768000608006ad16fbec80063cf1900072,
  0x27fd4006a08261df0000f0803208e6ac003c080fde50058ac8016102b2800bc08022ed0a0af08018083f9c500004080244bd688005e0264b4046e05ac6003e41049580168080046302eb78801408266050005e0801223cf9c00107071e4003208008511a79388022080ea2f001adc80085cc4d4001883c3740024182f54004643242000200802ff900842080060937f4002201b570009835d920001208009d90018648012080007f6938188018497a880028604c3800122bddb400120800907049110864a08915c00340c5d0c0002024c5000dc214c08001a0801f99063c7c8012021a40007203223c02fa0812f0100053880ae0ca1b40052080010f7c22e8801221696c00240d7c640024560b44006e0801bc5005398801c08857ab0000608006080043f1465bc80e00e3c2c058e,
  0x57621c01c876935c01ce080037707c650800e0679c400240803901003764805a0b36c800cc11f5c0004e0800449009d8480161a52780032044e6400c41f23cc002001a3b4000608036b901cf40801608370c0068,
]

theorem S0 : RSFrame.seg 52999726000000 52999726997842 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104510510114100114114110414414514410104504100410114004110404104010504404504514510010500404414110104100104010414514104404415515501155515551550515555514554545145555505455144444105155055505555551115555554115555545555114155151515555545555555555545555555555555555555555555555155155545155555555155155555555555555555555555555555555555555555555555555555555555555545555555555555555555555154555555555555555555555155555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999725991808 0x0 D0 7561 = true := by decide +kernel

theorem F : RSFrame.finOK 52999726000000 52999727000000 52999726997842 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104510510114100114114110414414514410104504100410114004110404104010504404504514510010500404414110104100104010414514104404415515501155515551550515555514554545145555505455144444105155055505555551115555554115555545555114155151515555545555555555545555555555555555555555555555155155545155555555155155555555555555555555555555555555555555555555555555555555555555545555555555555555555555154555555555555555555555155555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999726 * 1000000 ≤ n → n < 52999727 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999726000000 52999725991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999726 <= b) (hhi : b < 52999727) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999726 52999727 RSData.cov b hb hlo hhi
