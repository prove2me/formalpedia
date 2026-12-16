-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065230
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:42:05.832526+00:00
-- url     : https://prove2.me/submissions/07f957b3-906c-403f-b33f-1d0069a408da

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065230. Every even n in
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
  0x12ebb0001a08053f50090a4800a08001cfd6d8f8801808013af05ab588006072e94003808049b5009a9c80520800d81552168802a0817beb0029ac801a0800ef9109cd080840803e81021a288016877f7400681269ec002408003370213d4807602f71800240802a65027f90805608000b501a41c801008062650029f48096053688002c10000070800043c9be01000a034d4c00121fad48001204617c00c00800185036bc480500802ccf08b38483dc11ff9403c2947b8800420803a8700126480349aa9ac00181a847c000e08002870111b0804008022030164d0802631cfcc00400801c9900a11c805a08012b500eeb0803c56f3b80056086574f0001cc801c0335ac00200208dc006c0d3444000408012fd001074802a08007b5005f408024080109d0173b880260269740006080223101f7e0805a0801a69225a6c801e0800f4d0054d080588cac0000482a6bd0163c,
  0x80028d020170800a0b1a440036024570005a1b37ec001a08316250000c8802a080017f092e0c805208eb93f000030805606bbac004808000e3080010f24d8750052080085d0db7b08068446de0005401cb08003008233210000c8806c080cf4d006b00804c084effd00013880300e23f803026a01a400ca0404d0006008000a308000e55163f10012086b4c50000cc802437881c000817fc2c00940800d8b02bfd4822e088a3290000908270080062b00f9f080b608011a101d87c805a07a570004e0804f85018f34801208013eb0b56308016c8037c002623a988001c08001b700ccc0800c0800095a852c88020124ef800100800c3100952880025b7c3c001806f3ac000a0b77800080080097708c38080644cc0f801460802ba5001894814e613ad0003e06e6b4002e072a38005403123000684afcc0063c08005d16fc5d8810804a0c80064,
  0x7aa83c0030080316100500c800a0800fad001110800603018c003608c02b300001882120835f8300004483aecbd518046802270800340803bc30302a0801808034af0182d08014026ab8004c08728a10000f0801e0801b731250348014096eec000c08324e30000a4801c0803d2100164480020c4168003a08000673763ec80a8080100f0a8b7c800e0522e80034cfcb100014082207b0000b880101b3258003212eb8400522596e00042087e0530000248054080d27f00066c805a13644000140801127448528808808034570061c8802c04c5d000160272c4001803a5cc001a821d20005e1d59bc00c00ae4d40264cfc12c00780816255000444823a0800e6b026a788048595a5800780800acf0022f8801a0805045022aec804e1a37f801e408006530049e08230080038f0455c0800c08002d71efab880360809f890002a4800c0824e5100008c805a,
  0x3e26c00280804369001344801e08001190a5ab0806602393400380804025001d7480304b8c8400340554c4000201e1e800300386f8007808000fb0f66f8803c080023b05faa0801c085e180002185fec00661c28a80066080586f005374804c10000658ab31c80ae1909c8004a08001330224cc804808044db00841c808e08010910090188006080015b080049301466500206cae9400ee44ed10043208085a500144c80140810b2f00070c80160a29d8000808054d1019a388042027d0c000a08000e908001c9073651002019bc700018081b6000824b7fa404220800209006e18802a08021d700083c800a080265900ca50800608001f302727c802c0800047043264800478450c003208000bf62b9a08024080a5fb000b08804e08017cb0316e480420811923001c58800a08005d50a00a4803808176b30028e4805806195c002608028ed0141b88036084df05000254800a08019ed04c938801a,
  0x8012b5085d0480120bacd8001e0806fb501d51480b00803ebf03e75c8082080009503f528802408000a3025080803c08178df00232880180800d2d0023e880320c56b6f00000480420f5b90000408005172b80a8800802a4280030088b4e90000c880540800851001c308024698ae800660809c7f000f4482da0801a05007ae88230a7955801561e6b0c003a0c331800bc084f8230001908112080434f0378e4803808013bb059fec801e080009708001cd024f4100dc080036db2cc08800808011450272d880660800f07117ac4817a071eb8002291be7c0044080001f08000e50bbae5000a08004490045d8801203be7400060bb2a80008099628002eb73c9c002a0820ed3001518807a080478700040c80763586080468080006d080044f06b2c9000c08017bf00456080fc095de0d000018807430e0c0001002d360004e08005993c8c04801e34d358007a08008f501d0d4801c0805f470137ac801208001f70b85d8803e,
  0x80118d026630801e080510d01c4ec801c08012bf0a5654802a080223102eb78806c08066d100d4d0800e33bfb4004e080028d0179d8800c0800cf11163808028081649300015080060800029080011907766500120800fd3001b008146403fb400460800287022d28808c8aac1000820800c95029ea480180818d57000984800e080669500428080fa0815dff00033c803eac8710008a0807ba100285481b6080041908004c1009d31010829d680023a02f02c040e080110b00f13080d218b1740016080166f0047a08024079c98001e214d6400180800443022cec8012080a6490014b8800c2090d000146f0da8003a0820f5f00087c802a108fc0000603e5bc001e039558000c0803a8701a7608030214f8000081290700046080468d001d7c805c09680d100001480160800f4f15e40080840809b2f002688802408095ad0002d080e609a04c00222ec920001e0801c3d0007d4800e05e118035e,
  0x8006790022108046091eb1d00003c801e08001a30ee1888018c34ba80006125ebc0072078c7800620fe55401f0019914001e055b4800d40d8040001851a5b000c40800925026b38809061c9f8009071dcd80054080005308003550319e1006008002f500d6208098046af0010608016251ee97c835a05b77000180800a7b157ec0800e0812bed00220c80489fa2a40036081ea39000218801244ffbc000c0806caf00238480e4081c9d30005ec80a2206360025277c67400ba066d58009686d344000a0843f31000048809008001fd060348802cc6d5b0001e19f9cc001c088186500003c8012b250a8002a082c78f0000b4804e2d3828005a3a20fc000608001391ee29880f80bb3d8003a0802975001be481f4129b5c041208000d30184c881040251f000160800a6f00609c8054081b7af0001ec80320805d050061e88054,
  0x800713647d00801e0809bcb00021c806202a4000034100003b1cbb2880200803215001628801e0804c0f00c98c807026502c0008050e1c001608002cf06c60080180804b590417f0804a125864000a080aa15003468803c168ab0000c09e7b59000018807808011590a9ab8802408001070df020802a76035c0060080562300053480e6080026916b680817e25478400020cb78000280800aed8acab08048080022d03ace08012231e340008080002b08000a721050d0052080102b28b468807413672000100800455685bc08026081826f0000c4802e0543d8011a08008231a861480de0366a80362080071f0ad27c801608001b11604b8802a0828dad000264800622d208006e0801951000b0c807212ce9800120ff35c01ce080637f01bd18808401f070003a0801ef7038a9c800c1372ec000608004931265888008081cb8b000f588036a4e864001c446e5c00200800d6900affc808a,
  0x801a05009c70807008006f1051630803e08034ff005ef480940800b890caddc80e606eaa0001e32747c009ab057d0004e035acc008a075e40002c12402800301b03b800c40ad280001a08003371a41b4816206b3a800ea2834a40520083f3470001bc80180803af300d4c4802008009a9004024801601cab800061a42c4003e08000bf01d510805a31737400722a43480040080051540fc9880480b0dd8000c0800b29023070804438fe78001e04eb74005e0806ef3001a708018089575500006080380803f8b02923080300800cc70cd8d0808a08198eb000104801e574540001c08002330081a8801e5f973c001408001070800115015b1500040800d8700161480741dfcec004608003d10a000880420f341400560805f330005c8842c02afe005340ea5d8001e08573770001cc800a080059f0046c88080080ce0b0045b8801608003b901638c801e,
  0xdce580028797058000801bb980040080069d9efd48801408fc90004203b2cc00460ed4e0008003f76000221582bc002408038330217a48036045d6800b0036f58027c22e97002880800dcd0038c0818661b8b4003408020ab00078c810206fac800146b5660000c080016f0331b8802e081b8db0001a4800e03a450003a6d3f2c000c1b1104005a4c8e10003896a960003491ebe80026080013706953c805887965400c008004434f025480de0261c0009c080697100691880de08002d74c872c80142d9c0400580800e271a09c4810e080008b01aaa8834e080003d0af434816e38bda000140210e800181363d8002e0803d0300128480320812f49000398800c19a4d0002e08171610006fc81260818341000e288008a7bb88001808008418aeb28800608032d100673480a22b20b80024,
  0x9148c018408009890098f4825e1d7648001a239e0400246e099c003c08002f516b674803c39f314000c0962cc00460800175028308806e05f624003a08003f1024a6880d40800f59011aa080fa0b39dc0240080d7cb003f5481aa095e68d00001880380800af10b3df880900808f230106888006daa49400120800fa1002d0880060872c9700004c80c408000bf051144800c01f5240014b6b754003408000fb03af148014661754004e080b9d10001a88010025098004898bf9800d205baf4001e084b38500007880140829ebb0008208012080834100190c80b429f45c0024080204d04651c8006080055d1654408036029e9c00100800a7f0051cc83660801e1704e22883240816ef50013e080a408011d107530881960801ddb03e46c81da0ffe58002002c2b8001808076db00c90880363602140004080257302ab048026559c18003608096fd00034c8012,
  0x6c6980042083027100035c804608008330069788008046e0800f604c7cc00460801cf900e07080c24064cc0112080944f0008b8818ea41f8c0120080392500718c80fc0562fc01da3ba1600040ca3fe0000c047bf8001e0800ad900b9dc800c0802f4d000b64803008bfe7f00003c801e08008410027d88026080215f0008a48042080555102204880041c6200003880b030000ac4839c001208000a708000c50faa59007e3a3a6401be08022670007a0811e40ad6c001e0e72e800300c508800480801faf00313880506053d8003410fbf000c82dd7600106098d79f00002483fc0ec574002608043a9032e308028460ec0003e0800f43006e84801808002391c63348006097138004c0800fbb000ff0816208010bb0828248018080327700669c803e1236800018080020b066050802208002ab26148c805c081f7870002bc803a08e560001a,
  0x6982f8002c0800e5d1eb5c0807808035bd01dbd0825e6dee3c00823f1ef0003208016ed00484c802203c2e8005c080296f015a1080100a389000d40805507004d1881f20ab5a4003c088d6bf000064809a1841b8001a0800dd500bdc4800a26ecb0003008aecc5000030801e0800655004014800204619001300800a990ec970824e84e1ac00460800f4f0032e8803208041f901f5748046080024100da28802c08086c3000ee0803c0f1f28009608001c10e4c048022080388000608001eb041d6c805a08018b9064b488038022d180018080040f08004c1004559007c08174a9000660803c08031c70066488048094a5801ca116a74033a026a30001408001f701a85880880d50a8009e080009d017a4c80a0294954003008011150231cc807a0830d3f00026880700801777149e38804272f204000e16e868001c65ecb0001e13d52c027e415b680018,
  0x8009074abda086188581500074082e5d9000668801c0b0c10004a4292b400060804e5300e45080540808c810032d8800a188c1c00740c67f7700000480900802353004d3c8006085db5f000220800a0a5d1b500000c802c080289f0101cc802808007db0505748020b2e4fc003a01c0500042b48dfc00680859e1500028c81962f2b30012e080004708004fd0d82fd005a01e0a0003085bb80001e08010b100ead480068b4af80018080bb2d000cb8803408003370b2b60800c07999800d2160dac009208045c7000ac080a2019a1400340966f5100002481aa0816af9001ec080ae080700f00489c81cac5611000901049f0002807da60009c032208000e0801a23001894801c412be4001a23f06000360805c2f000de480ee080011b08001cf0251e9017003bd3800480356d8000a70ae2c00360800359024a0880260800be9016cdc82b05db4840012,
  0x3c5c401bc02c5bc00aa080d537000b78804e080bde30002e480a0080ff2b005c94806204a7980042511cfc0004d9ccd40020039b0c00fa034e18003208139d500170c804808006170a630480700b019c000614c7d80030080665b003348800c08103270004b0800e0807f61010da4807e0b03d8003c080002508e300819c08115070001c880e601ecac005a0803cdd00f60880d8085e859000058843e080041900a0948006080f6610009108004080366b058788809e08002ab1d5c9c801e08000b3019f9080760800067741c9c802a0800b51029490804e08002bd058ee4804e080002f08008e105194900e00800a9902fe4880c60d41d4000a0800b03104c58800826b0480016080349700a5b4801e031740004e0804705012ef48024093c32100000c801e0800ac1001f2080189b85f0000e0f1744001c0800bb7754af4822e0f90c0004a61507c007e080952d00061080402977b00048,
  0x3bb310004c8bfc3800020222f400040804955036c0c805608034d3005d20800c04874802080a16b800380800d8b3cf7b880460391a4000e0eb9a005700803ee70011c08006080325d03b59c804608107470026e8806c01a91000020e851c0004b554a4002408fe44006e17a8e000040802669002568806c0801d6901f140800209566c000410dcdc01a05cae440010839d8400481414a4014a0803275002430800208426dd00004c80240a31ec008a0856d0004c66661800080836c91000368800c88ad5000540800313770528802a08195c006c03ec5c00460554d000ae3aa90400500801c8b00254c80a8080156b0094348018794824002407bb740064b2a3f40120080001d080006b10e06d031223e44001400a2dc00012052214003a080011908001f300f709001408003970bfe008076,
  0x1a7f6c000e0800397699f98802e70167c000614e8c0004e4002b4000c273054000887c944003c080012508003fd01dced00103ffccc0042082c2000b4908b6800360ba54c0002081a32d000cf88040080048101f0f8801808119e9000648802a0805efd01962c8012046fe0002a08017b90199ec8050080760f0001f4801e4dc290000a080026900af8c806e080ab0b000640809a0a824bb00000c80240802d6100099c803c08471c700012c8072081e6b900031880060a41b4015608005571f65f08452082046700012481b40801e1302739c80e0080067f002464802a0800a7500d1b0801c88b018005613e5ec00540801e4f00ac0c807c04edec00060801ea102f880807e01fbcc003808134d7000104805a2298e000340804d410010988122080214f000bbc800a080016f0226e080140800137080014b01f1d9004e124a44008201d26800a40236300028080591b0027c08008,
  0x260b20004a4915340010080c7cf00165c802a0828fc1000528803e085e039000094803008005a77dae24801803e5c4001c08020e700885c80080802fdd0067848046084c1830000788014081a4a700073080f408043eb00e4d88140634fa8008a1d849c001e0260a800287d0b38005a080048b0954e4812e0800649147f2883c6080028d02141c8198087d30b00010c801608001394e9b70803c046578002a0806f790017f48014086d1bd00004c803401f0ec002408097d90010a480623ef45800ac082d70003006b3d0000c080007f16db68802685381c002808005d50316a4801a08332e7000088800a04bdec00d8080adc3003804802a080742d0048f0801e080035b282b1c8030066c9c001408001bb011d6480400812fa3000bdc813e084f6430003308042080035504ff8c801ad04458004e0800d551cb50c80063012d0001e3f4f0408d01bfbbc005a0802b4b002f00805e,
  0x9a2a3b00001c824c04269400d036573c020006cb7400220800c730074e8806208036370837c48010080654b0002f4810a2a1180001c2ee0d80012608de400088f4adc004608038d7001218802408001fd0f5940801a0800a7f0284ec800a08005d5200e688018086ca5d0000d880320802659000a34805e08aac8007e080cea50055a4803c066cb400180801a7b063b048138056cac006cab411c00ce0800e6b004c6080e208013933543b480b60294d001ec08001a5345a28810049f908005c03fe20001080f9400072080006179fa3480320498f8002436afd00010084743d000210800e0800581b2af6c802e08023f3005658809c0800d1f0153608014080888500dd6880a0080e6e900052881ee188ad402865eb0f000200804a7d005c90804c08002b3080035b00f589002c080015d080030500c6a100ba08003470b902480520809ce9000bb8819208016390f70a4805a0800acf00a0b081c8,
  0x79caf800300b5f18009008056ff003f28802e050a3c000e202b40001c08001910dea68800234ff64001e0283580018080396b011f788004080063d0a9e30809e066094002868b8fc009e7f4dc800224210ec03a4184e6400060800d2d00311080302665700096080016707decc800a0800d1300a29080180801c1906d2608030080086902e680805acd04c40050080098f00d4bc805821633c00b608000ad018b50803a4d022c04acb598ec001008181c004a080cee3005950801808058c7004520801008002ab21f540801e08032a7000bac800e0808369006ad8800c10e5f000340813ddb0009788092081580f001e94806a1c989000d81359c0000e089f5c007c87516c010eb82e70028402f6f800420814563000a548004088fd400380c1c62d00000480520800685018ee880020832ad10008bc80340839e5100009c8044,
  0x8006a149e4b0800225addc00a27afc08003a08012af2ad35c807ac7fea0008a02266400305f164c04de08007cd4346108152080cff10003bc824608764ff000040804c143ef80014057580001c144288000e0801ee3061c3c80a808041090169f480c01edde40024082cab90001348034086ee9900012c800e0800d3d0013f0800a080006108002a109543d00900800abd04583480180f7a34009e023410000a454b9c003c08003d70d760480124bbc40001e080244d012c0c801e038238008c08026b30014b0806a1bb39400620601b800781fd00800ac973e30047408000c108006170199c9002c2485700142080040900ad34802a30bc58036c223920000c080010f0171d8804a6de97c000a17aae0000e088d17f000074800408012d10526bc8042083a68b0003d880504e6e08000607b4dc0072019be8000a080163305a2f4800e,
  0x803d2d007e9c802409358f900003c802c08181f90000d480246f1634012a08013bb012ba0811001d38000d0085a22d0002a0800c0800133080015d0182b900080820197000748805a080368f0008e4801e080009708000a7041f09002e05e9ec017608039b300428081f0080166d0231608078cc01b0001808001c10a3f80804a03338c000a080005308000f10464e90002043f240012031d50001008019ab027db0801a0827601000274804e0804a870004408046ab8ae400d81809b40032080646701fee0868206e16c000e0a7f0000040801337004f68803c0825541000d80803205164c00480823f9300032c803a08011ab0337c880381356e8005e08050ef0002dc801e08010fd001b908002bbba6c00ee08123e9000210804408000b52cf1288028080009505c238800808033350607a88028080043f08c538802a084c2490002948008044a7c00700808d9b00918c8008b1e4d4008408dc5c006666b2100010,
  0x8385c8000608051c10038848004041ea4000608001bb0299b8803c19a94000ea0815ad5001d7c801e0820b000b081d870001c0802581032508807e080003b052c2c801a0cf36800781ad0e800ae254584011408028db0035e481d2080017559aab0807208085eb002d0c808608027ef003220800c0806cc70006b880640808891000780802a08008c3005a9c80260800059080009d0506e1003608327e30006ac8010080188f03762c806c030c2402360f69b001180254a003385af830000c08001390621888022080023b080045d0108850054080a24700d614802008001eb080020b01230502320b72b800b41ae4a000200800ab52759e0803c050a3800400803feb03b298802c08001851cadb08030ceab3000220826a5f000f24800e08208010000d0802a0820dc5000334801c933204005449092c00da25640803164c38e4005c357a7c00242e579400040800859337554800c,
  0x8000df0150008014036c08002e0937e15000024801201f21800e602c0bc02264d5d40037808000ad067a7080860800b15001774800608015cd0708288018080035902ce58800408009234d6100807a51df4c0148050c3400480800dd5039b3481da67c2780018080314b02cd48801a08043cf01925c803a0263a00002080aced007c64800a805cf8003204351400120801b9d0028c0804211d6dc002a0803ec300f0c880a80a6c2ab0000088066080009708000ad1ac26500cc0288bc030c76144c00360809941000ad0809c08000610dc6788064279ab0002408036d1064c08800208038b7029744802e080107b033918808c09adb001e4081bd990003a8809e08011a700143c8216080189d0038c08028080483100fab0801a0800d2b00ddcc8076080091d002550805607f1e4001c0754140012112218001e0804c55000474805a08292a90000788048080008306eaa881341280e002c4,
  0x476a9800648867a0002408003350c67c8804a080143b00826c80c408006fb375a8c8036085770009e2fe7a4001c1601ac0030083cd090001bc80180810903000b4c803e0800f7f284a70802208021c700f36c801e080015b08002a100b0d1007801d5e000f09a9f800032a37df400180c0d6c00160800f4d002f408044081bd7900030880fa085824014c08195bb000184823808007610150fc81160a217001ba08020fb01283482000804c2d0105bc806002e324003c0dd6bc000c08185f50000c4800a12b3b800120800101068484800208003d70039b0803a08901c005055e31c000a6312a8001208003a100ec94802a63a47000bc08004a30d511880ae080361100268c8028080a5c1002b2c80e6032a80009408011590611e8804a080064700254c80b80816d710002dc8066080033d01a1a881f2080085da471748020c215b40048790e2c003c080f30b005944802e,
  0xa5454800365bbbf4000e080107b20c7a08006080359b000eb480160800b5d004f3880125a2754000222d080008a08010f102a9bc80a0082feb700006c813829a8c4008014dd4c000409e0c7d00000c83c608198bf000408804208016f91ddb6480083e7c1c00120800107c6205080f008683f5000050800c080136900371880060802a9702b154801e080b983000650801e0ba6a400520800101025350802c0800a1f086a68803c080768b00e780803c08016c301b3f8800408006651c710080061856940032467b30007c0b71c800660478ec003672a9e00072035e2c002008001fd10e62c8078080033d00c404803601ade00018080037114867080a0189090001408001eb70e87880700a7418008c063d30004801d2c00028080012501d37080740800ffd001d1883f62b455402b8131b9c0204088f1c000606d588000492f6700014,
  0x87da40032080020900afa880302c9d58000608045f7017a04804c0809ac300de0c8042080002b05415080200803aa5002110804801b7c0004c5bb198000c5afb1000080bd1000048085c3a1000130807608e449f00003c801e08000e919cd288054080062300d9e0806c084468f000138805a7336bc00ce080011b0e14b8803608027b3001de4802e080ac8b00165080140800fa71e9cf8803c08349150001d080408cb0b0006c080019901b46880c0080050900733880b608004550043dc838207f8d80056091ebcd00001c83d808001af13c7b4801016b33c00140805f11000434801608009d91d3aa88026080004319f42c80040800a3939f354808411697c004e0800a3d968a0080b6080135d01195c805a08000897feda0801008009ad8bf7408036080653f00069c800e0800fef0016788112080017f12de0c805009c0d4002e08007d300c1c8803c080080f009de080020801ab9152aac800c0805f27012a9c806c080002508004691ca9e50022,
  0x7d80400129057880016089a80700002480241ffbe4005c023f6c005249df580012081ab0900015c80c00806449018f6c801422700c001e08038d70447408006051f7c004e1206280040080092f003678815c080151f0f096085ee0814261000264814a0283b00048080001740db2080b65817ec0012081c687000190804e0802c57003014800608116030019588018080062f05847880360808c3b000734801058647c002c08089b90033ec80160801f0d00457880320212d4004e1529d800160800dfd001f74800608000350c9db0802c08001eb745e088054c7a7d00006080676f0002cc81666cc018001e0801ac910608c8044c44ce40054080067908006fb0043b5000a828018006208028bb09de14801c2bc53c017c0800f47000eec8012080008908000b31c67c1007c080af7f0069a8801208001e700f744800e08011d100198880240804d9503afc0854608002dd1a1bfc8052080349707b5d0820a,
  0x80470f00042c80420800251022350800c08002a10604c880020806073001a5c80760800b1b006018800c0ab3f000260808821003ee4803c07c5c4007008009f50019d4806c0232bc00180a137c00328df08000940800fd303a3c8801208015c105d0848002080035f1249d0808a080204700986c802808000a308002cf0f48e5001208071c9001fc88018053628005615f724003601cd20000612f25c005208002c501e0f08030080025900a8f0802008005f32057b0800408001f708005bf00c4f9000808c30800480802e97001228803c035dd000f0085a30003008009e3af4ed0812a0801b310757748098080393d02401484a40808fd50021d4801c01a4e404d0080010f02e7fc802a0807e43014918806421c030000c01f7b8003844cb18001e080033b080038b024e15002204417800240619e0001e0a4b14004403cd1c0034141b94006c080276b00bb2c8054080373f002b8c805c,
  0x80227f00775c807c080015b02487c803e0801d89004e7080280802ea3016f80801484fe18000c0804a6b0130c0802ad1cb0c001008004430085d4805008002ab76186c8082080026b014208805a0b9d8400120801feb0d5a5080d2094075b00000c804a028da8003c0943e15000020810c0603d800cc1354b00008080023b1d386080460800fad042b648138060cb4023a0800e2f682a1083fc0801c13007a2880e408acb8b0000908002b02cc40006259720001e0800ffd003a34804e3133580028080332b00b62880480800b8d003b88800e0874c4100007c800402def4004a080443b0199f080421c7cb4001e0e9bd0006008003fd08004190100710004080f60d0026b8801a080125f01c12c80240800ddb00cf1c800a0800295018c1880c234f9840096082db1b0004a8805e02163c01880ca7ec003606ea700114047d8805b227b7ec000a18771000020800e4b00ba7c80ac,
  0x8000b30379688002192d6c00280e0d0c00062410f80078024d38001e080a31f004bb480982e952c002e6ab5100060086550001208009850075b4803c0faf5c000c08066d1006b04805a080b82d0002888008125dc8001608008db00534c803c1c7004006008029c3000b7c8090aab9bc00320802a2f0281b080940f7ea801220649f4008a080058f391b10800a081140b00012c805a0235c80002a30774000a1e1c500012080157f1d1474806808090c100037c804e080060d022e808064080041b163338800625bd74002a30bbc8001466ebd00016080108700c6b480243d11b4001808058d50007ec80320cb25802dc080076d1758b08076026fdc004e0800851808518801208001d3080028d0379d500d408007db004934857604fa3000520800233009d44801242190800242eeea000302e3bc00024080150502b068801a,
  0x2fccbc00be01b318006c8e25d000200801db3002c30802e080254f071e44816827e82c006e040a3801360f6cfc05e8c1218c006008002590ba20480d2051df80002cab7b4001245e92000a202a8b4001c08360e500050480483fe9f400020800e95009b3080241c14b8002e08003a90cfc3c802c08011ef002e3c80c00803821000e748082081458b0000f080020235f4008e100002f159bd08018080887b001c80802c0304180046027e9400080805fbd0008d4803a326a7801dc6215e0010808f42f700001080601836d0066c0800cb302aef8800c08033c10645a0800a08ededd00003c8014080102100125c801c0805ed9000edc805426c2a400481108ec008a9c4920006c021b88008008d322b000038802a080014b080017b019ce5005a0800107013600800c0639f8001c2896500018080127100b28080540803d1b0004988018,
  0x2026800261f2a0c0046d53bd0001244ff7c000e0803383075790802a0aacb4007608033ad00273080080800277136b40808e351d74009e8f900800dc080002f080052710509102660b1b140030082d4bb00005c80a80271b4003a089a6010000c0809c08a508b000048800e0ddadc0040080015b080031d02451d003c08005812aff3c801a2366c0014e08037c9000444801a05fed000600801b0500241080881d1d2001200932a0003605d6fc00140605740010080016f00fc2480b00801e8f01fa8480607a34c4001c11352c003e08077e90076e8808a1000053288ac4853208002810350a0816a0540c4013608000b53197a0800c08006170b5a888002085a51b0002748010a5c8640002080564d0015a08028080008b0800185263671003208017b90015ec804c08004430046bc806808024a1000df4802a081e2bf00011080181dd7c00004082b0c9000138807408a7100006,
  0x80050308006a10042f100380851b6b0001c080481fdbf000120800139128764802e080336b000450802c0ec398002a471e540054cfc7e4011e0302a000080ab2900004080417b0013c8804408002090a6400809a19074c0068080026908cd4c80600cc33400be057fc0006809f67ff00001083ac08002ab0725e882a8262378003403606000020d3774002a03404800300e9a28003408005ab0453c0802c0800e8f001988809c02a4f0001e062e7c001c096d19b00000c8030080015d080036d02ddd5001280485800380800c8900585881a208007731bc2dc8218925f240022058cb0007e01e2dc0006032b38006e08039eb0029e48006027e20017408000e30127888088080bce100097880180c61980024080b7d1006510804808247150001e081860800337005a3c817aac416001640b14fd70000088012629c5c002e08004690047888018,
  0x162b34002c08016ed0129ec800c21218c004c83340c0008019c24008e080049d4ceb4080200b938000523f2c4c02ae0805e1b007a8083700800f4f001c2080360800f53419cac8006cd39080002dac20c002a0800347ccfad0822217663c017a0800869004258808e0cafbc007a0384f800340202e0004408157c7000518800a08165b3000b64802010eee4001204db60000c08293210003588046027ef40054084d51f00006c802c08137b9002f24804c1f39ec001881819c001208003d71fce3080120800d3f0cc68480381585f402a608022f700493081841f90c800ae0807a5f00096c804271ba88006e09eb3090000148028080402101e03c805c123b54011e01a238019a08004cf11470480040953640006080044501362080024308dc0040080067f00d4c480da0ecac80034426fc0017a0800cc700138c810e,
  0x345c00060080003508000e916a40101260800cb301d4e4807a180000b2aea4081c6447d2c0186080094f017808801e04b77403f8081a7970001048018080ac2700280c805a1b8428001c080157f0188a0805609e7a4000c0ac4a400302b1404000a0800fa100b9b8800c51bc100008080048b008a808078021710002a0800d2d00bdc4802a15941800520830e090001bc807ebe3ae8003008040a900f5e8800e213ddc004c080134f02f3c48020080004f21c014807c0802db50ac41c80aa0d9268000a01d6f4004e0802b6d003e8883b409c45000aa080d891001aa4806c04f03c001008002d700e9f4808a08151cd000cf0802008141d9001b108010096c30008486f7d80042023b8c001a080645d0015d08042179fe4005808000ad08001150160750086059f3000480801a8900b4408298080076d2e34d080ae2a5e14000607d1a800320802e9d0027648028,
  0x7b35d8015408029d7073e90800c3211c8010a67bd94001221e7a0047a0327f40108086dfbd0000f4804c080277300165c8018386f04003e12702800704b9648008c02572000165db82c004408075a101198c803c080de5b0019e4801609f5b3b00001880120800049046c5c803008000e90152348098080099b00cf3480420809c2f00563080ac0800049080017f0705a9002c0800655005f20803c08010c11833b8800408004bd9f55e0812608008e9026d2481aa08314510000c080f608000fb1186748558080013d08003e502af2500142c5cac0046cc3930005c058dd8009a08ba8ef0000248024081343500114c802605edb00012080b7ef00085c801816d4040030275d2c002a0807b010037488012214fb4003a08004c10bdc908008080003b113a40800c3fad1800ca0800a6f02d414803808000e908001d300fdc5002a08024af00d75080300800a6381fd108016080184d00407480b6019768004c,
  0x9c93980148090fb4300001882fa08263ad000654807a08f630003c0800df334b338801c080010f033900805a0800c2f5cfa6c80c20813d810003b8801808cc18b000058802a080a5dd0014b4801e080193301e2a8806408001670747c0813a02af2c01e4617d8400069135a80008082a4d3000ab8801c22af100014189ef80022080981500084c800885fbf400069d11580066080072709c25c8090130bc40018080014b00de6480cc08042f100446c8012d4c29000346031f800200800185080051700a7c9001008002ef4e928880a8080160707a928802008a95b900002882a608016db003a1c8162080025111940881b001fad8000a08178e700009c80086ff6d401fe08017230d33288088080083f01d208800c080011b018240801e08001cfa2f594800c0ccb94005a6683b8004e0f1b6c00780800c251a142c805a17ca7800bc0b7380000a08008f50ee164800615d2600044,
  0xa39bc00489bbb540008080096b09c07c812c080023908003010135c502a6080022308003d102531900280831f2b00004880423e03c4006063aa4c00f85dda84000a08005b300d56081820d2e3c004e021a00003004556000a00800abd0f816080307c80000066080469d01f284800808000fb12b1ec80520800c910151808036022404007e1c94b801ca7a278c004008004d507827c809216262000543db908004e0801a23007364818a080074b014ef8802608003d70066dc80641404fc001a9382c00172080035b071454836c08001a307316480383122fc000408021e90135fc803c07d9ac0012bb3e9000120806c31002c4c80020802c5700a68880100457c80104572660003c082865700032880160800c77004434801808001f304401c80260801e4d002c00801008003d7020160800608000ad2d807c80086b707c001e0805567000a18800c86bab00024,
  0x8022f7011958811a0800c7301460480f208011a1000e90804608004c7762edc8116030778001c08071fb0002a080202701a0003008e135300004080220df7ac000c080020b08004a3016015003c2e78740026229460007003d5c0003c0525780038080007f080017b0e0a89003a0a8abc002008eb5c70000148040027714006e993f08002408004bda160808018db1f30006a080040900468c80ea2b8af800800a03747000008824408c22002ae087218500004c80700226140098727fe4000a08000df996c60802a080ace7001aac801a1c95f80352096a8c002a082c97100006080380e5030000c93f7880076080034700447c80140853ce30001c480600920f3500001c80220800aed009180801a080050308006230038b5011208618130000488024031020004210917c0032c03a78001804e2d80024080028d01fb80800a87774c005403e7fc0024,
  0x80045d013738801e0800b6500227c804806490c000618000134badc08066080010700da8c80b20806a4b0163508008093a000004082528b000408807803e988000c0801edd000f908026065444002a022d500006adf9e4001608004eb013ed880240804c99041c10806008022870025b080682cf1400040b7f5400264080001d2d5868845008c6d9d00001882160800dbd01ab8c802608296d1000aa080700801fd316d700805c0800abd1cb6e8802208008bf2461148032384f2000060802d3b00070480c6b7af8800060802947003cbc80165de850005c08005d11138d880240416f0000a08c06bf00002480a40803a4b0007cc8024746efc002e0443700006080a7c900021c805442b1e40086144af000065a3b44002e08194e3001d8880f00806283020058800c0803ebf00d0b080b608007c3006484812c0807b9b0153f4820416d1a400fa08028d900393081580801279001240816c,
  0x801df5000a9c807270fd0801900801da702f298800268c9e4001e08004bd009db8807c0801b6b095dc08014080283101ad28800a0803607001d34803801e38c000a51e580003808035c30016d08046080006b0281f480140499e4002808004c11ff28480200800c7300281c80060810e530034c08168080040f0f8830828c08022e10137b883680800fef07706880c03688d800300800a970338a8801c55cad0004e0d41cc00060801655012f18800e080260f000a9480421575b8007c08000670822f0800c18ed1800360a97bcf00000c80740858e2f00008c809a14a570000608146f5000bf4807a0802be7019df0800c083f871000268805e019fa4005409d83cf00000c80020809e3300e450802208296b1000114800202bd68004eb3f9e4003c06a4bc0048080403f0081ec814208000e9063c60828802cd30002a2cfa5400088658940094772ddc0290080dfc700022482a6,
  0x13f3f8002a057d440048399c9c001210e090005041653000420442c4003c080027700b0b4804208008a50cb5d0801c12fac8001a463bd4003c019f6c0036092d6b5000040804e27478c0012080013301228081f008002a102e02080da08003292108fc80302492440052a2c8e800b403a0800044da3ba801ae080003d04194c80081cd24c01c20801021002e58802a080064700328c81b036f79c000a080159b02ba40805a22c6a400380800c5b10b0d4802a03d79800520800b2d0034ec804221a4a0001e8a18b4001e08073850118988018cb3c280006046944001808001a5008dfc802008038d500230c800a0800df3029c888012344f4c004430be3401c6082f7ef0000908252090804021e1bd2d001de0800d4f00429c801a08ca6c1000020802208012bf00b10c802a6aa29800180800647025338800e,
  0x803b71006270802a08004cd0040a4802a081e58006808007f7001ef883f408008f900ad70800e26e64c0012080524301825080840827b110000e8800a22763400180b20bc001a6c7e50006c08014cb002d38802a08d0a77000034801c080028d167a848066080570b005ca0804e080092305b4ac8024045f8400ae20f820014c1e572801bc415f7001e008000ef52d1b080342000005620808801809d0279000018802654ea1c00280480b40026243a1000041669980054080281b01c0e080020810b8900026c8016095c08b000030805618adfc00161e8778001808133cd0002b8803c120090001a08019b500152c808e0802141038b20806e0804a8f000cc4807e02b71801780850080096046d1c00bc080883700040480b2080042d81e4308012080082106e7cc816408021dd10400c835201d640003605d234004218ba30012608000470333fc8066,
  0xf194c001e26d6e8007820f228008208000a303e93480480844f0f0000848080d3baf4000c304e6400ae02ea30000a292af40050080075511e06c8310080028116c41c805c4664a40102532a20001e08b87fb0000748030080990d0044d480760681d800a211270401ee080510b0003b880103ea828004408b889d00007080220db8f4003e080035b00e1b0813221da2c003a139ab8000c1602600012082a02f0000548108080109d0225fc8276080005904da0080480835ee10003f080180800761020ac080864618ac002a0800ef9001060804608035090005c4801e080027703ead88038758f780030bf210800600a2988006a032b2c00440c13a7d000004835408099cd000604805a198e30005e0804801049e848096080605f0024a88014bd65c000103bfa6000202472e0004202a644000c0803445001c0c800a,
  0xc4a41c02a608005c90146c0801e3f04cc001c083ee0300012c801408117ad00024480c008004070237f48028080e00500171c802a0801ddb001b0080962f20d4006c03045c020008020fb03797c8040092fc4001e0800773794340810e080015106ca8c80020803e2f0029e0805225d40c00380560e402860824f53000c00805008017d5001a20810008000b508001fd17fca1016208001a508005c900a02d004a08065c5007888802208043cf00bb74803808180d70001c480040806d250027e4801e1a481000f0082bf550001508002087578100013c802408039a701852480a208008596cafa0801608006490a4ba4800e0976e8005422b3b000587e9000044ca51748003a08074e7000624802a080120d010fe0800e5416940024b6c4ac005e08017a5001380800808002f9047f30806608abaff00001c824a0800101034530824c08c47f9000048801a08086c300daec800a088050001808000ef08007d3014101000c08003010093a88002,
  0x8001b701a4d8802a082a5b300012c80180803b2302cf94801e0cb6b80008080635f01e148802e0800305007fa48014081c4b300052c802a080189d002b708034025ea800a8064938006e2cd9a402a631591000040809e2d000a0880120813a5900083480180800d1f02241c801805121c00a2080000d17fe8080480830c11000090802a0801139001d04802c06a3fc00be08016f723614880f609327c046e88e600003e08003051bb6ec802208038c900dbc0801488d728003a08016e50010ec8006035118001430e750002e28d07c000608000e314d3188068080b9ad002a8880060800ad90127b4800c29b8d400ba10316001301fd340006e1343d4002e096fe47000018805008009fd006778801e0bc1aff000004808208432d90000488156494c4c018e0ef12000060928540004080016f07f9ec80560800b5d00dee0809008143e10027808060080877f007340805a,
  0x653b800320802903004db4806a01c2f00002021c3400580800ac100db24805c14516c002a08009a9001d30802202cd0c00060803571000ba0803c063378000e08008230042d4854c20e79c0268381c2400722071800026080c61300377c803a0800a31004740803004bc600002083af40030080154904d00c804c0e846400062c08f8003e083ffa300013c809408009eb0024cc800208003b91472f0805a0802f29001aec806430f9b4005a0220800002080010f080045502665d00581f668c002a027c480024048030005a080099b001eb4800e1ab360005a080ec4d0001c480220801d990078a880f605f5d40012046d5800800800fd901952883367606ac047a1eec48001008000ad3cdf38800e08009430cb314801e080149f00268080ca0aa1540032080022d45adf88034080229d000660800808035650005f080160a03bc0006,
  0x830cad00020080b82d7a10007e1fd0040024080009d024414800208835c300003880600800815001bb8815010c1f8011808030d70006a8801adb9b9c007601996801081221a8025a4076d4000608a8ecf00002880340810217002520806008002577acfa083a208018c10e05bc803802a1cc00060811617000820802208007570154d48036080089f26d5708060080015b011cd080380acd00001e080235900e90c8048080011903c1fc80160801a110f22688006656814005c0802c930011fc8006080313901721880225e7514000808039fb014dac80700804adb0248dc80507eacb4007001ce540030594fe400ec04371400a208037d5009718856e47f1e40002080006b094dd88052049a1c008606fc380034080f2ed0000f0800e6daa04002208005cf045b108068d51360001c08001af8861e8814408073bd00792080060800d1302a6848014713cd40022,
  0x986d81000010800408011d10070c8802408008c3058e0080020809b51002134800c080397d0032d4803cbcd42400489f50d400a60568b0010e0805261002cc4807a080df990003808606917fcc00be2d69a8011c0a9dc0000a08006bb1635fc807a080074501dd58801c036480002016b34000720800f25009f2c8024080022d0090c4807608040210015d8800cd6ddf0004e08066cd00d0bc801401d2c40004080096b005994803e21d708003c080098faf1170801c067ed8001208010c902fe2c809011af0c005061c1fc002208002f50506108018077ac000b40805d47015c7882be7e0a4402ae080946900028083644043e800380800dff0343b88012084554001c0ca47c002027afdc002a4b9de8000434e7b0005008016752d827080040800e21193398800608e1f4003e02ada00058039a50003635a45c0002,
  0xcb69f8010808033fd0610e882260b5df4023008026290b0c148028082d6a3000b94802054019c0018161dbc00705d1344001e080214f005640803602235c001208007cd00303082180800095026300802408028df006c8881d40805d05000bb08042080570b014f54801601b120003c0809efb0054d8806808006a3005a08804208070a500e18c805e0800fa10043c88036a0d96400920801979002f4880180800c0703ed888016080004f02f5bc8014aee2b4000405f9dc001284d0080012080002f06bf9480180800125487a6480683a0d5c0004b6139c00b6374900002e12474c0078100001323643c87e20e6770005e082997b000144801a0800b930a0900800c080730d0006b8802a080a8fd001604801608015050011e8801204c32c003206e7e0002a3a58fc00300800e1d003454804c083e179000624801a08000b30800125015621005e08fe8c001808284890001ec8092,
  0x16b73c0076080729500ba488018080486d0085c880062afb7c00f2080b17f000de8800c08007c90306d0808e0801951013ecc801a08000a304f06081ae06363c027e08177df0006988036510bb4000c1d18540042080624b0026c0803c01cc7800040800355298440801a0800a3d003d7c804e589910015679839402ce27e8980014080019908004b1013a81001075b460003808016ed0cc1f08064080694f00eda8804e15486c00140250dc00462c551800180808af50002e88006540084002c0d0c1c006c08110930042a4806491f35c00720800443312240800e08692b100002c80420808c1701012082ac0801615155c18802a08035400580805e2b002cdc8054080a56100248480241bbcc4002008003730180c4810c09df43100000c80a215934800660800773060c24801a0802821000ea880823a890c000e08016252f87788006284b24002e08001510b7030802c,
  0x82028100015c807429f80c00460804ea1006210806018bf70002c080025100a648803c08ad9d1000040800a080d3550018fc8018080014b04fdf4805608011d101caf0809608005ab01ea2480340e022c00200801bef01e034804602a45000fc081436f00289880d8080159b0c2bc883ae0816da1000354832603b1e0001008012af1b0f00801ab7230c0004080026b00e5a4803208090730007608010080034762f340801408730f1000028801208011a100287c805a10db40007008019db0556e080de0808563001b3c8014080018d08002e7018d85008202935800962809bc00ce0803c6b000e50803601adf400060818e03000c98802a8134040040080011b2b9494806208002b301c9a08052dbb4b4003260833802bc0802b3d0b20e0833e080016700d654804208085f90006e08030080158f0013c0806a0805683011f34801a089857500002880360e2484000408189cb000174803e9c1dc8001c0802717000b10803e,
  0x8001675e1100803e080039706bb0c80520801d4101f1a0806607c5b4005a196320004a0800977912d04800a2f02c8004a06fac4001008069e5004a94802492bbcc004a09f63bb000008807804349800180819d170023f880280800d2b00cd0880620802b5504991c8036191cf8028006a1e8021c4b5f7001a0020d5000d0080009d08000df020131002c1614e8012405c1f000180805d65000420801e0c036c000c081735700038480486aaeec002007944400240804847000bcc80940800065056b8c812e12cf50004e3abf5c00540249a400660260600024080051b02ca88801608009a900252c80780808909000624802001d29c0550080112d012dbc80b0028bf40082080083f017868802003dc8800280801bd7025ed88012092c9c500003c80126808e000140aa2b8002808000a308000bf0227890002c0f224003c0800e7d01cc648034,
  0x30ee6c00480800b8900c01c80460800a810015188134080024b00634080e8080001f079d10802cc6b9f8000a0815115000f9c803c080033b00ac748056080191b0d11a080e808003f505445080ba0801b4f15630c80b0cebd9c0030080f1ed000e6c8312080417b0009f8812c08159ad000220800a080e25b0002dc80426979c8005037f058003c0801835013930800a08039a702604c8074080359900139c809a0800209019200822208006fd04428c803208030a300048880160ba24c0014cac8ac003008272b90001f4801834246c0010080398b00f12c8012080010d65331080601e9f3001d60802867000f448004080018d019b24802a080069d6d7928815c61e7b000fc08000c10513d882d20848f2f00011c807811dae4009c0eb9dc007e038e1000ba023e4c01f20800833166ca8808894d208003c2cc0d0000e08007ed006a34800c06edd40040020a9c004e08024bb010bc08060,
  0x13e4b400600815c1900013c812c085c56f00003480cc4d59c400ee08016450018608018080316d0122d0800e0a50bc00541e52b40166308d60000c080143b015be8801e0800eb70019ec803e0801acf007ed0802408066f5000578800c075d9000be86e53c030c06d914004825772400300801f0f006b34804e080031d023370802a081090d003864803e080283d000bc080428e5f44002202d0d800060806f5300a884801813f14c00ec23830401c6123d98008a062f7c004408006cd7c2f7c801e0806bef00028080720800f4f39e9448042080023307afa880286a6ff8005c08e236700001081fc0800cc701132881d0080e7170001488064080007f080016117457100380801a6b0008c0802a081b45100052480582596bc00500d1d4400480a766c007eae8750000a08002bd3fdd64806008033fd0011ac804a080044900ae588280186ee8000601c644002c,
  0x8008e904d4f88028080042d0a3f08806298c66c00580800295006c0c80bc53872c0004080026b080065b00602503440df3ac027a08084050001f8801e0b27340008194ccc008e0800337009000801e080050901c47c800c0808e7f0007d480740a8764005e9baf18000e085d1bd00002c80841edc3c00485160ec006008190cf0005a480f60820def0015e880d808019fd0013888184084d551000150803e079ff4003008292e500020c80163bc838003002d2b8002411cac0001405805800104bbce8002c08e36000240800a7f072f3880b216404c000c3881dc006c08002ef1fe4bc816a0808209007c1082dc0a46299000008824a12e43c000c080016708004e10283d50066080ef270006008024178c3800241a76f00060080157f0022b0801e21bd6c000e09f5480022099924008c08001750671d48048879c7c0064019bcc023c,
  0x1a8ec00d4080fbb100041c808e4c81b000560804d59012cdc800408007e1002ed4800e0801da5004480800a0812d73000174801888cd3400420819b79000c4880248dc8d00012a8c6b40002080019102fee880400801d690010988054619e60010a080082702e1cc80664b9c40009008005ad0828a080d808036370119908046080098f135dbc81a40706d40162080357d004b1882240ba850001208000bf09397c81cc0804d2f02f10c819840ec6c00385cdae4005808201fd00048c802015db2c003a0800c25123b70803c147888005008210b3000088805808080950124f8804808002dd098b68801a080917b001444807c0a5b940020434b84004208012b50161488054122720012a0910a4000235571800240f6a4000341e58c800a80806d3f000528800808664e700017880c405bb9002224ee1fc00140802bf900346c802a0802149018bb08084,
  0x2b644000e08064850002f0804c0de108005a15db9c01d0235d44026ab9a37004c808102290001a080240800f07009808801802d958002e08006fba1a2348036080002f060420803c03bfb8002408011d134ba20803c08006d90f5e388018197d48001e0805399005f94808004cb4c0028080015b010134800608012df001aa0800208008bf053da48012041d38002a1feeec00400800ad90b3094803008003972c1354804e0800a9904e318802c3dc510009a080022301a04c802008005d50030d4804028be7c000608002f900573080ea082214d00006c804e08007ed002ca080ba70ee04001a080b443006538818608001b7034dcc804c464b14006c1a25e40024d6d0f4001e07afb800120222b4008a080003513470080c001c6800042c5d414003c0801ca5017c1c80544bdecc0048080049d00627c8006080014b23ba4080180800851008c70807e,
  0x25aa801e0080042d0069c8851c6a6840001e0840ab900016480524839600012d658040006090d95d00003080b4a14b8800180800e1700ece8803c08010790851a0801e04f4c4003e080366d00269880126456dc00040838eb7000204800c091ccf3000024802c038bc400220c0b880024d338c000500804e2b006fa08016080003b08000591d5e85000e0a215010000088046080ddf5006e7c8056082d20002a08073e5005bdc801c08f375100003c806e0810b95001888832e080d39700017480060800fef03543080a40805ebb01dc3880280533e80006720b64000e17ba5001c0080480b002190826004c8b00048308fc00012c88fac000c07a6cc00640801efd010fbc803c596ae40006084108006e080010dda461c80f602813000300d5fb000100a0e30004a081246900137c801608011f517d510800608437450000b4802008128bf0013dc804c,
  0x32a6c00146f60ec001c08043e101833c80300801307016bfc800202d0080078080c8b70024f8801c080002b08000c5067c51001e0804ab10010a4801e080008904f308805a080163900d7dc804e9843a800320372040022080817f00b1c080060753fc00480bb74c00cc0800a39002acc80e4080decd00159c80aa01a89000a8080037708004090168a100220800805007a7c806e1bde8000960240ac018a08004a9348fc080f0080025f0d40a08564080098f003618800e0254fc003415d494004a080bdbb0005808018080169f00e6b080121ae8d400226c0018001ed8cdbc005a08025cf00f738800643d58c0026080125f095960801042fa80009603cb34002608041f900c548804c080008b114a5080720804efb0297cc802006ab5c0010066f6c001408004eb13b58c803c08021c11505a4802808001390d4f94800e080074500c860801e02f024022e0800679015ff880a8,
  0x1610d4001c712d0400560801247002728801e080048134675c8010081cd2d0000b4801e0806791001860804e0802ee701265480380800be1019ea480060bd9e800a298d8cc002a01a0f0000a08000bf70439480303167ac004208043cf00172880380816cbb0000f8803008284ef000068808a08008f94079148108081d003000b0c816808004cd003dc4842a21e760002a0544140048080028301491c8050085d35f00002c8018080d84d004eec8018081072900389c802a1a6e8800f00800e5d00e2888018042218004608008bf003f5480140824d6d0000f4800a080403100ebb0800e08270e90000a4803a080a247009240800c06cf18006c4ffa10008a08003c702b3ec8054080008b080020b18ec050020127f9c007208010a3002ab0802a02c3440346080295d000bd080d4080079d09d828804e02126c01c608005f300c54083e60801d6301c99480d20255d0007808000956153a080182cbc10000a,
  0xe30cc00700800d6903852c807208001150174f0800608002f5014514800e793168002251fb04000e080011910d2d88030080068395d7d881600800101080017b131fb9000c080c4c90007b080381883000072081700b001bd4800a083b1ad0000a880140808fd5000220802203372c000e054e8000a274fddc00ae8240200016080015d0bc994805aa0320000660801ec5001104802a080019908001eb0275a1034409794d70000288324317c50003a0a380f100000c8032080013d01c9d8803c084137d000440801608009710ec22c80ae080011500cd38801415b110001e08000a308001b10bfe6d003608003b32a1088810c0801c99002850806e07853c005a08004a386a740805e07f23c002408cdfc00b60802f83003ad0801611ee24001236ea0000780826c39000270801e03971400a808013ff2f5ddc858a083a54700011080700a9830008c165148001c0800b030bf1c082b80fe0d0001a,
  0x57227c002802dce40002080095f0db7d0806401bf1800120800191080040701a16d000c5553b4002a19d2f8001e080366d00f9e4804e0dfc80003e082b6f300007c80220801d4b03144080fc08941801fe0800d7902a0e480b43eddd4015808004192cdab481f8081399f0000f4810008006790023c482ca0800dbd05acf0800e080236b03a7ec801e0272f8001c213360000e02ed6c005e2e0818005408f6a000143336e800300809b59001b08801c055b6000500800e7d012140800a46f7c4000e0607d0004e0800233008e94804e08006f101c988804c076a4000060605f4004470e08c0096080abdd0061008172070fd4002ca39744056a052f70001e15871c00160802f450009d880441fdc0000600800455004ac0806a080d315001194802ad863a8002a0803cf70003e4803803c2bc0028080017536e1248008,
  0x21f9400306f97b4001608003d10053d0803808002930800481014d2100ac34e46800d408004430800493003461021614cf2c043e09216801aa02e0f4000c0f011c001291c4680022081f2bf001314801a08019930207b0801808035bd07d840804c0803835005d4880b408001fd0666c0803c08001c1027fd880120801c2b08010c80241356fc003c639f24007804c704003809d859700001480400800647c3c05480240819f5b00030c800807b6d40078080044f5305dc80221d5f0801700804429014a288492083529300058c803004975c02ee14a9e8009c080009535bb80800a080013d04260c806c4b6dbc000c0d8f240030236184001a801dd8004623ab64002a08002a51898b880022bf79c00420800eed001a808124080263f041898800e1e73ac003c080006b08000e92acd4d007c06918c002408019330017948078080c953000c2480063d5c480032,
  0x8029750013bc81bec535100478032b20002601ed0c0046080332f014a7880140841e810000a080dc080003d080017b5b83a9000e2757bc0004536cc40002189e8000300804f810015a08040027c6000080c96d0000479486800080805bfd00189880120800257038054801e0800dbd16d7f880a21bc7fc001c0b82cc000e082d00d000080801c0821451000e28801e0802287079d34801a04ec0802e004de9800560800209028e4c809608009f706e8c080a2060c14014a08000bf0b62a88016080463904d0dc801e04c200007408004c793488880b2059a3c0050328ab40192080037175d2d0821c080011530608880a0080110506a518800c08076c3000420802408006d900d2d8800c0805b79005a0080120800cb937dff48002772018001c0241e000027b4bd40046080164f011df0804e0981cc003682bd08003c0bf0d000061887b40074,
  0x8000c5024b4c801e080004908dd50803c08014990a8528801a0804ad500a654802801fe3c004a3b546000062a0f440118080692901e3848702080001d080001f1e4f2100060a66440168080285100396c801e080016f07ea68800253faf400480801d390028f4805a926c0000720823cb1000524800a0527e8003801ee7800a80800d0f02d538801644e77c000e08016e1056f0080180800071080019107a6b1001e62225c0028dbe8bc001208002091748a08002080468b0066048012484478002215e07c00560800a49cc13e880540805453024620800a02799c0060080259300648c80da080955d0005188034037b90000215d0b4005a085a6f500009880640800133013350801a4c81940078080500300030480241042dc00120600200012080153d003afc800407689c006c351b7c0026b0725000400df530009008005b31aaa50819a3c079c00b8,
  0x82f90b00010480222f44b000128c103c00560803055002fc08022081012d00023481227ee15801b60934cc00d20293d8009a0800f4f00327c80f6080018503973882a2080493d005edc8274080163d001adc80080809e230033a4809a080c96b0013f8802c144bc0005e0414e4001e08dd9800240801c55006000801aadb7e4001e51d750003605d574000a08020ed061b30800208063ef021d7c8046096780003c0800d550092b88066080cb99002cdc8026080025180c6908030376cd005ce080195b1161b4833e0254a8009608001cf01c594800408090c50009b48002c7aec0000a02367c005019f30c001c1eba9c000c08fdc7500003c80020804a390017a8801099fd98001823dd0800ce080164f017cfc80160800107076f2080300801d53002ac080900801d35002be08026163b2c00345209140012128a1800185bcff80096,
  0x8123eb000a14804a3b351000c4c0424801ca0804e3d00034481d8080c57700092482fa31287001d4080088313b2588008080470f000b488072698b7c0006080551b01107880360860b4700005c802e080006d1a2da0803608936f5000024805a08000a3034500803e080011501022c8004080d6d900059480660800061224d9080c0080f4db0003f0803e0479cc000608043b500a438802a144014000c083ba4f00016480100a5d5c002a080640300862880f002a888007e2265e4015e0800af115fe3084ce085814d00004c824608013df00d4f880820806b750024cc800208003df004000803c08000a3375e78801006355800244586a0004e0819cb1001a348014081cf4b00007c802a18db5800465a3a8c00600b0cac000e01d020004c01ace8000c08001cfc1be10807a02f3a4001212ab08001c08001cd051360803008190850009c0803608025810220d4800608002930232c8807a,
  0x80442301e2d08012105b34001808015431ca394802008075eb01085c804c3c8ebc008409c6fc01e835e42c0454490fa4002c080d01500705480880802fe70090e4802a0747480008082263f000178808408008c30109f0801608147a100060c8078c9e16c000808002c5032b7c8156068788001602e94400320809127001e68807e08005c96f304c807608037a3060f00801a0da774000a45b808000608000670cae548008097afa900001c802e080045d0474c0807817253000da0801f9d003cbc80e8080a58b005ae48128080048ba4a9d4854408000d343d094808405baf4007808002cf019cbc80300802c7700d8848006080621d006c90802607d83c002808141af0004bc80080800e091d8ae480580800cf100630c80960882885000048803e0801bbf004b64800408091510019d4806e16fec8002e080e9b9004d94805a02a55800089da9780006054e740012089f68003a,
  0xac4c40086080309505fc1880101c198800142c59a0000608000e50150a480900381dc05f4082402f00022c80368027e0008e0b39f4000608021e5136668807204c6140006083b285000168807820b45801940801381002230801c080013776df58800808102bf0013d8807802046800343d5e70000c72ccd800260a2e44002e08007c310bff0800602b9d4009201c5200052106a04002408002c5919b9c80680806ef300821c82100801a2d029a048264c2ea24025e08009fd03dc00801608001af009894802a0800ab5155e80800c066888000e182e0400220803b39007488803e080c9af005fa4801c18e79c009c084a8c01580800137028d8c806027cf440010131bd40026082c24b000440800c08011ef0060e8801008866fb000078802a080d2590001bc800c08006d900680480540801a6b01c1dc813a08b2d5100008080460977be900000c8012,
  0x9e85c023c49217c02f201ddd80008a9bea8001e04d8c4007008035330021b4800608000f1597540816a3ee91c00700b5b2400422c6e38008a044cc4002c08008330041fc801c034b84003204e9800036107f9c005e089b5b70000a8803808000e908000ef048569003c384350016c170d78000c08039fb0025808020d12e4000ca08c22c00320801d35043388803c080aa5d0056f0801c08254d700058880060812db500131480aa080024b03fd88802202ca8400800800329470a2c859882890c0002080098900f2c0800a08047dd000c24801a080009d03b2b8803c0808ebd00050080160805323025f2c8012080011508003d70590110048080033b0089a0801ebc6e74007e0a8bb800fc0800161053d90813e0802cad08a09c800c5d2c94003e01fca000464ddfcc00440800cfb040f4c804e4748b0000a08002a505bd7c80b0375c7c0064,
  0x4cfa0400f205a760020a080010f028964819e02e730001e047344004c083d8ef00009c80140199fc0006076b380004080236307ea808054080011b0834a880361f014c001e08000ef0800233056b510002080e3ff004d748004da283c003c0800f4d05537480060803e23033c60806008000b508000e9178861006c08135530000d8800602253c009c02900400180fb3dc009e0802d1f000688812c08017e101e10082560801357001b6c804408001a3648ab480280800623019134802a46aa780020101bd80052080085d00a43481ca0801369022eb0800c028af800b42f9ed0018c0800cb9078a78801c08030d707ed2080382040100004081047b000228803208013f90012948010088e6030000548096132fa80012080556701413c806c08a3cc00020f7bc8001004267800380f63e802440289200032237c5c00720802ce90044c8802808030ef005748805a,
  0x266fc01ea080017f256a288068082ed3b000068801c080065ba74090803208005810d906c80120c2698005a590504002a0803dab056cc08054d920580046436b8400260805989006440801601a034006c3e6d6c00de080027708005db007e01003c08016af0017288006080105105553c8002080092b035d9880d202c3b4000c080856300f9f480640803c5b01fd0481b808170ff000acc8010598a9405488f17fc01ae02ce0800120800a8582e90c8020050b0c002a10000131ab4c0801c0803b2d001788800609ad640042706848001a05035c0048080010f21721480a2055c70006c523e98011419f3f0004c0812a5b0003d880307d9d180002b2daec000a9b57a000329055ac002e08225d9000d208002080035f00b254802e0805b2b01fec0803e08031c300ed94818090c13401bc080505303babc8268d51c5c000e080010d03df60808e,
  0x4bae6c004e08000ef01ae08801408068e100761086b494ce68000415ba60012298170c00e4227a04000a0800013255a80c018088f10500003080120800e8700131480620800d81001bf880760ca77c000c01b60c002a0801ddb0009308026080575f00044c803c0e9c14005808002cf50a954800e0800089080008b020181005208019990063b48012081fc270004c8800c08007b501a520806834d290000a07d37c00a2080000b08006792456590048080007105ff58801e0803f8b057c3c802607ac600070048d8000203665c0015a080031d08007610053ad000238013800460803eff0009b48026080026b0118f080220811b63000894800e0902de1000010807c080023b007b18801e0825ebf0009e4801e40000034a5ae0802401ee2800b6080011502e1bc80820801c2d00958881f449cb4002561283f400b00800a7508141c8010080349d0031ec80120802ae3000750805408276bf0002b8807e6b184c0050,
  0x6db22402a61839b800820806317000564805c080370302b5f48034080023b00acec80b408022b70009e4814a0803635000e5880da2221dc0010080016704fd4c80187daf0c003208003fb00fc40804c089c0a7000018803216ba1c007c0801669008604803e080521b012d10809c12d108004e080a6ab0013dc81f608067030004b080480415800006082741500020480380c56ab50000048004047fdc000e08019a9068c2080ba18865400a63aab2001be080017f145f3c8072373540014e080a20700072c8338b4f03403520799b0002657478400300507d4006008ba10900002c800a0821fa1000270800608000e311010c803008029e90124d4808608002a50a18a8804665f034001208011470106f880080907e8002e8dcccc00c20a79f8002e2eff8c0042080191b00d9f8807808619eb000078804408008cb00752080602327200024081635b0002a88022,
  0x671dcc009601f36801340800c2526146082320db624013e189d8000240aaa4800b008001a31fcda8801e0805cc300883c80105a2f1c00320a994800040842bab0001b08024118a280014080006b080022303d72100120800a1f00a504804c08006f704f7dc801a0253f0005808001f7011100801a0de4840036080a3fd0018e08066080b85500238c8064080059938fcac805408051a701ccd481e634771802fc8635a0004008002b3190260802a0800de54eef948050080065b060eb480840803607003dc4819208079d90010c0809c3b0ee800303ddbb8000c0802dc5000d708022098874006204cbb800160800a9904ae8c8006082f9d50000f0803c080afa30016f8802a37fb840026080d3970011a8803c4b17c000309cdfa0002408005a701901880543bff50000c10000117a77b8803a08042970009848084076df401381316ac0146ad7e200126,
  0x80c367008f84802802ecd4013a01c6d0002e08010873d8dbc803060324c0066970ab8003601b56400ce0801e070017c0812a0804d33003abc802c4f6754001c03b844005408031ed00c08480b00a8df400120208300060048d9002ca5ee54401ba08005e71f5888800c0ea630002408907e1000048803e2f7fec002a08004a900ee1880a60801003022014801801aa9c0078086e8df00006c81a008017b9000ecc828e082fc930001d08064080004908000a706250900060805e270017648066080a2c50002d0801808001c901d3a08012080031d08006070071650030b499fc0032080006122f538800408003cb0091b08042bdf3e400a410b8ec00d00806ddb00032480de080042d406158801e571794003808001d30539e4812c08001990290a4825008103270006e4803e0ab4e15000008804e972bd4000a06cdf8000202cf2c0040243edc005c0347740004,
  0x1cf494003e080810d003a40822213fa3c029e0802f7d00d2c08050084d7bb0002208130080107b06f240800202bf1c00c608003a104f0f08028081d765001320805c025df800be01e1bc00320832dd1000508807e98bf340036080151701b8e080120348bc000c1f178c00420804e1700bae0800a0c8ba400cc29f5d4005408092d500dcd48042080014b08002870253f900181b1608006608001a502727c80680800737009424801ebbedc000a60803b53002cc4800c28364400f208085d300d988809a25b30c017cd70e0c035e08003973644d081da0b594401040cb56c00060808b21004c18812008025e1099d88800c2f00300052080061f2ceb84804e12237000a81b4f20000e024524000a080040f07cb908008432e20000c0855280064c36b400044137f68007208001c9080035f00982500180811ccf001754800a0ad670003e,
  0x39b73400280582cc004e0807a57005370803c2d7d28003c08013f30695a0802a0811c0f000bdc801e08000c70b6610803808074dd0071608078779290004c08ed745000018801a080036d0107d4806c6105dc001e042a7000160580d4001e08000a72c788880d2080051b9ace3c802004e9c4001c04232400a40b8ce9f00000480583d7484014624e6a8011208403d9000054838a2bc470001e08005f348fdec80b00805045001bd4800a08043370020a080540803307004878800c03f2a000120800e591cb12c807252d5980014028570003002daf0005a09b8ac00dc080729500128480e049d36c001208006d9008bc080940898665000078808a13d4b4025e08011fb080a18804e08000fb08001f3075f0d00262f81e0001208000e301333c802e080296f0454e0803808003df00b770804808001153bb7e080700805047026400804208000670800095a741bd008c08005cf002ef48154,
  0x8020e706068480187747d4003c02d0e4002007704400460857a810000c080082a3590001608024f7011d0c80a4474b8c002a365c180048132508002408027e300b0b080b8066360007408026d50013a880e808001cd036ee881da084699d00023480a40804c0f02b6fc814e080534100e2b0810a08016d9000c0482bc09fc81100000c801a03187000400801afb00543080a218f09c004408066f50016fc800c28380400180869b0b0000748040080003508000ad04350d003e05500000543c5ea800540803d43003dd08034039288003c0197d000866a7f540030082c30900069480700807957002f34801208003df1d65e080380804a5d005710803408000e30227b880c0b66d48008c21edd0035a081392d0039bc841e08000e508001851dc70100180932d0001808033a3000660803002364000020801b3b0008a480600b9a06100000480a2091b9910000288036085705b00007480a8,
  0x306b4001a0bcdb800e403e1a00004081c171001728806c080048bc21780806e08041bd03f21480583bf0f4005c9ec3840064080004308000473cb25d005408085a300e9f480060378c0000e0b344c009008022250014fc80820800e710cac8084080cfb70015809306f1000040801008006f70311a0804e257d54003e319048016608066730047dc80b64ab550002808002b3053700805408004810585d8800e1e1c9400541e50a400162c82a80006080188f000924803c080058f00765c805c080033d020024807879795400060801d6904595080a208070870002448030639e7400048522ac009c0805cdd003984800e01e97000ee089452b0000b48488a5bd4c000c08132d90007ac80120802593001bf8801c06219000420800119080023b036e1d001e0800e571d5cb083dab1abac0016241950001a08196610016b4800c0ade6c001808b913700002c8040,
  0x80005994cf5080680802089029320806a0801e3d001be48090083c53b0005f4809c080b3ed000474804adb65e0009008051a70047c0811e080ce470090cc81a4083a7510000cc82a608c53e300003083840800d21252fa8800c01e4500018075ba0007808004a9913170801408013930134c8807e08001cd0a7fcc802e08018d9007cb080200815faf0003b08052080abf5002d6c806e08006859d8a1080100810d53000e10801205b77c007a28dae8006c08002d7245960803c080120d001528800c17d950001819b620003c08b640100003880040fcba0014c0802683054f88800a080039708006470071ad00c60802e25093d68801e082b240006055c200104077ab8001e16630c0046080c73900783080a45b3798021c03bbd001b008001cd03d310819c0782b80276084c0b10000e4801204c7e8001e032dfc00080931a4f00002c801e08f37570000208054081d86f000358800c1635200082,
  0x19015c000a08921d70000d880020800373005b54802a0818c9d0000e081140800d797eaa988244080011908003df02ecb1053c0802419003938800408059f50008108008080352d032e6080045622a80006072b64003c080006b0800175070b850018095fac001ac629b00016031f2c00bc3d7a5c002a0805a9500bc1880100422b8000e080b3c5000cd4806008105f10001ac807e40c3400022082e547000a5c802a080025900c0a8806847ee580024080063d1694f0803a57630c01a6080032b0243b0805407d008077e1cfbe4000c346a1c003039c9540032080082700739080240814f810008088022080018d080051101065d001a0801f750024d080180801ca50009e0801c179d78005a0800d556cb22c803c08090b9001c5c803608011471d08b0803008019cf0578108038080083fc373408066ab32cc00161668a8000608492400022e254800120acbec0040082be5900069c8012,
  0x8008690169ac8040448c74001e0803c1f0057d88024080094f0028e08042080040f03e9348006080011b02fdf0801e0c9e64002c12e7d4003a4d3298000803374800120c1f9450000048046080002510ea388036057234001213b8e80008053a280022044db400240807ba1003f9c802a08016e501d71880300b59f8007224b42400140800295007da48010038c9400607ff644000e080312700e260802e0801615001a34804a0804a23000530800c082dff10006b8800a0a17fc002c08005fb03d31c81000567fc05a8ae3064000408180110000e4808a01d880001408aae80052080010d00f4bc801e0806731000378804249e74400180801bf7000d8c800c686e1400a40802f4b00228480ca9213f00014081ab13000488807c08000c508000e52066d1009602238c00440a9dec002a5f3428002408000e9080046902bca1007008000c1019080801a,
  0x2202c00660800cc72d4ce0803619b5dc0018080025f7b8c94800e1218b8006c068fb000280800a850a9380801e080041901c23c800e3cd468001808efd8000408003d707e33080c004ff50002c08004cf007cb8805e25184400501cd614000a0800a610bbb78804e0801e25001f2c803c082c3c90008ac80a808012b50b5dac803e082f95f0000c881fc1afbb004f20801ae309cf6c800608000d3014460806608000710da3dc80080802fd107b19c80480584a40024094b6400a2080395b02dde8801e0801c2d009c2c800c08000d304b41c80886b6c4c001e0803217006cd8805606f67c000a0800d690d339880a824e238001204329c001208031d5000db0800e0810ed9000cec8024030f4c000c094534008e08002ef006bb8801e3e454c00740802c0f004f3c806a0815fd9000360804408026cb00339880e4080025708002830104510072101fcc082804a8c4009c,
  0x8004630bf19080f0113610002c1300280016080a60300051c801808fa3c002a0d55e8007a1051fc014a1a4fe000d808000c1080025f13591101141071e8004608018850a104c8006086d30003608003d708b5e4803608da08000c684480002043f24000426f097c000c080406d00079480040806179020cac8096afe45001a021917003ae1f81e400340829d1d0006b480b008001250102ac803a08009ad8c74c880fc080038f009ba08002283b5c000608028070012b080041068a80012086119900003c801e1e59880054655080004e084c82b0000fc800208002411ca1a08010a3df400080b715400004178368001e08041f90502ec803c13e09c004296978001045e488801aa08002650ea74c844a12851001f2c3bf54010808030230010fc806a60aab8000c01f2f000129ff9840030,
  0x5e480000608000c508002570db2a5004e02f128002e08000c1080037104aa550072080085301945880ec080425b010ac0800a080006708001c9056515001e3695d000180bf64000982ee5f00090080c24b000770803a03e3ac0012aa30e80030080f5c9000108802421207000540839bef00004881560801b6b0af79481f2033768008c03be6000cc08001a308002a501080900460e8f2c001408041f300f374828817aa3401d4025dec0052080011b08001eb073de900de08000a72adb9c800c0809497002a2480680800be900c494803c08005cf91f444804c081302b000c9c80062512c8000e0804ac5000fd48046080015b0127b0801a0801633131b54801c0362dc0036085d58002a0802501058884801a05b9f000300919d6100001080ca080658f0003fc805c0804b430422ec824c66004402920f8328016a080016126131c80040800329080044300555d004406a894001c0266c4000e08018370333d08040,
  0x8004eb01b8f48014080092b0088b4804005d39c003e0800b6f23ce28801c0c9060002408021dd000828806008011ab0051a8824e0418f4019e082ed9f000380802a4771240102080001f0800329113af90028d3099800a207aea4000c01db5c000212f99800100800053080021d038659001e61e8c4002a080023908003d1007759001eb6cbbc004e0800e9b172f50802a08062e900ad6480f208500630001a8810008047290007f88116823394014427d32401780801319001bb48182080062b737db080240800b110051b880285ffa780032080031306df9c801608016750034c880080802ddf0007a8803a0800071080041b03957d001e01f7b8002408000e3a8966080380800a3d003a708048054b6000580807663003570801e0805fcf002724812c037cbc00e604a470004e0800d8735783c802e080642b007ae8808a032784026a0815fa70002d082c008040b10003d0801c0800e570117788050867b78000c,
  0xd635c0002c08001cd078c388150080048bbc5d7882bc08006bb02fa90819a0845f53000074804208cdfed0000388010083c6df000078800e1555b400240b165c0016064c9800260803e1d0010f48022080ca75003078805a080143b00be5c803808022e501113480540811b5500013c801e087f34f0000708090080025701e5b080b808002c51d3640800808000a708001190278310018066e0000400802bf30193808054080edf1000228804808fb2e5000018803208ff8c006c1fdcbc018487198c001805c1e4002c080176305caac8084085bf670001f4804002052c05f419a004000e0830b050000d0802eae687c0054080006b063bf4801205e7b800540e166000080803aeb003490803a0800029265d7c803235dab800640800d0f01e2d0800e0803f67002d7c80ba321c20000a08092f300137480fe3b6a10013603cf9c00260800fbb089c68800c4000002b3e5e0c01cd8a5a80006,
  0x80a5a300271c805a120b68001008046cf0369d8800608f0a4f00003c80f80800f53016cfc800c039bd4002a096d155000010807e761a64000c03085400f0064424002208046e502daf8802c0800397037760801602d03c009e08000e3018298800a080002b0d6494803c05865c006e0800de5256f10804615efc401a00800233010b64812a50f9d00188b9fc60015c08ee19f000038805203965400120801d87000ba0801a058ce400180802c9f002bb480240ece840156043e6802800802287001518807808000c1015f188012080c8530092348006c35e680038d1ea48000a0809e870003fc8014091dc4f00001480fa8b5498012c0800607005af0805c5d34b8003c08001a5012ec08046a47f3c001a08044a1043100803c080e23d0008c8802408001f32fc5c08022051d2c003601fe900060085345f00003080de0813f990000b4824c3c4884001e,
  0x9701b300002c8028388fd400620800259006238806404815002300800fd30916f081ce080069d1c7224838803adac000e05cd580066080268f011704801005139c002a0800709079f98801208007cf01e03c803e5c68e800105383f8004a7b8da4001c4df79c002604c19000ba2011e400cc06cd4c0004097c2c002a031278001808011470028f8800c08050b7034260804808d6b1f0000308030082c13b0002d08026c12b9c000a6d29300042087c7d700015c803c606384001408018fd0a5e2c800a081cc0d000df8804e086edad000114815024b64c0068080112d0339d48010080bae30002f4800e0800b2d1e15508028080059f002880812e081e517000bfc815a080141b00195085280677a000c008043f1042de080240801bf70159a880141e76f000720806f4d00232480300800cc700f85c80b208014e3000d38805a5cacfc000208000590bda108012,
  0x873d4b000160801c08036af0027d880080800d132231d880900b1c6800107bab180032080139d2218c480060800cfb2cf188803c0807991001070804e09d332900001c808a0df700007008001d338c0a08038080f08f000b5081ec08003d710df3882645fad30005a0805dad00041c800a0802c410026588008081e0d3000938800408005cf207db0805a08002390200048018436c44024e167c3001c20843c490002b480ba9f33980028085016b000198806208071c9013f6480b202274000182a0630006c577cf8000608158350001bc8048cfddac00301d9f9400180dd2bc008a043e180014082c30b000050801c08001fd0c1de8805c0801df5027a608070031e00006c08006f10192a88012083c8e100005480060800371020bc880060803cf70026ac80121d6c28001e45657c0002080036d1f38f8809a28da9c00126b727000a261fd9400fe08019450020508042,
  0xb829000120282b4001a120f2800780583e80088080017f04558880fc0548400098040f30008a894574001e080add1008ec0801e0ba014b000004801654d2a800b49dd250022a080160f002e24833a80c0580006080254b004ac48062084e6430000b880220801b65121bfc8002409a5000400800049080012506b611000e0800b1b24b4148322080009d0280b081202a0ed000060e070c00140800a210641e4800608004a34a76108018080652f00278080483128b0002a338e9c00280800ceb00a0d4805a0c8c88000283017c001215b390002e080082305646c8002324790001e027b3c0076d8adb800a2080e80700029481bc0800bb9020c0483f608f1c00354080004708001b709f85900ae01a7e4004e0800f0b0296a0805006dd000006080050b00d3648006080475101fca880060800fbb1dc7d4805e2a70e000682fe1500018,
  0x8133000260632e400a0019d4c00ba0800a3d0fa65084a008000ad0470308042080b1d30004e4805a0809c490010788064080084100c4b0807808003c7025c208006682eb4003289cc90005a05e204000c083a68b00028c807e04e1180016052d640020268e1c00428c0e480066080092f03839c81420803517003918803c08008cb002af080de0800679354f9c80180813919002dfc808c08238a9000a1c802808cbcc9000024801e3d6f20000e0f4ae4003c02f744010008022db001224801aa34e880010770628004e0802dc7073e3c800e04ab40000611eccc015409fc82f00000c80203a41d400660e680002e6777abc001e0196f800cc6ac0e001461626ec004021099c0020080dda1001f7c80d004d0c40110080389904921481a813032c004e63046800080802afb06c688803060a2880034,
  0xdaeb0001e155e44002a08003f12592c080321873c4003a0800335d7ec9880a408be7ff00002080660800c77001d6c807e0800b298de8e8805201a6ac02f601e02800b4080015b9ca5e0801e27257c00360808851000ba88072080004720846cc00a0803d370006c0801408006412d41d8807008013570554888032080472300049c805801b80400560803bf5000c88837e05f6fc006408005992b1d8480ce2ecc580022042bac000e0b35a0500000880420b8f9400224f1250002a019be4003607b270000c02b908001e0800c250014dc8054080ae4000804e9a40028091f740012d8d830003c2253a8002a08006b900e30480e6123448011e080815f0089648264080080515fc848002077690001e1c31d4000c08000ef04fb34801c08002a52fdc848048348bc400240801079002814805c0b9bdc006c0805c39000fdc8046,
  0x21b98000601a134013c080586d0074f4805a080044900f8708020107990001c032118002c08025bd004a00804c0207d8004849585806c202732c006008003ad00f0c4803608001bb0490788028080c1bd0087d880060808e91004b6c8018080f35b00162c80780804a3900048c8024080083333bb2c8002525760004608aaaef00003c800e0800259103c4880e4080279b001b70808208000890fec4c80920a7138000a2f3cdc00026abdf0005208056ff006f9c806e339dd00012080491900286480760800b650020a0803e0800c890035848018080603700208480468171e8004e8f9fac00243f79140002491b00001e08273c5000104808a0800305a5a570808206b1e4003e08000b301b67083aed51a84032214e950008a66d98c00c60801db700c0308096040d1c0048b35d4c003208006fb464e1080d81f0b200018c96b500010,
  0x8011054426c88018081b54d001788803c85f590002c080122b00df888010030ac80066b7843c000e08035ef00f0b0800408031ff00049880561989ec003a022c38001e0ef424001a0b132af00000880280813cc90029e8803c045630006808004432a7b2080280801cb709a9b0807a39f994002408006fb00d804801c3946ec005a3b4af8004a080098f00192484a24b513000246fec8800623794ec005208001b108002770238e100600e8620002675e4a400821d8110002c04f988001e080378d008e84800a02cf28002a080046900332483740800d8b03f484808408001fd6f2a3480280802ce9036ccc804e080cde50050e880680800d790015f880240800b03001a60801005100000a824a2f00066b6823c003608041330011b8802c8e55200028080080511e0b080480801c4f0b13c0803608002c5005e2c80180a5bc4007403a5bc005a,
  0x80006702893080d8a23460003408017f505f0b8800c082c3e300006080243f2f280030080214f11d1c8800608002cf11f04c80b4024e4c028a0802065051dd081fe0813bc10007dc8222080006504c310803c56cf9800ee137a2400aa699608005e08053b900bb5c802a1c17d800120801da5002d2480062f09580038080037304eb48803a08020b9007c8c801207cec00018080253d00a3b0800e0800a630175dc804c081b3dd00089480060800305015090801208007eda48d0480140800a9901bab4802a129ad0002805dde0005408006df002478801e083e3150001bc804e080207700afe0802a0800e0900d59c80120801115026328804e080ecc9002cc4804e08584ab000030800c0805d65016b48800cb8fe00003c01b01800060800eb73477fc80a208000c70688f88084080050b04d610804e0800c311b3924809e07b26800661ac3cc016008817c023a0811a4d0000d8847603bfe4000a,
  0x36ced40012083cb0b0001c0804c080038b0d3f988054080149f0d2900803c0809d5500577880620800e8f0b857480043682d401a008006170052e48078446a4c00280805723000f3c8026080336b02f750802a722be4001c3cb244001e0c25f8003c16653000e00805945003a9080e207f98c00960213000282080012512bb8c8048080663b00123c800208119a500012880468b143c004e080066543f74080060802a5500066c800c0816f2d000654806e080303b019b40804824d2b0001e08019c7002e24804e02e83800162cd6540062080065b0093088054085dc6b000040803603de7c0502b07b10023c082f917000478801c10000530e0a60801402c128006405a0f0012697e26400060898f65000078801211982c0014049274000608022ed0ea28080400806f85000300808c0800c77127478804c08161a50003908038080e6830019a0808408573e30000e88084,
  0x1744fc002e08000ef055308804a0801f9901a14c8070080092b07c83c805a08002a508004a3009ea1004e084417f000084801e050358006c0800a6105e65080120800a930020c4803e0802f45039fd08004080474b0142688050080035b03e2b880468602bc00906c768c028e1dc5200242080017f04577c803c1b5f6c000a08034d30011d08018080031300f120802c5d8438000c088d925000050807c08af7800c808002dd01064880ae08007cfb8fa54816c06114c003895b27400d6019d5800da080854f0001cc808e0bc148006c080013708001a502dc310036080005356577c8096080704f006e8880620800043099e14806438f5d4006e0933687000010801008014cb0752d08048080002b08004bd17610100964765440242080238f00539080820853d890000cc8128040fe400245f4b8c007c026f64002c080035b1582b4804c2331cc0092080a459000b6880c632d0f404120eb578004a,
  0x2bd52c001229c9a0000e08007d300914c805808fae0700003c80082c2bf4001017b7340050b1007c0024080b21500986c800a68aee80090369a68003c08006f7005c7080720800af3221bec80d4080022d00f6a480300802011008c84807c854b14003051147c006c0811c1700471c81400800425006ebc800649638801620802fab00293c821408000950ba1bc82d01d24dc005c01ea540034045ef4001403e20c00c40800b2d3af32c8002080092f007e08802a1a8c34007c080037130531c801e08009e306b700801e0ee3440024854424009c0803f410013ec8050a18c0400040800dcd0f0714800808002510494ec80700800f9500b01c800610b8a000980c407001960276fc003e080594b00c7d8803608000e91ec40c800634d2d00048080137b001940825e0800a1fd23acc8232080097110d6a0800e259d5c002404e23c000c,
  0x42ca28000a08036cd01a6dc80780801f0100ba3c80380c2cd9d000004806a0596400068035470005208002410ac0bc806208056e700b3a88066080009d08000e91de4bd0096081189d0007d0800461039800060834f9f0000b480840788dc002a080ac150049e0806808009c74aac708040080fd000241139b8002a69d32c0108050cc401620f34e001081445d00624080115f0097f8808a01c86c00200cce54001008005f300945c804a1f3c0000061b93c4003a040c80000e045c7400421554e000847d8c28000c080406d0289c08006315d0400040806d2b0054fc805608004450049008018080d783000b5080240f4138000c0803b530104f0807608005291f6fd480743f293c005892889c00980801b41003bfc819e06058000341512d8003c08017b9001c2083023086e4010c026874028236d080001e,
  0x123dec0450080065334ee94805406b124009c0614940054080036d00e88c806e1cc588003656db74001e11e3c0005835769000148ab768001808032150020d880240805a01017a708022080490302937c80364b8940001e0802581004bfc80144abb4400640800161033dd480843fd89c0008080131901adf480540800407025dd4818c50791402080800985120b9480b0259334010e5636b00168080019904202081980803749054ef08246aa41e400040800c0700174c805a08000c78b8978802408003b9004c2080060667740020cb95ac000a080011508003ad038ac100084541b0002801da60005c0f1468000a0810dcb00390c804e216c18002a07f14c00120ceb8000aa080138b047054800a080019902ed88808a93a32c00fc08001b715b88c824e080cbdd0005f080fc061ac802fa08015370026bc80362072480108,
  0x802d1f0012ec8088080229d00a62c80b6111d78001e7f9ccc001208020b100b88880486816e8003408088210002a0802614fbdc00120801d21022970802a93197c0030601bd4000408322e10003e4801408ffae700003480be08002b31bdcb0810e080376101f07480960803c4300265880da0822ae90002d4805a08002690090e0800acefb740006021b40003801f2d002ec0800e3b0c08e88434062ad000040803001013ed880127b393c003c081c67f000b7c804808009f718d1648008080b81900a8ac805e0f8af00014082a8150004b880300800665984d48801e0808bd5000634801c08a5d2700003c805408003f1005fc480260800ab50032e0803c034438000c08121cd0003b08022080f38b000b1c80020365d8002a10906c00160630a800449869c000c609993d3000014802a0810409000a60801208091270001f48058d3731c001e0800f7f002f7082c0cff1d000b2,
  0x8001b14d0dbc801203ac4001020803bad03a0fc803a1514580006080b855000e64803808000950c8384803407aa3c0012080128f3b39408030bb7520002a1271f400b60801f390242e0810008077d500792081ce080006b0210fc80621290400018080024100a3f0801c0f48a800080802a1d046388806066fef800be0d266c01d00e008c01a80cb76c005c256f4c004e0800b5700524881c808cf905000038819608000ef08002230936e500ae5e6650002a080686b000b0480323c5708000a139fd4000e080047f0800509003d2900d8085b2ef0002a8803a08001cd015fb4805c04ffc4001608b17cd0000c0806215f96400c0080010d5c1d8480345221740012ab1650006e8ed9a400660806d390106e880780801f91046768801008009550ceec881a408001b7103a1083b0b50930024a022ac4002a3ad08800480997de90000188018080ef95000108801a,
  0x802f75000ee880140808ce9000c10807808205b5000080804e08002f923116c801c3206c400060848c070001208014114148001c08006fba11b408042736014002002abd4000a08013bb125b38805c0466d000600275f0000a057a140056a42f70003a098c1c023608005c91086b081900fda1000c2080a3e50058e481f606f3c00038080687100ea1080120800d550296cc800c0819b970001cc80400772ec004e175c0800ec08000c5080023b0636e10052080059300bcac811008096d3002dac8012633e18006c01c5e00042080020b0ab2bc803a08000950f7ed8800c302bb000240836e03000438801e4101cc00140810e5300010480ae080d5b90038d8805e0407dc008408001cf3e3ab480b408001af04304482c00801bef01604c804608003df01b51080e6b5a56403fa45a950004e080009708001a50ca135000202aa90003a0801d0900c9cc80141d1eec0018,
  0x7f7ea0002a0cc48400360801367033e608018024250004002451000240858547000048800e086d35700004c80c608001cd0800481007a81000404a95800384b94e80096add194005407dfe40076080649f0004f8804e08027d1002274803c0c5ea4004e025d580092443d64015a23fdc0000201ad8c015c0800a210844f4837e01b758019e3c9094015608052eb0017208022080062376b1d4800e08000b39ae9408016082cf870000b48084019aac00140803a27010bac804c04b5ac00360838a1f0002a0800c0907c80024080001108000170f0001003608009430d1cac801a5a5d20001208006cd79dd2c801830de44009c08fa22300003480466992e8002401e90000ba5dd37400500801f490018ec810c08002572ec83c802a080002f08001152a0a810014080663b001658805a39e28405c240dfa001320801b4f15381c81760450d0001c,
  0x80189b000e04801e13f5f0000c0878467000168801408002831535b0803a09a9ec000c08099f100021c806ca1bf74011c043b1c04600802527088a94806e159878000608014b708f224804203ef9800280800065078228800e130a14008e08007e1081ba081740802c57002268818c08000675138a080ba100003b8c511c8096080747b0039c080440800a7b010a98801c0800511003c00801418a2680028291288006e08026d504db0c80120c165800160ed77400320800ef9000fc8800a07e50400083e8d14001e0800a3902efa880900ef69800123eeacc00a0141c84008a238e0000e0080033d1d4a4083820801223050c9481e20272c8003001d128001c63e9a00020062b60005e08004a9007584804a26521003766e41d4001808595cd000054802a08000970996608018082db29000090801e01e06c000608041bd000ca88044,
  0x264108001a0326d400360800b5122250881148f5fd00382080290500a6d480b60800e8f0197608102080247f00133c803a0a3ea800cc08049df012c90806808003a9704b0080040803533005a18802608173e300044c80a006b814000e0586f00022080110503db9c801e080009742ac50800e080475100b4d480280800853057aec802a081e26500117080a80800e4b14de4080300d4b20005a46debc0002041f18015608000ad0c32d481d235a4080048080eef10004c88024080068500af8080020800cf7062a5c801e080388f0094c080041ac2f800d80804513022e4880d20341ac01980800ae7128a2480fe080160f001e68815cd29b0001b00800d3d004460801c08481bd000078801e15b904005c08004ff0051748030080011931a3e480b86a491c003c39f48c0014b82cc40010097b6c002c08014e300cca4802e08016c30c30f08072da4c54005408011fb04aacc803c,
  0x269a0007e086df0700002484401ded9c01de080146b05cb988008b98d98003c2e1060002a08008a500bb94810ed8b3f0001e080166f006f7c80524b3210007a27560c002220c7a80014080d04f00013080820803d9100cdec80f208a783f00002880400c6108006808032c9005b78805e0f62dc009e080023b00ba4080704e5820002a04673400120800b47010908803e08003a18cc7bc801896f61c002808007e1068544809c13f2e4019412c6bc03b20800593058de880d208022210049448050372c5c003a08005c916a9d080de0800bf5009e7c80680801ec1000ae480040800c9d007a3480020802e7902982880540806dcf004fd080642cea2800f008006070fbda8814c028eb000540800bcb003928802408000e9058c0080340236e8007e0676a4001a08038d5072d48803a704ed4007a08054b300b300804001f9800098bb5170001c,
  0x80452b00129480240800923bfd75480040803373000b34803208099af0019c0800a589c140026080bf5f0003e0807e0801a6b0024c480dc93ffb400e60354a0000a25b12c00a401c8d4006408000e9080010d04577500140804c73000394808a396e8000b8072690044a3a1874033c01e99c00080800e9502ae448054080187f02186c802a105208002e080015d080037700a795006c086622d00011480320871d190000e0800a073164006808048cd007dcc801e080052937a44080066904dc00700817eff0029f4801408000951df7a48016037b00000608c1aef00009c801abc4f400072080044900caf48090080329900d744804e08008c3862360800408009f7009618809c080038b072ba0813e093a5c001e0801acf0038e8804201fb9c002c08013eb001094801808009e36d6d14801e08002e7311260801e8bae1c0028080305900063c8026080071f0056188012080c763000d3c805a08218b70001708028,
  0x3fc0800540862d0009605b204000a046ef0004a0807907018c8c80c4080028108003370130a5008608003710589788006b6ec5400400804aef014034802a59b87800360806ffd0014c4803608005db039ff080b40802e3900139880300803bcb01993880b60800443d46474800a08000b53a5a388218080263f00ea2880be0800823059f04803c02d08400180817423000114801e1de5d80026085534f000064806608009ad0f29808084080f1ed00189880280800fef001788801a08000ad08005a702e9b5000401e75c00080fbd4400280805f63002bbc805c08845c900002c830a08002b3585e4080500b5ee0002ec3072c007a08002d70b1670805a0806e770004c4803c09c73f5000014801c01ff74007e0800283007c5080cc4b85c800060801951204e1c801a3b5e98007c01f92004d408037490111488026057e1400408bd19c00020800ce558d318804c080083f01d970800c2c86080002,
  0x802b970022bc801a08005f3122780800a08093e500297c8066080346900b820802408056830096a880142ac2f00070080021d08004a301b3f100de129c0c00441144dc000c0800a7502a10480e408001f3012d54801804ea1c000a03274800320806ca900040c803623e4d800400807a05018af880240807d770057f080de080118d0068c4812e0248c8013c080121f29d0c083300802c41003f60828e01f50c000207cc40000c0804d59018d78800c08057050199308046190cd4012632d8e800060bbfd400500800f6b08237c80040942fc900000c8078080836f00698480780813d33002d6c802003073c001216c1c000180aa8f0003a04b7bc00361b6e700276080049d00b9ac80aa39f7f000901f2d1000480801aab0c9f40801e3c8c3c00820802683000f008080037c00002808002392aeb508042080061f78e61c81340800d790930a4822c273144001a,
  0x199f0800361e3d8c0066081a5cd000390800808001a33ae1a0802e0800d8d1f1c1c801e0801a870032b880240a3bc0031a080252703bf5c8040080060d0c054c808004f6dc008405f0d40016080df33001b78806c080028397da00806c08002c50129a880f00800c1102938880e6080042d07213c8018080306700726480360801d890072a0802e27459c010a08000e902a5308120061c700022565dac00483a2f0c000808a167500001c800c0800df32960fc80d0080625100600c812808022b7014f5c809c08002d70056bc81c220612801ae08003470064d4801a0800d2d0cd7f8801e080115904e0348022080289f00082880183d465800840800053689340805a0804dd700fbf4805408a402f00009c80ba058e3000080810e8900166080a00576600020019be000dc0801391000ca880120802a6b007a7c80d20801d71058920808c71b37800824aaf0c015e0522280034af95600036,
  0x58bd4002402e844007608003d10063f08026134f5c00580805fd5004404801808007cd04448480320e7620009c08012710cd768808808007d329200880e608021fb003134855008007c9004a3481b214acb800881568b8006c0838e0005c08008c3055948802e08121250044ac804a1d71e80004555390001a41fc3c003c0809de7000e3c80244de4b40028080026591b1448054080a7150095948030080176302be3c802402ed7c008602d130000a08034570012cc8026103ab0002aa7069c000c080569b002b54804c0800ad9056694804a08002e70a6148808208dcb4003c1c008c02ea0800af1001658805e08008dbaeea3c8204080141b0648fc804a8d9470006c962258002aae3c640058080167501bc84801a0800a670023e0805a080032903dd2c801806411400a608000b508001910652514014080037700c298803608005ab0623b480060862100334,
  0xb2c9500080080038b0043d08072124a1400243ee3240004082ccb100063c804208003d701b288803008000b30d7a48803c0800a4902a9c0809801f6d0002a10fe5c00b208006fbc66d0880e602ad64048a080006d0acab8805a02f58c0044080026900c1ac80164cd730003e0809cd900070c802e49b6780012080188f065c94800608005ad0107588050082318004008002f9062f88803c02a330001a0800517002e84801e080052f01868080425552bc00c60801105000d1080700800097928a10834a08004a9366e2c804e0f9560000c08064c100740880760800fef142c74801e11bf2000180806d31004ad080aa40e6a400460956d003bc08212330000c88076a94acc00480802653002274804a0800d0f040e288010082ad67000ca8800808001370800371015b990150040d18001c080022300b2808020080011b017b40800a31b1140030bcbf14003c080823f00033c8038,
  0x802f4b000a3080767f6764002a857c70004e1d2c5c0036834288000809df88002ec37d4c003e16814000580801625001ad0800653fe8c001a0800dc707d5f0805eac89cc00cc080546b0004a4844c6b305c005a08046c7009fd0804608044c900801c802c29ede40052039d080024477a2004e00431a00014045188002e09441d90000248014156d04001e0adb08f000008801e08068d1014cec800401f38c0002080e300028080452b00546080181ce6f0000e0be87400f408060650056948002080136d0b36a8805a19717c00420802a6b009a1080b40800cfb019e88814402444000b80807589012f9081580810655001a2081f60219fc00420800ae7165f30807a080f9e900031c8204080020b028f0c81aa01b920004008064f90007e0804209f21c700000c801208002a500e50880380c84e8005208002ab05283c802a,
  0x8021e5041220800208002ab069ab4801601ec9000a8080060d0cf12081260812f83001bcc82c06980bc018c08002e7080085d005c15037e08052c30265008070080001d08008dd09bfa100446818c800520940e8500003c802c08060bb0060948018483b3c00700803d0d05634c801208066c5001308801a08004fd003e0c801c0816e170000cc804e51a0e0000c0800139010e188008080644300be78803a0c134400500800dd50de1dc8006080512300c038803c08003c702fde08096248b24002808009fd01cdac80300db9b400440855ac0036080188f1b0cd0802edb7a04000e080696b00f1d8814a08021f50f547c86ae08024190153e880420265ac002a2796d0001e07d2fc007689b638000c082427b000630800641eb84005060e53400180392e4000a22d460002a08083d5001bb4800e03aff000be626994004223559000080bc1e0002a0805bf1000f44804e,
  0xa13820001e080039715a31480680ba6945000004801608009a9613ed8800e0cbf6c03ca08029210005b8820c0803a1f02c1e0814a696f8c002a0b51f8019092e398000c080013746e3008006048e94002c0c6364002409ebe40022037830001408187370012b8801008000c1c44aa8802c08006bb6836508010021870001808018c70722a080e67aa7e40052022c50017613c18c00460808245000918800c107ca0000e7f4744001c0800407033594802a080050b5009e8811c08036d1056bc0848a08001b7080046301395d02be08000b39972f080020cb204005a046d38001c0807e410177c0802a080052901b7d4801e08006a305a9908008089ae000065dd1a400041f992c0050080122b000eb4806408040bd00bdfc8026080094d002d28809007f76800180802db505835880163282b40068040f34009408063c1013134800604b498003c,
  0x21b14001e080006103a3008336acd62c0256034bd800ae080110b005214809808004430441bc804ea1aac0002408016e100db08802e25da6c001e162c60000e2d0e54002a090010001616ba740002107440003a2178240066080008304e00080120800cb50914948042035f5800360800a93027c24803016c434004a31829800582609b8001408001e702b12080940800511282cd8819e0801273040b0c80560800a57da0a7080b4080044900f5c8839a080163d26cd24802008024df00430c80a86ed2e4001c0802e2d01188c80620dc918018c08003f51189f0813cd5f408000e0802f7d016e34802e080094fd26720800c9c238800747e4ba0001e08002e702b5dc800a037c50000e2379d4008a02e3600130080121d17b2008012080350901655480741b29cc00160800ed500322880080e91c800040803a7901bb108048,
  0x28d6ac003c080556f0004a480ce08010031fa410829a2868f4000620000113979708028109c80001e080035f02ff94800208085e100034080481ce0100028080a3790022e0801e08006fb020154812c08004250044dc81700692d400820e2638000616ee4c001a32cdb8000a90b91c004a01cd000006080499700155c803a01fc8000b4080fd7b0003a8801a01ed640046334c3800c208012fd00971c810c02d384042e100007104a92080dc08017f5066fa88002080006b08000bf08a045002a2f22d000400802bcd03d5f08074080561700d97880d002e4e800840836b470002408074045218015408007c901d1f080020b01dc00480803cb5006a0c80780212e4004c062994003e080157f000dd8801c080db3b0014a0801e03f2640002482120000c0800c9502f6a88004080020b071580801a2d73340036284de000ca3dcdf40008,
  0x36ad800580800295080042701d95900420833ebf00008480ba0297c0001e0bd7a40030080653f0050f4800e06d77800642733c0004e03186c00aa0419b000583bcb2000549d30f8001408005bf00919080060802fcf005a348024055624000408018df0017dc80360da148001a0801fb500be54803c4645cc00de08073c1004a60801e0800061080029503febd020808011ef00b9dc82840ba8440216080c64f0005e0830608025cd00790c801e06e0f80078080118100ab9880300800c77018cb8801c2d84f000320b530400281baa3400840e804400120d2150000608a9ccf00006c801234be40002408004b10288d8802476e450001e45a944007e080017f01033880b4515e50004e08183a9000894805c08000830464ec806c019f5401120808a770027c080e608ae839000044831808001b100f92c808a21613000169a47840030,
  0x8026d5000c308030be86f00002539e7c001e382ed0002a06113c0046080012508002ab013ef10012079554001e0801d8906fbd0801203e2bc0014915f44006a0805f950004508038045e200040098fa0002c080966500a3588052080155f024d7480480801f0d00635480260579b800040800a5700be808036029934007a08040f700046080767c506c0318985ddc010262a90002d00800727003f608032085607d0001ac804008007510238a4801a08007550025b8806608170bd000154801802d634002808bcb39000084801e08013af0033c0804a080062f481a14800408000fb080011903a255007e06b1d800ce0813e7d000a7c8094082b31f00006c803208ae000042503a8c001e08467dd0003408034080091d25a238802c08008e101df8080a896bb1000d80d7d800018080274d002bd0806a0801471319adc8024b3e5b401b801f69c03a008030a904bdbc818e,
  0x5218900052255e34004e080189d01293081d408012530493c880f20a2c4c0016080070900e118803e080b8eb000394813e3b25200214090fa4d00004880180806b95002388800e080016763041c802a081cf99000fe8825c080007f080038b01e06100421006a4002c01c57c00280800af100183c8002080022d00efb0801609c3cc002a08000650800115c8aed1004a0bcd5d100000480240803a790053b4810c080044f01682483500461a4005e0800bf50ff7e0804a50ef3c00060800ab5027e8080a81c9d9000160837fbd000594803c0800cf10131c48062080048b052ca8801c0803463004a1081b208024cd0015648040b0c1840048080014b08fdcc8062080037300861880180823880010080092f1d3c58801402e060004c0c73c80038b025e8000408000533cda10806e144724003a050b80042e08325010004548348052cac012c0407b400606f1ff400040800ceb0029ac8012,
  0x8001f304e7e0805c1394a8000a03c834000e08005c90046888006080909d0054748012080082719bb68802812712800360810d2700042c80080800ce345545c806c02cfa400160800029181c08801808021590084d880260464cc00282a1794004e0801b31002490803008000bf29913080327e32e4006408027a70112a4800608047830006d880740801cf300ce90806c0801327008de88090080015b0f1cb880b207e75c024608002dd06b6b881020808eab0003fc802614e348000c0800059192800817e0801d8708d78c83aa02ff30001801a080005a08413db00011c802e10000114ae2f080020870f0f000074808408bd3c010c06bb74001a0eb768002401aff00010080032900b13080120352a4007801adfc007e019b60002406b058002008004b102e7a8801008136f9001a8880680e7de8001e7772a40058041064014c05c14c008a,
  0x1ca1400540f767c001c08001c900a71c802a08026350bae58800c185e50000e08271fd000d3c807e0800617003b48810e0804f070007648738080056500b6b480f6056c8000706f46e0003c08004430352c88018084ae790003d880081f4a08001c08008210c5fd0802a08085f900ad4c801274335800140207b000660804dd70014cc805208011d1014520802408009a36e13d8800274281c003a08002ab3e4ea080a20800617008d3c803c080a2230030e4800c080028d04083c80380803ec9013e3480160800de70af8308042080279d0057fc80560a3040001008003b3407d608030085866d0000c0807208000711142dc80265623900048080002f129400802801b15000120803469002f9480020800305006b9880700800653045d38803c0e76f0000e04057c0016080055701e258800c080675101af10809808007730066208046076e8400060801a7b0540d884dc901610027c080076d406d98801c,
  0x8176cb000e3880220801ab100327c8008080979300b1f4815a08116a5001bc0801e096d5df00000c805608024dd02a658801c0d1820006002d12000842b2d98002a082af4d00062480020807703007a00803c080224b009e78801c08adc45000030801e093b0400300800b7b2e485c80180800a81a501d4805a08003ad0058b080421256c4006608274f900018080b40e3478002408004690036308020076070005e29c8bc0024078564003e0198d000280801c730023408164059b880060081467b001f4880723b8dfc00d608005bf035f88806202fd8c011223b440055e24998400360804f09024618801405c69000d096825000c60807415002cac802a08021c10101d08014080443b04d878801c08016bd2054708014080011b08003ad020e290006119efc00065b7e30003ac2136c007a080028305b1f8808a058bbc0022336e10000c0b4108000e,
  0x56344000622a1e0000a03bff4003c0232a40002080d6870003708028025800003608765b3000054801208074e7001c508048080152b0037e080180803a5b001530812208006551376748004080030101446c80440800a7500373c801e08011a70012208034240ac8001e080191b00b814815208028df030b38835493d970002e12f66c0054080a6ab0025a48026080035f41b5e080fa2f772c02820ae13801aa33135c010477bcfc00660801a7d0008c0800c0570e800240800fad007e20801608009ef00ede4803e083c169000068801c080022d68a600800e64c48c002805bf74001a08000fb1a8f60813e0800f95040514800c040b8c000a4e8bf8004a08023c50006d4809078fbd4002e126048002c0801d7d01ad50814a03935c008804311c000841a14c000a8720e8001208000b303591c80800800239040a148270080040f2bd27c831e,
  0xac302c001a080d8110001908052171924002a024a080018029598002a08182c90000b48068080024b02f30c803c080619100103c801818cd8401740805209000514830c46ee5c02ce02a720002c08016d9005068807008000b3080015102266900ba08075b5000e4c80660805689000318814c080732100fa3080b4286fe8001808013430815a88016053b74000202acb800600316d800220800a7b001884804808019b1003294801e0800623047bc88026081fa330008cc80345f0f040060089888100003c802a228150000c2dfa680018081de87000108808c081a53f001190808e08044ad000b7c80623bf230027603c734005202d960003c01f7e80008080473900d76884980808cdd00c3f880be4cfb0c000e0851ec50000d08016b230a400148f0534001c0e514c006008036e30011048062080cff7003f80808aa558ac00660800e6b005b60805a,
  0x802a83002c50803404396800ea080044f00b85c80440b1cbc012c04cd6c000a080010f08004cf00d141001e204e7c003868713c00060dded8000a0800a7f190eb480ae080410b004b48804808000611d35f8801e080443f0006548008088e87900002c804c042e1c0128080080f03ce2480781ce74c003a121a7001bc080006508001a5157699039601d31c00840d1f64001e080c07d000378802408017cb000cc080600800337453d8080380800a8b33dab0805e0ab42c0234099621d00000c80680801625000e0c803c09cfc4500001c809c0864640042019af8001e38bcac00063fdea0002a148184000a0800d816cfdf88026075e54008e27057000148f7d18007808201550002d8815628f19c01f008023f300369c8086080061f007220800641e36c022e0e0a280034080169301545080180546600012080ecdd0050348008080277f00071c8004,
  0x6a4180006a3f11dc0018076ac400180af46400060800e1d04c140801a080004f0bc8f48028082825f0001a480660805c4b02c850805c0e9518002e0801807007404803208007b502573880ca080399101a5bc802601bff8001c08000b308000b5013f2100ae083dec100009c803808005571452ac806a081aa370000c08006769fbc001808001df1b92f4804a08095bd0003b080a208002ab0107fc81ea083628700007881200808e2500e6b8800c0800061039a8086606765c0000c080004f0872b8800e08003a108bce4802ad27c88000a08246cd0000b48020080c3ad0007ac800669d7f8002808003f1008928804808006f7017c28800c082307b0007e080140803acd007d38807e38559400420847f8f0000688010089879b000078800e08012230034fc804e080058f283f6080a00800137051960803808008410231d080e8080016f09b46081441e517800383798f800c0080c22f0004b880e43be660054008003d7011fe08018,
  0x80041b0800647003d75005c093524018403597c03bc0801a2f05c9ec80ca0386d000a2080014b08001b10637bd00b60856c710000e080900801c4514cb00800a08786670000548084080016f0effc4800c08000f127d4c48032031b38002408020ff0bb0a080ae418de4001c0802beb05c9f4803202edd80028774c780002097b8c00a20800709003cd080886682800090080010f781aa08134019718024a05ec5c018208004e1011e6081140800abd081b788136080013d08004c100b1e500260801acf003b8080180803dab000e30802e22a82c00187a471400620ded00003408001f3008058804e23aa1401f80807d5901731c808008081af000274800ccdcd9c00120807dbd00025080521305e4009c3d584c01e804b0ac000a02af90003e03df54046e079708012c08097250026608072204884000c02c27c00120818e8f000c4080480255d00018,
  0x80a4230012948022c917a000de0800059080006542606d0018082d121000174801208dc475000030804203015c002a080006b080040f0431e900020802ec300499c80a00800d5506447c80200800fe900ea1480040804f3f0320f4801824f8ac0012080049d34d208801e04653c009e0800095023f2080880807b01000390806208162070000ec85a0080e2cd002b6c80120802755000a78802244c8a40008062f8c005a08001b1080029301e02100ca0800bc3004b0c80180800035080007f1772dd00b00809b9300121c800479977c00725dba30001a08006d30096bc80061d59d00024080079d09b438805e080c9370062f4803c080246b008d84801e22ff9800f00800a630398b8804208c5a6d00003c805ac86040001e214bfc000e9be73800b208012b931f2b48096b8c7b80012080011b05498480361520b8000643a63400480800abd00183c801a0b4ba1f00000880547174d00034080fa25001ae880c8081300f00195881de,
  0x806305000468809c08078ad002760802c083fa150000b880280800ec31f540880600801a350039a880320801bbf05d994800c06ceec0166d1cc7000324b422c004e290470002a01b1ac007c21d1f401be4caf6800a20806b110185d480c60801159016af880dc0e4a2002ca4f3a0400720808c9900019880021615340012b55c400006085f19d0001fc80a6080016f01c188801408001f32402c0801c0801003030eb880f201f504001208080a500ff808034084a32d00007880fe0801237324014803a0800151080025702f0b900421e60840002083f6c70000a0802208083650005ac80186c00cc00060800cc700c96080a42083d8001e9b6c3c02160810be5000610829ac90e7400b88cfa54000208023450007d8806408015d7001380805a02f3f400140802c870056b4801e0801093000da8802e0802a6b03e5448086ac7800014401b7a801740280f00036,
  0x8017f30c79cc804e08010c900cd78809447343000f648cec4003c080560b0020dc803c081385f0000fc800e0801795000ab880d208016bd004a0c86ae0472d8000a08029f302904c8020080069d00472c8040080e09500444c801401c75c000a081320500109880060275c4005459961c004e0818c970024a8800c0804553000d808012649644001254e59800aa08b60ed000014802a13b8900066022fdc009c07088c0112051df8008ab7552c002a2c9a0000080801b0512fd30801c6cd7e80048080e29d0055f881e80806781021cc88166080568f00662484ec0806cc70002348006111ee8000808005ab02ed78800c023d80006c08039ef01dae8802e08001cd00b9ac800e037750001c08023ad0613c880688b9298003008008410226a8802408015b50adf80801608051790024cc80620800a6300737080840801f91040678801e062d2c00460326400054,
  0x3fffc00900809b35000624828e080096b314d6081c40800de50610a8819222363c002894e2f400b6061a7800240800ad9003110800a08045f504257c8062036ba80066080065b2533ac80540802287001b4c806c38a544000a08028610e59c88006080023900f00c801a01df48005815e0e8000c08c2aa900009080360727ec005a08000590a3950804208194e30005ac8398084173b00029c80cc08044a5001c3c807c095248900002484c202cf88006e2d1dec001806930400305bd33c00240800d8d034a5c8010063cfc0068087de9d00004c8004082ef3f00032480020390280004078330000c080010f08002f903dba9008c0801387107de0800c0f1f880010220ba8003e22126c002808037a90140dc800e027700001c08010853f433880320229b4000c082ef400a808005d501c514805a154a6800c00803e57001558806408009550ccc008026,
  0x80038f080051b0055a5005a081037f003f90803c407a780030a0c27800c023b128000808057c50254a880941395c0000e08005f300365c802e0800455124b48806c375db000b608014cb00dfac84809d5c4402b808011fb00587c81863ce78800040807267016b00801e02337c002408002f5005e5c800e081d6000160220a400060fb5680030166038000c080044904911080b43062b8006608136f10007a480240800b930149ac8014080503f009c948034080006712870c802c019c4c003a0807c73004728805a40c92c00020800a973b60208024081d7bb000a78800408008e1037d10809c0812761000708801e080015d0128f480a8081f1450006e4802a080009d01d53880a808010730166f8802c080366d003710801608089b300a3ec8038398474001c080385f00b0c4802ac64ff8003c080024b0220b0820c08007c903791880f606d114001c080007f08000a30b3d55000608039290009a88006,
  0x5a9b2001500c24400072080079d022e7c800407eb4c000c0800b290341c48056081066100401080720804cfd02062c801c08006850170f480da3c334000ac01c0c80066080026b1a9274803008005f302eb5485a6293fd0015053dc30003608002e7005454800c7961ac003202bc780016077f3400142da63c00120800445105310801809df400004080153d003eb880140b1e30010604c89c00628d0940001e1716bc00480b953c0018081f59d000094809a030e10000603a11c00620800acf4cfc408034083c1bb0000a880440801aab00125080060805afd000df481aa0800ddb026b7081800818a4f001d308046080663100068481ee054a1800de0800ce30025b481f808073f300fe5480d20806e81015cb8802204ad3c00060800e75023868806e08074e70052248028080341902930480200816235002ecc800c03c37c002e0982680042,
  0x801433002904804808006f10145ec80320803ebf0004a0807608877c70000b482586f327c000e76a308001e707e0400280c8a0c001a08013800482de9a800066a8724001808008cb23a994808e080003d08000593960010036080011b069b4c804a030d00003001f220008a081c84300028c804c2e23e4004a9e0920003618aae4012408008f55baba4801e08018d7022050800e080af75000a7c801e0801cf3000c38800c16b70000480806ca90097108250032b5001222f10c400a60800b15501cc0803e080056540e5748042080c88f0004c0800c205a08001c0802051053af0832c0801a2f0057f880180800b471b1d98801c0e8650008a0801e8f00459c802c080006dbd4574807606a78800a208000df11568c804433ec0c002eb5bdb000e03b04d0008a08016f902420c80520804b6502c508800245cfc4002808000e9080038b05aa7500360825e43000138808c,
  0x800fb500239482b208000c728fe7880800826c93000488807004a778001a080021d01a54c800c0805fa1000604805a08000a70298d8802a08004c10082cc804c080d06f0017048054080040f01b654800c0801d2304a0f4806c025aac0020490d74001208079af0004d0801c18000057f44d8c02c080109d004a008010080183701da608002080529700eb24802408006f7008d34800c0937017000014800408008155ef04481320803cdd035bb0802c08007d30174c8816e1f41a402a61c78f0003408008ad034f088020025e5804de02eee4004208035ef017dd8802408001af088fe0803e084eb2d00004c80160805dc701f9f881220806661000274806476449c001203cb58000c5013f00018035f40002a0800029080003b19754500480804e2b010e6c80380801241008e048006096a8ed0000208088a59330000e05896401080801e7106f53c80160800e1701eca88032080049340d51c8066083189b0000e8806a08053410009b48390,
  0xdd04c00bc0823eeb0009a480de231890002408009a30a30e88028715728000e0602140114020a94021408020ef000dbc80bc897074007084f89402e408a20110000948048023b4c006420b2fc006c0888fc9000024801eb90400000c08001c1008718808a08003a98047bc80200641bc000a342180002c0c707800ac08000c50800125029e5100cc1060c8015e01a29400c408036b900189c802608009eb08f848800a0291cc002a0801c2d0021c08018080177b0144f08012545c6400381b984400180824440064080378d00125480141740740016086fa37000030800616e1bc001e15dc6800801105480004080128f0068a0800208025e1023344800606bad000280800da3038b80805008001c112bce0805e04cc740042080003d03b6a0801208002a1025fa48002175d68005e080044f16e69c82d054b10c0030,
  0x86fe8009e3cebdc001e0800a39425900808e9e751c01be0840459000298805a0803c5300291480060801bc5000ae8800408000a30860a08072080015b00abe48020082b17100005c8042022fd8007c052b00001808005650c6b7080060c6864003c93ff0c005009aacc00400809bdd0002ac801808010910014c4800c080261504961480560801b9d006068801205a37c00880804a6b0060848032080e1610048a0806c084966900012880160800b6539b85c80f042f3e4064808013d50ce7b480b0080099b03c4b480060671c0001e0267440006080fbc30001b8802808059570215e8805a18c75c000202e1b0002408005bf0169a880060801bf703d4ec800a080629500049880120c441c01ca3098500028065400001208022b7001614803208054a9026498803c080058f00cb0080460802bf301635c80020325f000700646b000020800cb929d98c803a633ca8002a,
  0x8479e70003008036080f697000abc800608039e501e22880060812701000a8c800e08016390014e0806008081530064a0820a080067f595e7c8052080d3690006d880260800e2f0b9c2c8016a0b15000180803d850054c0805c083c3b90002a8806c1cc3d000acbaf01800fe0447ac019e5d37a000281a03d0002a0809a4f000474801802283c03560382a0022605cff400d808066c5002a9c801803a17c003c0813fbd00129c80208d8b64003618e2d0006408080bd0005e8803810000590b466880460800683037104803e08000a70433108094a4689800181958b8002c7af3e0002a08049e5000d3480700274bc000808004a9716ac48022080006708001df072af90038031d08003a08012c100414c817c152aa403b2080127900286880d20834cc00300f216c00024baf10001cc95958002608007db206ad4806c082e0150002a4801eacb3980040,
  0x800d1f01b8248046080042700ab30809e2cb94c000a0800a31005fa0803213e41c003c0aeb1400580806695000a4480b40801b55013adc8158080035908003e5008b7d037c0806ac100593481b8162cdc008208004693594308036080b17900063c80062fbe78001a0801607008ad4803008003cb015ecc818a08051b90013508014b73e68003408086a5001260805408002a101e3a8802a08003ad006414801205bec0006e318ab4002a084559b00019080520808ee700059480e60801583025fa080161991c4002c080b9b700239c807008000b508003290d16dd005453b5b400180922a400b41cfa4c002c8a48940024080016f03991c81a4cc23d40040a3bb0401dc085e8bf000214808210000f1094398802c0801549012500804e0846c9100008c8070080483100231c81fe0c043802ee08ec8ff000054807a8add780024080069d08006b900497100221c338c001e373d1000380800b1b002a808040,
  0x85ae3500003480a6085020002a0820cbd00057c80440800e17009ac48052080b263000660802a08090df0082d48012098f88007e14f5a400ec080074b00c2cc80a808190670000c48082064e0003980802e0d023150806412be6800483cb8f8004408008db014570810609bbd401ac93986c004e08000672a0cb08046081aa670001a4803008047c3003edc805a2121f0005a2b88f4003e08016c3121420805409c2a8000408005a700459080020803e6503a8f4803ccb25dc005808265af0006248104081e0a900037c8160083ea4d00012c800e2f98a00046080903b01263c800eba02680150020b880252080281305ade4802e0210d80038a578c80016081000100269480420838d8f00013881580edcb801a22f8dac00300cb6dc001a08000d3080040701a6f100040801393005ad8800c045e7001041bb6d80016080580300360c80423c9d68000e,
  0x8067850005bc80ba080db110080f880dc08589c700003080c20800b03018464801077e74c002a08061930002588012080337f01bf8480240802185000f6c803c08041bf00a89c80ea080156b0017a080aa04ffe402860839ca30000c080060804dc9006edc806c036f840006af5ed0000608018df00f30c807a08007ed660f10818c08004d500333881cc0805855001b60810e0804ec101994480c0080066589d03c8018a483bc005a0810f19000ae08014080cdd30085b880049c7050001a1cabb4007808001bb13fc1c807808006cdd2ead48028d8a974001a0866a450000c88034093074d00003080260dca3c000c0c05ec003c0800755c0c89c834608000df67d92882300808ff9001478801252e90400040800d3d001a3480800802b27005dac80a0080007f0267b480bc1d408c01680808edb0060ec807008003c70800655007f45000808803c001e01a0f8007e0317ec0060088d51700008c803a8c71c80056,
  0x80102b01f414800a05541000200ea850006603878c031c08000bf080036d03447d01c4788edc00a8567d04006c0f23e4025c06b07c002a08040a30203d0803608004eb02c8d48056080a2b3003758805a40613c00ea0a6c9570000108010634050002608077f30020ec801c31c374000c0800f17002cdc806e8952f800120800dbd32d5fc8022112770008a080382100d92c800c0ccdec002c33a034000c080062301221480040c5a0c0008080f319002434801002850c001eb2d1c00018080006bcdbff080c60802543001e3c80d20804f850187e0823c080137b076f58844a0805e1b00292c810e061d78003008340d30002c8807c080002b05c0a08030064500004e0cd6d4000c0801f0100b25c801e08005ab026f70800e131aec008208122b30008d081b8830980002408024790150688040084591d0001c8801e0802b3f021684805a08003d1080074f0062290026,
  0x5fac00014030ad8003c08ef8b5000020802e019c440026485938003c080064700bc008048281f90007cb980680018086294b000048800e0800d2d055f84801608016bd056a008044019dc800282033b8004e0801c4501359c80c008002a100d98c800608001c9047d0080600802063000cc08128542270004e7fbcd4013608009d9005ce884640800191239da082c40800e4b0012988036084650700010c803c0806ef9009c5c800a080175d041a60802c08006df00e348800408006f14551c080245cdee8001e0808963003d5c807205ffe800023ede5c00100d625400205ddae40094080296f00d50c826008018430053ec801814b60c00282e79ac004e2f6bb000d208004b18b64c480444dfc840082080015b08003d7040a410036080065b80f4cc80560c56f800526fd2cc0002080089b38b280803408005a701d2c880ae08004fd088efc803c08000e50677ac8020,
  0x802ac5002a9c800808017e91a237c802247e71000360761ac000208799c70001408012138bbc00247046540036389918006409912000c008000ad015ea080a808a079f00009080500800a6f0089508036080264b000e5c826e08002b357d248820c83551000160ddd9c00503e9aa4000a0822da50000f0804e0800a21d07ebc810e08014cb00d7e8831208045f70017dc8032080266f001790800a08008ef4d19cc80360805ae50012308024080020b0800251012979001a08002f9008854801e401668001e0807de90055dc801c08000c103b9dc800c06e60400320801e0701a1f880c008018f513b538807e29762c001801c5a4006004639403cc0a94d4007008006bb08b6bc8114233acc001ed7c3400038080b705000a10806c0f91880016a84efc001e0804b3b0030f0800608002b308007c90078b5002c080065b8eec048012083cc2f0003f88460080be93004458807e0805bf30002ac8006,
  0x89077f00009480300802e97007414804208006856173c08016080006705c2ec8012218d90002a0c6da400480801bf71e50f48084031ddc001e08005170a3c6880360298bc002008008e119308480d608684cd00003086c00800d85007890824c080007109e0e8807808e4b800080b26e800060800f9505579c80060800b7b03f340800c11afb800580272b800840800d7901131080080ac8a0003c0bccc800400835963000198802c080461300619080040800655014b08800610284c000e0800347666820804c3931f8000e0804fa502a13c80160801cf9001080800e0801bd90665a48018080248500095c8066047588004c080276b001770802008025430055108300080013701b0d0867e1db4840034083406900045c80180ff9fc0024080540d006e94802c080388f00f8ec800a6333d8000c8f7e1000482cfee00012095b8c008a1af9b80018b02c68005a,
  0x805a11001a7c8008080050900388c807e22bf400004080058100364880a2080184d024f54804e08010f3017118800e042fd4006002977c01b44e59ac010e0804c0703073882940801af304c6b0800808008f501aec0805208005d114322c833c08004e105a3548186ca9cf80014080eb010030b0805a0800305080040701433d004e0e2ea000340af098001402bf900006080128f080ce480461abbd80072081aed3001b2480120800d21024630800e239384003c2fdb6c004208046c70008988030020108000a2eda0c00780812b3f001674801404588c0006b71040003a0805c51000edc8014357f04003a08119e9002df080c008004b10245d080f8022240016c08006f702a798817608a014011812fe340506c0e3c0000a080b62f000354802408014bd0043bc801e0801ee300c5588044042520001801a71000060802285000d2480180803ee700194c8048,
  0x817e5b001a94813404838c003a0213c0001e08000ef01c6a4800e091a18000608057a10031e4801e0804a0f0191608016104fdc005c080b8bd00277c8070080051529a084805a0800125080023b00f5e90032080067f00a8c4801c3a76c400140801f67000c7c80a20803f65000620834e093241b000014806c4cd3d4004220bb98005a08083a7007bf4805443cce4000a0488e8006008004d50212b8800e082b3d900005c80b8080012505ecec807a01e86803e808042e300382880240804fcf017160801e04aa9c001e1415b8003c2a3e1000300800425009270802a024c84005a080b8c1000f78800224dd5c004e08016bd002c3880580c1128000c100001108000df36e8e1005008002e30800397010b8102700ab0a00108162e900040080011b0156f080300801b6506f450802c04494801e608003fd003b9c801e0800c7700c6708016080c12b000624804ebc842800180250980006,
  0xfe370000c08027b90062e8802a081fedf0001d48020080316d0006bc803a080006508000e5945ff1012266238400c6080016f1061c0810e6e3ee4008208034af00096083d8080280d0b2e9081021639a400d80801003002c6480721b02e8003808007cd001df880180800f6b0038d88042080275f009aac800ab6f160005c0617d80004064920009e08068bd0013dc80a608a771900001880982ca0380070093f1800b617507c003c08b06400a023e8fc008008a5f4300005c800631f8680064b4ddd00092080047f00fe3c809c0806c8f004f4c801227b3300028080002f0a890080180800373da907080c808002590d51c08066029dbc00dc0800fd32405348452891ef800e8659088004e08093dd0014dc801e08016070017708030081881b000090803202038402681e1e54004205f6b8003c08000974763a0808c0babf8001208155fb000e448004,
  0x80263f092f40820c223e2800ee0813c990000cc803c0800209009744801208011151554f0807aa010240006087125b0000b0800a0800833a0f50c802008019a901cd2c8022160f380012080015102fb7480021730500222081919b00026c80b408256bd0010cc800c05c7140034087b9dd0001448026080113904c138802e35f4b40072080011b08005bf01bb890024575eb0007408003350059a88030081a0230001288094080279d022b00804e08040b1003e7c804271a4e002b20800d2100183c805adadd080150086023300007880cc09050a10000308008080010103b78080c40846d8d0000d8804a0c784c000a080059500b43080620809c7f0002e4800c262bdc000a08019510074a0810a49a2340022919938001408088ed0006a082b8446990011408025810017a8805808018b902da68809e0804a6b003f3480343c60fc001a08260c90007c0818c032c98002e08004192c289c800e09b8a0d0000108040,
  0x8002a102a57882c21f5b040146219d58000a09051c003808159c00041c0b54001e02f4c00030070560001408019fd00e37880060800e27048fd4802408002870800359012a55006a08000bf01eff08014080008308001bb090e9901c217f96c02fa0801b9d000c50801c0cd578001808000a70e10d8801e080074f00287480541f376400026004a0001c080ca7f000318805c0802753001270802270e9e4004e088bf69000030801e080044f080048100636d00268e8b180064080076d007f80801e080127d0a3c14803609bd32b0000188006081b979000ce48026080373f03d780801e080095f00770c80e86e141400f808039a703649c805a080097704f310808231062c012203e67804ba0847a610001bc800208005cf0098308028,
]

theorem S0 : RSFrame.seg 52065230000000 52065230997392 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004101441000010445400554510450410101055454051140510514010414554010440010410101410410500411555411115555555555114555455455555555555554555555555555555555555555555555555455555555555551515555555554515555551555555555415555555555515555554455555555555554555555515555555555455555554554555555551555555155415515555555555555555555555555555515555555555555555555555555555555555555555555555555554515555555555555555554555555555555555555555555555555515555554555515555555555555555555555555555555555555550555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065229991808 0x0 D0 7635 = true := by decide +kernel

theorem F : RSFrame.finOK 52065230000000 52065231000000 52065230997392 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004101441000010445400554510450410101055454051140510514010414554010440010410101410410500411555411115555555555114555455455555555555554555555555555555555555555555555555455555555555551515555555554515555551555555555415555555555515555554455555555555554555555515555555555455555554554555555551555555155415515555555555555555555555555555515555555555555555555555555555555555555555555555555554515555555555555555554555555555555555555555555555555515555554555515555555555555555555555555555555555555550555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065230 * 1000000 ≤ n → n < 52065231 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065230000000 52065229991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065230 <= b) (hhi : b < 52065231) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065230 52065231 RSData.cov b hb hlo hhi
