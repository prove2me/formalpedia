-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065120
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:30:14.846892+00:00
-- url     : https://prove2.me/submissions/f63c70e2-c1c6-43be-b47a-e0a5fe00dd34

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065120. Every even n in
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
  0x80975b0001cc802a03d880009408003f1205968800808003a90696088028208f38005408009fd0b0010810a080833300efd48018080016f08003c7022b950030080076106dfc480220801d87054918803008429ef0001c88002080b1a9001174801c13a364004808978ad000054802c080b387004b4c80b4080e0c0088764874003855eed40136081b0d70000f082a812e440049601e06c002c023fbc000a0f5b38000cbf0e5000364fe81c0036080254f000978800655d9c40018476a84001459d80c0048080ae13003124803613fbf8005409a73000fc080031d5f02a8805408207530000d0804e03eee4006a624ba0003c021348002a0b82540002084830001208d1e4003408208c700008480081718e400cc0807b350045048006027b500004080024b59d438802c08026ef0ac190802208a3913000024805c0800f29000fac961e,
  0x4b5e00040049560002038d16000060a268ad000014801e0800dd317883880780800283046b68803c08008bf3bf8d0804608001391a016c817411ea9401b004cfec041608007ed07a8f0801225927c008e1bbf70001e080011b01d664806e0801ff3150dd8800c051940000c0373880006080058f017e9480767e7bf000c20805d1300118c808e0800d03002d90807e02565c000c0800d2b01cb5480420802cb3003828802a06e49c0008080030108004ff007a9d001868a0ac00460802fb30343f8803c0800c0b39b820800271919400a6600db000144806e8017208004270bd54c80e00800cc718598c80580800ce5050f4c807408019c703c784800408008f90054e48024a4a6e406540c32c4013a4064c000280801625002730806e022ec40010080cd1500489c801a763fc0001825ed900004040578003220ad84008808011d10048cc8020,
  0x8000e5028080828a0b701c0082069af800180800c77001f38803824ce18000408000c1015240809c0800259151de880c86530080208137a4800144025c00048080022303133081900800ffb008070800ed30fc4000a08000a308001072033a100960a3fec001a08002a5005c80803a08009e3004d64801a0a544800be28f98c0044082664500082c800c0828ae70001dc806408028d90a8d1480740fe2cc005218dd58000c08001a3020eb0804208624b50000b480081305140006b797f000a608002dd01101c80e0080193100dc248546540238007e091ed2d0000148004080122b002c3480380236cc00287126a4006c08012c104df34803c080082900306c800c100001d080006d67ca65003c08453a100003c8012080136d003270802401b348018e46d7d40016080c547002dc0801a080a00d000f14801608005990087608012080238303951c80c20802263004d1880820800761039d5c804a,
  0x615f00054a99b78001208001fd239f4c805008000c107be6c82da0800c831c971080542d6df8001a81e804002a080553d000b60805a080878f00646c804c01e59400480814c1d0004ec802008003f50800509003ea5001c1fbfe4003e08000670f6910803c047768004815a0d8001c042e10006e080b0cb002bdc80d0891c3c00b6080033d4000588028a40fb8003e125f2402f20802f8101bee880f24fd38c007001deec004e08002ef14de5883740813f19000a1080a00800305c63c3080c8a928e000100801565074040803039f66000140800af168cbd8802a0810e2b0043e4800a0a2b70000808000c7080051701c54100180a167190000108034828f180018957918000208016390030348016080ff8f00577880240291000050080230b0023608174d04af8001e01a7ac0036093483d000010800a3f927c00140800b0300287c8108080a3db002eac8082,
  0x809b270020d88046080021d04812c807a05d2c800520804a3900b15480080800dc920d064800a0802c59030b10801e1f773c00140803637042824801608358eb0006c0801408006f101b538801e080071f84709480121566e80058080040700a4288006a38b4c008a080684b00bf58800608003df012dec802008004490387ac805e100def1000360803651de5400d204eab000ae082ee070000cc812c0803b0302c76c824008006797f0eb481569885f000c008540e3000030805660829400162006e80072080026b0fc0fc8080080fc73000944813201ae1000665520bc00302262ec009a08136c9001290808c0802683006398803c08000a303c1a080521c097400e628a090001808031a900524080100b0a6000ec0b27c801302aa128047008000b308001150472490016080028d10cc7480240d8bf400200809a2500067c8036080035f00e3c88042157ffc001e569708001c,
  0x801b410121e080aa080e22b0027bc800a07fe78004408004cf0050f084f80801db70856008300080004f035c00801603747c00020800c110a33d0809a08002cf086ff480202d07e40004023b4400c6080f881002f28803283b0cc002e481a58003e080f2b3000ba4804e0265d0000c08019cf18927880041066500054080103f034158800c0800059080009d076891001e08003f103d554804408008db006794800a37b6180084080011b080077300cd51001808025ab000c00802c0800c9d00eab884f0083e51b0000d880080803a4b00110880f435001000080801e1703acc080701250a0001408057ef000308803a0266f4003208005ad00c3208028d18bf0004e299514000808012b33eda0c800c0842b75000154801e077e70000a08000a702529c801e09c54000020807f63006f74802e0269a0007e0800025080002f1d9d3d006008335930003fc80fe4efa1803a202410404560800f950086f88090,
  0x80013d02f370851008002a5010b30803e080856d00046480066db878001e28133c0006443b4000300800c910a6b20800a08027950016a48006081bb9f000840805a0b78dc002a0800209080024b0250f900203a08280012082e60f000064800a6480c0008ab0f544027c04683c0008080394d003cec803403da1c000e0350e00078b9bff000ea0802dc50005cc8048080ee490006d4803c08035bf05fe648040083bd29000054800c472a3404441f8414003ea9a1080018080871f00e73880060803055014234802e080021d20ec2080680810729000250804e089b18300002c802a08008f9008320805408001f70293c881ae080aee5001a348014028e8c0006080079f0024288010082d34f00016880c84c128800221cade4001e08062510002b880f01a02080038080481d0006b88034080004f080026b086941007e0767c4002a08006d90152708008081ed85000160803401d628000c,
  0xcd39bc0048083497900008480024c5c5800229bcd84003e0801223056068803434d4900002080062b005bc48036050ba00024080010f024548804c100002b874380806e080121f00ea748012080259f090280804208010210214f480ee08df60016e02d08401285c9fbc008215b730008c080e98f000328807c08002bd7ee3a080e008000b308000c70fe9e1000a1b54fc009e080075100613080647d26980476b882bc004c2762dc001808069470006e480140802e970100e4803002191c005a086a1b3000028801e56485c0012081f10f0018c88022080105112af2c804208008a503d350800c7e05b8006604782c002608001af35854082b2080119b0e158c81300800815005f4c8032082065d000e98809c0258a0000c0801669036ec8800c080a543000350804008005ad0030f0802a08008e10864fc803e085456b000160800a9c894c003008013f3075bac80a208000b3017c8880fc,
  0x1ee340062997118006625d684001e08029110028d0800a0a0f74001ab17b38002e080bcb9000a5c804a1287580022a8b0040074080179f04858c80b80808353001254801e086ba4f00012080f608008ef3a0bcc85d603a4b8004e05d084000808001f75f65648022081dcf3000a9880c0080040734eaf8804425bf50001608f1ff7000024819e285a0801a608069bb000244802808005ad47f9dc80020830bb1000068800c0821cbb00031080122b99fc00306e22c4001e080062f9ba4108046088c30b00003c805abe81b00026c94d7400100800a61001b848036c607f8012c100002947d48085f4081423d000c18800288333c001879c61c004208009e335daa0801e0801b911450ac800a080050903d2f08038312860005a08e4cbf000014800a19840800200801d4b0a71b880a208004e157796c803a0bdea000600802da9004e60812c08014e712df9880de,
  0xa46380006080922f00c1948018a0ed4c008e6733b0000c080148d138e88802a08009d92a3c0c801246f74000060b5164007e02fc58015208028bb0014fc80480800265030f7480045c2464007e080223100d68080262c2fac019808003970077ec81c003630c007e0800f0d003558806c08083650007b080f20fa24c0040864edc00f02e437c002a0711d800360800b8958e45c80424ecac800680803b2d0010788046029e44000e0acc70003608257bd0007dc8058080358d072204813a080fd970003a0801c08001df04b37880440582a00102080153701577c8142080028d00886881f40406f000120800abd00b23c803c0806ffd00055c82be7f0eb8019231b484001c05bb6c003c08001b10cda64800c40b80400b40801945011a3c801e180000b560328809c08053e9002e50805044915000060b9a2c004c101c4c0048,
  0x194714006408000a3474fe4801a124d78000c080204d0d16308006100294002a224570003c080016106d35881fe080955d0109dc819e18d040023e9c984c004a63d070004e023974000a0800013283200802a0801e130d6a7c8044366c44001601e4080032083ca0300032c808a0e218001ce1be6b4000601e8d800700803b1b00133880180800ce5003d08805a088870f00006c8006896868009e0806b7501a96c80340887340012aa13c0007e24609c000808016c3254eac8058080002b3d6a1c805408009775f8cbc809c1d8ddc0018081fa5f00084c80b40800fa32b457480120800e3b01a35880202b25980064080eb310004e0804e080509300044480600808867008f94803c08010a508543481d008d06401060800025080018506d6e1014608007c9026c3c807601f008004a1a49f400340e6d5400300801df900a1dc8074050b3401fe,
  0x803923001a4c8014083cdc700028c804e0710b000643639a8013402a1c000fa08040db00146480ae08002a5086eb083480f0c60012c078eb80072080cc2b00035480020801b4702f4e0801e0800755009524802a0801c09006cd0800a019b0c005691b5b0003c0800313010e68800c08000c5080044301edc100360805179007e8c80100811e990006cc818801ca440142024d200008080ca750010d0802e3b3eec003605eff80038026ba80078081854d002768800c02a71000346bc958002608000b3080031d03113d004e08000e908be80801e085fb1f0000bc802a177cd00034080136d0027a88312080015b1071fc80500939bc004808024af003cdc800408001cd02f37c804e0800265102f9080ba1423740336080132d0d33b0800e1bfbbc001c080035b174c54801408258f100028c801c0820af10003fc809039b3c4010266df68002608015170037b4804e080201d0115908006,
  0x80029584f9888006c4dd5c013c08005f30035ac80144750cc00160807861000f3080020801f9901599480282e2aec00560800e4b00a69080b40801a2d1fd2b880960801c450047a4817e083d97b00006081281444f00070080ac63000a50805c1035e8003a08011c30169a4807208139f100252080300858d170001808062080cd5100682480d224fce8019e44a08c026a08271a9000328806a084b8150000fc802c812f14003408016751cb87c8044153f7c00102c85cc0038035374003008978910000d4802401eb5c0010080d9510034d48042080019102da5081020cb49c002a096e8801da259adc00d80803d850650f4803e080062b38912880be06a4f4017a0427980110080302902b018802808039af001188803e250844007802c954020e081cf3d00087080bc0804465004708800a0b418c00320800557004280800c080132700354880720b686c0028,
  0x8000e3047f0c8010080059987120c8014051f0400300585c4001804a99c002a2dcc20009690e26c00061404880036080a4210004b480a001a27400780729e40194080358f005dc4814a0800335101a10827c0e13f8019e080189b000cc480ea0cfa48004e08001c10b54b4800a51d218002a0800eb90092c4800608020a100ec28800e03219400060997a5f00001080880800f433d710080560800ae75645148052080007f08002d70418b10014615a18007008052130013f88006080b07d005f6480840815b15000ef4805a08002830238e0803008002650976808072027054009281cbf80004082243f0003f081e85af160023808002770185108036092fa5d00000c8018474b4c005a08079b7005b208018577050007e09b218b00000c80d208012cd001a7083ae1b8c1c004408078ad00064c805a0806863000338800a20be540006a517b800080e63d80060,
  0x6b91c002c047524005408021e90471ec804c080125f0010ec8066269c8800260802cef0012948072261e3800960992240070c866640042554718008408003b965fac080f0d9ae20018e0802c81003c64810608314db0000d883d20800167086a248018022f140026083132700005880060802c9f01810c800c21898c00040800949004bcc801e080009508000d35abc11000e3827740018b032ac002e08069f7012b28805c084609900005082e60958b9300000c8014081075d000b848016080002908000e9979e31000815be60004208020ed004034802801ac4c000c3e583c00620817627000a3080485c62a0001e02164c002208000490784e0818e08064c1000704812a080251905d75080aa1a122401561725b00012080035f24c8a4803008546ad00009480be0830df100015081923b61cc013803f4ec02100e49e4004802361c010e080fb0f0005d08002,
  0x71c780008a08002f9015bb4805408165c002e54271800600c8b98003c0812b350002108012081fbe5000174802408001f3028b0c80060bed58004e2b5b1c005a080013304d1d8804808001bb0b7918800608015371814c480b4080149900c1d4804abf66f001542ad5d8068c028a500082080bec00ea0974547000018801208044090014c480420800167210ab08038080088319d72080240800a8100471880640801d8902cd30803608000d301a064801208006ad13a28080380801b4f001c308018080097715fb20806008016190153e0803c02dc68002a08356ad000064803c7f653400360802aeb01a4d0803a54696c0074089935500004c801608088190026e8803e08000a308002ab024d050078081ef25000124822c04112400ae0803b8902c0e883bc1609f001c8b0f140004e082f04b0000bc80a24ac960004c026d18007808005ad032b68800e0939ac00044b91a40024,
  0x803173043b3c821c1afcc4014008008bd0049dc8024049414002208e218002608001c908003b9009a4d00a004124400080805227012ae4802a0f11f80054217210002e0800097089d3c80c208005aba0f6d080120802a8b001034804e0805a17000370801e08019b501f8c4803608008233f0e788058080055d0160c8804e080630d002a6c805a0bffb8001e08010f1006f54823a097f6800b636313c00843884440004043c2c00020916117000028800c03fe6000a00abd20005c0203a800d80572d80064023550003008000c708005270169510056081360700377c8022080009d080041908e0210086c87ab4071e01d688001213dfac001e0251580074060d900048099340005808006830038d080b66d1d340012080028108002bd01fa01000408007db0037988038088e380004080134f29cb80801a0800191009f7c800c082474002248f0900038,
  0x8000a720fb20804804c9b0003008003f568c8b080f00800e59004bf080aa080094d00a7e4822e43306000460801b3b0157ec803c408ccc00180806dcf0071c480b0078fc40376080017f018ae081a008002c5005960804608011fb292854803ea88188002e08015b502ea4c800208043a903b7688048039b3800780c4b28002e080095f0d236c801a02db0800880800a3d0092b8800c069c0000fc080121f0aaa1881520825e4900007c810c027e3400aa0804e37002e1880de082f1d100028480dc0d8114001e080003b11da3880740818f550003a080c00800649022a608094080a8e5000fd882280804aef025ff8803208043ed00e77c80540802b27032d7c802808017ff07e3cc803802ed24001601a8500038163600002e08006d903b43c8032034840005a080058f28cf34801c081103b0001bc80d411ca04016c40512c001a0806b41003860809a080512500adc4808c03f8bc01e4,
  0x45eae40062081110b00046081ea0801025075684802a0a8738001e1e3d14003201fd98003a17019c009e080023b21d7c881240800293017ca0803c080d0210001688002b26dfc00285333f40084080033d00fb1c80783a02e400500800757018154805a080092b3f58e8805a13d17c002201f710002c113dc8033408001a50192f080b4281f28010a080348b00ad5480a208003d7007b708076080110504235481a608205ed00011880220d3ac4000850c7dc001208033a100abe0804008018f5000ae080141c56580030ba72b8003a080bc3b001284803608002e703f858802cb6806000ac039cd8000201e79c00e20800737ca4580801a0c98cc03528b9ff8001418578002100800047c9b360801606e2ec003c97f6d4001a0802f8103d018801e0804e3d005fb4803c08005991bbb4c80520805b9700c1b0809808003ad0062008010,
  0x4f7fac001e0801369044dd8801a080ca010002ec800647a428001e080022d00878c803008012713012bc804804ff2400120800971881398800a0b88cc0014035134002414557c006092561c004e080592100062880460c45b4002a080033d5b6e18800c9914d0000808002330cbc00801e083228100008c8066855838004e080044f0fd78c800c081131d00020c802a2d62300058080a715000fc080e601a384002a1f8be00006086bc75000104803610c2080058bc6ef800060ab841500000c8074317b34008208011a70c240080440d6e5800be082a4850001ec850c3df204005a0405d00060081bb2d000230804608002f90a73dc805008f560f000014801208000f147f1e0802804e630000c08000fb120048802c080189b0140e08064080db11002958802c021f40001e08b4a8100004c805a08edb000900800161034870801c05ad98002a,
  0x30d578003008060bf0003188008080019112da68800a080119b02eb6c8084019ca4004e01c6b0005a080a1ed00201c8014080170f000f8c8036a62a78002801cab800380810e1700408880120801777001ec48024080017f08005bf00aaa5003a05b188014c78b410019608c838d00003c836e0800eed03b4088376080445300606c804a08000290da768802806e6e8001a08016450d427c805e1cdf28005c07bbb000286505e0006e0de0bc000408010b1001c8c8036081bff7000090805a0816e05000e34800e0804451000580800603be9c000408000495f4684800c080336705214c80080bb0ac00d20912db30000208012090f58300001480160806e93000330801e2fca8400061797a80060c006780024080005904470080f008000897d226080261f0c04001808adc0b000094803c080065300ebe4804608002571039e0835408002390ed1c884a408424670000908032080a1c30078d4804c,
  0x8032590006908096bca80401020800da30473a080320803e650003f4805a081000f000148801e0decac00060800d0302ee80804c0801c9902d168801208022670130bc800e02add8003c33875000783ce440003001cca000d608238e10005948030793aac014c19ae64063a022158001e080887b00bcf480600804e4f0200dc80120800869c25cc880140801835004e80801208023d5000dac80220b0f58004e153234001211cf88017a0800c2500333c800e0f1688002a978acc002408000df1a782c80281b91bc0050080cc4300742c800a080af8b0034f8804e0803bc302e6a4809602b5600036080074b0520ec801408049e5000b24804e2419900078080036d00ba40803c088f60500002881663fc2dc000e080095500fd60821c0800b8d0021f883e408028c1011d2081ae045f5400020800dc90140008036514bbc003a05aea0005a1d163c002a,
  0x801fff00b6e8801405f8f00040080141b058230809c08538bb0002e8813a08001c9165a84803a080001f080002b0e1ff100c802e5e0001c03bc88000c0800089460d708048081558300030080780800a67001fb0801a1b76c40040dbdfa4021e06f2e0007208019fd000934807c31c95c015e0800b1b40eb18804c080c3670050d0807e0801d990cafd4800e080024b01d69880040aaa3000260802af10cf6d480280213cc0030053a3c00b0377ec400400800dbd006654800c03e4cc05a841a59c004201dcf8001c081895b0014d080120801b47109e9c80868d796000120806817007ad480880807f8d0001d480860800ae50018e0801c09a128004e01deec00141ac60c000c081cf2b00017c804e080157d3161f080041444f80014081456f001580802803033000485cf9a00060080013d0800409015ae1001408060850093f8803c080025f027ec08096078fdc0082,
  0x8002f904699080300802ae300e51080300800a619563b08010080047f0753308086081e3d70001dc800c081a7a90005b4816051f204000c2afbdc001254f5d000c0084c59700003080e40e08680224080d1950001408352280f8c001e1f13a000540800e21059d7880b43b1bd0002c08005950102b88024daa4f000460ba33c004e08002dd005688800c0802335010e3080440805e69005198800608024fb001774800a081f58f000288803608002930106d4800c08000d30fd70480440803d1f001b2c80340dbef40008a611f4003a081306d000e10802c434858004208003d740f18c802208097f7001170808c0800f31001f58804208005030127b4813e07cb88028208151b50005b4804e08008710023f8801008003d108b3c880080800a7f0060e8808e0821aff00015c8008080144501b7ac802e2688c000480ace90003c280668004423e2b002a0d5ff70001608001a35f1d5c8006,
  0x2f32800720801e13016734801ec4a6e8002c2f1da0000c0800980046080152500fb04802a0802419010c688030080349d069618802a082a02500011480261e7418002808007cd005f28803015e4a800921ac0cc002808103f9000c9c80260806e29013d78800a0800b930890048044349784003c080085949db6c80be08007790036d881261051ec00e00848f5f00005c8286080222505e170810a08000e95b016c80481211540052080991f0001f88014aff7e0009408002bd08b93880ec029ce000600800fb513bca0800408002f9033cd880b60226b4012a08098f900c1f882d6080025700624c804208007f7006e28800c08026f5029a30809e087ced700008c802a08007ed055c0081cc08001e7024ee8803263f16c0082383700004e08000b304a7548086023b8800ee03b70c01040803ec3000bbc8066025bc8000608009890032148028080059502952c803c080004708006110330550002,
  0x8064f100342c80506d4564028611ecf800060804bbf000ef4805608002cf007670801808308ad0002c080100805d6500cc60801e080e615000474805402e5840042080269f009b2880da0884f5900004480220800097080090501d7c1009c08020e300b988802408001a3012cc0804e11771400080e67940012229fd000b841238001ca080568d00044c83600778c4003c08009d9016c34805802b68c001429839c027c081981f00133c802878b30400de08025f70009d880c0080074f00b4188048019f08001e08000830f0354801e08c2c9b000090800e0800d0f035e24804208534430002b08010238110002005f5d00010081a55b00063080b00800071080008b03edd100186175a0004617241c001e080119b0a9e78805a40596c002c080c7f900160480fc08096c1000874801c8d76a400a80800edb64817480080800a130743b480460804735024570809c082ad2b0000d8846a0812f5b0000bc80a6,
  0x3f904400a00800c0b002ea48020080245f00268c800a2f499000bc02136801120807ebb001f8c837e6451f800ae5596a4004203c4c8001408001df011570804808002f5012980802a5c459c001e0800bcb01f8d0801046377000320ba25400240811555000254801808776db00003481f6027948024c27b7f0001e08007cd150aec805008050a100068c800c080008b080016f1db12d001208132af0003b88072080007f02f414801c0802867021cb4804e080069d0f4b6080d403b858007c72ff000090081a3bd0017a08188c251f0000c082931b000e18800608003472eb14c803408006f701154480bc08020a1001a44808407b82c01cc08004cd0bacfc80027c25d800c46f9720003e0800869038af483ba2b05b0004614f124002632e0a800280800083080013703c019003c08b18e300009080aa399b740246080c3130065f08030081564d000250808214d204003c,
  0x7d8d18000c0a086eb0000108028053b200002bc50f400240800e7100d214801e08322690001188064037b90001e0214bc0186083ed77000078840a19ec1c00280442440044086d1630001648006260ff0005e8d5bd4016a08005bf08006f100544101c008004fd4a52c081201b918000aa47212400180434740018089090100005c800c061bac003408002877d50a480260800065080020902da0100160807a1101916480087af2c4004008000970c09e4800619aa7800088bda880006081d8a50006bc81320801795006ab8800408002dd08003fb01d8510006080543701a52c800e024ea80178082298100052883420801741001dac821c080010d04605c803290fe680004080127100171080c02a9630000808077b90009a08036080007146a8e48012080012508001610514f10034594108003208002e7014204802a61d93000060bff54003cc1e10c000c04cdb400a8,
  0x805e57000adc801808035c30153d4811807be340026537920004208028bb05621c80fc08009e30036ec8244081809b0029f482ee08003f100d5c0803e08033410014ec8006040c88000a10ce0c00ba08125ad001f5080080f2b60002808043f90126908026080033d2dc044802a080260f001190808809d1a0001a080247901c984815a080c4870001688002080014b00fa3480106dad54001a0803e770003a0800408009ef00a45880a2082b6e500056480e4085ec570000548056080206302822080881b5c1000e615d57401c20ef740012a099ec401043e333c006a080619100cab0801408647390000f8800a08010af011e74801e13ab980078080107b001d28801208008832cd384805608409850005988232080055d04dcc4815208509001180882600042081e30d00027c80cc08021af011a24804a0804bd9008d50804c0802acd0166088078081a88500145880920227e4007817e61c0006,
  0x800a6700429c801808019310008c48026080015d080024b082371001c0801241106e7880240800fe9001650803808014710015e0801c021588001a02230c00100804dcf006414808c14d4940034c96f0c005a080003b08001eb18216100486608d001980820759000420815c3afae80474080202d066300802c046588005808015250030d8805c0811237000740805e0800191080021d00bf1d00320815a1f0000e080360830eab00007c804e080c2bd007c88801875ba38005408036cd0064c0806608005152e992480220802eb1001e9080380346c001021e81a4016c0995a0700000c8002333fe00022128ab40060903a8c00140800da308f84c8184080046900d17c81d4b6dce4006e0808ad7006608804009ebf8000636243c019a0800be901817880220801d6301d61c80aa07f73000420800fa1068c54821622bfe000c482c2d8000c080151701db80807819a970004877f400001a,
  0x8002c501dfb080360801583001f84801010f284009802675c011408033a100448c80060328a0000a08068d10006e4800653afc0003c16726800120800955001fd4801e0804a7d016b78803c0801ac9009270805c08262a9000118804654a0740062080038b00d85880a04dbc68002a080013902f88c80961d57b8005008009fd002c388076d0506c0128081470700038c80124872c80088080230b00f948800c08001f702b200800816d770002e0a0a4c000e08000e908001f30d628903a80811a4d001a0883de08018e50588ac801c035c1c00740c42f400109dcd340024080007109c39c80141b54040070080795d00cdd4804e7dc940005a080012508003df057d150032d35b08001608003fb006084803005cd3c0032061648005a080429d022ccc803a0800d8b0073b08060088c19b0000308050061c7000220800295030a1480329c57f8006a08001df0d78ec8054,
  0x1ed0400be1b871800a209609b100000c80080cb894001215487000942f635800020803745003d54802208000a7018fc080080800e8743ce10806008690430000d0804808016af0029e08016028bfc002a080017bcbe0e0802c0816ab1000728801e0801733000b6c80420800199080023b02ace9001e080049d04ed64800a0800c8913720880900876a80072080138736107484d6080026b717938821a0824709000324802a08006fb4f68c08066094b2d300000c804e080006b485418802c077f800024082e505000208807808004932dd2c8801c080016f00bcd080180800cb50b7960808c080024125946880300800035100006106e1b9005e08007b567cac4806008016bd0053ac80441e5e94005a12f6d000540abc625000008800a0ff81c003e076418003603cd4c004806e3d400d6080155f00141080c80801ad50016c0801e048b2c05a40ac725300000c800e080042d004d20806a0802b270198cc803208002f508004cf015549000c,
  0x47601800e408186d900019082100e351000dc035988004208019b50cc35480ae080009508000b502a01900140d14d0014a081880b000554802a08016d907cdf88076096734b00000c80380904f570000448058080009d164fac8014770a1c0078080074b01253c805a0800d4f00a99080580801529025080804e19c284003e0df7c800220801e8f01aebc802c5aa964018a080152b000fa8802a0f87fc05d80803c5b00e8e4801e0804205013cb88028181848000c0800e2f00a770807a03ea2c005a02b078006c08000c1013fd0803a065c34006e03b9c000820800107018114800c07c3d401208ed244006204cde000220807f79000684801e03e9a000241afd18001408001a35010b080160dac64000e05cf68002808009a3001788808040a938006a080130d08e41c80b00a3f24003a0800355084e1080ce148a9c070c0867dab00009c808c,
  0x80006d02a63c8066080028703b9e8808a0804bd9000dbc800c08000bf34c68c80900808a3500045c8054483b1c00180be89c000c07c35c000e083295d000350809a087c3af00006c808a08067850034f88002080049d5d804480281a9c4c014a0498600152080103901fd9c80ca0800259036cd88038316ef800f408007eb002d908050b65a9000a808000ef08002ab01d421001e028604007216d240005e08000950800373093d7500b49055a402ac04335c001208001010875a0803c08010a332a078807817b1280020081edfd001318807e4f000c005408010f3006e54804808165650000bc802207fe00005008186d10012a08090236140004c0801ad7060468801e023cdc012208001eb080024b026919008e080d94f003f8482ca334278000e08067cd0006c480660800f2502ebd0800abd3fe4001e0803217000b40802c0805f470070e8803c0252d0003c066b08000608059bd01d704802a,
  0x886b0000e0967c4100001c812a0862e0000e46e4dc00b40805dc70005fc80be081fc1500012080ce06942401f6331a88007e048174027c040e54004a9a4f30005a046c640034b18dfc00020b03f0000a306b94001a0a5b9c500000880c43b74e000140803139003d5881780801bef007c38800eb9958400e408006d90679c4803c0aa8e4002e0800f7f00237080483c5640017008000ad08008510151a100de2ad42403240810a7100082c81980801079033aac80160814ed500018080ae01f86c001e08052eb002bf880841de7a000840831541000378803e086005f0000f4803a080004905cf88800808001e71bf23880dc08156830001e0801e1134240030080037102f78480140d0aec004808063410002e48028b12cf4002a081cd15001968800609ecf40054080022301c01480081dc11c0012080031d00efc0803c08030ef003488800a,
  0x800047080009d088c99002c0a450ff0000108096826d4400301cb4e40070082767f0006fc80420f12c003720d89fc000201dde8001e080265300b12c80a60694b0003608461c50000fc8014088949d00010c800a08005950041e8801808043c70003a880140811ba500463080240800883096038809c2acd3000228bcb24014a080002b080003b083c890018ab2088000e0804c0f02477c80100295140014080149f001484802403f0dc001c08019490063e4802008416e30000448042c7c9a0021c2ff2d80594d345c000460804ac50003b4807e1c92a80008080c27700096880661ba65400107f7ed4001828a994005008000611287c4801c09b01a900000c802a114f60002c0808785001d18801008011e70577f8802c080010d7e0110805402a6f800e8080983b001a5880303f91f800784a8bd8001e08083dd00251480060937800018080d8250001b08060,
  0x2c401c01c24f7558001008005f3048d68803c080d4630006f0801808000e508006110129010032082fb0f0000948004082fd830002f480963f08e800260c789400780815b3300215c8028044fac001406791c003a0801fbb010ec0804a0818311000184820a0bf3a8004208081a7002cec80640801d99005eec804eb08b9000060a02b4003808015d718838c801c432bac003c080982900093c802008008dd9d53dc800a0591f00018853b00001a0801087076dcc82b20a95380162abb53c017208873790000c08026080043f006c74801c24ed84000c373e24000808020c510bc7480120800329353150802808003f101a6a0802a08101ff0001a480620803565004be8811a0814a1d002f44800a6e49c0000c0802501009dc8801e0802a0100c84c801e080045d003870806c0313f8008041aef8004608250b100009c822a08013f9005f68805a0801505000f44819c088b9870000248042,
  0x8001fd101c48804008003730054488014176d70001808013ff043520800608b695f0000348052101a30003037d310007e1c2444000608006830492788020080097137d1c880a8080bb9100075880221a3acc0012080065306705080600800eef02c0d0801e03516c00020802e2d053c5080de6205f400a208008ef039770802e02880c008c391624010c080570b0002dc84da92a63001ce08007f7002b2c8006080568900298880060392f4001402a89c001008106430002948014064dfc00480852ed900004480240800b5100d1bc80065709c80012080d15d00014c80f60830439000088802e0a661400120923e802d0080b31d0002e8815202ce84001c2b44fc00140817c17001954800a02220000200df8400018044ef00012c91784001e0801e2f003670807859374000065a9d6400de08006fb00a208800a057abc038c,
  0x81d3c30001cc800a4c2d68001e080033b0cdadc805c0ace5c006a0330f000840810ec5001c9880e43198000054021fa8002a739e240050cc6a04000608017d5027a8880160806ceb0003248002080cac90002d880ae08029e30005bc803c0837c4006612068801ae09d5e400fe0802a6b0032b0823e08b734d00006c801408023f301d48c80181e7f8400102d8ff4006e08001cd0358a080960ab10c0016081f271000168805c169690009c08056f30002d8815a8c996402409b42f400140f83540036180a30001868cd20010e3c202c002a29b210001c0ea258002a080092f4275fc803608002e300f76880303479280026080443b001b448018069ee4002e01e780004acf3f4400d0080005906c4a4836e1c0d9001440802e6f007a68807c2cead001b8080074f16088081e41ac1480020,
  0x1572d400ee079e7801ce0801ad70335dc80c00800449080047f00789d004a0220a8000c0805707007670807606df2c00381475cc001008000d308001071005cd005c08001a3542024800a08000e50756188336080685d0004a482ae32e88000160207b40020062d4c011811d62400380811ccf000104801208005810a1e708046073cec006807aa5c002408bdf2b00001c802208032f903a008802004cac8003c5b0150001006d0b00026080010107afec80720803d1b003e2080a608008dd006c24801a0800af1267b608006080e4710005b480340801915003a448024029c94000e080e8e50037e8808412f500011e923e5c032475dd9401bc300e4c00a408051b9000e6c806006152c004802bcb4001837543c007e0800955012d40800c024868002a147ba400220c8d300020080091d015d10806608035090004fc803c01bd7c0030,
  0x8007610bfec0802a3800a4003416b504018c08034810510fc8014084ea3100037c801e080035b0c2c9880340a33e005b4022a3800220802519005a9c80380b014400a208003d11a654080f60800e570b0bfc801e0800709570388809c08038e1000fe0801001c5c000360803173009564801e080201b109e4880d2084d5790001d48036610608004a0b752cf000004802408000970ce31480640800fb5006a4480540800f955fd1bc800c0531e400263488c800480801db3156fb8803c400a900012080026503b3b4801208042b500098880ee195fcc014608007e10025a0810c080474b011cb88416b99b9c00640333540020097f2250000148046083c9cb00016880300802335000768802a080041b06da4c803208018c1001130804616cfec00bc2f84d4000a0d4ef800323254b4004686e878006861a078003c064de0002a0737d4005438e9640018,
  0x804e6702ecbc8054040644003608001015f56388020125648000a08001250f6264803608002d7007ea88066080ba2500030c800c080029301d6f4800c01f5b400182f465400140800ffb02cfa4800a08005e705b8f08078080120d09a860805a13d874004808055b1000b7c800c083d92100006c80080803e8101e33480040ebd7c00aa530f180082081c433001524802c024ba40018081f7d500055c807e06c17000a00f88500222107ba402c40801c130036cc83f01ea3d4002c080412100083c802e08015371f617081022d768c0048080009d3ecfc480020a8a780010080c9af0024d8801e2fef740006080018d0196b0801a1d10dc003008043af00920c800a02bde800203281d800c017fe180024080ee190002008046080a3490002ac802a2bb060005009ad800036080051104954480360658580006080402500401c80185a06bc0096,
  0x80227f0052808012061c8c004a08002a1009e08801225b3a4001231dc8003e4087521100008880540931d4900001080161361f400a47cfcfc001c097d27d00000c8020066a54005e08006794e4578801405b3c0003c082f74300005880340801d8705bc2080b6031ffc00ba300c800010030f6000188c007000422f346c03320b8558012a80901c02461ee1d8022808003e508227880140807efb004c30802e8a078c002a0812f830009c0803c1036380024080021d4a868080140816d590019d880821eaaac0020849e8c002208006650352b080364d1294005608010f104866880060800e8700620c80a00800a7f00288c803e080040731f430801290257c003615956000600ceea00034082e0cd0001088012199e840008080107907885481c80801a03013a8c82c4091754053a0800a1304a94880b40291d00022,
  0x8004cf02472080a4192368015002c5d805e0080134f000d0880ba08028db047c34801208000a36e08e0805a033b0400660803b89001860801269c48c000208000a7099db8802aa92094000c019b94001c24d0140012080007f08002cf02d691005c099a2800060808b5d0003948036080aca9009980803a98745c01020205680002080353b00ee34802a031a30008a95df940076080081500cb10802a08f28c0002080052fccec38801e080385f020d7c805a0806845005368800c080259f0172308030080010f013bd0806c5de648005a0ce6e4007803b7a400a008462010000b480865542d800220802a6502265c80860802ed300132884ba131724001e6ddb68002418be20000c081cb490013388002650ecc001208697090000a0802a0a367c004c01da54002008006116fcdcc80189b2b8c005a0bde9000460801cf3001a4c8042,
  0x80005904569c815e2fa790020a080022d08c84c806a1589e80162080556f000444808c27b02c001008043a90345e480260802e1f0012a080100800a49145800800e481d84003410098c012c01feb400800804a5d001a0c802a086d901000050805408062db0086a8801c6b0cd00002048b140042031178004004edc800a453e82001680843d5700011080460ab13e700000c800c080064d3d5324812cc698dc00a80806fbb00603c821208015490075208064034fc800d208e0ad900002480b4080244d046c74802c08000c501726c80660a7f9d1000008801e08024cb00082c8076081a34b0000c08014080035b0100a880f0137198003a6f606c00c804db84000a4e2fa00090080044f004200801804eff0001a31ef2c00582bf254000808f6ddf000014801208059d1012c5880460806415014094801e1cea5000180618c000022201ec002e,
  0x8001670102ac803a08005570075c0803608004ff007bb4807a43d4a000a008000f102766080f02f52c000140362a800429151f4001c080189d000dec803e02d460001602712c002a7a3e2000320800fb30296ec802e08004630817e0801e08316c000e1751f8002806e71800440800445323e7080b20800ac1014d84800804dd5c002208002390d1688803001a928003292a70c0142080069d2dfb1080d80800a1f002040822808001252a6b1083360754bc01a008006df0112e480240a37a400046272f4002a08000132b6ce080b608009eb36b78c8082080031d080038f004b310030024450001408017a50663c8802a02c654004e080187700d138805e01a22c004406e0740006080809500ad6880a28cba54000c1839dc002808006a302298c801408002dd08002e30189c5003c0800b150113fc8066080074f0cb230800a081ab79001dac808c08057e5000314810c,
  0x8064a301e7c4804c080890b000b94802c0801f0d0397cc806a09eb96500001880a2080033b08006c500954d002ccfd3940004080356f004914801a0803cd100137080ea0897dc003c080036d00863c805e0804771001308803e1ffcb400062cd9e0001c08003551064e8802001f3880034cd4d00001e080046300342c800c2c96040092080024b0103888016020f7c00060f3e70003e080a24700beb4805a08000530474a08604080006705782880662800003bb490482460809397010140801a0801e3d00251c801c53d2dc002c96496c006c08017bf000dfc803408000830a707c802a16c45800da043dfc000a136ce000142a1be80058080078d036d08804e080119b2ef62c804a68db6800243e489000103f91b00014025988004e05b4ec006407526400320802921000f4080a0080008b0f9900812008008f98415c0817002de2003ae09c18730000148168,
  0x845bbf0000c08030080312d0151e0801e4726bc0030a42a0400027a1940008a08008cb0019dc800ac6cd98002a080d84d000954803885982c00aec7a138000c5fc1e000460800737360f6c80260800f0d02b02880a6069d8c04c8080083f0b44a48480080006110ee3480360800a8b004140800c0800eb703c9d8802c38bf10003c17e448009408006ad0290d0801e0e232c006204aab0001e025c4c003a0800119062400803208021e9003d9c801e8820e00004035928002008006c552d49880064282cc0016080dd57000420802a3cc9b40018084b1ff000084802c0357c4003007c27c002a4a9f5000421f858c00c008017b9000eec803a0801b55000eb8c07837978800140802e0d003dc0806a08001b7008b1480e6080c5090002e082ac080045502594884c6080033d08f55c801802bd4c001e0325b0003608005f37c5c9c802c,
  0x818daf000f308012080669501e1a481b20801387001468807e08021dd001f7c801e0d16f0001601a9f40012080061f13f92081380803ec3052470833e080006b0348a4808808001af0110ac801a2a0fb000100800e090020d080ae080650b001104807e0336a8002a1445dc00d2080743901488081325c5fec0096084459f000150805481d668003008003370046c8803206002c0072080009d5b26a080ba08029e900896c800a0860997000258807808005b32811a8802c080cde70001708030beb4d0005a080002b1c8d5480120801a0319386880300800d2d02a4d8807e0801d090009ac82702d88dc0088a5534c056cbb92c4003a10000050800061bbb00100020937f400120f8818001cc0c2a000145d1238000408158b1003270804e0803af3005eec800802cadc001088509c0006080385f00214880e60820d2500161c807608155d700252080320241b4009a0807c670006d88084,
  0x5af17c00fa5e783800aa080006103bdbc803025c6e40040082f5370002dc80480761f40012080166d00969080ceb8088c01cc08046090020dc83fe080013d08001a50bc0c1000a0873fc000208023ad002408803a0ad5d4000c08205090003b4808c080c7bb000304804608009230543d8807e0801ff30058a480f00877ef300009c801a08000fb08004b101449900043bc3a0001a080009708001df111f450040080006b119dcc804808d9b400bc080243d0f883c800aab34b00032be7aac001665a900000ebeb4ac00180800f6b0035b480541da99402080800d3d0031a48012c095b8020a08000b3026ed481885a7afc00100810873000564802c08029d70198f4818031c3dc01e608052e50003b081b608149a500020c806601bfe800100308b80014024ef0001c0801421003a388036049dac003c264b7c003e20db780054080035b081c50802a0842d2d0004248016,
  0x8012c107ec0082d830ecb0000408001cf00da88804a08027b90052ac801808010031a3e24802e01a598002c080064d0042d0802899fa800024080074b122e9880d40800029080052f07f49100220803775004b6c8012089e311000018801e9465b4006007466400a40800eef0043fc81ba0802ed3001b90828a01f8a40024080b92f0031c4802a080325d001340800a0800137080094d00caed001406aafc002a97493001d201c3a400900802419000bdc815208008ef0019b880ac081067300057080120805ebb0273848026569f000016080ad81003f2480200e64bc000606b55801180e6c58001208003c767d81480e008000bf0252f480a80801f3901d204817e106c980062046c94001208028f7018ac0819608025ab003bdc80f008018e505d6b4808608015c5032228811474b7000100176100002c0804cfd0027f880120803bb702724480ac080160f01767c80064dbf200078080009501bf308032,
  0x4ac140024080017f023294800a08000490c7f38801465dce000fc02a20801b00804e9b00c30881fe08020ab15dda48198025cfc04a4080026b03fc64800418b004000e087a105000070800c72cba800121b5f2c000a080029505d420800c0800851002e688020833938001c08002bd024810807237e4a400123645a80006021bdc002a080434f006798800c1793100012368184001e0800ddb0022b0804a08138cd00065c802806e54400f6080155f03c96082b4080a9a3000698831c08021730e0a008032080065b04201c801e0800517006520816208097d90025b4807e02246000820800239080033b00816d003608000ef11a4b080ce0800b6f006104800408003d10efbbc81200817407000c6c801416eaf4005a08000e308001d31a9f51001804c1c0000a080555b01e60c80b4081f8a900078c80060824697000258809007bdc8002601f1a4002e08518e100003080501177d001a8,
  0x184f20002a08c456b00002480200824ddf0000a481f8080399500230c8534080020b017b24813e0803fad025f78802e0800463027e9480180801073043344800c1749cc00020802f09000850807e0d38d4007c474684001a6cbf18005e8109b4002479164c003601d02800029251540004080098f027354807208003a1005a188042a690740002080063d034e4080781ae37000400601b000140800a3900650881540800373006f0082ee0800107080032b01775504e00259d4001eb8c728002a05646c00260a23f0100000880122f2ed4002a260dd0001208003970a8304802208018b3002628801293f47400500efdac0064080028d041844801e0804bf1004c208006080051503072c80204903cc003c080142f000c94805a08049df005848804008309890000a8801a081c9d30000dc8048196a9c000c28d44c004e0802665015d708012084e4090001048054,
  0x800b5d01a39c80de08125c9000c10813608c500500008480b4080fabb00117c807a1ba53800180a0bd69000008804c08015b50059a0801e0840fc1000234800e0804c930070d880420523e4000a25d850003c0803b45000498811408001e70818d080f201c59400ca08007cf00e95881fe11f7b4003c1a7c5400720802581000e40806e040d54007e0804561014c68801e0802add01ca14804208016cf0b06f88034080f35b0002408078566d900006080016f0c456c8038080074f009be480061eed58004e0d591400a208170bd0022d8802a03afdc014a0827ed7000100825e067fc4017808013430012b480c80a2d940006080605f023e88809423cf7000144153b80004080006d031b608014beb368005808099bf00cbe8808c0800425005410800401de680012080006b08004a904359d00140e2dbc00460d3410000208461c00541e220c00a608001d3007b78809c,
  0xab26c0028036474001a0805435001f008064b56ab800561a731400a801c40c000aa7a3a80084080077331a2208032080dd5f000cf4801001ece4009e04166000e23606fc0014080bcd500a4cc803c08006df011d94818a0807be9002928804a02ec24001206f130003a0800fa3008574802001dc2c0064073f140054b7fe34000e080416b0247908016080102b02484c815847bf5400a60801b9d006a68800c08000e5071a90846808000d30709e082420802ae30061ac80100800b9b008dfc801a1d4548000a081799f00012c8020089b94002e0231a80002083c84003c021a0c00540801337001214814a09d420013c08009d900b838800208005f300476c8028082bc5100015c801401dbcc0028080d04b00036c8060080ecd70002f480e0100001f9b6864801066558c0066080229d12723081680804efb02b3e0812e08330e3000074806c,
  0x9265090000248032080139f18261880b408006791761b0803a495aec00480800f250055ec804a08008270183b880be080bbed00063c81ee08006fd0102e081020800641002e54822808017d5000f4c83b4080125f2cc41480720801ca5003800803a0255540044080017b634804803c0f026c000a0801fa50309a8800e080244d02936c800470278c002a080001f08000291cf20100481be43000060298d4000c08007cf009d448018cdc07400b40800d3d075d2c802601aeb8005208101230003b48006080fbb70019c8801e0800b290016bc8032080f865000118810e020404001e5ef9c0003408016550169c8807e02e7940020080d1170002e4800c14c834001608170db0015d8809c08000a708002690a9ce100ea0b4774024836203c00060ca370001036e250004a01b40c0040080083f002a3c80060848da90002708014080142100b8a8804036b358002a08108eb00128481680463d404d0,
  0x215ffc001201d2d0002a177f1400f40807d1b000dec821823116c015615f0e800e4090b3970000508126823154004c08007bb14f2bc80080800b1b0027f4803401e4ec0020028b34002e08d86dd0000188018259308005008007cd43c13880f625df6c0088080a12f0003e4802408000471ae8fc802c0804b1300070480580800eb15972f480240c003c00b407e60c004a3802580118080150b05eae8814c27de10014e08001af008bd48056019af8016608058ab000a7480c014b05c00780819ba3001f44803808531e300006480660e2c300070136290018c0802a1d06ca988294370410000808000170800049187ba1402e0800089059d24800e08013670024c88028081675d00076880027e07340084080afd5000e6c8012084735d000118807c0800d8708ff10801e01f854001a0b5b800054493898002e080009508001330990fd0036080042d54f2d0805a,
  0x80003d1604b880780800287023f28802c0802033021ef0802e0295a4003e494548003c080475d014ba0807e0800907018cec849c4c0cec007a679c880022080049301b8948012080010d0bce5080140803a27007f48801205d0ac0028057594002c08073e700492480304246dc00120800e2700426880280a5e88001e2fa8dc011608160f70000e082340802069025598801036c0a800240801d990033308056080008308001071fbd6500cc288e8400f00757fc00b402d7fc00b8083cbad00035480ae1aef98006049d5c800320804f870018ac800a0800869013d4080a4077d2801ba0984b3500000c8168080089b0d8834804e082b3cd0001f881460a712c00060815cf1000680801008002590b32e08030080009d08003b906420100180dd670002a080019100d104809e0801849000ac080c408017ff006f788108c49ba800087ee2580022081363f00048c806e08069b30021088042,
  0x822f5d0005c8802808000ad0440e880bc3169f0004c08002230c388880383d0fb8006410da6000c606a49401b0082761d000654831808004cf00f7ec800c08009e3003654809c080406d04ce3c80120b7510005006aa30000408080e7005ec8801a76e95c00545f1044002803b19c0008080024101183c80460800bb900b5e0800e924284001c0806b870078cc8024080162507104c805008030bf00cb1480180802bf3007324800c127a44001e0802903001160805843ac700038290b4000060800d69034ce480960817c8f00054881320812aff00024480721433c0024c0808fd5000278800c0f96b0004c0817573001ba8800c019c200002082a6af0000a480d002168400140804a81004b04819070cbfc009e019f280016080011502b11c81e0080008304494c81d608002410972e0803008008cb00b5408004081ec7f000318803608002e315b67c802404065c0006,
  0x13b3e8001608537cb000264804e0800ae5092e5080660f61a400260da908001c064380008c01d428000c0802e6f01d6f0812408111b300394881380804613019ab8821c0801525001ce0804408006cd02b6e8801c054ba000c8080051500997080460800bcf044c64800834cc6c001e570ab80028b2a1a800741cee00028814f450001e3611e40076080166f007a5880329436e4016608021fb0688c880d41698b00012c303f4005e02d27000b408006f108c3b8802a0800f4f004bcc802c08004cf06c76c814208002c500f7f8816a240afc000608215cb0000b88034cca650016a0496cc01720e31180012080020b2835fc802a0800049080009705d001005613aa1400600803455001afc81ea0d2cc0015e0549ec004208002ab0a8e808016d4aa2c00b6080e71f0002d8807c201330000c398a7800200800bdd030e788030,
  0x79120000a080070901e594801a074a68002202d15c001e4454e8007e0ab414030251885800f40aa5b000061cff5c002609b278003c0d7b60004208d704000a4038a80078693ee800c8409168000608004c103460c800a02bdb80048080004f0375a880800800c2505e53880a00800ae7002e6880780e620800c012ba18003c08018670084f080a20881f5900005480384b63c400b808013c304aae48080081284d0001e4807803e62400a008002a112af8c800c08002510081e4801a080029508002e300cfd1001c080051102cbf880d21998fc01bc08028d90764c48102080011b0d0098805c5183c0004e080074f0a25bc80c608002a10086a880184f19f800b2359a6c01700845b5100004482582596b400d608043e100991881a60800f95527374805e024b4000665e30bc005a080094f9eb740800e0465d40006,
  0x82c4fb000148806a3bac8400380fc7c40072094c371000010803c080074f004e68806a08004930707c48068080562f0004f4810209559001a2080033d2858348210081aadf0000e481740807bb30004ec815608016e5003b58818c0802b31016920800e08013270a8db48010081c47d0010ec801a34259000048cb0f800721edcd4022e080020bda8c9880180816ed90002888006080177709f5c48026230120000c08023ef01cb3880180800cb9087658801802298800600e057800309e7d28002408034810137808028080177b16cd10817c080094f014c488240084fb8028802acb80078084798d000428806c0800035a15ae08016074de40056080b213001af8826408029c309a24080282e5f9000360802c930081848036080031d0800581007f69005c08000650281e0801c080017f101688805c080e4eb000190800408000f101d95880ba01a07c000c08356e900018c800608009350f73b0802a1f6a94000e,
  0x82e8fd00091c80240b2d14003c03bb0c0006176e48005208186950000fc832a08088a500090085240801f7b033b68800411d9f0003808f5669000040802a0800f4300d19c800405817c00740800fd300413c8022080067f010968801204785c000c1a885400080806a6700a2648066086299500016080102b2780001e0800d69002e2c804a1c2ad000060800c770aee0c802a08f282b00001080480800c11483bc081020698e4003c080091d01888c800c080299b00187c80060800175021ca0800a3d1814003c080468b00d23c80a8084621900008481e2080015101a68080c0080e2ff000200807e080016f026b0485e60800d8b0036a88060080296f02dee880121eb9940006080430702f628802408009a929dc00801208016af00d71c8048080229d031f8c80300817cdd00060c806c081061f00189c8036baaae8000e0800d1f02192c8006082443300008080285de4f000806405d00030080b5ab0072b0806c,
  0x800a3101ae9c801004d57400ec080040700628c80224fee2800060830e5100006c804412a90c000607cc28007eb8fd8c009405ac0c0020023c5c00ae056c0800340609f000aa03f2b400b808041f300c4ec803c08069c5001b5480f006465c0120080097102e80c806202cc90002208012d10072fc801a057aa8052c0801e4900138080c208003552fbd24802e19b5a00054058de80006084bc590000cc80240803103011904800e0a69ddf0000088006085b3390000648030080015b036a94803408000612b7ba4800e08090250003b88010a745b8004ad2cf6400420800cb5002620804009a3e002a2776a94000608b28410000b0806a08002dd05481c800208388390002d8811a9bc5ac0010afcc74002a1fa010003808008ad08ab2080780526d0005201f0a400f09c5e8c010234f0980018167bf8001a,
  0x800d132054e080360352ac0012080010708001fd0851510066080d4f90005d480061a6e18001208a4c2300001c80481bedc40072080254f002a2080d00800fa110c740819a088129900007c802e07eff000200801ebb02a850800c064d08001206f89c001c082eac5000204800c223404038408000710344048284081c22500013c806003cf64003608017ff0063f88060300cc80022080144502f31c8008bb01bc00306a8ac4006c081947d00190c80c453d5ac0030080ecc30002ac80445f5fb400180e0d040042080425301a6a8806c08000df073ee0800a0f45b4002401c2e400122afea000ba0800833034104808607ef20001208020110065cc807c0800a6f094f2c801406765400820802a130009a880f06d246801f2562e54006e082257700006880be9217a4040408a3e37000064800a08000c1080050b017ca100300831cc100018080500801d3f00d6a08036,
  0x955fa000f608009a900f43c808a08002f90ae6e0809c080c49100018880660800683011c748018b031ec003c01b5fc009601b548003a0aa6c4001e0802bf903e688800641fb44003e431390007808089810008208094127d28001a08018fd03ed74802e0801183013c688030085766d0002e88038080025f00a5f8808208000df1125e484ce1873f8000e0661f404c610a4f000020801ab104756c80463f89400014517cb8000601a0e4001808004810381348012080118d000f28802ad3c7a4000c0b72740036610be0000c200ff800520428ac002408019a90455f480b412084c002c03cebc00604071d40016080003d05db108018090780003208014332c141c803c1ab1e4016c9ca3bc0084068cf4013e080013905afd881ce080361104ceb4805c24cefc004608000e5080032b020c59002a081099900039c801a,
  0xab5cc100000c8006080d7b3000780807a0809c9700055c801e447010004225d504002e080017b59e3b0800809a0a25000020802e16c7c400ae08318410000d88024136920000c0801b830a7b9880320800301080042701016d00b2080119b00a980806608000e901101c808a08060bf000ba0800e080017b081afc800a0803a13006a508042420894005608032ad01bec08484080748d0043f8809608004c7005eec80020805b1f01ba78800614da54000a080050b274b78800c0806607003750801e081f23d00030c802008058d3007bbc8010220fbc001a08001b1018700807e0e9bc400a20866707000040800a05106c002a0801229004e18801803b958000e080043f015eec802a083318010208004cd03248c8082b954d00372080027735574c81ee6dd590002a080093500247c8040065724000e085900001e55f0fc0028080006521e94c803804c45c000a44175000505559d00018,
  0x824965000128802e0ace84000c080a0990003fc802a08013eb09a050800629b32c000201dec000780262f00004b8bee8003222758400607c48cc003608017b30073488010734718002008023b1000f588046a8e1e40060b8986c0032226448004047afa801e806bbe802523f184c012006e714023a080000d1b5f0081d2080f47500093c80c203030800160800283060114801e2441d000060808fb300099c8002034a200046080a9310002c4803e082d191000128814a08533ad00004c800a037c5000180806557000d80800c0800c95029298800208837c002e728568001a74f58400584487940096080005304507880025c35fc002e507198007808001fd064b18808006467800dc082141f00039080d408292f9000118846ec05f14016208219410001e88168083e73b000188801008283d50000d88096,
  0xcc31f8001e0ebfd400f62693a00014035728004e0858fb700003480962bdb1000047c1508002008045f7000338805e0802333000e948066139f20003c4a26080072067adc001a0803637000f50807060cd50001a17e2a4002e0813f2500066080c8171370014a49abdc003a08ecb3d000048803c08060650007b0803008002951418108062080024b0893fc801002b164004a08000ef0b6848802a0802beb06f02c83781bc2ec0096080c1090005488022080128f000ffc8012837de0002c0801e95002d88809ad11b64003609a1863000018802408050770026a08032081c3cf000d9c800c04f6dc005e08002bd0b7e288024080095500a32080187dd45000600800089573c3080180800647017c408030019da00050080027702e94080c420d378008608029470079dc81aa366d28003c080069d00832080be0801ecb0cb5a482be083358f0007088368,
  0x8099ad0010e480b4080862f004a8c800a08003b300e028800601b864004809966c002a080715f000fd8804e04595400664af2b0001402ab68005a322aa40132082762b000230801c0801169239fe8801e08005cb008064800e080009508000e905d6410060080a5d3002680804608096ef0002f4802c08048ef009f148016086e2b1000030806206e9140006418ea000406562e0002408015251243388776152abc017e08018710982b080e008005cb0a4b10800a08007eb229fec8008058724000a08023090061c8803011d8e800620800059080032b028a850022081187f000330802054e3b00010080009d0800199065131004e08003d701d5bc804a080673700650080120532b40052080fef3003be880560801bd100145c8016080007f07d820803608008510f465c801416251400400813f55000dbc800e13f990004e0902767000014822802096c010209ca40042466e928000c3170a0000c,
  0x800dc940ae388006083a64b0002ac8018080095f094c44806608000c705f070804e08013bb00a0d4805c10d6d4002408002f900ef7480360801fe10403188096043b44007808013ff00b3b480220801357002928809002419800263535f4003009754400820402a8007a39d21c001e0800119048f0880d0080127100c31881fa0801b55091d14801296c1d0059e08131ed0001a48030080019901d8ec80240800e6b0cea84801e0821b5f0014708024080099b003b88803c08001df012750805408000ad04b58880120bf49c000808067270074a4800c080cf6d00493c802a183c08001e080017f2c1524804608002836ad4608038081e94d000cd0800c1905f8004614c5d40062059038001c08030370050d0802008002ef04b5508022081fbaf00057c801a2d485800b22459f4019acd2b00047e0ba51c011c28eaac004e37f550007802e04000820806d3f006b94802c,
  0x166e8400a40800859003f94802407789c00060971b7b000010801c08010c1115188808008182b70004d880d02c9178002008007bb014938802208243af00051c807e08072c7006798803c03e3a000181a4f900012084c8ad0000cc806208001df0160a884ae82c68c01220803bf5005e48813621939c00d40804c0f001144805408017e105f3bc804e05f9900048020b40003c0800d3f004b5880100801d991058888036087425100009c80240805273005b2c8078080015d017cdc8014c883cc006408000a781cb9480360719b8001a0407a400045b437c004408007cf22c4cc814a08008ef0482f0806a28ffbc000c080134301d31c803e08004550f73e8803009131b5000028800a08011c50023dc8018907d64007e02a828007a03c3f40058080046300eb8c84b8080370700767c80ca0358e0027603a2b4002c080026b0255f4801e08b5b5b000020804208006cd08fa5c8052,
  0x72dad4003c36f6d400464b5070000283dd1c009613312000120800419006eec80461a8cb0001a080055d00dc848058080529d0006b480ba0800eef0338b882720802717001a7480040a356c005a08023ef03337883420fbf4c02be085573300031880081794f8000c28db30000a76caf4018c08035ef02fb5c8002080059900742080127867fc0066034f70002aa787240012c4d518001c32e740002a07f8cc003e080460303775080d2080039708004c7009fa5001008015970040ec80080dcf7c009608049190299b080480f56e000520aa7fc0038b2a8840064027e6400566360b8006a36faec002008023d50257fc82a630a778049c0800377a73dc0800c080332b007db880027740a400100292d4002a0951c49000030800216f5040096080000b69e000801275242c00461250100042,
  0x82dd0d000138801405a7f000180801a7d00236080760801bd701197c800e02148800b803b988000e08000710221e48060aefd3c00485d1ed406a2195c38019e0805093001c4c803c23a9ac00160801d71000be880180804a5d00121880420801acf0c8c348018120c0c001e08031f7000c78801ab3deec004c08228070003848008080119b0019cc806a27e8980006d50f0c0008048d0c001608000290800241116e810068d9bd1000240be3e800040804b490004e0801a0801a510011448016080050b0c69008006d4c6c400361a7fa801e208004d500b13480125f76e0001208f50c01c01007dc003c470a8400480808105008dcc8018184f740044043574008e0801a87023e20829408000a3080025f0bbf6901160802329001774807081651c010e07e8d001400c943000880713400002864374010c08007eb00e8bc8008,
  0x800aed408824805a082536d000e6880644d9a0003140802467051ab8826a080607900130c802808038ff02d9fc80060800511b1fbb8802426106000260914f4300001c809008b714500004c8016096b2b3000018807208005fb002a54826608005db1b7b88801c0800c5f007da0800c081451500085880120ecc3400200809b95003644800c05bda4004e0c7310004208005b30135bc802809ce9400323503480054077d50001e08001eb6e6f2480885d27b4001e0801ea100ea18805608856250000c4802e08008832b5840801e21e4cc00080e5d840034080079d00300c804e281b50066c6175c80198083a6a9000168801e08005db03951c80121a2a280014299c2000180394d0004208084250006d48016133f8000d40801aad0029388006080106931726c8016080187f053ca0809e202ce400422e7fe0003a0800773db6f5480b40806ee90004a480020800f4d04bb008004,
  0x82a87500028880f6728b2c01c808002ef386ae4801208065a50073088042573eac002c3034e4005a0801d89069bc88066080013901d1dc807801c714029e0201c0021e6920a400ac08010790ca9ec803808004d5059114806c080121d0030c480220801b4f029a6080243f56b800389402f800b4051080009601d93c0082b89b9000120800551008acc8006080090731f4a080840324d8002a08010af00234c80240ad934003808f294000608006a33f4300805808b48b3000030802c465058027c0847939000100816c08001f3080075100bd7900020cd544025e0800b6f018cb8800a58319400480803983000c24807e084efb50000a880f056a678012844fff800e2076b24004e08049730127f88164048790000463a2a8000207439c004003c44400a408851c00363e1c10003c2542b8001c08002830859808002,
  0x8e64cb000010801e0817c0300181480240800acf0016e4809a0801cf30f0be88428080033d00b438805e0801ba70014c481c22c560800780800e21002118804e080013726ecec800e08008bd01e5c080a60813481000b04805a0840f630003c08026080894d000254800656f0d800d8684a48002208ed75d000024800e080af8b0058b8800a76ae5c0038080595d00286c80127f7cf000e4bcaae8000a18d134001e08000df0142f8800c0801741059b80801266c36c00360ccdb0008008003c729efd0803a084dc5f00003c80aa550d9800543b408000100800b3f065d6080c2c6448c004c08040b100111c807a0c0310006c080127103329881ba06e55c03080800c0b00a6b4804210909000f408024d70012d8800e0c62f4300000480340840cc006c10bccc005c137264004c080013d1815b480fe5efb20003a0803d3f0167f4801e0800095080018d01881100204b56f00004,
  0x80532300294080269eb3b400160801843019a28805a08011590564b480083b9ef400100802681063fe48018127df40056104b5800220800aab027e94800608017c90973688024a9b8700054041b98009e0800503080062b00598500c60800abd0280008714160598014a02b70c006401d24400600a65fc00020800f070195c8801c08005036f7080802a080316d000834801235a828001a3fb9e4000413629c00320550d8001008001b703d038802408000e5080017f0384010018066090000803934000280802753001290800808423410000a080280717f0005003a1b000700804c07001e30807e0800d01023364800c20000050800071820b6d000c04c7c4003c13c4ac00c0083ebc000626d3600036159b340030097ecc005a0800b6f00a86080480c3f9000060806449000654802a125130000807b520000a08041590013ec800e,
  0x8058a300ce10802a08000652968bc80069a2f90002a029f1c000c08086c50007a4806c0862b9d00005480060800373006d80808403b268006e0c2a4c00180803a15000d94805e0802c690010b0809c0f3cd8013408017a50379d0802808000a305a0c0802a080201b00126c8012cd3308006e080246b006f4c8016280a40002c080082302b1488004b4f42000384f39100006080611b00b8e4800a0800199009bd0800e08071d1001c04805e08004c10054188060080003b0627a880740808777002930801e0365b40028059514005002e22c01de5841d800121032cc06ec04d1a4002a0806c31000428808a08005bf81f764802a0809ded00d910805a53313400060802f05000d70801617273400621e578000180800da303c2f08004080006d02a588801edad99c000e61b130001208000c708002e7023975002203b7a80008086858b000148801699c7d40006,
  0x8048190003f0803c86e84800387cd278001c0803517000ab0800c080335b063528803c08145130001208014c86f9800220c2c1c002a0866a000180801f1b00093080260801b23002b1c8048080285b0959548046859a280014143920001008000b5ba6e4080120788c40072100002b080007113db09003c0829a970000c08098080321d00173080c608037f70013e486b8080824500044480ce09bb28b000008800a09e37c900000c800c08015050120fc800e028ed0005a080010f07b55480040801bbf08571c805a08116b3000240800630dc4400540804d5900033c800c050d840134601a2c001623b4a000300840000020179e40002a41c204015c0c448c0078090d933000014801c675e34000c385b6c00140801a030f36ec801c924dbc000e403da800580800115012a98807a0806e4500518c80c60809a9d00d3b8857606a574008406cf340052,
  0x91cd404980823911000b04802092758c003c080052700c94c8034d3464c00240803b1b0006cc807208076690002e8802c32ac50000a0551dc00680801d63001844800c034b64002801bedc001e0d18c8001a03992c00225cd7b000300304500030080016f727ef08020080440b044770805861e720000e75a4d4001e3c4bf800584c4e0800560800bcf02fb24800c04d5e4001602fb68003008080ff006108800e0800971046d2c80ea08026c300da788052080c18d00012c803208002819542f0804608020e303ef9480300f7dac001808033c1021a2c800c0801471000aec803208005d50104a8808a0ff22c000a1e495000ba100a1c005408003e54727f481221b5830032a355b8c00520806dc3006288808009d8f801c82384d80070080d57700232880c8080469d000d4880a208030fd004d2481c80809b9f000254800a,
  0x158af00008080059f0800907002e01003a6e9b14000e06395000227a5aac0036080167503ce40804e2ab5d40032a47f400058522f3000360800a8500285c8102047d600020080344507f060801c026778001231a49c0092062da0001c3137e80014080115f0012808228080166903a550862a037fe4004813d79400040803f6501905c80143d037c0028080fc59001d04804a08016070ca5b88010080d727000fa8803c608ca0006608003a102de4c803e0823eeb0003888042028d8c003c052714005e08002f50262e08044bc3a6800ca08019cf14eadc8024080041b00428480a2907428001e080035b08003a9008f35002a05a3a800a202eb24001a08c60bf000050801c080139f003018800e64066c002816374c002005e544008208004810124c8804e0806295003bdc8006119160002a080004f178914819408171f50008b48280,
  0x51c84037801b99c003e080197910bd008058096090001a05fc8c007818800c0018180f7c00180824dc30005bc802408174fb000bbc805e0efd48005c21c850003a071a6c001e080001d08000df324121003c080075704c84880080800f6b029f1880163056340014080015b4548ec80163623b8003699084c001a095c08001c080095f008b8080b00800aab11356080401000013b50020803204e52c011a080002b175e288060ccd5f801da04b9d4001c08002650e5d7c802408e89f7000024802c537fa4004208267c70008788004080013d00ca50804408003975df598817a080f7cf0002d480f0040a5405400c7564b000004801c4fb384003607d5b0004e74085c000605326800de080127d0021848044040cc40004080397d0003e4801e08000971fff8080080800fd3073cd0800a08034af061a9480200805aef000a9c803c0804b6d00538c80ca,
  0x800ac1001a40811c394a08013608016ed021edc81a0080015d0800565013665006608016bd00637080ee081224d00030c81800865b6d00006c810e01e018004a0806475000bfc802a08000bf0800115040c91004e085b77d0001dc807e3c93680004080143b13773081080805341006f0080603576c0006e0800b9300703c807808002e301e87480400e759400201331cc005ea2d5a8005608a3c5b00002c800417c6dc00140800d85004aa4800c030aac009a1a0d30033c8a097800440800e9500b1d0818487f7c802d008022090013f8802c08000a70316908034084e56300013880140265400054082e5e9000068800408002bd073e30801208001370ae09c80623ce0c80010082d205000108804a0726ac001e08041f90040b880060812ca1000c8c800a0946911000018801a080ac8b00015480480800ce50304c48042073c9000460800859401cf4810a080116f007cd0816e08003e534c6b480be0a49e80276,
  0xabdb98006c01f090003008006110220d0800a08038d7017b8c825a01e7a800040dfec00030612de0005c0232e8007e080629b0193fc81901993bc03660803f370021c0801849dcd000560800a49005e9c8070080c211001ddc825a02b1f0001257674c002a0da018002808010254771c8803608000e3080017f051115002c08005110046cc8024806bac0006082d1870000b08018080599900b9c0804008006a30d3ec0802a06fe7c007e7fcfb00032bc8f0401300291b40366430fe001fe0801613005a0c817a0809007000570804e080021d0800443024c85000e080055175e9988024080016708001e7033951000c0e71b800280f2a48002408023c910adc0802c080058100443880120e239c004ea56e68005e080059fc216b4800825ccf400720726380012080d66100146c81f0100003b08331c804a07a9200094085a617000258800e0801e17167794802e,
  0x80e9e7000130806a314ff4005603443000fa080440b001e8480120dab080050080202d0049b880460819d2100024c809e08001d330ff7084f6080014b5e36d4800e080011902cf08804c034530006e08011450016e4800a080055d0041a080c208020e3000d1c81320801d5317211880160de2340006080007f08002bd141f01002c08eb280138971ca800581db6080066087a6270001448056023e1000cc0d6eb8004e2c7f4c000a39eb38001206183c000e648e4800220254c400207374a4002203dec0001208024d700105c810a046ec80154080059f0f4e6082e8081d23f0012f08368089c0a70000408004060a9800200fb2e800fc279500003a088a04003604d8e000300800283168cc08042100009518dbe48024080a47500dfa4803217315000540801c8d0017d880040801e2f0461a0806008001b1043560801808005f30059d08014,
  0x802597000a1080dc080096b0030a880240800191677550803e08073030023a4808208001370b535080506aa83000580800aed5784608084494bc8003035d6a8004811e5480020080c7570020d8816c1000bb7035550806e479ac4003c08008ef003f1480840801b9102984c8028080017501a7fc8018085f9ed0000e48036174f18004808002f9087bb8800c08010930f11a08024080006507fbd8801e082f7b3000054800c17d414000c08004a9007d94809608001070e54408008405a10001e4b1d9c00040594cc00e6127ae0011e0801d35002094856608005990a3e98806c1d4d40000405617800060804f7b03339c802002c60c00120ca8c800120832e070000a48010080067f02eefc80903fb8d400720800295047a0080120808fad001c5c805c5895640016223158000e0800f6b00181480d808016c300b3d480b8080015100be44806008008f5036b7c8024057d140002,
  0x473c0001008029c30025e0801a03a5ac004830d6cc00460463500008080015100ba40805208152a10030cc801e0805761016c20805c08fd080058038ad8000c02b0e000120808b5d0003b480921c88f8003c5dafa000b4080051701a19882200802443014ef88048080005902a3488060145b1800141000065032000801e0f24a400a2082076b0003808034086bf3b0000d8803203c254004c6463ec019808000c140c2e4820a0817eaf0027d881a40804f2d0024908188080019100ad80808a0a7fe4008e154a700062080e5450001548036084e4730000e0801e0801e6d0023748078b0b3ac001022e8040062082fd00036080029501d3a4801e0e0f78004e08020ef0a56a480e40800d810023ec80720835a2300026080101872000018022ef00020080ac1b0005b0801c08001cf0538c8801e08009e3001d7c80600800305008acc8356080024b080066500cd3102a0,
  0x8004eb548928800c0819727001620800e080043f3e064480282d249c006818cbec00164d0808003c08003f163a5c0809c08000470494588026140ef4005208001f30c6e58806c0813171000240802a3f55d4004a073e0800a0080026901db3881ac080c3650052c0812c08003b90079e880d2081a77d001804842c0800665002bac8004080122b03765c805a066e700012080009d080059901704d002a0800d870021d880302878f80074b5b070000c08000c786fd088036105b3c00220cef28007238c2d4001a16bc7000520893c8b00003c80020803b110003c8807044aa08006039d938001e0800053137a54818e0803b5900be108034080094d0048a880180800649d4b008805605f8fc010c08266a7000114801411cd04001e0824ee900007080b81e51c00048080089b003ab080aa080cd09000d9c805e080e6d50065a0830e02db2c012a08026d50316b08182080011b080029301946d0036,
  0x2d4d4c01d6178c88007c0327f000de0802065009e4c80ea082b60d0000c080240801999000c78810208030c701b5c4803008018eb00099c805a080005924bb2080147748180004a3e9f0002c4c890800241066900006081444f000f148256081bb2d001098832c082f4eb000280801e05b16c004883e664002a3b852000600800c893507a080285ee750000808128d70004c08022080102101025480120800dd3002058806e625304002201a8f8008a08251db0000cc801a2d955000240806b3901262880460802c69006444808c0802987009adc8018082cf090003ec810608016db0080e8826c2e58b0000a0800a9901548c806633e2b0001a60c1940006048050002e0802719010b6c81340801795021bfc8286023e800176080020900f7fc82202cd84c005c0db2840022081069f000198800e08009f514663c8064081679300045c8002666770001c,
  0x83fb5f00009c808c028bec003a17ecb00036095661700000c801e0800b7b24253880bc08001df058790824661a81c01c20800115d2f4c08040064bc0002a0484a40072080158300be38803202a8e400a026967c00240864ff300021c803c080083fcd08848036063ac80090028158002008001bb08001c1051fb900ee081ba0900009c801a0808c170006e8800a3d09a4003c70284c00a40802653012c0480d64e7248003217ccec020e081635b0002288036080006708000d307edbd00aa08000a308001e7196ef90058080028126f95880300eb278002a0800b3f0319d4802acfa0b00012199efc0008b7c16c0018082cb4003a0ff61800480580f80026080004f34547c819209b038017419909003e4062368002808001a5160878801401e050000c198268001c049980002a08078830002348024525024005c0805d0b00d55c801c,
  0x8f36ad000030800e09529ef00002c802a0c8e60003c08006a3005ca8801808001df008cf8804e089b305000034863c49f33c00700800065026bec802a082550b00009080141f3d38002a63b7f40004087ffc00a208001f700e8f8800e0802d65002204802e0801981001950802a08005cf013eb48008052cc4000407950c008ad2e0700170274930003408004cd0048d8800607a2bc00186200640044087b58f00008c80d0bc8f5c001e2c77f8000e266fb400127d3cc8004601a9dc007207abc80006080020904ee1c803c080015d080028701c23d008a080000d0800191199801003e08126d700035c8168218b6c0028087745b0001a4802a080259f012f3080480800053638280800808003e5073ed0808e2768f400121b1a1000080ce0e0001e32e0c400581220f4004208002ef0574b0804e1386b400bc08017f30045ec81b0709da400a0,
  0x803d6f05c2a480420800dc713df70800808cb17700004080ac081adf50000a8806c0800bc300d47080124297bc00120800529002da88054080078d2d17a080ce080017f02d11c850401b23c02a0c6095c0006081317b000370801e0801997000adc803a08005d56594008014cd79380064160a700066080443b01271480841ee3c4002a4f83d8000e08030ef00264480a299f818000a08001e7056a54800c08000bf08000fb11f1b5005608005ab007bd080340809931000708801808008270068b880140801a3518ce90802808023f906b8e080120805dd700fa5c80560800067043ff0814208007eb006234821601dbe002041d2338019e3d554c0056227bd0005208029e30005c480060fa6800002a1dac400346d0a94004203f870025408013d9001d088042080724300204480645d7794001e0802ae30005a080860801949040c6c80120437300042081973300019c800c0817b4f0003348022,
  0x59b44000804dfa400520800685009be88014049fa000b2080016f08002e7027b9500380813aad0038fc808409266c0474228cec03ba023dc8007e080486d000a64802a1cf7680028080019108008a500c9a900128f343c0018c35f4c0044080a295004dcc80103e0bbc0006082eec10000c08014026d5800b8955e18003c031d1000780384c00054768558004e0815233000474800209108800bea2ef94000c06f47400560800257040df88018166da8000403870000980803c71026ed0803a1667f4002cc7864405e80805f09022a5480105179bc012e1ac0c800b40801cc9062350801201999c001e0800821005d70800a0da91c00840803b590182ac800808021f5001414801e08236570005788028080092f7b42d8802a11118c007e080020b01fcf880f60dd82c001a080159b001018802a08005990051748010,
  0x80249b0009d4801c0842bab00012c80120512a0000c0840ab1000348800e08160b1001ebc80423360f8006c4484300100080cea5001a7080ea0800aa900c93c837a2938b800f4c2502000080805c75004c90803c08068e10002a8802a72f694003009f40c011815e0dc00e6080006b0e22e880040cb2e0001248f65400d208a3ef5000048807aae43dc003602009800520801ae30021fc8008085970b00007c804889f2c400120ceb70001e0800a49141b9c800c0800655007e0480460804307001ef0805409ee68001e0801d090013bc80ae04b7b000320cbc227000004804810ff54014e1e07e0013a0204ac02e8682f3c004608040870547b0804808013d50db8408126080006103efac80184fd46c018c080061f4a154c804a080baaf002858801008100c10002b880068763b4000e0d4f5000488627c0001e08018a70019dc8004,
  0x80298703c8ac80500816b9b000a648148045cb400ce08001150800139203531028e26d9ec00480804fa500ba7c8264a4003c01aa0800b2d484dc88138080108700692880167bd1dc00388e618c00040d137c000c080015b6a28c4801e0800061032040803008b6db500006080123f843c008a01c3f8009c048c300026082589d000494803408009711bb004804e08000ad28f1a0802a08004190d22f48036414de0006608000970dafac806c24a7c4001a46dde8001c0804eb5004890806c08038e300697881043470b000760802ccf0b42ac80a20800029080002f0bff410080080035926aa40801609ff9c005001a504012a080f4db003ea08408080003d06e7308252080075102e8fc80680805d470134cc80360804511006a308016b5a81400080800e2703314c801e35615800d20804df900278c807e771058006a034a4c002c0272fc00040523d40008116df4000c,
  0x81a8ff000974804006468c0030566e5c004e6cd42800208ecd18007e01c45c002a0802f57004a3880a2b8d164006a080051100570084c438d338002408005510155b080960800607009a94802e03e238017c0804de103d6d080ac077d18003e0fbca4008a080193300cf88806c08001f303ccd08028080023300816080140800185094138801e08015bb000f64807208a51800760805fe300c63c8030080052904bf3c80360a4ee00056488f3c006408059b30032dc80181790f4005a10000ad01e378803208058c7003ac4806a08000c738d6f0819208013ed0674c4852a047ee8004c0c8a00000e081558900038c804094860c00840802fd104c5cc801e080001108000471aeaa100aa23dd54003a08089270015488002080071f00b5cc806608003b33762f88046025ee400122321e80050080004304a768802a0801a210077a4801c20b3a40062080637f0156688016,
  0x804b7700aa2c80dc08008050a3f1480260272a80028080137b0b0e688002167444000a1972e0001e4565ac0018081b9b900089480783e82cc00e006da2c0034082a1090000fc801e0bd720001208961ab0000848014869af4002e393d080020080023b0d4d28800408001ebba297080300802d43002eb0805008642d3000110806408046430015a880560807f190001fc8028080018d010cbc80745c6a14001e08035bd0666b880a60839640036060d5000c608003b302f004808a08000ef08001bb20229101ce02cf1c007e081830b0007688690080ab01002b088048540d08005a08058a900065480141d52a40018080018d011d4c80122272b8005208004eb00d98c80360bb038000e908374000c084281b00043c80ea49e4600022a0c1640032085aa8000c08017c90017e0802408030670020f8800c080b2c70007c0800a080008b08000fb0fc655002608271570000a0801e,
  0x8006239636f080502c305000100825bcb000a50802c0800aed0661d8803c0819729000100800aaaf64c003c080157f2041d4801e080236b004188806808808af000058806008000bf080013904e209006c08005c9005bf0803c0804e2b005c7880dc60786003c6af3fa405a00802303000c0c803e157d1800641ad8d000080800133229b8080040801e8f00a99880800800281013fd8801e08016ed1cd414803063398c00160ca35000020801223008ecc802a0312080028080d82b000f18801471ede0002e9b2ddc00140859c23000154802804ea5c007a08016d9015638800a08006830040bc8012080074f6235e0800e0842b81000484801e08001750800377052019005401f460002e060774004e080049317d34881740829123000c008006c9f0540002036d100030153a10001e0702740016131da8003e62f4340060080723b000d3487b0080b8a5002564805aa81a680006,
  0x2f49000020800df3042d1c803a0814b19000348803c080161b006cc080080800eb101055080241decb8000408027e30190e080f6080dd57007b5481865ad8a8068008004090046a880460802c59000ad4804824a4640078042b1c005a080685900133880020d65d4006c080ed6500350c803a02d4c8001a0800d2b00f6dc808839d5b400020802429000f7080061c19e400a0080037351d37480200c646c001c05367c003e0805fbd001130800404a2c80006042e64004a03a4d800900800611034568803c5bea10001e0498ec005253f430038408114bb00025884080800cbb0127f881e60647f40066223f800018081085f000570800808002d7005740808e080e83d0052d4800805941c0012080a351005050805408001a50761f8801e30b1ec001808000e90128fc802a08015c105ac5880360591ec001e0342e000040379f80024,
  0x689e8027e31a9bc005e080073739c54083d4d2b168001eac0cac002a0804bb5004d4880420a2a6c01420477000012080089f0030848012475ae8001a0df58c001c0801b9d00339c801e0800593392af0802a0800083080009d3e7415006807ac14018c08002412ed744808a080006d07b44080d808002a5005750800a083a07b000534800c080118100120c804a08020ed14a3d08028057c00006c08000fb74836880320863b5d0000a4800608004699f0a7880e2080b5af000444808c2266fc0028081186100042c80aa08046d50006c880304519b803b2575f4c003e08260c90002a880169d86e4009608ac82b000060800208378670003bc803a08006a300a218833e078a0c0048080b629000464808a049dc8003a086ee6d00003c8054379bcc0014679dfc001ca16ebc009c02447400600800305080074f0068350068080122b00a7fc80640c7e6c005c0800f4d51250c800a,
  0x801949007638801408288c10003e0806c774d280034080052f00e3a0802c083040f0000b880600956a801000801b2f139638801208004eb43710c8054087053100018c805008e09c00060808a790001f082b20259fc05a00804bad0097b4806402586c00420839d5b00006080080d97f000300800ec30156d08078080001d276dc0800408edcef000018801e084a389000264808089bd84001c080006705f76c801208005ab0172e0801e08012b901cbcc80061008a800c608001f70b7bac802608000bf08000e905e601006408030bf000d98802009e698004e01994c00040800d6903705c80060800f0b1beec8801405fd2000280199b0005c08025270124888024080260f00955080040f40c8006008004fd3d3938803e080047f00fd84805808299ad00008480962d06f000b405fd78005c7bd4f00058080038b10ff2080200807ba9000e6080664d0794007e08009770018688054080763d0001f0801c,
  0x812aaf001924806408005ab0278ac8012043800001e01bc2400d4127324000a0420a8007a0804f6d002a4c80a608005b3096078803e336494003a0453a800540b655000b40652c8004a7d668c008e04f128001e080065331d1fc80140802c770049ac807004db2c000640a9b800b0455188012c09df9000cc020498002ad6a4d400220803599078360806008004b1051360803e04bf7400ac080022303425480420801b3b012c78805a5c493c002a1c7340006e080095900253480464d8818009c038a600014080061710f98880b81b6978000c2084d0004218bb2c001e08001750159f0806608002ab08003df019285001a080862f000e9080ca08c1f6d00003c819a081631b001b5882ce080026905ce4480f002436c002a30ef58002a080ec29000804802408002bd0778a48050080568301b07c80661800007c0dcd08004,
  0x6a60c0018038f7400660800115019e688024111f7000460810e1d0013ec806e01a158014208043ed0004bc80da0802e01027bf0800a40ba8c00b608139d5003a9083cc080119b000fb880580800a57cdc81880380800239045a58801e08013450e995480180802cdb0072f48028089f7c008a01a1a8002001f9880156080e695000f4c805e080025100c2a0809008004a9397d408006080467b00e694800c0800cb90161ac801e08000970baea0802a083ecf900006c80da05dea80162081b9d70000ec809a080221b0008a080900800301176640800c080051b0034988014080f4ed001f008010080003d080005903c1e1002612379c0024020794001c10ca64006608042cb0033d880304befb80012080005308001510605f5002a103170001e08004690464dc803c0c12e400b40b4e6400020805897000830802437dbd8001677ae7c001a18d0d800160810c5b000ce480aa080281b0122c8849e,
  0x18428c001244204800101fd778001a0801b731578a480041b0eac008621bb1000367a4bcc002e06b5680038080082104554880f0ad6318006c083b189000680802a4ea23400040804f070013bc802a080094fd9d3708152080326b0027f480880a43f403622aa2380070080025104eac8812008002e306a518808c0465a0000a0802e1908be0c805c0809733000c0481aa080015d01ba0080100805123004e6080f606d2cc00ae20878800a807e8e8001414dd600012060d4c0022072ca8002608072070027948010022854000e080864d000a30809c85dc0800de084b743000154807608064210027908146258fec00ee080028da0177883d2081705300030c808a08001c99dc1d080243fca380038080bf330080488052080007f09fec48020086ff85000194800a080024b0325808044081be7b0006c880060800455106f34802a0800abd0215988012,
  0x803a2b06287c810e02cfb000462f2ca4006608001e701ff9880a2080a32b00033c803008205b50002dc8030295eb400a407c4b4007e08005d50045b08012083131b0000ac8010080109100401480360bbc80007e02a27c00380801feb03b894801805579c001c929b5c001a0a2e38006a01bc5400aa080b8c10004d0809c12a9a8005213ac6400060217980018193c08009609df140008080008308001a340789d00ee02c3a00098080e3c500019080641316b804dc0800071080011b116d7100b408000a30174c880940800233009de08006189fb4002408077ad010674800e73103000643926e8000e2b9bdc0028698484004893c3fc0008088a2fb0000d4806c08011e714ed44801c080015100b8a48342080095f0019688012080119b09d65c800c08009f5003aec80300800b158d2e44806208026690105f8801e0802e9d0019cc8024be3c340114,
  0x800c950f5bbc803808008a5d3bb8c802a0845d31000410803a21d0d400ec01a2e4000a2010f0002c08011050403e8802e08006fd002754801e0b262000680800dfd12461080400806bbf0166b0800c2f2d28003803da68000a080043f05e3bc804408037f7004ad4809a0801a210943c881d6080018500b9ec828003a01400f008b788300006c82760800b29093f0080b6080009d04a23c800608e6e4300002880120c87a4003c08001af01261480360801795008d808058035610003c08000c501f33880fe08033fd036bcc8006b76fb00028579900000c0800e9b061a888044081fba70000a0802801a4f00096aa0d840026037ce8001624435c0020ba58e4000c1c0e64002413a7040012080020b080058f00f8190040080064d0391c8800c0802987007830805053cc9000120800be92c0fe4802e01d8b001d608364b500016c811a08008ef004010815c0571a80336,
  0x8002519c8940801408003c7085358802408006a3224ed080a008001372b9e9080120a065c000e026470003c080026b08004270202b90034080050b008fd080240828b55000078803008329b700022881ce0e1a8c002608032e9005c60800a0814ca700054c801a08380b1000268802e0be71c00140bb81400b20808eeb00e8b0823608d90630000348466080465d01cae880080811aa10013a88006080413300626c80280282b4002c0800bdd21f1b4801008c364d0000248032084dd7900007080301cdb90000c036568007e080368f01b364805e0803b59002a00805603f764001e08001f70c8d988030081897d000458800a02124c00860800dd300b0f88046760a04008c094bb6d00001c8178080ed0700084c801e080002f052f98800c0800655430350806885f22000940800a6f001a88818c08850a900006081b20804f9100961c819806e5b40366080024b02f440804608061e10189fc800e01e188004205bdec0070,
  0x82016d00168480c4080030504c8fc803e080008b08000951535d9001c08015bb01aaf0804a08046df0075a4800c1ce40c005a22efb00046080b11f0023348012294420000807dff0001643adcc000c08101a500069c81680d04f401e6080003b08c73082c62c4854003c09c9367000014801c08790c001e08000533ff10880241ba290007826b200000808042d303adf080a8080005308005cb042fe100660b64dc00a0080021d3357cc817008001f301070c817e08c2c33000018806c080006b08001610634210020100032b0096e080520965a61000024806e01d960001808001af00c4f080340b4d980008228fc8001013c4e80032081053d000e44817a026e00020e08001cd080068500c9b500240508ec000e02b580002e0802c09049cd480d26d6080010a08089ef003bec8208080091d007cec815e02dbe0005e0801073024da4803808017b3000c94801c731a9c007439d264000a,
  0x80035b0284e0801c06d788005a9367d40026599818043008000df080026903e3b9008c84ef30001608ae34002408005b300495c802c5b00c40076164058000c08013930890a08014080602300fe48800408867bb00015080b408002d700b89880482a1458000c07e5a00014024f28007066d87804348367b000180811f33001580803008010af00d7e0802a085ea8f0000ec800a08079690001f8801407eb9000400800bcb019ad0800e081089500021480700801d7112402c801416470400240800f5b22beec82ca05d290023a16279c0004080033720b95c80840800095080024110e8ad0032080038f032848808e5c7174002a0be4e8001a08010250588f4800408004eb1462a480540803b1b000b1c801a08009eb1026a08010a3ae80000c089917f00004880b40800859007e0080268de3840142080165501f2f0806c070698000c081a4a70000c08008121ab000a2,
  0x80008308002e30f0b350006080006706789080ae655e54005a746fa000266991cc004636c0d8002a0800823cfad1c801a0836bdd000280800c080055d01850880160b9e44000e278f6000100800347027f00803208011452b7eb480a6100000b08000fb70fe9100660234fc001e0829477000108802408000a30800335085801003c0308e800980800b03019c58810c080543b002ac0805619129400dc080738d00d59c800608002a104fdd080500802ed3007fd08246080232f00262483e801cf2c00383daa74000c4a5e5c00540f3e2c000468dec4005a59e488008452dfa0001e157d7c000808ea2fb00005c804008005d154600c803c0809c4d000a5c801406829c022e0806d2b00cc8880040800025080003ba000b1012025c5f000242d469800380801069002768804601a1cc00181d108400c8080e1430044a4802a02b7c8003608006d9ad45d4805aca22f8003c,
  0x4dcdb400540810be50012e4803c090f0c003608000df085a1081100724100118080020bdc0980802455cff80066080385301fefc80500800301080048b008f9d001e083c2770000b0801c0800161010c988054070ef00044038d58001c080028303273080aa080277300710c804e08005db3b9600804008004b1005880803008024cb04db20801e08015111f8a7480aa080040703aed0802208006b9002a0c82ba08002ef09f54882740818cb9000c3080fc1cfc98000c0629a000900213c000140800ed50f0c38803c080061f051a60804608852fd0000548056080061100257880780802cff081e08801c0539400038075f5000400e9190007e065124005c01a0a4007c09fb7c0176080109d000e4880ae082bec006008011d7010e5c850e0800a1320c4008002080011914e694801007d06400262a7b10000c080006d0bd03881c208000ef038dc4800a083569f0001e0802c0800139012f688046,
  0x78f68001246a56400163cb4d80092081cbfd00041c8060051d1c013208000c70800161155181002a0f7e8c002e022d100038a4806000120cd1b770000048016080103908d03080060cb3040012638be0005a08006ad009c6c800c498054001e01c54800080c5f38008803c91800140a47ef70000108094070ba80078abd27804560800871438f84800851c1c402fa0812c8001e0803a5100e65c81180809ba1003414803c08034c901e804803803c0c4009c2c5b2c002e0800089080010723e1a1009e092a640016080eec10009d8800c0850563000060801208001af08001bb0321cd003208000a708004c1023259002a081484f00031c8016900b88009c08022bd139020803001a1c0001426a5f8004202ffec007e080817f001b58803c0492a0017a0801fff17613484740803c97001c3c8100080017581710480060800fb300caf8800822b87800a6,
  0x82a4c10006b080e2080468103ca4480569c9b00001c06928801b002008802e8081c0490000d8819a081c39d0001ac812408049e70012fc80ae2a7d40002608002b301b8bc8024080002b080026507453d000a08037f10006a88020080f941000118800ccffc4000240800c77007c5880240bc7b0001e08006cd00245c803a072a8000241e625800360b57f40002080092f022d48801c08004d500621080aa22f414014808165b9001b6c81ca6835780310081ae67000e5881162bdbe400960f60e0000a08000ad02342480122fc9b8004a11c7dc00ba01ad20000a0800737025cbc81ec478ca4008a080232f00126080020801979000b2c8004080fd6f00042c8006095538008c0a6310000c21a4980100080004369c58880021cc0dc000c0834b910002148030080074bc18d2480820812ae7001428821ec24cd4036c080052704f5bc802a05fd70000c,
  0x94835100002c80c40804091000dd480800800ef90b072c8022086c44b0001c8802a08005f3041694801207fe00005c0801b6b00113880883937f8006c966d2000eac502a4003c2083ec02d8080356f000cbc804608011ef0f0348805428f770004208069c50008ac81ce0363f00438195120001a095e30500002c805a0218d8004232d0f40012080bbf90031d0801e01b524003c080db23007a8c80300800833006e14800416f68c0032080062f08053080060800d2d002ef4802808fe75300003c801e08025070050288026080057707ce4480160806da50025808048080d1b1004b9080066e9bec01d09b12cc027476f76400507ad80c005a1e8188005201aa9c00322ef600001e08005039d4cec800c1664fc00460828747000060804a0a2c44002e08002e328917080e6080570100054480642e2e040056209b30006408000e30800511021f49005c,
  0x2a2e8002a080fd85001a1c80801553e4001c08001eb03d02c80689885c400460842bcf0001b0801804fd40005402110800b0596d680018075ef800240200c000661c217c002884e1e40020a36fe4003006a414000c08229c70003bc812c08003470053b48034080015d086c4c8032042d280022042d44005cadef6c00160831f870002a080f0b8944005060826b9900021480de203938000c08e585f00002080945976a8001878bf58001220f004002a0800565004a70800608000e50db36c802c028964006a5c25d8003c080007108000c7357d21004a09cc35d00001c80820af3f8009c08001d308001f700f0f1003e035fb400102fcc1c000c3215f400120802d610b2998802008079f3000fc880040811fd1001410801e0803a31001d64803218efb00088080092f0f9240803608028c100e4b4803c082f077000174808c,
  0x8007d3016e18802c080349d01918080400800359156f00801e0810e650000fc804a082cfc3000650800a0c5e14001a0800fb3070d9880640811a1d001260802a0801fb502e7348048080486d005b4481ec0803a1f016494831a0800cb904f8b08006080b9d100077c8036081b29f000ba8800a082362d00024c803ecf52d80166080045d09c7ec82780801e2f00841c808e0a9770006008002d70054f080180801d71006c6080087d4dd0000c04e05800463d158c0080097980700001480c00953b3b00002c80940801f6701d8bc80203821cc001008079d900033c80326a5440002202eefc0002b2f538000a08075e500174c8030184d640026071318001208000c508001f708e73d002a0805f5d0010408192375ed4000a08cb6b1000018805c2c8810000a912f54001a0a1f18006488cd400300080009d08000d3601ec1052808000b5018b70807a036b8c00120c4a38000c08000bf080011908d0410034,
  0x6927400fc0acd14001c081ea970001ec800c477534001208043330066f0805c2cdb48000c121de0001c080a2bb000ac8800e18023c0030080972b000a4c805202458800320800e1d00295c8024336db4003a080831b002d18803801c168003c08018d7000bc0801e08000e5028b9480100803edb03431480260803085004c78804008174eb00067880986ab30800d008006d34c480880ce0c4a7bd00000480a275ed38002269f36c0012080003d0a020080127f42d4006808005935500cc8006080416b000500804608039950006cc80b6027c08001c1f095002c60800dd3005744845a01d670006e674e84000a080cd970007e080062216f40062223a90000c08018430141688018080771d00e0a880460803bff001404806208006850039888042080033500db2c808809e8df100000c807848d11c001843e8f400200800233080025100a3850030aaa9640106,
  0xf2ac4000407aacc00d22800003632d8080540801e2500208880261a361400120801433001b2880820801d9f044a2480380800427003664803a0be98000480800be10067b0809c080044901c63880200808e63003f68807003f3a8004408001eb45611080060902eb10000348034080004908002ef0bf61d000c13cf4400620800eef0017c083f608006170afa0c8324046fe4001608012bf166020803c080014b1051088030049c38006608019cf01917c809e0819f7b000380808408014a130d1a8804e0800d0303155c80460815eb7002610805a1990bc00b008005cb009d648022081ac690000d8800e080010708002950b77c5004601e63000420968b5100000c804aad1058002e08005fb01848c809008114c10006e48026317b300034080121d2c81b8802a03603c0062031090010208135890001f480520a687800d260fec402d837a38400a209c32d7000010801c182bf80186080d26500038483c8,
  0x8071c9004b308006080017b077e2c808408000df080014b254e8d002a081ee930001388032081681d00261480465ae6e8000c02682000785c307001582c2280007034f260002c080f30b001e088022082598d00006c80320789e000ba0800581002eac81ae0b50500030080045d0034b0800808002cf0f4420801c08016550a68a8803ed9bc640282080035f0defe882c408023b108f6608016d6f9a4003008013af3813b4808a080059900cd808002208d84000a080cb09005f2880302222b801940800101080010f029f6100b20332ac004a0eff98001c01af70000608000fb00e2ec80320809aeb001ac0804608009f5002a9c800205c7b0000a08003470dfdf4804401a614000405a27c004e080002f06e370800e42c93400ee08005b33dd868807802692800840801a3f02ef80845e083fa6d00005c80c6080031d02dc58826a131a7c005e04ac88002408691a3000060801a,
  0x97e7800c60802db3085f2c800c86202c008005485400160ecfb8004a081cd4d0005ec806408062a5008c4c8006082e66f0000f0802004987000280800d8b001980800649539c00329268d000a209029b30000148126d5808000d00807277001aa0801a020924002808000ef0908f480020c51e8009608034c900607c8084080131900a87c825608004d5aabd888258080020b01024880300800bb97f7ce880e0083ca7f0001788016082762b000bac80300a2b4c00b49da67c016e08ad44700004880480804a87000438800809b2280090b11268008a0945313000014809a0372f00026080064715baa4804e08007c30cee28803c0805633014870801808004a300ff4080060802eeb004de480040211a400860802a4f0057e0804808034f100113080a80fb240045ac56f4c00200e582c002e0800167c776d0803008000d3b3c070815e082277b00019c800ca9360c0016,
  0x302ae4000e0800ffb0eb658803a08000f112375c800e0f0b08001008002656738d880cc080293f041df080140808d910044a8807e9cd04c0258081381d00017c8034086b56d000054803cc018b4007808001c1a6c1dc80240a0fac500000c8050080a93100ca9c8004080092f001ee4805a044c58007e08004b1004eb4802a080109d039fa8802c080134900d58080ba46efc4028e08011f500a250816806c22000c4080006502aaf8804e0811b63002d6c80721717f8000c08008bf010500802c02a338001608005294c41cc80540806b59000e1c805a080275f08556080a4034628000c33eb40000c0ace580006025c0c00180811b670038fc803a0800fd1002d78800c0658e00048080161b029d90801223697c0066038be0006c080039732cb0880120801d89011f948048ac539c009e080edd9001a68814403d93000dc080175d0015a8848e0802c810207ec80deaf4c80001c,
  0x800c250757f8807e08003d7003ec4827c080c93d004b3c801208000ad08005bf023701000e0cf96400120ae4c00030080022308002f500e7a100046e38c804b2c3c14c001cb4e124002408003c7015dbc805c081a8d9000604801c0d817400369cead800060ac2fc003e0802c4107297080f40800e6b3f47288026080e66300103c8058d8ffcc006e080158f1ff310803c6c5f48002a6c092c001e5a62380030080064902b1d880be08003fd52cefc80f22f4db80058080310301e258802608002ab022ef48004088918f000054800c66c6840126087636f000060800e037c840006084d719000088800a08008ad162ce4803612ff1800b608043cf0020cc83760580200020080da5d000a60843e019ff40010a656fc001a0b2b100058080007101f7a0802415a90800920abf2c001e080017f00b10880460801e2b06d59c803608005b30420c0800e03364c0028,
  0x80005907ab808018080156b0189308156d66e3c00440801ddb049c7c801c1024bc002a18d1d0001a6d291c008408024cd00274c803a2fcd6000ec080011b183458821a08001cd01d7b4802008007f71ba6dc800a08045ad016c8082540801607014ac8809a080013d22fddc805a080999b00021080aa0815a9900317c80a008002cf01a3348006080001f2809b080120366840014080108701de5480060800ac101ed28803c080041903a180806a678144001e0800db70852f0802a07e024004e10d88000320800097054efc80d245cc98008a12345403340ad274005c12eddc00660b54a80150080003d080010d03be19004823cdc80028080122300f438805c503e4001ec391448001c080139102163080060801cc9145cd480420800aa90057608036080085900429c802ad90620000e08051f500c4fc802808004bd00dfbc8012142b30003802ba6000400373e00024,
  0x8002410800347008749034ad1257400b25b1730001e028734004408003cb531e5c803c081ba0f00044c80340269dc005a081e1cd000eb8800c08002d7072780800eab8bc40010080561703192c80060800c9105746880a814ac78002424d3e0000608010c10586748054021dec000e06443000fa08023e3028b3c802002ff44002a08020b100d078800a06c564004e72f4980014030070001e080061f007b34807205e090002808910000300800e35002be0805616cd1402620aadf005b4080092b07b9e8801e0d2be4000403f75c006c08009f5145794805c082075300032c8042048c700024319dc80042db10640058080017f581ab4804208032e9000930800e0808a2300ff2c809c83855c001e08003290b3aa08018062a10004c08015290074588006080ba7f00029480360800883609ea0800606d074001809dd1c0072,
  0x80004308000e507fc81004a096e3c00660810e8b000320801e083c9230002e4800a080015d00b4f080e00800cbb0277108028080001f0969c0806008000250f3c008002080024109443c800a043f9800080811f590001b8803605561c00a61ba26001920800f4f243594802002045c0036080675b000f7080400803e0f05aed0806008029d50006f08386032bcc03f008a31c000a0800bfb0a4af0800c080078b04fe488054080098500e9d080260301ac001e080035500650880283c17280066190e3c001e080021d52e0f08032035b94000a060ca8001e088b42d000024808002fb1c00ac05826c002c08001070bbb7c800608001012890008010076f20000c08017950157f880b408032d1000a2080420805cbd0007a4805008010930025cc81440800af3a990c4815c13b334001c968514001a31fff00010080003d0bc250803608053b900525c803c02b79400ec8a262c02e6,
  0xdbd604004c0800c31022404800808013930045d4801608d8280032080164502fe6480820800aab002e5082ae0821d510008d4813008025130097ec80180800b9b01ce84802c0800c6d005674801e087e8f5000070800ca73c480076061bcc0044080033712b36c841e080003d0864a880180801337001b4880741fd9f000880800b11151da08048540570001a03706c0034080556f00cd8c80b60898b800106368b800720813a03002484800208000ad022c00804202dc440012c2fed8001e0c4a44009a02260801020cffe4026abc2cb000ae04122c005c08004810033bc80067b3ef00028080041900726080260842ca10000c480360804f1903d1d8803c1fbef0003c1f5f98000a080092300474c801a3990500084080096b004ad8803c0fc0d0024c03ce980156080782500ec2c8258587474000408040b700dc44800606c4f80054,
  0x80014b08002d7010c4501ee08412570000b8803c0cd450001e0a24340016080105100232880200816d8d00018882d62379ac00a20800e1d6fdf88802a08136c9000194801c08505c000c08000c111cc34800659e668005c087d7001440864d7d000088802219d6dc0032082492b000e208034080a6250007f8800c0800137080059300bfa100300800c6d9c888081ca080749b00208c81a816f44c006c080c9b500021c808c0a3f0c013008053f50047ac80860eb5400106080078d0a053c804408006f700349c80600800da3003a94802815672c00f6080064d08fd90803e08003b300d42c80780877c5300014c8088080269f000f6c8090080018502efd480aa0810f5b00034080a6069cb40014080041b01567c804c361b9c004e664a28005008020fb0067a8800c0a8fa001a201da0c016a080fe4d001688810c08008f50ca650819a43399400520607080018047e68000cb3aab00062,
  0xa7fd94003c6867dc002e155298000208be86500005c8012306650006c080a5d9000cb8803445e6100168361c800014080042d08a0e8808e03ec1c0042083ba9d000048816215e46c007a0f7400005e08006ad3109ec8002405c4000120804b13003224804c04c704007408001cf08001fd012a0d00300800607005c2c81e608002b301ed3080dca62d3800fe3211c4007e080014b28f0c080b20c000c02cc046ff4004002ee9c0026080015b080017b04503900360b19ac00042eef24002408001c9403854801a08004d50b9fc8801812128800d00803599000be8804e08000df0161348012080172307237881260811cf900045c816e37101000060800059080007f03f4d5003208089ff0051a080220816fd90001148014085805d00004c80160800b0301e438807a7b4d44006c0800cb32b0cb480d00803a670006e4807e0cd3e0015e0e78a4005e08e2bbb0000188042,
  0x8000fb080010d4b2f2900209f6b68000a04a574003608004d504669880444eb3900088105b400024080398b04d26880360805bd5014a54801408163430001ac802206f960079201be04001e0827d790003c0801408006854b06b88058082746f000b2880360809e3300d7c48014a927cc000a1770c0003008001fd080023904e2a100260311fc004202ee100060049930002208008db003c24808a0e3ad800480a3e48001a07a42c00040537840030080668b01cf8c8012080006b030318806e081f697000154800487933c00080e6cb4005aaf4780000c0f1138002e080061f00aa6480140897e4f0000dc808208000df0113a080200800d810020e0800a080094fa592dc801408510e90000348078ce9a5c0070083f2b700024c80d2b95ad0006c1c55b8013408021410034d083be2d7b3c01da0800175ccb580801a0807a57003cac801e369d300042,
  0x802db50039fc806c27603c012e05446000d8080098900791084c029f55000eac6b244000c13bdd4002c273cac0036a8194000460a86b4000c08015650471e4802a0821ee1000be8803008aec670000788020052f4801720801d390074ac80c60b5e78009e08308b700088c800c5440fc001608034ff003558803e088c66f000094801003d5cc00a40800dd3059d1480d002997c0080082c43100008c80ac08022e5001d6480081039ac002a02ceb8004e0809f6d00053c809a084868300022880246e7c6000540856f110000a8805a1c301400062d72d8003036be08009869656804920800611012df4820a70fab0009c2db2a800a208008710033048054080391d001b3480ae1904f0008801c1a0006896629000160801505002a6c801e08062410009d8800c0800be900ac50c01e0da244006208065530073f0801c,
  0x5737c0034b00ba40050a4bd8c000408011ab29b4dc80c0211614002616586000340807c1b000ac8802a2a921c00200800fbb0823cc855894b1940070640c14022a0801f9d00568080a010ee400194080273506f548800c087a4f1000100806008010f1086740800a0800ed502ad14802a0b8ea80012a30584005c96188c0006080013d0800527016871005a08029c300266c806a08345250000d8801208002ef59cc1c808a08001c900b310801e1737fc0012080051510b750800e0804c1500154480061073080064080042500e220802a080154300ce7c800c080006b08001bb296f35003e73be18001208001cf03319c806a170d0000de21ca14000c080244311edac81641744fc000c18abdc010e0805047004d30818675182c000c080be0700047c8010080038b029ea4802c463a6c000c087f33f00002c8060080050300c56c800a08076f1006f1880182492e80012,
  0x4e5b8001a0197e4002a0802e1f004fc0804208004bd00367c8028080144500315c80387aaadc002230cdf8005a0801e4f13b14480b40668f4000e080043f007000802a08001850120a48022080023bd0a47880240800305027de0803c08021af109ea880720579b4025e14f928025e08008052cbd3483660801d2302c88080120979ed500000c805c34d80c00340800dfd071e74801e033c00008008019810a870080180539f0003c08433f70002d8802e080ff8500558c80080853017000074802a0802a89038c98801c080769f001620803207e91c00843ab9d4001c0807dbf00438c80b4212e4400025fec90001e0800059b0c32c8012450f7000ae099eec00be08080e1011da8823c080103f0111a08126093a24020a21d7c000fa0809c6700137480360802e3304d82080124c229400740770e400160800b99855b888026689b7c000485f71c008c,
  0x8000890800259043141002646b79c00065f0b28009608074150039a48022080a63d00019880200b1ad310000088004084974d00015080060846f9700006c801a080004f080010d60b991005a080493d00a85c833408036ad02da8c801408009851247248030080b95100893c8024080098fb0c89c802204ecc0003608005db01ebdc801a020d2000d23bad34027a0800551002b0880f0080013908003cb048ac9001e0800e950018e4802408008f57df724803c02820c006e0800a1351a25081b43ebff80026080059900812c804608013d90bf0d08038087e1550000e080280801e2505ff1080383bf8a0005808004bd01263080440a0078002a63b60c001c08000f10f4c2c805a080611300142880140801597013c40803a5e77240020080fb4d000154857610000430832a080420800a6700226c80c608013870015708010080010708003590578110024080049d053b98800608028bb0005dc8012087e92f000138803c081516d0001808024b98698001e081c9d90003e4805a,
  0x80415900a0d8803008002a509102880460800347905574800202ff18008a04de04019298fff0020a062414032408010b105b93480480805d1300800c804608000533a84c880180801993000f188060080003d0513d8802c08008f92a0af082160803a03000664803403906c003c0244140018080319901928480900b832c002c08034550024ec802808024a103231c80083ab2cc003a08000e30168188060080017b0556988008099118008808019c700fa08807e0bcf04009011298c002c080127100be5480840bceac019e0810f5700403080a232fc44005e0800a81010230800608000e3080022301719d00180805c330154a480ae0808ca7001b18800e092d0400dc080018d02451c817c80f79400be080004f573bd0802a08005092438c480140542ec0018b4b4a40054081a1a90001648046a9fad0004e08006b90c0fe4806c0841ea300009c82be080968f00186083d40800dd3002dc8807c,
  0x3d0680020022778003a080008b0704f480a208005c90462f0807808cb137000060800208009ad003434802e080406d017340807816d37003ce0800bfb04909c812a1309e0000c81d278003808000ad01c5e880180800107022b38800a080018d89a4d4813a6d65e001180e36d0001a083222d00007c800602c150000a31cfa40044118b94005e08011c3003618801a0800a850279dc801e0801d2100221880240800c6d0356e08006031b8c0070232f2c007411302c04d8c75ad402e4080120d014f54805208003cbc31b30810e080006531563c80360801db303c73880420800b6f002634803c06912c00980814e870004b48042480b68006647372c000a0800b2d813eb880120801b4f06ec348006080a585000198800808016932ee928801e07805c00162cee900008080293f06d4e0806c0801fff07956880660bdbeb9000004800a08029830014588038080065b04f2588090,
  0x2f62cc001c08052ab00222c8002022e88000a08003d131b48c80600800a610d8dec800e0803217065fa8802808007090113e880740a3a20004e09de1c00b808002e3005d3c80d40c3b14004c0803d37005c1c82c6bca8680048080006111c5e882f4080177b00605081141178c80162080900d0001b48052080017b08001cf00ca81004e11874c00540800101080060d014035003c4ef8c4000608010c1002c588054080096b00e550800808000490800239066d0100280818d0003008004a30047d080182150a0003808025010aa99080d864de000018080e87900095080823a69bc028e23e110002008516130000d080d028f89000f6080127346128c800e8ce4180084156a400132083bd8b0000dc809603e710017a080243d005eb480ae080006b0e0120801608003cb36d9bc80ae080a913007398803e080015d67a0fc80760803db5040950806625a1fc00180485c4007e0decd80078,
  0x6be5940054080056553707480180804243000b9c806408000e908007db013b5500620801e250d32988076083c935000114804208018d1005aa880620430cc002e08004c145b3b8809808003d7004cb88052084468f00009c803c08065530009e481206732fc01ee080234500628082446ff5280050a846d8003008126530004188100080047f00454881286e82e8001c0b0eb00008419560004803fa1000d808009252cffe080cc068318010074f778006e0802dc5051314801e080165500be90804c393678004e081aac500026480300809f89002d3c8002cc333800060801c4f0022dc801608000e30d5de0805a146c34012608031910043208038080315d00e830806c0803707003d78807c3ed7200008085ab75000050807008016cf0232b0804e08003291076c4808077ca34041e08383c300010880740404b0001e9cdd54001008004cf3cafbc80900800c1100204c801803b5440020,
  0x9861ec003c08058c700053c80b408004a323a6a480360805a0100087880d6080152b00183c80242caad4000e04259800c027c0b80046080179b0016bc802a08f3e4d00004880560336c407080800f530253048180080033d1af074802a024d7800041ce6f0000c080036dcf4518800c0b5b000024080871d00dd5880b08dc50800060caea4005460cfec004050e6ec00020817d110000a0801c082d5e70000d8800c080002f080011904cb31002c0e68180010080e37700016880500801d0900fed8801c79b180000601e8dc000657faf80012024834000208043cf0017c0803407e0a8006015efb8013208016af00479480323a8290006a08003b31755fc82de0800265027a40823a02110c03060362c0001608010f1035cdc800e080143300e4f8800407b2d0000267cce4003a080738d0020b8803606e0f4007e0801f970499b0801a,
  0x69c3c00300809e4700041480d469b8fc0088129c9c05c008009ebac5944821401bc6c001a08002cf006838801250e534005208007eb26f43080a8081fea90013208002080141b098e04803608117910001f080220fd6140042515688002624b894004e08002590490c0802a081500d00121c8012080154301d768805a08000c706124c805a2f9fe0001219bd94000408214870004d480841a1bc40006080160f03fde0800e09730400f40804e7900170480027aab48001e02006c001e0425e001841dec3800601ee11806c0081a957001f38802008055070031e880300808a77000598800c30d660000676ab9c001608015d7129a38802008029870106b880040800c0b005a608048162ab000d203c4ec00c8080023985c85c80160ffb70000cd907b8000808a268001c0800aed016cb0805008000e50590b0802202fc1c0074,
  0x80598902ef0880ec0800035085690800629759c001801cdd4003c0557cc0042085b5cb000098801e08011fb143fcc80221953d8003c08009f7022f20801e08596e300015c80b6080003b0b4938802808005cb005898800e080a62500040c8082074aa800060813fbd0024cc80902a1554001498d19c008808012bf2ffdb4800201a96002fa081426100291481c80ee03404140806dcf0002cc807208048b90012d0801e4b304400049a60d4003c0664d4001e08003d702be48801e01a79c001208021a101cf988030020bc80048367248003e080356f0006348010080247f00087c8014084d11d0002b480161a59c8001208087c700af5c805408054e9018144809e7c8670004608125d100083480aa0716b000120804541000ff4804c082145500006c803cc785c4001808001c9008bd4803e3f3e50005203c864006c1930d40036105228001e,
  0x8003ad02e27c804cd649c4015cc03f2400aa08007c90778e880600801ce10030c8800a080006503c36c801e0814a01000768800c1408200012084feef00005480480800fa7004a4c800e0803e4100577080fa080069d09f48c812203bcd800581263480060125448000c08000df01f1d080f036f8d0003c01b91800080863479000088800a034794000c036bdc000e877d60004c0a2918009e09c4bc700001c8132082b6af00005880cc70129001ba13a13c0098080204704ef8c80ac175ca40054080acc00c2080073706815880e40803a2700b860824c080181300c17880967e89b400220472380026080dc4900017c8016b0c3a00012080011b080019104f77d000206284800280800833853368801e77910c006008008a502802c80840800851001fa480260801b6b0027e880d603b36400b051c1e4004c080017f55617c803c02a924044a,
  0x8020770048008050080013700ede0802866453000b00800fbb00125080060811d31000ac4809c63ec8c0078081d3930002bc803c08022310254cc803608013ff0bc6c880460832647000084801803e5ec006e4ce70000700800089031920815608039b300053487042d3104012c18cb2c00060801aff020f48802808000a70ab558808a0703d400020800f0700332080241933b8005a02533c0016100001fba8c88803e03647c00100801b41020db4803603201000440c19b80030080042500791880220801d350009cc8012080061f1d93a080240801fe1007458803c080149f352fe0802a080004308006850477850054035b5c00a4a0d6b400067a00f0003c080271905afb8806a0802141048b34815e7c044800040801b0500db00818e080045d0212d4817e0ccf48001a08000a303730c828224a5b00084081aa110000e880400b0058002a3e7f9c00ae4ae4b80086,
  0x84bf9d0003cc80420a2390008608064210003c48036080146f00a228801c080546b02184080300317a0006801ead0003c3eed1804208d2798048a08026cb002094800803b2240006034d680006020a1c003408d50df00005480303bdd8c001237845000420800269013b24800813aecc00a6080f8b70002708002bbe9dc001e08086cf0021708012080d9790048ac8006081e0a90002208022080010d01f53c801808001c901b4148020080663b003bbc806408001610222b4800804b2cc004c0801a87000fe4806002937c000e08012730661608022072c6c0074037954005e0800977007fc8827c0800c5b05d60081b0080024b08002bd00c4e101c211583c00e416106402fa2cfa6000660831c2100015c806008003d708003df003e05001a080158f27e9e080060802383001e8c8040080696b0010d4800e0802f4d000878803608003a9080055700aaa500062b2b80002408043eb00a658801c,
  0x803feb00088480840789bc00ee0800083033d3880483fdb4800080815dbd000758801e09fed400040800a210026f4804e15c918000687417c0024080172300483c802c0801aad000d04802208000d30ad058802a023d24001a0800a316b29c08036081557d0007f4803a19a6a000260801efd023ec4800a1a7c000066c69564005a0800a85005b808024080446f022bd880363d038c001a0820381001558811208059ed000d14805a083c473000240802a644f3400120800eb1105cd8801408011a5139ea0800608a57400a06b7cb400aa080bce1002780867813c990002408013c32166c881c605f5d4008c0800aa92cac64800a085adff000270802603c31c009c19315400160b6b200002098180500001c800a164e98000804bfc8004646bc0c000c04a214007803ce1c0014080015b013f94802e0800a930aad6080600743a00036,
  0x800f53001d0c802a08014d5008e0080720806751008f9c800c080011905e8bc80b49b6edc008e0800fd9007c8080080805671001bd080340800751ad0538806208122710012d4806c08013f91e8f2c80e80800287248cf4803e1cace008860823f8d000fe481040803a6300056c80221ef138002a0811f390003fc8014ad7424000445264c004228cbc0000c9759a8004493b660000c0805fbd001e5880460a4cb1b00000c803e080030104dc0080243c10b8000404a670003608020ed004224803c0d3dac0020404444006c8f34ec002e081c4bd00067880140ad3f000360800a13001d4480460801da5007308803e02e41400120800d690118b8802441ced0007e1691bc008e044bc800fc080120d0015c0802c0801ddb01368880060806b410140fc8010080551b02295c80080735bc0066085058d0000a0811a18eabc03cc0801241010b5c8220080160f00c4bc805c,
  0x80bb1f002a68823808a2f1f000078804a03b7ac021002635c024008012bf10699c802208003f5047d30800282125400be084987900015080360805afd02700c801e080003508000670c90490002080059300e9fc80185c8a44004c0677dc00540407940042080015b00e5b08020313190000a080363b002cf48012701778003e56488c002e04afa0005408017f30033d8812c081e43100036080d26e21f4007a065ae8006008000a72f29e880221bc8dc00421629c00090080107b00ace0805a080067900e304802c081307f0008a48028150d2c003846b2e4000416e30c003208004e1003f2880f408003b3007b0081c2020d2402f40951d3f00000c828e091518002a080076d003b64800e0800dc902fd68800683dbec000a0a91e800500633b800125db854001201a900005e08000a308000e56d6d4d007e08007370149888066068f940014,
  0x80135d0018a4800412407401e226e2b8004c0804b07001590802c08046d300b7688004029df0003c06bfe800500803c4301b57880ba0800ed100644c801845ea1400ca080006d06afe080a202606400260b3ab0000c080e9830002c88096085a1ab0000c48034080161b00b31c80181c2f9c005406b94c005a0801297001cc880a208015370057cc837e080a6c1000198802c080571f029d80800605be7c0054253ebc005a0f65c8001e08001510800199013a0d00c00dd434008a047618012a080090720a2c4822e09cbcf1000018802408fe1a3000030804e01abd4000807e554004e0a24e8005408008410050e0801208001f70a3fac80460804bf700249080b60585f4000a0804b3b001a10802008096a900ed70801c080051b3334c8802008009a9015e38803a08453b300006c803c0d78a400620800d1f05c78881060802b3d017c7c82d8246e2c000a7fd0280020,
  0x10ce100022245ab4003608000530cb4608060afdbe0003e0807d9f002864801875f5740082a626f0001401ef680058216108005a08001e700c89480142fbd8c00ac04038c00ba0e691001e2080064d008e0481a20800b6f006018800e080015104408c804e087a30013201e0ac03580207540068080246b01391c805492a27400120698c000340e4dc8009e0809c35008a5c8052080d28900058880300801087007c38806c080afa30005408096951f24003c01d58c00c22d0d18001212535400340331d4001208000b30f55c8802c0801e2b003df08064080089f18c588801a08005653fc44c807808f2b030000148082080006b6ead208008282e3000348d02e80014032c8001240496f800c008024c5025848818e080166d0012bc8382665f58002a0f930c0062100003b04088080723ad1040054,
  0x778d001740e3e58009c08002096a403081621c7cec00a2081e167000968804c8f4b7001165c7244044408039eb00044c81260801b2f02af708006081228f000b548016231fd80006080160908124c80066ed4200018080b21f0010508002082ce4006408002d7010cd4801808016db00da1c80240592a40086085c6e10000e0803a0809e230015e480201589e40022080138b02b578802a0802803002ea4802a0800aed2abdc080240502c8002a0801f490043bc80a20a146000120800581b0c7b4801e08000a357e400805c08d8187000038801c0801ecb0eca908084218c88012e6f5f8c005808017b300168c801a0801c9901f0d8800a1d4684004846f9ec019809044401be08000430cbdc8825241348c00a60a6ea800180366d8002c072700009c0803a1f002fd88084150a4000fc2fa598008208022b709734480300800dc71472c4804a,
  0x800a7f00161c8036080017b015728802e080085910665c800c0a14fc001a129370007208001cd834e3c803a77e8180072042084013424dd2401ec080096b001c7c800a08001a3080020b041f41001a081b79f00157c805808016d31047cc80ea0803ae10563b88038048b0800166a890c003006234c0098232d1400040800053035574800e17732800520802f8102f184800865cdd400160800059080022d0de19900d40800fa7161510802e04b9b405662acf38025c08002e701b39080780805d31001f20801a125c3c00460565e0000e0805047002da4800a080100f003f9080140e6b88003a0e72f4000c0806df70024b4800e0daba0002810ebd000a2080008bce8fec808413557c0014344f3c0028080007f039da4800c46953c001e0800dd501780880262de50400101d916c005c60d18c0052165750005c572e780024,
  0x283bc00082e2c14004608f160003010b2400006674afc0036024828010e081fd6b00084c801a086ccd10001e8802408001a50554b0801c084d089000288803e09f51c90000148040ab4f74001e080352d01d3408038083b1e3000230800ab5d484006c0d7364005c0805ddd015c5c80960801dc5000a0080e83a8690004808002d701122080b40934380014b27750016608019a900375c81f2249960024208014590155fc807c080337902b164802002cd4c00be05e9c802a6080406d008b2c8026031150004608003e5099e94803e2aab880030114068000426e1a0000e2f8b14001802689c0084339e2c0042027088001c04ae500014ae50480006089638300009480062c993000760b478c04b00822e3700054c80143754cc007206ff58002a08036ad0005cc8042080015100ad20801e,
  0x8011ab002dc080f208012af001004813e080078b69a420801008d6c0001e38f8a4001a080924700023080301406f00028089f2c3000060803608006f728452c807409fdfc050e081a0ad00021080207dab30002808041650249608036080027700e96480321f81100028100f800024736b78003603252c000608304cd0006c0800e08044ad01b11c800a033d500014080657d0161a8800c2563900190081510001e0801ac9031f74806858ac0c003608000b508000e9018aa90082080092f005f3480200803c2900f1548022480270004e087f54f000144805a0800cf70796e080981588f000182f4980004008013af04ef00800c087a207000048826608b6c8f00001c807e0802e190079a080820367ec00240800ae728aab48066618408005c730d5000c4080008b1d2c988026026b0c03d890122c00f0031454006008054d100074c804808495cd0001cc8070,
  0x85fdc700007083ba30742c00b4080240500430c80280801a511fd2ec800c0801b9d05f85c801e030570002008008830053f0802808321190007e0801208013ed00ee5c80500800f590133e480d60806f610021f08050085bd001c6091be9b000024800c047bbc003003828c0020043b5c00460806d73009d8080120a9b0c0002086d08001c034c20001a035684005e0800d85001e3080360a899e700000c80300807e2f009024806e0801511002288807c08003b9193590808004c2d0003a0800097070404801e100001757c7e0805c1cc0b8013e2da76c00cc05245c04ea0800409031a4080121cad54007808004cf0043448014085804004603dab8002a08003ad00f63c80200b4efc0004af07c4001e080128f1736a0810e096f06100000c802a1e22b0000808113db0000e0800c0800d0f01628880720800c5f0029e480e4080f04700043481ae10fb000060,
  0x801e25003a14802a0833971000150802c89d5f800f60801bbf003c04806a0805209004128800e0ca206100000480a00802b2704f76481343e335400060d9c18000c0807c31000230801e08cdf57000014800a080020b133da08020038aa0001609b25bd00000c807e505b18002c08083410009e08028ad8f500062080477d00f9ac802a0858d5f0000888720080002f121cd88046080586f0043ec801a04ea58001208eec0700004480529b64900060080186709e9d0802a080037101c2cc8012c175c8003c09ccc0005a08006111f5a2c8032083f6130000c8802a0800337006e2c80460800295094218807e85fecc001a08001af0bf968807e03569c000c2389f40016428388001208919af000054800602c6e8007e080737f00306c80ae08016b50009f080680801bd9000b80801601c7ac008005b0c4004208000ad79e2908004080042d0695e8802a080051100414c80ba02a3000248,
  0x806d4f001a20800a081cc9d0000fc803e0800c7701dd108036019e440010085bfe100015c80123272a0002a5db61c00140804ad5001ce48028080217305868c803608e3980014227a800028338670000cafc3c8000e1ca0e4000408019cf00261c801e0806e170003d8804206bcdc00240805a7700030c802c080bcab001b5c80a6080472f00e80887740800fa10085e0800c0801d7d019b18803c080150507215080440813d810006c8800608005db0028fc802208009f50049f880e60800509008a2c80520800241080028704fd59000c08006b90d94d0804490f088000c572db00076080bd9b006a2c8008cc1a2c001808790cd000074802e08003fb00cca8800ed36a74001208c57800d2080017b72347c803a080298300075080240800ae70091f88012,
]

theorem S0 : RSFrame.seg 52065120000000 52065120997652 0x411441000110541514450514550510515555055555554555515455515454555555555555555555555455555551555555555555555555555455555551555555555555551555555555555555555555555555555555555555555555555555455555555555455551555455555555555555555555555555555551555555555555455555555555555555555555555555551555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555455551555555555455555455555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555551455555555555555455555551555555555555555555555555555551555555555555551555555555555555555555555555555551555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555455555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065119991808 0x0 D0 7636 = true := by decide +kernel

theorem F : RSFrame.finOK 52065120000000 52065121000000 52065120997652 0x411441000110541514450514550510515555055555554555515455515454555555555555555555555455555551555555555555555555555455555551555555555555551555555555555555555555555555555555555555555555555555455555555555455551555455555555555555555555555555555551555555555555455555555555555555555555555555551555555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555555455551555555555455555455555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555551455555555555555455555551555555555555555555555555555551555555555555551555555555555555555555555555555551555455555555555555555555555555555555555555555555555555551555555555555555555555555555555555455555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065120 * 1000000 ≤ n → n < 52065121 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065120000000 52065119991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065120 <= b) (hhi : b < 52065121) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065120 52065121 RSData.cov b hb hlo hhi
