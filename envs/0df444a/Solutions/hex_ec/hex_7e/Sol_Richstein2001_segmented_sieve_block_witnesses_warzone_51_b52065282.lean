-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065282
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:49:12.24452+00:00
-- url     : https://prove2.me/submissions/81cafc0a-fde1-408a-8592-c6655b77accd

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065282. Every even n in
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
  0xc5f8c007e08083cb000200804c082cb97000258804ea96b24000208010e7033bf880300a8622b000008800c7629b0000c03df48004234399400e20800083080029514ec51000608038d503c21c806c093391b00000c801a08000ad017f08801e0199b4002e03c3c0000802705000ba11b3dc004608045f702ba1081160800137010cc4825e08000e902e62882f40807703005620815c0802c57001f8880ca111894002c080e6e3000dcc807e08006d90455c08010080002b08000b31f87e100840923c0d000018803eba5dd4001276592800120800d3d1e1d248012081e4db0002f080700800b6f09975080901ac73000260810a110012c48006080dc0d000a18808208310a3000324807808002b31f824c802a0800209031a108030080062f03a5f0800c080771d00151880180805c0b002e98803085a5c8003c0800eb70068d0803008002810dfc50800c080202d0c553880a80807c190044e8800201bacc00b208011c30010e095b4,
  0x1dbbc006031d5d400ce08012410683e080120935e2700001c808e08001c1030ae0800808023f90030b080eea8fcb401b802b78c0090030074000a1debf000f0113430010208030d109c78c80121e56b80030080017b00edd8800ca6e0f00032d06a9c007008000ad1f4304817a082492b00007881700806b11000638806a080fc950021b4815801afd401aa0803fd3001ee0804c0804ac3002c88800e080f07700011c80401f96ec00023680a8002208000f1015e04801e08006410998e88008080bd19000428806c02788000480800e2f0025f0800c083074f00038880040801e8f0081f0802c5925e801960f85140042080122b16ba6880080802d71003e18802801b7f8002617569c005e0800eb10055e08240080023b011b208270b31c00036001b840000c080275f006c4880963dcaac000802f36c000c16d6cc0018080430f0097648054,
  0x800fb5083644805a17a9f8009a0e35d400562c5588012608004fd0f38fc809408455f900005480de08001910dc128839e08045530062fc80ae08000e5080013307a0b1008801cf20004808009fd00c150801a03d5740042081dee50008a8807201b104000c080716300328c80280198fc00480a182c003001f4dc001e9ef8e00026080025100d6548004080107b001b848024080065509b2ec800c08007c900e31c81ec080092f00f86482ae080009d02739880282af8e8000c06fdb0005a0800d8b29e53c80500807b5f0075bc8076080035b0de75080020b9d34007c0804193003f9c801408052eb01a90c8024081ef29000154830a0800161019a70802a080033b00ea24806e048b20005408006fb011b7880ba1892b4001208003559f31a080287a9b50002a08035ef004a4c800ccddf1c001256acc0002c2e0fd80022464124002c08002230a235c80a8080018d080023b0117750160,
  0x80ae9b0002c88018b0e9e800483104d800300378b8001e0234bc006408001df0108cc83e0080c5d70001fc80220800dc70219c0800e08004a3747d8480100804d29021b6480b008033eb0011d480b208c4c000f6080024b00be4480e008735df000044810608014a100ab48815e08024670014748004098468500000c801a2214d00012080018d08005110175dd00460801d75060420810ac0b4f400220803acd00871880620ac95400467a2c680008080178d08b32880660801807000cbc803a08005fb0041b88278027da80004083703f00057080f8047f8000ac08016d909f4f88042086930d0001a481ca08003f5058db0802e08001610985a480506f0c04000a15ed000008038e700010080c3e3000ab0800c08001012dbec8801e08dc34b00003c802a0801efd108a68811a0800abd06e91c8014080de3d000964800408001f30c0f54809674d078004a0b720c000a14f1f000d41cab58007e,
  0x93e42800121992d400dc087196b0000fc801a020438006008003052808e880a00ea1c801c21855ec01522f399001e6d16ca40024080bdcd00850c807001ef9c00da08021f5001108809a050e4401320301b0000c0238f800aa3532dc00481b1004001e0800fd10026c88004080017500fcf080060801a4d00395480262aca2800125e711c003a08331cf000360801408087dd002ca880540b5330003460eaa801406fd4f802860800b231990ec8306080e33b000270814a6c02040068c19cdc002a4d4158001209cac40070080001d2c336480620800b5d002a7080b40439d8001e08192830001348042080033500900880180802d1f002948813008010a3005778804207737c00020802dd3007850801278ddfc003406af2c006c08014e7004464809c554ae400320970d0001212e4440042,
  0x74e66c00d8100b4400580804b43007464832c0813c4300062c80e805a42c01dc6cad24011404f5f401d440060400880a3d7df00000c800c080134901bc9c80180e5adc000e8554c0004c02206800560804d410256fc802808033f105b98c806208053db011858801e0803d0300f91c800a054dc8000208000d302b304803a0800d8b00b8e0802a0800a8b01be7c801808027c10a212c801808041e70065dc804209250800b02e3da800704a78b802fa0805dc7003ec48276029ef8000e08020ef03d364800a08008f5008988803c08ded09000060803209342e700001c803c05497c004208003d7d8c2c0801c08001750376988044080016108001af00ed810058080067900471080b408002dd00cc18818601b924017c02aa640028080f83500027c8048080016708001cd04f77d000208043a9003f80800c080b33f003b4880420800851080ffc805e3b8c98003208051f700ca04806c0800287005cec8012,
  0x4ea278002c04ce1000be01b9b401a401f8cc03560d7fe0009660af4c012c0d25e400a6080d9a90001b081aa082ffa700012c8066080322900057080146a406800e203576c003608005ad003eb8803808030a3028d78803603f5ec000a041b38007e06b30400201551940016080115f027540800c0c5b68008a02a63c000208003a9017810803c08001f34475f8805a080141b073894805a08013910078108010471b700054088478b0000d880747efe00054a08f754022a080020b0b9608803c4b646000de082ce0f000064800c08015bb0218b480a80801b3b000a64800a12d6f8001430ebc00034147e8800480a1b98003686681400680800a1f027094805a080d343000128801c5efce00002102914006a53e248003c080383503d83080240800bf5009f48801808648ad0000a8808408056710002d08086,
  0x80048b19d8ac802401b67c009a1e97b0004408003f1007cd880a8232ca801320c0b24001008000b308002a10199ed003c0589bc001e08054b300ca80801e08c947b00003c8020080033b0083e480300e4df400544d2424001c04d84400384d458c0046080bd9b002a1884da1809840084a78c8c0114a6d124002c03c55c0028080bc330037748020084a3b10000948028080195100438c806e080016fb0339080f0080041901e5b0802e08008f5002184802a057540008c08009c700dfd8805a0a105c004808007cf0438bc80960800abdca06788010080064100b298802003eb88007e08056e70155bc802408e5dc007e82859800220de0fc0036080060d034218803808019990de908803c081396f003c80805408008536ff898800c08196ed00014080540a946c50000088012085fd6500002c803408000c114e26c80540f645c00b04d9b24000a08100b10001b08024,
  0x10d4a800260f3484005a0517d8001208000890caae48046564438008acc666c0038123b2400187ce16400480a3cb400040499ec00600800db70a4934802ad4ac78007a080050300662c80300800a57003334806608022870aa2d8800a0806c5f00e3f4800e7be6a8002a0800443014e4c801e1dc7e80018078928003658223c004808008c306025c800c20acdc0058019d3400cc0801d091a8b6c82c0755da4000672751000120c4e49b00000480120400d8006c09fd02300001080d801d6600078082f4dd00029080d8080011506694082b6080b6e100150c803c080b659000ccc80120800eed219bb8803201a60c0064057624001478dfcc0076080398b001ab8803008045130019f8800208004270049fc80d002091c003208017a501dad08028020040009c080640300031880360215f4001e08266f9000060822a,
  0x674e74004808130af000594818631ca28001a08034690279ac801608003370800649006a0900141765700030020170005248f1ec0038080079f0023fc8004080f6cb00093c80602b5b1c0072072cf0012209547fb00001c83a2caf79802b206eddc002a0599f0000a08003770233dc8068080033b008bfc802802304c00320c46d8007876b368001e08284db00032c800a08305cb0000d8802a08005a722df1c80267e6748002a01a2fc000a08002ddd301d080500800e5d001310800c7991a800c02f8df800044aa630002a285bf4004e140d60009c0801a7d1bac9880060219e400840803d73032844800c08bb331000024800e080028d0069208004080863f000288801213d3dc001808000e90800119010165004a02857000b808000677fe480815c06f88801440bf1c0008013d8400010080025100bbe0848c02bb480228,
  0x80366d0038f48072080010f2b78b08006d42704000c08022e103d08c80260804465001ea08096080a6f7002ef4807008845a500006c8014a366fc00e20821b170009a880a4080058f0188e081fc080009d08000a3025b4904143aec00001417fb5800360800f6b07328c800401b09c00e40afbcc0032021818001806e7b800463bd1ec006c080319900612c805008001f70c5f5c802408023f903af94800409765c01320800a210046b08056087d4910000a4801e080055116a8e88076082c04100009c806e0936639000020803a36afec00fc087e72b00002480740849ed10003ec81865375c000640801b6b01ced88048179058000208816350000748012080022d03bec0806602c15c01a2d5b5b005a808055d90137608022080298f09c30c800808002e704504c801e08025d9001e50800a224c64001e080020974ec808054080166f00220880600801525006018811c23cc2000180295d0005e,
  0x28dc40038080006b09a6b480043052d40006080413b000618800c08005fb00e700801e08001a54f75d4806c080095f0150cc8080080d1d5002bdc80d20872c8022008000a708001cf051ee9001e0b1744033c080074b05a294802c080232701935480a83137fc003008007db38d04c804608020ff000b40806818ebf0003a0880bc000c33a434004a0805f470032b0807c0800e5d00712880c0199368002c080110b30830080ac08001cd082fc880900806b8700529880262141ec0066085d521000250801008a5700032050564007608012b33b9a00806e0805e2700061c800405dbdc00a80800c7310e654823c327c1c00280809463004044850080bedc007813baac00060800f590060f8802e083cfb30001ec805a09320f500001880120801fe700108c80020800373023210803a0801393369a8c803c080468b02f754802a5f9fd0002c85ca3800242f6830011208d692d000054800c,
  0x8005bf005320801e01d3bc00480990dc0006167558003408004250122a0803c0802e030214f880200800061878c18808230fd5c001a08002f9026a10800a01d8ec000e08001e7080055101330100300ca4e000a2816ecc0312080315d0132e880640a82d000180801567004a40803e085a8e700020c83f60805563013b9880d60800463ba70148002086f98003c08018b30085d080d80802573000a00802a08317ed0001848028080089b01602c8008191edc005e08004550218d08090080008303b130803808292a90001008064114e8800123cf6b40024c9d5fc00360800b7b400860800c68dd3800180800f9501ddd8805a08476f90002ac80720800427258480803e13e95c033008001eb02fbfc8216082888f000068803a08723a9000024806e8993a8001208169e70015a4822873215401740807957000304800a080015d080028d0165790036a2a02c004a08001c9c15c58806a651cb40024,
  0x151a70006828cc40007c080244300073880c00800829008d78802c0a4570013c0801b59000c1883060808d01008b14806608000438e2ba080140804f7500c4b880160801475015594800206a0e8007208e5d40040081d891001a4c80140801549018bbc800a175c6800200800f31002048805a080299b000a4c8136d8fa380092b98da401ce439d180010092ce3500001880240800013080058118ed6102240a373490000088046080059305a93c803208031b1004b88802a04fcac002e0819237000348800e080069d00a4d4804203b30800761d94540414080540d011e4480321748600060080319102c360804611e224000c08087590004ec80265354b00010080345500f5d080080800d210023c0800ac7917c001a0a341800549112f001de08024cd008f3480480827e170000cc805c081041b00014c807e08005f305f0f0836a07d364007e08001eb08bb0080080800779005ad08048,
  0x814f9500317080040800469744d0880840800a1f050fa08030043200000c0800047046c0880e40a9c200032100002f2df6bc807c080f72d00539480ba8b1c10001e47145c0078098964001e100003b52e2b8801e08008bd03f054800e0258b000c002b19000100af5f0009009480e500003081ca080127d003a1c81a208011d1408648800e293804000a01f1e80006080035f01d4fc80723563b8001e08001250b987480c608c61000620502940202080ac5700199880140853873000220807e08008bf41b6e4801608066b9001ed88020020f18001808005ab011e5880a0080ad810006a8805c0800089080061f049251001ead1c2c005436afb4015c2a5dbc00284d850c002428634401040af55c01e608004d508004ff004ce900400b6b38012c0813f19001dd080ae08015b500f7d4804e08000e902014880180801843007de8801408632a1000260801c01d3b8000c,
  0x8090b9000d74804402ffe4002808010a5164a548008080242903fe248018080008b04376c82da080363101a430827e0800b150d5a0c805a0803055003b608016080065b0800853003025004e04a44800180817c800267d5bc4001c080015b01b8dc8210080305900417c804a9142700058080003d0aaa0080360aab26100000c801e080e02d0048d8804206d52402c0034f54000a0802f5702a3c0800e3e4c94003c0803a1f052304800614c0e00024085702f000118806c082cf45000080809c4f5a58024008005570047188066194da40016080aae900189080063b0b8c00a80800ddb00e5148068081456300037c8034071f1c00780814dbf000594801808013d9009c9c80723c8b68015e3bc70403fc0c80cc00160827517000198800608007cd8c9934800206b0680028075318001e0805ffb01b4d4803858f2d400ba080bb0900474880120800dbd060f5c800c0a33240096,
  0xb42a1000667f168c002808002f92ac534810a066440005808001b722d010801a14bf6c002409e0377000014821c08017771decdc800a0216d800146620600046080802300288c803608007094ae9688042080bf7100396c800e08eb88001c15e070007a0800b990d4344823a08007cf025088808824ea780002080003b08001250de2e5000a08000d31317c08074022378001653a2dc004e0803c290047d081da08000e902fdcc831808001f7013fbc804a036778002e0802d4d02d48c801278364800320828da10003ec800c1258fc000414558400683a2d94005a01e9d00124080019907720881fa0271b4003608087c5001348801232f27c0034d780bc001208000a316a7188074019b7000723da7ec003c1af1ec002a0946da7000020801c1ebb68001a080e8750001dc805408005770074b4802e0805a17000c90809c2ceb48004e,
  0x8052090006f880a608036f70649d48054a7004c0086019a480376080032b06afd4804808126d7001194802008bc6b30000ac80160407a0024e0804e8b0012bc800a69ee50001a08007f705017c8084149f0c00a60bcb680014086432d000040803c1f72d8006a1c0344005a0800209008640803875adf0001804076000241da7b8001c65e4a00002d1ac2c007c08004930c818481080801a0302f04c811a2473e0000e0800b6f0fcc5c8046586578002c08001c134aba08016080ac4f0014dc809029b4dc00120802a1302f4f08014211cd8043608000975d0da4808c09aeac0012aaab6000344b9fd80014084429300005080ac08007ed161b68805c02ed00007c080e2fd0017b8801e11418c0074d0b4f401900802bcd03d71c802c08d6a4001807fd9c003c08034d300eb7c8052080036d00486082d008004bd05ef808008,
  0xcf9cc0014080303b0005148040080254f07934480120800d2b002bc880300800013080036d0eecc900480a4b080024080064917da80801e0aebf4004208019db006840804e0801d3f001ac480020802fab000560802e892ca400081ff47400220800ce5043230806c08010730053e8803008236f3000108806081979800060802beb00378c800e08008210836b080be080634301155c80184dbd94003626c6e8001e213bdc000c046d4c006c1373f4004204fe18005c17a9d001c608020a10119ac81aa084a66f0000f0806e0231a400ca28f080000c053bc8003808001c1080043f0230790094080033b41aed08038080004f62b46081960800851003f8482dc080228500168c801a07137800340800a8b0018608026080159b0010ac802a080ed41000140801604763400382ae8dc0090080aa470003f4800602dd280004080130d003330800608006cd00cbf480380c5b5c70000048036,
  0xad550006e082e5cd00031c800c48005c001218c5c8003404a7300126058e9c00d811a264002c1ca51c00700c759c033208021c703d7f8801e080035b080041b0072450064080061732cc94811a08000fb43cb008044c4773803d808032f3064748808e0994a4001208225310000d8803e080d3a50010dc8024080095f0090c48018093f7c0040120c5400540800e9500732c800c080062f029214800e08002930261c880360be392700000480b202de8800089a47f80028080028d0feb98805c08002b3020b7080e808003df2b6f80825a08006cd2c91ac80ea08009075737d8806608aaee100008c803c08034c900f49c800a080006bcdf320803c080013702f508802a08005fb197994810a0800089080014b03fdc1027c0803c0d004cd881c2080049d08004bd0065bd007c0270b4000e080078d001d90801c080e22d002058807a2f97a401540804bbf00999c8012ab7bd80018044f5800180807e55009978802a,
  0x80112d00333480940802329000e1c80020806fb501e6f880040800c2f0d81b0804a08038c9011c54802a0808ac1006fe880040805111002ca0800c080df3d000bb88054080031d04c260803c08067df005bc8801817bf9802167d44a40002080017f3339588064080068501a4c0800802ba30003c081cb0d001078803c1dc3c000ba14defc00ae126f70007005ab70004a08018c7002bb4818c08b45a1000034801c0888481000024803c7715c4002606b2d8003482038000140803307000d2880248da03000160800d013318b4809619e94800fe08004b117fbb483b2080d12f00331880e6aa49d4005a0667d8004608001f7065b44807a025fe8011a23bebc00a611b9f8020a080071300a58480240892d4300006c8078893b440006080094fcf43808060105cc000a2d7da4400145f01dc003408015650033b480320801a6900726880040a72800018,
  0x80137b0064648082080c70d0001e080140e1d4800787ca58801ae0800fef2c5efc801805c694004e080041950c9a0809e080017f08001f709572d00301819dc004608002335379a88090080024b0c1f08800608058a902d7d4802008009ef1b9004809020d094062a080139d001708801e01f40c002a08011f5008de88018080065b0049b8800c063ec0001c49fc68002a08003970209f480a204395000a806bee0000836aeb00010080980b00d3b08038080157d05bb808064080089f0047b8801408f46c1000050800a08000710521ac8018050de40018080098f00437480ae9447c0005a0800a9f00153c8012b039e8011a03497400080803b530404fc801208014bd26bb8080220802405007b9c80d88081640002080004708000530a976901022fd6ac05f208000c5663d20800e2a3f34002408009fd034a6c803c0818247000604804603a72800c002ffe80002080078b00296c8078,
  0x80594502b41c800c0802197004014804e08000b52fd618800e06f17c001ececb900010080021d0527108020080064d067490801c6885a80030d087c80024080d75700051080542916d8000c7f341000201e5830004601d34c006e080037337e0c880160859f6b0001748008053c0c00160804f870085e0815208001af301f7c80600bd284004c0802a1d06b3ac804e1e1128019a08967a900002c8070ae47c4001a26c5000028646950001808001af012780805429e3f8059024788800460651cc001a8dfb38005a028e04007208003cb0049a080160b9784004e01c038003c2944e0003e127b94005e3035e800600801cf9039a3880300800139080036d00ca6900260801da503631c80340800f4700d7ac80080f510400e408003550042d481180800b9b01992c804a0800199057b08801c080083f3ee2c08050080e4eb001ea0801e,
  0x80c95300052c800a01e1380086720944004c0801475003d148066080064d0c8988802008de313000068800603b014005e05dab0003e115eac018408093c700453c802a08220a50005e886a25b4c7c003e0800c6d2f70b8800a03504c002604475800420801e01000dc4802a0818dc9001d60800c08256e7000878807e080042500caf4801814c87c00064671d0007c0815b770004f8803240fe64001c0809e8f000384800e08091510004a0803008008290f59c0801e342bfc0010080091d1c6794801e0802c090014b88108083c9710000a880561cc354002e0488d0000608371530000b4802c0804c73001a5c800606e6e00066087f9a50000ac801c080078d00378c80261a093000280801d8903b700802c0800fef4863f8806c0800599068fb0802a03494c01200800aab004f24810208001e7055448863c054d400072080118d0d72ac802a08026050034a8803a360a44000c,
  0x145fa000300803661016d80801004bba00032102c2c00a002a6b40068080d8fb0029d48028080973300b094800e080181d0fb98080ac08000e5080017520b12900bab9229c00ae08003130059b887940800355005e90803a021b04001208002f500f8e8801809b4001000018800e0761b400340800199013344803c080cb9f006c848020af78cc000608000df023920802a085ff71000154801801eecc0004419dfc001e0802b3f001cf880240800509081d5080c203fc1c007246a1f800600800cf1007b088090080048b14da288042189d840130080022302acb482220800445005a6080680801bf700101080600804e0b00499084d2081d4d1000264806074c27400562e7f0000cc0807e4300027880343e8500005408009ad35836880126b1b7c000802b3cc0076200f2800840800151031830802001a230000c471448004208053b900049c80160f5d180056,
  0x8009770856a4801408000c57ea2948046080006d39b940804ec024cc002659cc980018120478001c0804223001290802401ff98013808009ef002508803e080071300df64807084f23403120800a630127c880c00809e6f001ae8800601d28c001a6dfdd8003051c838002e073ee4001e080020900ab00825a080476f00049c816c08027b3001c7480aa02b820006a080082303294c8030080056500399c801412ddb400189a493c004222fdb0000c0801c1306c5988030136b3804d408026c9001f70804610000172cf54480a408004ff06490c800c05989400180800c91091f7c803a0801229017b20801a06d81400460d27e00042080d82f000da4807e080004708001f3268fe1004e08004bd01167c80600936cc002c0806b2d0021c4801608023bf00dd40806208ac5c0004080175d006cb480c80800ac10282048088080005903227480240375fc00181a0f64003e,
  0x80062f017a1880120800dff020d54803808003a900f6dc80420807133000ac0801c0800fb5001a58827e080181306924480a00800241033b9480a2085177b0000488204080055113068080c2080138b00fe148012080337f0731188028084282700007880020800b15203af4804e02e0b8001e0808c4701131480120804a0f0154b8801801c658000c2398c00022cdc074005456b0ec00f8bb925c02e6080c13300202880d808017232a220880209911780090030b68000a0801edd1220f480cc08001d3080023b0132fd000e084450f0000408028080022d008d30800208011d7021794804037b47400c808002ab17fd648024080b6b100159480180801d210008cc803c0803d3702acbc8006106a60002e01b3b4003c1663a4011c0802ee70029e480f432c19c01ee082e59d000490811a0801bef0c886480789843dc020e08008290127508044336568000c416ef000181c6280003008023b10405a08016,
  0xa08a40004080676f0006e4801e080254f0086d0802c0802fd100077880b408022750178308096dabbc40046080095f0061688012a0f35c008a080026b5012a0800e0805e0700a0ac802e0948681000018802a0805cc900cfe480800802d4300172481bc08014cb000fec804e08211a900140082e275d484007001a7fc002ac821b800660864c9f0000248012028f9800a801c81800260e17240010076e9c006808044f900808c81aa049b08003a026ff4000808069e5006fa4808208003fb014550805c0824db70004b880160803ec30078cc80c601e840001208079b700ba54801e0800049080006b1a5c21004e08104bf002e44802c080235300aa9c81780971f40110c33c14000c0801b250292dc808811ff3400180800c5f0e9c7c802001f15400a60807e670063d881fed3449c0096080160900f2d080aa083cb51000064807c0d1db4001410d10400300805d5b00f3c48052,
  0x97faf4005a0800b03001ba8800c080588d003b40800808a715b000050805408009850097d880220310a4002007ee8c009a225db0000e060b8c001096d86c004e0288a800c6253b54000280468800463e271c001e0efbe000ce046804028633d4b80206021ae401360803571004200803c0800f5b09bb08807e0802fc300060c838450dd44000208003ad020f80801c06e65800063ed90c00aa09f21670000088004080009703ac2080200801393058de0801808000b581f610800a04457400c2080099b0068a8800677b8ec000a080025f00ef58805008024d7002938806c080183714a2c080160800a6777a4a4812224d4f002b608137c5003e7c80f208005db014c8080040800371830aa8804408018ad126350803408016eb00127881460bfedc003c080f84700229c801208008e903abe08022080083f0fa13480b002945c028c080038f01dc048068,
  0xa288c000a08006f101f608800236c134007808006c5003dc480c40800b1b889cec80240803ff102a96c80b00ba8ec001c083d0bb00018c802c022d0c002a0317000006c0902c008208008533e1930806c08000619e25d8822a0445dc02222b2980016e195fc4045a080014b843e70803808003cb19e68080540807ca3012928800a046e6c00c8080062b0053cc8004ad37cc00440800493003b74804043260c0024019f14001208032cb000648802402253000060290040014080023300f53c80304d615c000a2b9ae80002080014b127474800ab8e390001e08000f108001750afc450012022ad0005607043c004c2081f400a209e337300001880300802fdd009858801208049ab003f5480601a0a6c00da06035005820807e9100391482dc08021a1000b8c806a08003a901be40800e08006237c24c4800a13a8b000264f1ad4001c,
  0xc7370000780800c25006970801008003a1017d9080480817e450004e0800808008711bfdf08016080e65300023480747e68a4007e42d6c000120bb6f4002a08011c50052e880ee06dc7401160802c17042f408214080102b00cd3880300801615000ca8805a0223bc005a085cced0002d084800802a550118b080c81d26c0006483c0b8004e0fffb400088c429c0070080004f08007f70407f5004a08c6980010246af8003c08007c909ccc0800208000b32102d480120800fa7074608800c08011d72d4b80804c08002e3192b28800e07244c0052080060d06f948801a08010910f57bc80960745b8002208174400320af8e000640803db5000b2880ba0800a31013efc805c0b938c022e22b9b000b808bda0064408040210082e88024070930002e080109300a71c800c06876c00120800c5f2a7128803608003b300f15c8024080157d0b511c800808005810bc344800c,
  0xf4774005a51df58007c4a54a0019a235364011e091e60900003080ce0809faf00115c849608018d10c1de882c60590d4000c080531d00067c802808001c105ca6c806608028bb00742880020801d0900e57c801008041cb0006548014080a1b7003674801e08001c9007c60805208039790263c480120800f29005f28800c080035f00b64080080c60700030080203300e0f08016033dec003601a8c8004409557000420800e8f0032bc8036023740005aa2cd0c006c08014b118f95c800c080e7c50018dc8012080131902a968809a272fc400ea0824b1b00009081620805bd5000f6c83f008014e31ad894800cc525b402cc02db9c0006098dd0001812c220004605252400480803e8101980c80540801ca51b1bcc80e608021590068508040055b30000c08009d95c51e8801e080036d11d6cc8014080398b0025948040123b640008238cac003008097d90002448072,
  0x800989002a088004080236b000ea08092080359903424c81e008000f100f62c82529a5a1801660800151c561b480120b0dd80002303a6c001e8a8558000a1b6dd400bc322e2c003a080b3ed001038801a08044590006ec8004080bb4f0032ac8036080109d02dcc0800c0800fbb001878806c056cd0009e045efc001c24c1bc000c10fa0400020800139119bc0801e4eab14001e08004d5004e08801c01b990008c0800ef91cef0880d68e0524010e08005d10d77f080d8027d80021c1f70e8019408014cb00a760800608003f5007a44841208003a93b66d0807408000b308001370a1ff90004020100001a43df24001e145d5000180800a7512b4e080702cd4800014080016102e9a881000471a8000202b67c002e08a3cf3000018805c08001850193c080162c664c00420802a8302ead080d2bf24f4000c080028d1a2d7c801208125210006308032,
  0x8ad34b00003c8054089fac000e080016f08001c900ff89002e02f25c001e7997100050082b7930008f0809c08000d308000f11e9a89058c075c60006e0806e930060a4801810000439271b4809002ed0c00d80800a211eed74801c01ade4004808012b91a9ff4801e080025f28d4c08006082ae6b00021c8020083af6900020c803a04a880000208009ad0018d4802a084ee1d0002d88082080020b0e355c80bc08018d1002b54801c08d144011a0806661000e4080063499bc00c208037f100b0b08028080087100bfa0806651726c001a0d80e004bc04a4b80042080be7f000904813c5ea70c000e2b9bb0000608010510104bc805e080042d02f2688050a79228002208153fd00077480320802acd09794080103c9c6000aa08019fd044b048016081e3530001e080480702900032085a067000034800a05d94801280800295c68348835e297714000c1b9b4c00060e93580020,
  0x804ad5000c84805c08010af0b48b480960826ee1000a40826a0482a4001c08003c708003df007fbd003e0f759800a00803367004a58801e255024005c08005d12b462c821c0800bb7004a0c802ea360b0002c0809991001cb8806c0800419983ec0848605461400040800cb57ef7a4801a0801391013588800a08004cf00918c80122db6400002405f4c004008000a3080069d01860d00240804c3300164480360837ca90006a88038080cb05002eb88016080277302cd548096080747b0027c0801208003f10d767c804e0800107015480807e029e2c003209457c9000020816608094e7000f24802421ccfc00020800097058228803c0801feb011530806c0800bcb1aa4e8c05208001a304a5748066593a48007e0801db30664bc80421160b800f817b958003c08035e70006208006080146f03751c8052081a22d0000f080620801c7303c6648048276424002a082a4a300008880b208bfec0096602fe801380815f910000d8804e,
  0x427e002fc11d9c800340800b290123c080244d8848000202a3f4004208018711aabf0800c0820281000988803a01f10403da080137b01f8d080a66a4514000c0801ab10182dc800c3871d400540805e85003d14800208006ad0c4658806c0808333000650805e080015d106d3481ca0808065000be0800c0805e45009db8802a080107300bbcc8054080035b0121f4815a0813649000af8805a0d5d8c002408002692dea24806208018b903e948802e08034bb01245c807208032b30535c8800c03138000c80804a41005c308040080007f049230801a0873340022072a08002453f25000b6038d7c01b60805b1f00750883e20d653c007e042a68011a01e84c002001e8bc0030080062b07e83c80060803a2700b7588048080a58500327880160800a31044c348042021618003c080f8e7000a8080380802afb0409d0804c0864d0f000078800c4954200014063cc8000a,
  0x8005954fcdac8072052b18002408027770078c0807e021bc400023db740006c09ebd80066094e0400100a8eaa300000c801e0a2b400038119dd0000408cf5770000188024080434f000c0080360801f670138cc80b60800d4f058a48800c08002810d595080820b2194011004e2bc000401e5f4000208126a700032080280800649041370802a08002bd02b89c809c0800bb702067c800e0c24c8008a922f34027a0339600042080018d495f84807209b238001808006f74a0898801408000ad06d660812c0803aa50008c880ca08004c71a7da482d8407e54000a42057000566fa394001e0805789007b58803a1cee6400da0f78a0019e087b86900002c805a0332500028080015b0ab7e0803c08038dd009e288018080a9c100d0388006082a79900018c802c1b94cc00545eb8740030080064d04e41c801608009a31f46a08024080060d073a58803c,
  0x80004308000c5656a81001e080098f02fabc801c0cd944000e087a5c30001308042bf6d5c003608131530001008010080035f1223a0806805f350005208001190168248068080020b06bdf480840804c010007e4802a08006c5036d4080100f17a0008601afbc00e80800097059d2481820c56c000f408006a3080089f0026290060503d18007a080022306565c8030080041900a924803401c5b400f60802e6f09cb1080fe3c3e9c00840fdd74024043ab3401f20838d7300026880b413d660003c0802ff501f228809a080077902bd94803c09b05f500000c801a44ba18004c0800e7d01a7908018080008b080013324e701005a3174cc000e080058f0058f0801c08004bd80d018800c1da2a00056080013d03a054814e0808465003078810e080008b08000c50a51bd001a01aff8000609c41c0022401c880138669a68000e080389900331485d0165f2c0046081d3110006c0800602fde40024,
  0x80071f046d78802808e570f00001880180808a7700de78806e0c306550000048028059c4c007e082c009000180805408000c104aa788042081384300027c8050080062f00737c8018080b65700041c801008042cb000a2c800e0876187000038800a0800bcf006dbc8090335f94030208209a7000310838408016d3002a9882040800949009800800a0824b69000b4c805c3ace740004082223700110480c6084420002a0816d270018848032068c98008808000ad080038b040039001e1096a4000808fa1ff00004c806612aac0001e0800b93008a3480b2080003b08000c508e3e1400c08045ef003318808408000350800449048001006c06baa800a808010e7014a188146081071500020c8024080b3e30001548022698940001e081edc020408001a3108204815c0801a2300749480320800b89002ba0804216d2fc006a08003d102adc8805405d06002760802c69002e44816e0803c0d05ae88801208087850008f4804255b330002c08135070009b8800c,
  0x800cf716dfc0800a0a30ec00260800823063be080100805dd3007d408048d6b0f0017c12996801d808002bd026328803201f9f4003c098ac4002e08027af0d8a50800e08003290048f4800c08009fd00617c80f4019df4029008061e100109c80e4081aa41000a0482dc01fd0c000408e86970000548006080b501004c80805a08001bb7b693c8006086c40001e080033700f6cc800809194a100001c804c080335f00a914807408005777894848004080292103f39c803608003e59a698080020804e050178cc8096080062b127c308232080144519ac64800205d568001808b228006a08077ef00020480ce08004630033688058286b48034a0801d9f006f7c80040ad2ec00262791d0001225dc6c00042dea6c0006080403101141880080809a91002798804802ba9800b20d60d402000a7d1400a00d06ec001e0800097b446c88018080035b080040700bc29001e0800e594fa6f48032,
  0x80279d001880804608001e7020cac802c080025100af8480100802ff501eb9481089cdbe40162059b98003c08003f1c36690805c080108500402881800256a8009a08019cf0027cc817441f3c400f00801549042bc48014c17d2c0058039b7c0012736680001408006f195594880400da268001a02e9b4001e08048cd03bdf88070080864d000288832c1ea0d0002e0800d2b3ff69c802c238904009c0803979004f4c80121f34e0006a18e49c000e0800a9f0047b080f41e799800e60386ec03760802b2700333080ba080480103222c800608640b50000f080a40acd985000008804c0800fa30a023080140800a39005e88804008cdf210000188036a9d0c40038080b2ff000194800608002690470e0808a080462502a16c80ac1e04ec01d00800d870bffb481000800ce5001c5c812c080040f008a8480620848743000088802e0805d410022bc803808022a30a4efc800c0805179001d8c802a,
  0x803635061170801e0802a830007bc80120800aed00beb080740801583001078803c041e7000421aeab400d2080541102000884740df1600102080062f0387ec80280843eaf00006c806008016e5066264802c13af54002499e344001865392c00160809ef5007cb0800c08b2f1f000048801208013d50b6814800c0373a4003c0802d43001c44801a0f26b0031c01f368007434ea9000280809a0f0001e08062080b2b70015ac800a043c6800060935edb00000c8038830c84003a0bff880066974dfc026a080065b02b1e883a40bfb30000c08199610022e88028088458002608005ad067b4c800c667ad4001205e100000a08002090152348030c83c94002a043c38000e0807a6900023c80360b6690002a08383c500008c816258c4c80114080003508000c141839100d60800dab18ed6c807e180000536a128803e98b6b4003c1d7664002a,
  0xd95e4c00ae5b7400007208025d90156fc81040a3144004606d158000653bd3400024c83f8000ab7357c003c080287502d6cc805a03298800620b0dbc002a3713600016bfd0e4004802fc1c004a0b32300004056da800060800b47199b5480900806b89018b7c809e0d5b60000a0800d03002b5c80541941fc0008080090701015c80b20800065080021d0766b10018080009708005db0318010012080a7ed0016148008170c1400160808d0d0028e08074346bf800a22a50e4001829a17c004623e5a80090594648050a080041b7a7b948002080002f080004907dc81004808009f77a1ad0804e0807b190001f4801c080045508814c8078080815f00e30482480e0444003c0808ac7001ccc800c82103c00040800bc303c984803208000ef0800277050c6100522874cc000808197e10004e4806a080136d0e5f98801208034970185f480440800b1500588480be,
  0xd4f218007e4a7b14003c2e5c1400ac6f85740126080013708002230245a100b00d6d80029255476c0342029b9801f2080263500099c800e08007550061188006080043f00341c802a0923c8008208125150002ac80320c81d0007ec3b764002a0800f2901004080580800481cf22508014060878003c02ddf0002a08260cb000bcc801e080818900fe60803c019d48000c0712d0004222b89c000a08479030003788068a08aa800300800e5d019028800c1d58b0000c0833b93000188801c0800071046620803e0800d6901187c801c1a11a400080802acd00e524801c080143b1cb2648006080045501f63880080800a810637d8801208016b50022c48018080220f00127c80040a27aad00000c8038085390900002c800a1b3378015e7485f4008a0807aa501967882d0080067900e87885941d80d000301013b0004608097490070a4801e080701f0030788006,
  0x4dff8012a33c84c002a3c41a000180514b001a0080493d00d7f085465b8704017a0810cb70009d0802e13bf84001808005b30b5efc801e22159800504eea38002a080033708800480a00800611045204803e08020470102b8802408013270013d08022074904001e080c46f005a9080380802a2f076e40802e080012519b8048026080273701f528813244653c006008007cf0073ac800a0801c2b04aee0800e449a640004744354009603e310000c6db3d800181a66b8000e617d14003a08000d30163c88258080062b1a9f28837208002ab4150ec824c08000c7080011901539d00a808027b30121bc804a1c02b800e2080af4300b58c803808005ad01344480180800b5701bb9c80181be114001c0801ca300693c801208002e3022848800c080d91b002760801804a430003208000650b8b94804008004fd00372c80026642e8000c22115000120966f4002a,
  0xefbcc001e5994e80046080709100977480062f538000021e6694001c08002bd00b034802c0801aab114b84806a03b4d800240590700018081a64d001ce080180800e5d00a3b08012063f9c008a080107b156c78805a08333ad000684800c080671f000744801208014b70014e8800c08001c900a5f0800c08090c10024a8802a021b04000e080060d175448800c080016f00b9f08046080156b2f0544805a405ab0001202e0ec00b60800859002440804e2c70bc008e08264d700007880ae04c07401b27e896802fa5e78c4000a08017cb09f240800cbf7e2800305ec5180050080bcb9009e988028080018508002d702fd7900cc08932b10000c080a41f6fd802460801b3701039c80702e7a9c0074080013987ceec802208020630037e080140abba2500000880480800e1700b0f8801208001f300cb9c800c0f63d400c40800ae5789f9c803c1fee4c000c04c8840026,
  0x23744004007d844005a1442d0002408000431116d88050080134500a6b8801e080157d01615c8018080048b00334c801c0800c2f12d67480a80810049000b7c80900b39dc02040801597053e44800c269acc003809257e300001c80421b0ce0002208022750fc4d4804203e7480074461770000c503a38008408039ef02575080300802a9700c290814808021970104a084580861d0015a01e054000c080074b1d2374802c01b99400420807f8d005f7880040fc3c000a44e82d8007e02558c009008003c7cf485c8118043f2c000e084da1f0000b0804c080224b000a68802c0800c0b7485a0801c0800c6101baf8802a080011b0585e48044274214001e2343d000120ca6d8f000004806a100001d27457880140298f0001c08abe6f000018800c0807f3900c0608012080daf50055ec803e679f40001c080457f00244880f24a2c2402b205bac00576,
  0x852775000040800608016cf001c0480ba0807121007c40841a0800313d5e4bc851c080021d50ca64802e0800269018a9880680d3dc800420cd5aa10000048004085e8d100027c801235ab8800120854a1b0000cc80180285e40026080f6970036388066579d94000c446a0400220800c5f40ad908020c7afb000040c9fa800680d82c800040810805000150801e0800d8b082f2c8042057510002a09fd44001e080003d0c6840801802caf000080b6f0000160810cd5003b1c811c080735700127480be40d2e000e60adce401065105b800801144b8003c085630005e0803a63000ccc80480889b1f000024804208000c108000e524cc010048100d70001abbf294001e668300003466b0e8001e080019108006cd00acbd01e20801aff0825b883dc0803a6d0032a0808c019988001208093c700023c800408001d30187148032a3763800521c6b9c0038,
  0x80963b004d9480020801139004028802e3b8af4004a0b6a35b0000088012c3bedc00460af0c80020a4682800069be06c002e233460001e9a7f940012b63f400008080036d00cad080a2080085104661c801608537c10000c0801218e574000c080135d0443ac804a80a7d00010cedff000180802fcf07bea08036080229f028764807e080024104eb58806848da18004c08058f1000c9081100800de50aa9b080280fc4e007c414d658004605e74c007208b9be7000018803e080179f000b84801c3d5c6c0024037524007e08e3b000300805c470120908030048d50003c0821713000438800e081add70000ac808a090388000a0800557009c848014080047f6d3d4480280a7371b00000c80140801505001dcc8030099f63d000014803c062494000c08a61c001c0800241023dfc802c083b2f300031c804e45ff58002a3836240012,
  0x8006fb0f3480800e0803cc70004cc8054080cca3007d848010083b1fd00009c800803ff0400120801aa7001658803c4d9ef00004629898007408000f1081100800c0a69880058087eaaf000078800e0a176400fa022938000e08211f7001394802e0850500006717d5c000e0806c650007b88040080017508002f502cc59005a082002700126c8156080109300697882c029b978011408003e501d600803c080112d00101880b408000ef3aaf2080a20800c95274c0c82da94d7d80002080759d003574807c08618a700005480600800773002acc80080802f750033ac801603eeb00014408358004c080d2f1008250802c080067f00dcb8805808000c7041718807e0d94640050080024b11c264800c38ce6c000c0b70a4000a08001a5052308801a4e6c4400e8024b94015e1aa608075c08004d500ca10804c0800d1f003f4880a23b106c002608750370000c8803c0403300082,
  0x80357b012cb08028062820004e086978700015c809608020c5001c08802017b34800240800d21015e5080340207180020080456100a5e8809a06c2c40036080156b017c58802603145c001c27a26c014a0829b3d0006f08020073550001ccce5f8000615da94007e0800bc30b06d080200806c05004f9084cc05da98041007b0e8000c01ade000100802ea50009c080060805fc50033e480380801181006b6c80463298f8006807341800103ce268005c0800fa32915f0802a02657c0004082848700009c801a085400001c0803059000918803c09676a70000308008968fc00142708f9c001208065a1007d2880360808a5f00c114803c6b9bd4004a0adc6000b8084ba5b0000308032173ef40070319704004e0800e57002370805621df4c076c08006d920c8d4802c0800d1f06a19c801c0808777009204801410bb5c000a,
  0x9a8d50004a081d81300023c809a05797800020800185392614801201eb00003c080083f00693880fa080085f003834800e09ad78003a25443c00180800b5d00147c804e433728002a053cf40032408e8000c4302898017c080004f6e320083cc08002650452c8836c335a7000709e7ff0002a08000470800119505d1d0020041c74000a08013c3014a188006082a4790000b4803c0461f4003016965c0032050ec000cc0769b800341206c000180801aff005c70802c04c7f800162cf52c0006023a00006608000a706a49480082e507c001e278d28001601aa6c01be080003510b7c0800a0807f79005e2c80ec0535cc00d00637ec003228c69001780817bcf00012080b07d030000240794c8025c08002f5027c0080ec02258802621fd93400f208027d1000f80800c0800aab00c668803c,
  0x8002595d420c805a080a9310056e880d80801c8d0020e885a02209f800180b14c800360800eb700ac2c80920800685072898800a08004ff0d8ec4800e0800a6f2f9fc8806608018d7000b7480cc081e6fd000d7c80060801843004fa88022c98db4000e0800b99004208803401da9000440802519001858801282cc9c000a080154300c7b080a20800949039f2480260df66000300803c5300dd00801624d16400803aa1f4000a12abc000782bd7f0001a081165d002c5c80240809cfd00026c802a4666000028080092b0a161080c00266d000c20881b9300007481bad40c88002c080085d02efa08004080f4db0003a8801e0801b41000f84829a08001a5063a0880ae31d0f403b0085999500014c80100800059080064d02b6a5003e9e831000400800a315f33d08018192ae0000e0cbc6c001208030d102daa0803c215728005e080775f001014806008021950039e480020f2cc8001c,
  0x80d15700095480740808ac1003ff4802e08005f301e2b88054080102b003f3080140afb8802b877235800460658140030061df4000608003fb0ceca080140800a67367468805208000bf0211ec80300802dc50026dc802a08000b3080012502fb21001404e3b8005a08013f3042fa480520801a2f1292a0803808327e500049080289914a00042040a3400060287d0002008021e901ad7080580801567037aa080cc19e10800320801655174a6480280800d2d008d24806c8e338c00260801f49000cd0800a1d06dc00020fda78003a0804b250364d4805c1b85c4010c08012df02f01c8140081f267000bcc823e0800a8b008d4880e00802597002948804291cfb4006a080062f2418008048080041b01bc30802069313000420801db30f305c803a080042d288288802a07e234000c08006470048fc80500802e030217cc80102a5b8c000e01b43000dc293aa8022408019970c2bf0803a,
  0x44dea4001c08006f701df4c80182501f400300801021000fcc8042080016100a4d0800eb950c400428cd3d0011a0240f40048080594b001f9482aa7b98e8003c08003d100f4e0804e0800bf51f967480060801237001f38800c0196e000440ac3653000008800433a2f0006008002097a62b0802a080006513ae5c802c08038cf00046480a608016f9001d8880c008005570d0c388074080111527241080b40a4618023208006ad05015480145f8714016c35dbf400540a7fdf900000c80982c9a5c005a07c1c8001eb6a79c00760804ec1000630801405bc180004075cc0000c08025730010088024080164500816080080800d03238ab08036080bacb0002a480ca27f27000080800755009a408048080013d08001cd0154d1002206f42c056004643c002e2d7350000e0802a010032a4807c8a1104004897ee4c0020052d0c000c080120d002944801c,
  0x8000e504a6a0800c080014b4f08d8808c0800067091b70811e1d675400840800e273fd3ec808a07d5f8008418baf0001e0375b40002ccd930002e086078b00008480205373ac001e08004690502588018080b26d0004a880362ec93c005a098a28002a08058f1016d8c801c0c45fc00242adfa400800c4bc5700000480940801a6903e634802a0815c730028988008080099b00abb880ca08004c1012b3481820ad630055c392da8003e080276d03770c800a0800959016ba880260801ec5154b2c80280826c2700029480140804e8500035c802a2a01f0000c0802b3d000658802e080011b08002f90488dd004808004cf02325c802408055ed01149c8042907d4000140803ff10013a881b408009f7005730808c08000e5021778807c63f120008a20ea9400440800e5900454c802a01ac90006408007ed02c6b88020079e68002202400c00cc080349d058eb4815e02a6b0041a,
  0x8001b7189554801e080006d02c6e080b807cd1000180803b1100dc8080062a78cc00c02021dc002c28f634001c05eb840006080010d43c09880020803dbb03433c804e08013bb09dfb8809a080f0670010ec8042080139f064200801a080040742ccac80a608004c10bfb808228080040f007050807e0817a0b0015e4848c06ca8c00061e081000600800059032c10801e09e2d6100000c80600801ff3051cfc802008132d900016c80580802e7900344480020cc46000960818a490003a4811a0802cb3020000800672770c0040080011913607480ce058ef800122954cc0048c38624001203ad0000182e48300006080044f06ca24802408313400581b93fc00260800067488c80804e08004c7004264801e080029300c11880820801f4b0273248074080118d0220e4800a08128dd00253880c808001010115888046325224009631b2a000ec08014a1000d48850208037f1003cfc8012,
  0x80063d007468801c080184d0374d08002080144d0139848018081799f0009f4800408abac003275ae50007208088cf000674802802229c002008001e70376dc8018080af2b0016c4800c08003fd00fc94805a0800161055a00802a03c7b4002a03fa28001e08003fb0864448094b73a8c00b01775fc062e0828d2d00043880e6080281b02cefc80f411c15400860800287007c48802802e758001849393800244a72d0002a08010b11031dc800e0e39c000e4080025908005a700c2f900300804a5d014488800a5f55b40084080244306e634803ea52c800036305a64000a08002c503240080380844fcb000170803051af700030080015b00bd1080a008000f1080010d029a9100a408157670000f882da0dd37c03e6080089b003b9881021aaf2c001608017a500559880c608000e53087fc809805c0b40046080153d024cf0801e084155b00015c8008080024b080026504de550034070f2c0020,
  0x8026050054b8813c08018370012008012080006b5b98cc80420802d9d005b0882c608011a5016874805e07b33000320a75dc00301cb40c0034089e31b00009c80840809b8d00bc94807e027ba00032120f5c0066080e0f90004f08028080002b08000df7232a101104af3c00094080465d00ee388020084e1df000098804008113cf0004088014aafcb0009604322c00ea0800e590038f0803408001af8d56e88102080da8d002c04802a0800a49008970801e08034630008dc80540800f435b3ee4800208005cb00cff8802808066970009d880c8080015d00a7a88022023ebc027c2e9d34052208010fd001c38802608604810001c4801e2186200010100008b050b80801e39870c00500800cb300377c800c519ab4000401e93c00300ebf440008080074b0105f48022080094d001dd080a4080134f00848880360b1584019605a7b0003e0801391001004803c094a349000014804e478660000c,
  0x19ce0008a22c74c003c08000b30b862c802a080026b082440802c0809725000838802808002a5080031301ab39000c08000838c8200805a055f8c001808001c94d48f4801408212ab0003a48030080195104c9e48064080332f0495b4812c6e97e400120803db5028f5080e008002ef030b508100cb27d001380800607004260811a9aedec006e0839d430002b0802413d5a800586741a802ea08013c3008bfc81f2c64ea001d219467c003e081edeb000640803008bad49000020800402fcb8003c080025900ada0802613ff24002808004c717639480080801bd1004444805a081cf4b0001008010080042d0ae960801a08008cb076e44800c12eb6c00a20800f0b010ab0800a0287ac0038080032b1e161c80780f206c005aa023c8007c08966a7000030812008001370bd39080c60800fa30177b481fe2147880044080224f004c60800a080fe750000fc80200800305017494807003a8fc001a,
  0x9518000242eb748002a082760100071c804886240c005208015b50018f0800e0cc014000a3a84800072080228703cdec8060080529d0005ac80180806871000da482c4080008901edd48030080be8d000264804206264001da46c374001a0bd5c80036961c6400640800713011bec80020800059080008b1a55e10066083b7c00100825939000d2c804a0800f4f000f20801202420c00124393a80052080914f001eb483540c168c0080083e3dd0002e4804e198790000a93512400740263440006081a1970004d88054080276b02e240801e245ac400880801b3100155480d40b1ff4000c01f0e4000408008f90f129c802c0800259037e34804202cbd000040441a80012081bd9d000c6c803e02b088009c08316f10003b081da8923fc01c8c1879c020a0801ea101d998802208000e5080016702e22500320da3b0001e080385300ba14800a,
  0x42448002a08016e10062fc801e080064900269880540800a3d003c70802e080c09b00030c806c08005cb038514811a080002f0800095719d79006808052810044a885881726b8005808042d30028f880240ac4100006080409100198c80da080f87b004af081a408005d11e1fd88084b82220002a08003010f029c806c02ceac00040d4dcc004e080157f0081308084290a4800320807b5f00d5148012034640002e08025010e9964806e0800125012158802a08002b30f9164803411f5ec000c082f95f00006c80300806b1100066c80240800d4f0065c48006b80680001ace7c64005e080041b007ef080060800529004e0c802087aaa400a04ad99c001a080089f002690801e08248d5000c4c801008006076a47cc80960800641113d18802c3aa350006a0800b51003c84801208093d7003c48800604584c0024030fcc004a08024f7001f1080a60da3dc004a0816b170001308376167e140062,
  0x730cf8009008021c711c958802c080a7ab000e2080220815995001c74807808002510bec2c802408018eb00fb648068080274d016b2c805abb83e0017e1ec93c00e02ada6c025c49e894010e0800209006e7080080d430000d62ee09c00a80800f17008f4c8014093c67900002c804c123ec400360588d802e2084db2700003c80260829e150002188042d893bc0024080954b0001cc8012084a905000038800a0806947000234803c080009d06260480140811f2d001e04800608078d300047880120803d6f0056b48070080017b2b6b9c801a080003507c6a0802232daa40018d29da4001a08a2031000038809008003d74291e880a695fe1400ce08001d3080059f00a0f102f208049970019a481620800065080010d1b100900b4080fc950020a0800201f34c00180d0934001208014710132088012080169f0a92a4804608077e1001c9880020e5c940058080029503eae4800e637948004c01c6b00044,
  0x9d5ca402408b969c019c251fc400923577180054568730004e01b5bc000a0320a000020803653009d3c807005298c00180801085011a3c800c9d236c0002080044f0044508118080015d12d080801204680c007835a62402960561400006080206300acdc81da082d3dd000080804c47f02800b0080150518f778801c04c530003e492dcc00124f2970001c0800049049368800c0cc4e003fe0801d8900137c8028080020b03a3d48012080634f002610802009499000be080e1d10070ec8006b0dc18001403110000126db95c00180352840034569cdc00901c1034003c0800b030243cc8066080c4570001e0835611c38c00180800e6b0166dc8004cb3d0c001e658d40006008001cf01620080140801387003f58800608000fb0ab97c804e080da7b0006108034396bb800860c176c0052,
  0x61578002c271610000402af48002608000c502d7e48136080227f043e9081d640013c0054080e2cd005c5c814a1d0f68007204196c0004080ac450015e4809c18882c002a0807c370179d0803c080188504a358804a080052900e06c806008000672642ec80c00963a1100001c803a080019900d2f08008071c20005e08052c3010f14807e08f391f00001880c29c986c014219746000240800959003048808c087d30b00014080840808617006a588028036078003220acd402680803b71001e0c832605130800280807e4300d4b8802ca0a54000460800dcd0aeb3480680848ad3000034803c08010c91e8e9c801c03d6bc0050168244000a0803f6700bb80809e05731c007e056af8003a0524dc00a25640900030081c6d5001a10803c0800c2507927881a608008e100ba3480c61499e00012080068509124480300818b350000f48004080016141bc748020,
  0x8001eb081eac82f60277a00024158d2800240932b0003408006ad008e68800c7df250003808000470708a0800c08b8ce1000058806a06f6fc002c08b00400e8080093500d8e4800e746bd00018080050b188b0080a208002093a7bb48006ac7830004e01c7840052080060734e4508008080048b01dae0808e46b75c025a049730004c0804bad00238880aa04c27c0024c6577c000a0801ca5000a988038a2b2780016080485b00c47480f80ce46400280803419006a2c81b6080048104e600807208002d708f39481740699fc02763d1358000808028db0113488042163cc4007208020fb00083080300804c33009970801208002650177448066074680000a0801d871455b480123a5af800d4080314501f9a0800a08007c30050dc800c0800ce501e4a4801e0dab68001208592af00029480960bd8580008080a0d900029880c042b7880298,
  0x80017f00f300803601dc4c006c080001d08000830d52dd00d406ba7c002e080018d0b473880060800fa30d170c80600800e5902bb9c80a20eb0080014066e80002e365cc4005608009556c20a8802e08003131aa504805c080085d2a9c1480100802c0f00663c8020024e3c003408004a302d6b4821e080011901e5e0807c0822b67000378801e0811f05001a64800e235b500010080099b005a90800e0aec6400ac034fec01f808016cf0abc2482902e3064019e369950004602c1fc002c0c1f945000004804e3d13500016132dbc002a208fb0000e080017f0fd6dc804608043bd03d90880c00805171003d6880bc0802209002270802e080077904ab448030080004f2ff34c801404f784004e13beb0001e08000c7080059303235d003c0802afb01eab4800a080038f096bb8818008005cb11d498814a035c04001a0808335004d80804853ee10003a08207e9000294808a0809d2d0001f881ce,
  0x80017f009e7c803802029c008a0803367000808807008004cd005028803c080004f0bb800802c32c2e80022080103d00171c808c08e24400420824629000638802211130c002c140b1c001e080507701a2d080420802a5500488c809c080036d48a2bc880804716c005c02dd7c006cbe4e340028745644000c080083f08008830022d5000c080035b742a94803062463c00080a7fbc00540800821010024800608015d701de708040060a50002c04e1a8008408451c700005080b2080a24300078c800204de180048081393f000388801620fc1c0012080834d000798804408001bb3b7040803c04062801060800d69040fd48012061878000208003df08006a10082f500d008003b314b02c806c08000c10d128c80e0b25ff400c40c264c05240359d4003c06118c001c08005f348b79c802a0801a93015fd8801401a06000d813f8d00046080010112eea48012,
  0x450d00028bfa8a0001a031bf4000a080028704ee8880781e3d0800b401f8c0001e4cd1e406f208009ad0495a080d20800101144fa48012178d38001ed493ec0036080199905ec70801008032ad07f53080e034de70004c0830383000438801408044a1002b70801c080148d151488805602a1540022554988003e0800d2d0014b48030080f8270014848046081561f002e80800c0810b950009d880540449400044082595b000f0880661d5d9c0004134334006e4095b8000a08003a101eb348048077934012e0434c807d2080823100dcec8012180000708000476cec41407e08097510086dc8014088c3c00288fdfe4003805aeb400a0337fa4000e2937800006113594002408080a50043e480be080007f2c0010802c0210f800600800313007d78800a5ec0a4000c0800d0305ed7c803008001a5081894800c1146fc000c,
  0x8873050000b4805008005991858e4801c08003710385d480420825a0f000108800802c428000c08003df08004bd004f9100941e4c9800440800259080029301c841014808062a5002c7080f208004b10297d4822e0892cb30000b082ee1cc5f400e80f585c000eaec238004e12d0fc002801adcc000208013eb0aeb68800a1f67ac001808019a3015bdc807e0801e0b026bc8800808020ff0929388006080c18d00088c804608014b100975080c20c562e7000004801e0802a650008f0802a0818d450021a4806a020328000c080c1e70005d080845a1f98027c43afd0019a080001f0800833099a3500ae080009708001c903164100780f08b0021018c61000a008047dd003f3080241b1ba8002a08000490c27cc80e0625aec002e01a0b8011acbee6c0024080274d00546c8020021df4006601a750004808005b31d6360802408010f10014c8810608165410002dc802608028070bf18080840818653000b388024,
  0x31980003073956000120800a210021cc802c01d3fc00fa080357d000e708012080015b28c83c872889e64c006c0803ff1000b2c808462e1ec002a0803f79038eb8802202dd14007e080048b75ceb88068318b0800406dfc080002a1581c016201a4100078071e4000040828d800060800f2500329480202c39cc0018081a7c004008013d500381c801e4c2780002408078530006a880080800cc7002e48800a080663b00024c803002135400120fb2b0003230a72c00160800167039300802a08008dd22aa3c80242ebe1c000e0800a570b4038812a1000bb7005c1c838408003d16ac32c829c0c6b54b00000480662bd4c8001c08011f50028b080141adef8002a2eab1c0226080006108000b50c9799019208027e30760ec800608018c7052638800e08c88a300004c802e0801db30009c0801a08000c54e93448006080465d0172008034080031d498e888012,
  0xbe850002e080036d0da0ac802008313d30005d4800ac24ea0003c046548001e01fd040864080033b0192e480020801da501b4608016024a5c004a080006d023120802208021e5004b0c803008046cf016b84800809f3a4003c080119b499d6c8052204db000622e5dfc0090c91ec4002808313750000fc8002083f38f0004e8804e080061f05b33c80101e6d8c005a12643800023891f400700e8794001a7b82f0000a08025bd0029ac800208002f503a1d88018329ab8009c01fdb0046e0800277d3a80c84aa8795200028080062bb18130801879bf60001a08007f70b21bc800426f16c0012080006b0c60c08014396908002a2e04ec005808007cd0bf3c480200e81bc00e2796c50000608009770c0f3c801a44fe3000046fc3d8000e08005cb268a9c80040800e8f4d7fcc804e2929f8005401a8200030,
  0x31e988002e08001a3011e74800e185b400100080130d2f39408018080098500c63080d208000ad403fec80485a8ba4008008049450004548016080210d042e1080080800f2907f520800a03510c004423698c003c036524000a08000290800277547ab9003c0815e59000780805c6edc8800ac080082901773080ba0811593001914809808051710006c4801616812000140800a7b0042e8800ab6b9d4002c18ee0c00f60caf60004e0e845c000a0800c41007770802009d6b9d00001085ee0801bd900344c8012080005983a6d0806408010690b344880200376e8001601d43c012c0801bd71265648068080028104ecd4801e08026c3006fc8800a0800751018f3c8018121f8c00a80805dfd000294800e1ddc9800a89b8028000a2dbb8c0032082455d0011e0801c0d207800900800e7d099858806c08003353151b080425ce95c005a0800ce367de08800208005810048bc8072,
  0x293bb4005a1966d0007008023e3011d9080261412d400a208005652d7040808201e5c400020246980046080564d01290c806c9324e4001e0e4678001a0beb2c70000048072080042500dd80800c082418d00053880600800cf1032618805e515b2c027208001af08acc880e422a14000e808008ad0708f08084035d78002408030590030608038080260b010e7080ee0bdd2c04160800d2b001e6880460846ee30000548050d452f40004080148d00a074801401cd14001608005270031e0802608007b50067048096092168004208045770089a48004080121f001d0480f60808fab006510804a05445400281373040044080b4c100143c8018020284000a027480008a0802ecd0668ac818e08027e3001450806c08036ad0009c8800c080065b03dd60807c080011b00cca8824e08000b5080010704db9d0046057fc0039e11d71c004e08204d9000658801003fc180008,
  0x256c64000a5e02900032080194500231480180844d25000224814e5a85800464032be8011853da0800da08012730025e48270181664008a08000ef73eca08006080013908002ef03283d001608246a900007880080a00ff5000008802208b07a10000248030230514000808263a1000dcc800c019c1c00120353a8000608008410073fc803608030850176308034081cbaf00016880180800cc781ea788012080413503a524805a08926090000c0801a227ddc00340800ef9003804806264fa60000c074428008a080033d01aa14804008002771fcf74819810db8c03420801025030f00800e0803b89001cb4802aae8ad0001258df5c005a9c67b8005e0945fc100000c85a2080109100330880040862989000030802008006df00aff0800c056578001c0802417007da08014080045537f2588004080033b2b2c908038318f8000049829c80026995f8c000c08028f700892480d8,
  0x8026690028c88044393c500090080bc8f000fd080dc080008903f9d88062cbab9c000c08040210010ac80060800283006d708022080035f0056dc82c6095aabf0000208396081140b0003d4801ea54df8009608001af0232e4804608051cb0007808068034570000a080037702c7b4805a1484e800ba080020908217c8014080025f00eaec801e080013d032690802808014b700ce40800e08346a3000434801e0800be105e1f88024080364d0040608064080018d08001a30edaf9000c0455400060317880002a0809a1b00218480a4649634004025a94c00420801d1b00306081524f5e3c004c080012514f4fc848226da6000b208011ab0c3dd480188a7b84001201fa2800ce08004a92dfcec80dc080189d00239480c81464ac00400811ca50005ac8012057c6000840803f910149e88014080352d000650803c0b4fd110000088048d3f6880088080055713927880720808eeb007164801a0800a3100f500801e,
  0x80b7ef000320802803f1b000120804dcf0006e481be05cc3000f008001b1080037303b871004c4f71a8015622c4f40030080794b00021c80360800a990c7200820408008cb028cf88480081313b0004f8801a040a0c000c080023b094714800c080d315000a7c80100800115023754809208009f50c1fd0806a01b2c400023dd63800880801fb500d7b88014ac40c0000c0800277058b38802a1371dc008e080546b0296e8800ec3416c0016082f61700087080e0080179f001f30803008004c123cbd080520800503495a8c8128080224b00f1f480e8080063d3dcefc8134b9e90c00280811da700030c80200954d5d00001c808e08000491b2958800e08e699f0000448010302034001803966c007a04eb38002a027f5c01ce0803b030004b881ae0800a5716c64480903ff98401e64e9ba0009e0802345000c8c800a136e300006085044002c25879c0030112ed4000a,
  0x863f80070025368000628437c00540803853006abc80aa2b0490002e083aeef00014480b408040eb00cdbc804a174a2801d80805fbd0055f88014080fc730039e08024080580d005668800a0808cab001a04807208004930035a0804a08004810053bc800cc2da1c000a8930a0003c08000650c7f38804a08bc24003630c03800d206e5c400520800bcb00df2084aa08003d101d45480240826f0b00012c80120406e0003c08013ed0591a880180dac8800420805d4f000e34802007f7740070a4900400440800737027c04801e0800c250de670801e8927cc002a08170410023c08030434360010203163400b40510dc028e08006df03f9b88006080e1970017ec80420952e8003a08553ff0000fc802a0801369001500803822d21000ea081bacd0009dc803a05d678009e032dac00045324ac006ccfd764001e080083f011bb08008,
  0x801ca503f24080180802a250418b0801e08cc869000024803208000ef021650801001df700048080002b5c2ec0803c0c6048001421b42000ee01d1fc018208170e1002d408028080076d61335080245f0f2800080807cf70001e88046080388f00042c80020809b45009a8880909bb648006a2d69b4006c5e140c0014052c0400520801a2f0040b0800c0a79e801ca080014b53cb54813601ef78019a0c9d2400460800419012e5880440815b77000ad0813c045c78016413e610028808001f38a0440802401b778005e056184003c080026508007d3009dd5001e0800c410050e8801a08000ef02c62c8012082b897000250803a0803ea1012f0c801223a2e80056965c8c00040b673c000ec7fc580094080187701d2e080180803d21014f7080083fdba0002a3663c4001c080026923fb7480e6084f8970002988430080040f1adcd88026080016137b37c81f2,
  0x80b37d0004a4801a031a8000461264ec00500b6384000a0800f5b02c1c08236080040f009cac83c00824a2d00050c849208016db020c908046080046901929c8012080137b09dc80800608030a900104480140804b1f016f34800c10398400840199540006082da7b0001608004080358f00c5288002080b5ff0041e4804c279da4001e08089fb003840801234827c003c03c66c00240824679000e1c801a080043f061fa880365ba594000a080010f00d9c8806008005db0aa5c8800c086acfd000030802a08009a90019d4804208410ab000078800c6e7ba000300800acf00ac808012080017f0a482c804a0800abd394738801c1680f000120be164000c0605f4001e080020b0523c880a808000df08fd7880aa08004c702680c800a080028111a720801e08001af28287c80b4024dd4000601b87000782085c0005a03ee4400360800c2f0e076080b6080295d003ebc8028080005908001078db7250012,
  0x800251029f9080284a02e000900800c11047c408008353a7000780c13c0000a08032ad070c5c8066c0ba6000180802051001b90803e08006fb13595c805e08043a9004ae8808a71d90c00501fcdec00421ea34000ba04b22c002e081b353000690800e064894001e2e9228002e080682d001a7c8026d160b0010007bf90001408004fd014a6880060815d250000dc816008001910800277009a2d006e080037306056084bc5d84080004100001308000596acfe1001e0831e5300006c801e2d39d800c00354a8002c07aed001900f1470014602f42c001c08104bd00561c800e087d76b000130808808046390045c080c29bb3fc003c02b97c0012bc9120001c09cfa8000c47d330002a6dd2d4005c080148d2b400c80104a33640012207900001a080232f0a592c800a0800223026508807e080091d132a2c80541056b40030,
  0x8001b104bce080102ad680001a08134400280803c8904a57480801d5afc01361d87700216080150509993c802608001af042fb8802808016250530e88066080329900159c801a646ca800660809d610026fc814a5ec47800703a2af8003e08001b70230d4802e0c2b500080625af0018632a07c005412568400a001b204016e080909b0020a081ec080022d00a668800e0855a0b0001648022080096b010548802085905800340800b5700450080aa031e8c0250080763300165c804e080c2770073b0803c0808951000768801e0802a55017f1c80ce06dfa00090082171b000100800c0a5ba8006a0801e1713752c81b8083e4e9000154803640cc78003a08005f320883c80326be82000b2080003d0506f48032024d880034027a50003208089f500a984805a083944b00041880a2080041957dd2c80a6080007f0800455035fe900de4b0eac0546a2e9400008,
  0x584ce400cc094b44000602cd4000042283d8006c0ae7e00036081114700042c803808003fb04a1dc80a2085f035000040822808004c7017650802e6592440036022c08000608000530e822480724bf3d800420804d2f006c0c800c08021dd00579c80120263b8003202298400a0081ebe7000dd4808a08000431b1a40c0c208016970028cc804608000fb080013701dc7100061f611c006601eac8001e0800709004e8480082ea4c40006125f00002e0802149001734808c08003d1003a3480b807c29c000808054df0003dc801044ef8c00420800977002718816e01ebf4042608007790dd1c08294029028001408010030f27d0806a0985113000024800c08009430ff654805008020650011e480cc080980b000b0c802e0800e2101167080260800443097ce4802286f8200044034b98001808313b5000658803009cb6800a2061d4400040818e7100057c806e,
  0x80008b08003fd0266a900162711f400302b1cdc001e080025f043ce0805008318e5000080806a0801459000e048030081092b0004d480269b780000760800a6f0023048006080011b011da8809c08007db2fb11080660800175080049d0098f5007460b35407300804be9003c6c80ba08018490013c8804a041d1c00540801025039374805a0801a6b1e59a88070abba18000e080146f202e1c80664f24f00040639a500006074c34003c0a41b400b605f72000120820a25000bcc800a080cc4d0001688018067a28000808bf273000068801608015cd00234c80080801aad1352bc80160800d79006b40803208039290013cc801e08000bfbc1ee08010080011b24a680803e05996c000a08038ff001dd080b0577190000c08040eb001748803a080817d00024c800e0b3e18001e0800b3f001514804e0800185080022d0a57d1005a02e694010c01fe2403ec390eec00d8080d1b100054480ca0802b330359588062,
  0x778f70000c08000a336c5188016080026b2871cc8024080432700080481320801e25089ac0845e08044bf001a2483367bab6800c6113d04007ecb95f0002e08025130008c4800e082071d00105880a2038aa4000a080006d189840802a08057050036b4803c0804783004a04800608008590023588018019a5800120f693c002a02ebc000446128f8003c080030512f5c0809a086395500018c801e08000bf08000fb3a0b31000658c5b4003201f22000120eb1fc0004145e3c005a0800d8d399f0080080800223048df080dc085383900007880542bdbb0002408052c300142880ea7a9a24008a01ede000da1dfe0c028208022bd00762883c609b2fc005a04e7880054080010d0177408096096b0c006c0827e4b0005b4805e0e6700003c02cf28003c0800233009f90805a05d4d4003608039ef008fd08048080e6110001e0802008040250223a0809c,
  0x80008908000951c85c500600840f27000144855a0d162000ba08000c18e9aa480120506d8000c45db7001440800cb30018f880c408001850ed4e080300802fc308a540806808d530003a04842c008003ffbc0006037ab00058080080f037440801a0ec95c005e13497000142b7b78001002de28003602ec140080080ee490049848064405bdc005c39bc9c00340801ca305d99c80540811f7d00018c80060800ab5130200800e082df130006d4802802a984009008018d903164480382f594c002208232a50000c080a8a4a330002c04e398055e4c4b3400360801c8d01c810801c080139f059bc88048080055100703880aa08066b501ac2c806a080009d11880080060800e8f01788c80440243940048084c73f00011c8024080267b0acef4801e0284d80064080841100f2d08036080cd3d0007a4801e0304680030088cf800246201c000c8,
  0x86799f0000f8802408067bd0002b0801e027a94000a080061f00fe40803c09319f300001880d8082f1410001c8801a0802f4501b40480e4080033b025f24801008012bf0b86ec8042703578002c96baa0000a0e87ac00f604146001883f5bd0006a0469d4010a73fdd8050e08000a70170dc80480809f61003d2c80140801e2f00260c803c465eec0012080266f0f6f388202080b11900219c802a08006bb080b20801a080555b00ff64800c081170d0005a4801004854c001a087e8f500004080048e7e68004a04172c000a0ca2300080661d9000282e5cc0003608000470800059069445004234413000b6090a04001208000df2236c0803a4e489c002c080026906b5ac80424b1f30001008002dd0053d0801e0815db7002fdc801e0d468800c83c50480046028194004e939f60006e202c1c0052080079d12972080f808065110003b0802e,
  0x3a080000801d830007815dd800022080260f002c1c800608026ad013fb0802c0800dfd00cde8804203064c00183a48c4001208003a101750080284b74100044466928005808059e3002b08819e0a4784005a080036d0a6c388212276c5c00120a76c001f608014a104bcfc81a032414c001e0803f8b006548805204db5c01b82f8d840022cf79800030432ae0003c020778005c65da9000a809b420001c080003b08001676b0329002a088704001a0800ddb1f47a08064082fe490000a8800e07e6ac003c2cc314002a08000e90360d0806408055b10004088410083bbf1000278838a0801999000b5480c0080bed900050c800a02cb200048080acf700777080607b68d0005c073fb800520801a1100240c80543c14c4001e08480430001b0809008029e90631b0802403e74800020801cc900c29c8040080477d00039c8026,
  0x8004b100b6688034080037105aa5080480811b67000420820a090cfc003840504c000c08052ff0056e480280802b4f000e0480020803dc1001cd080060a03840058080098500207c801e0800511098388801e08001b769348c800c937d1c00660459d8009e0801871003fac81440330bc013c0481d4009601e4b00044084ffdf00003880180864880016241e9c01340d495c022c0800529012d8c804808045490006cc8048080a5a90006b4806e184bd00154080012508001b7019a89001a080008b0ec0e4807c080a301000894805006a64c008e08000290767408134782168008a0416cc00be412f08008c29081000b2120edc006608012c100b400800e0c665c007e08125cb001c488036027b4400be0800089080009779b90100c8080051502c5d08166031d6400200802a5501035482c2be3b60010e080043f140d0c800e141cf8007808002b314f408801c,
  0x810b95000b6c800408012df00141c8006178cc8002008018df006ec880340805453011700800c02968800120862fef00024c80122f8aa0005c29e2b800300887961000028801c0805261000cf0801a0c6404004e893380007e08193ff000844800a08000df0e71b080fc2d5118000e08014992c8e3480e40800db70103cc802a08000f1019ac0800a55a37c006008000e37e7fd480860810f570002208438082f32f000070801808008150082c0800a08004250c450c80420385f8001834cc38002a05760c002aa2fed0001220045400f8080e351006364800408000530b301c80f20801241003470802808060f502790080b0087374b0000a081b00811507003740802e08107f90012b4800c82bfcc001227d5180002080116900175c800c10be9c0010080015b27ecac800602e920000e31e34c002eb78448009008037a3019db8817c08012cd0084b0839a225dbc0062,
  0x803229000924800c082e3c002608002ef019280801e2247dc00180f7444001c080017f00c714801a08002bd053978800a0aa50dd00000c8018226eb400de0800a610040f88014080057700778080540837603000538807e0802eb700539c830a080079fd37aa8801208002e300567c802c3706c400060816cf3000140801204109c002a08344930002a8801c2f811004da080067f032e74801e08001190f6ea08014293218005e0800eed009c9c8044080931100d9c480c6bb82f8001608006a3003834807e08002e7022680805007b9a0000c0801349179e1880e8033ee8000c08013ff1682a080860220fc004008057af00df44804405a76c001203efc8000c974f5000160801c330503c4801a080127100641080060800b1505767c801806d94c0042080025900d7308054338a9800347d046000fe12a76c00b8a497fc010408019a3000aac842002147c01f8,
  0x3d029c001a0800a63026ea88034080033d669c30803008005094a079080442e6408005e0802d9d00a4dc801a0802c35003088800a02279400022431a0006c0208e8002808000df032c8881c28c5284019a0803e6502a7c0800c081250500011880de2f33bc00a20805b790042f8801c097b900020402bf0005808007d300bd008030081ef83000960800c021e2800b436f5a00050083909100058084180800a31002490804a09b944002e08004555cc6a080680801471013a50803a080022d1e2c3480060800515a975b080180800061028860801e0972ff70000248032028f40006c095eee1000028807608288d30001bc814008078d3000a6c807e08000c50a7c00806a0800713031b3c8050111bec027a0802173026e38801a0800af10ed18480a208b2897000020801c023a78001e0800aa907e324806e08008dd11675080ee08002570114fc80684042ac02c80813eef0000fc8090080089b00d6bc8048,
  0x446c1c00385371f400040800427007dac80360800fa300f5b8803e3eb174000a1d49a8000c031c8000609f03c00072c6666c005a08008a5003558807e0447cc005a0865f800c0080580f001ba8809e08082c700034c83d008001b100c804800605bd10001406f0b8001810a0380202047c6402960a55c8003608042cb00343c80100800191044304800208033a3002078801e080a60d0015bc808808000e902b89c8036109bc0002a0801dd70009b480140814aef0000ec80540bd167d000004807202ea08000aa3713c002a0927f0004a08000bf0a313c80040806f1f0185dc803eb32a38003c081ebe9000340806c0803ec301464880280801a931d5ff88048080157f19ae6881c20a2753900000c80180a71e4038008165890001348168080058f002e1c833a080240b007ad08012064a1c002008001c10d48dc800c1bf4c4002a44dd40000a,
  0x82c947000120808a09aa94700000c80240800185041214800e0800f433a49f8805a0818abb0000ec804c214704001402ff2c001e080175d12be788042a1437c001c08014cb050d24801a03593800605308e80202080121d00c4bc8020080122326050c80e4080013d4b424c85220819841000248804c055860001a2a14fc001e08006857bc850800a0eddec008a2b79e8001a08017b9004acc816c0227c4003c198b34004808000e3010e248038080017f033874800a01b030007808204eb000780803c0824d6d000258802a08074ab0003cc801e0877779000138801e9cfdbc00d4120724026a601040009608000e51ad974802e080132d002b6880542dbfd000145be1e8000a0801b3705c21480600800d4f01fb8481b2024050009601e46c026410107400240c2f74003404a37c0084020d6c0008148f04000c0801a8900f1b48028,
  0x1d90400de08007dbbe1118803c6bc370002c240898001e08043a50003bc8034a84c7400020bf8f0000c619c780022087298300018c80c00800139018f248008055b340022080096b028ec0802608001eb02dd84808a8343e0004208003b3032194800a080363703670880b4080004908000590be7a100180800f4f0035108066080069d00362480e008a963100001c816e0b597804361223c401580800b99752e5480a208002cf00dfa8806c0800dfd09a070813608017e11d1c2480020801d7b00da60801c0572e8004251012c001a069c5000120803aeb04a15c801c0283d40036ca07b8004a08003d7472d9c80164bf528000204877c0034061dac000e080204d021d60800608008413690c480280801b650010bc82d603ec8805f408007730a46d0802604c55c000cc17b1c00062d334000221e03e4006e607c60007c080064700cb588024,
  0x59c56800e60801093051eb4800a18000059301c8803610437c0024657bc400ae08025ab002fb88018038a78004a0a3814002e0455b80066086f4fd00003c803e080030503fc80812008000350800083957a4101ea08000e902835c81025dbc2800782330b8003e120764002a0800293007208800a08007734636148096080835700df688012365934000808009233c6bb4801e08b73b50000588016080303b0a4d6c800e0801d53036130804e0800f9553b2dc804c08028210118bc827203ac1800460804d6500197480449ae1e40024080047f00ca4c808e352aa000fe92560c013605c178005011c78801cc080006708000e521bb8102ba540694001c2edb1400480ca734001e0805dc10050b8801e08004bd005b14801a104f48006425e030000e0800edb66fbbc802808001bb188e8c8014198004000a0802d6503316882f6026c8c021c0c41e40070,
  0x80013d3679f88002080110b446a74807810d63c004e0801f99000908800608872290000f48024080022318f614803008000fb08001fd024db5001608000b5080037106394900a4083a1950000e080043680e800c00444a8008c080008b08000c538f181001eb7154c0202080089b2b2e4082de0811401000ea48078080555100875c825204b29000c008043eb00cef080ea080052901de24801016ec6c00123a7e080042081da6d00009c800c080036d01dc7c8068082d79300028c80100afe9c00841cc67400740811f8900032c806403abfc002a04e840004e02cd0c003235b040010608002d708003290232bd0030410afc00660313f8000e0cbef400e4080095901c2f4811a029cb002fe080035907c77c80800b567c00d80cd264004c2d738c002a08007139781388030080015102e338803e080158f0bf0848034080003d170e2c807408000490e92b4802208002aba271b8817606cc1c0052,
  0x8024af00dd18801608000e506a4ac806c08005030052bc8026b4d0d8000c08013eb1ee150800c080385f00ab3880580882201000168803608985c00600804205000564801e080004908003b30dd221000e2c1074001e08338690007488078080444b02016881aa08001a50a0f64812c22919c001c05ab1c00064a58d8003803315800b208153e5000e1c80420801eef0319b0805a0800aab07569c8026098e987000010803a08016af2154e4823a3f469802100801813049c0881c80800b57001c38808c422960000a08059f50175ec80180800b7b003d44805a0807b01006c188024080175d004620800e1d7a0c001805ef84001e0a6c78001e0802773017254822e0802c39000a00833c85cfd800d208008dd01c384802810071c00020803001000910801608181670000fc801208001673413408044080325d0006f8802808098c30011b881800805ea5003c488132080017f11d3cc80425d6480004273a49c0012,
  0x5b86200006a21edc0028080db1d00687c8060080052700396c806eca983800a23f6304014a098c50004c0a2438006003d6c8003003e35800028ae90c006a08000e909f9c0809e14d4b400400550ec021c0800185080031300fa45010a0247a801ea072e0401b2074c00004e08122ad001414801208011f536b74080101d56e0002c080312709285880345eae200030080037101aa0080c208027d10902d480ee0808acb000d208014080142f0e17a88076080100305859c809c5d3834008c4eff8c00ba0800d2b00737880460802185001cd4800e080026b6c9d608010080023301b3008210c43f20018c080469d002448822a03550401c20807489001c9080160808ac100065480ae06a0f8003c0801b410017108006bd081c00a8571824004a0800dcd04120080640800c91001728801a08002410a797480100d797c004407acfc0012,
  0x80038f45cbcc84080261ec044408858cd00002c81503848440016080002f08000670fb04100181d35b0001e0803c6b00222c801e081fbd30000a8801a07ecd400120800ffb003140802abd4b4c000a5fe218007808011d1002148804e08000ad021c6c800608006f72eb540805a08006a101d28c80560800c41013f60800c0198f8000c08002bd00bed080041070880006080010100e87480180800883006f0c800e080c365000d10809c01b2c8009a081b9d700015c800808004e1083dec80ac857f94002a637e1800ea3de87c000c080017b08004bd01557d00906f366c006c0801ab10096fc80420800c6101ecc0816808002695ccc10805608103cd000824811e331f08035a0801efd00318c800e86a518001c080002508000593f2a0100367d37fc0036080046902b218821c08002f508004a900c09101f808027a7008d00802601c55c001e01a068003c0800cb9062c0080120815a990025fc800618bd100018,
  0x9cc070060c080153d02bad8800617b0b4000a0865fed000048804a0800da304de6c8072080b6090051808028229dd000263c1ff4003a08045770003f080660802bcd035cdc801e080025110a298801431eac000285a86100002471b8c002808001c91cac3480080d6f2400b423ca9400160804327000a3880120800065181dac809001c014004408773390000d48066080c88f0002e0801c82a268076808001bb02dc18800202443c000a83694000b60801e9500695c804c08002c5016af4804808020ab00783c802a374a180030081104d000708806233f49c001e080010d03569880042705d0005c0806b590112a88006080c9eb007ea4802808004a90fc8dc800c0ea48c00060800e4b0124c880960b8cbc000208004938c0b18800c34afb00028332460003208ed44004e54c860008a0803be1000724801e080214f001490802802cb80006e,
  0x801997001990803a080037700a1f480200685ac002403ef2400340829083000834803c064bcc000c0ce58c00260b4b90003c0808717000b188004143d30000e23074c003408020c30155f4806208013c3001138809c2f4410009608017c9010c4c800447f10c001a0401d8001008989d7000078806c17be3000485bfc2000c804849004b00802eb700aeb0808a080363b0044cc8294d5fecc0144155d44013262de68002e09518400062bfb60004802f550002a080191b10236c801250a6d80002081032b004afc803c08029ed007fb4800a0803f5f00376880120800f6b53d96c807e466b4800020460b40016b3bbd8000c080021d0068a080320882f400a608031db022470800808f0e0000a0865d9d0000fc800c02c934004808002f5004c7480d41ba93400d61d4450002a08024c50006cc82c6,
  0xdc638000608002d70e121c809842018400f6084488d00016080701e16800012080145900ab9c803c0801a2d06e69480d23a3740002c080d0c1000e9880060803dab012e0c83ae080264b004d80800a08001c100c6fc80140e522c000c3916dc000a0803c2900a69880660802c9301d10c80ea080179f1aa6d8802c05d76000c422cde8000c0cbe80008a3f9054004a054118008a080026501d6b48246080202d00140880520ca4dc003208002690141708094a574e800600802d070007c8805c08001f300bd1080124b2a5c00240427b4005e01e6d800180586c80012080123701584c803c02c04c00960294f0008a08019790011c48032080014b080080500ba89002436c4d00006080058f250e2c80280f06cc004a08000ad18f1c08028080a0e500ea30800e5c030c000c0460dc0322100004308000950fbb690588080085f0075d8800e41f8dc001e,
  0x800df3048a1c80040801a7d00870c812c092fc4005a0cdb0000443d346801540802db501f89080080820e19000dc0803002776000400362a00012b3ce8c000c0c711c006692ab28000808199ff000548803a09879c00ae08006d9002c5881340800b7b03e590829a08f07ab00001c809c33230c002e08006c50054d8806c230430006621f2dc003201cfc000642d4038008c0cc2e0004602853c00540810a6f0003cc81be0b79d0006408001e7135b28802a09bee5100000c80320a7150000a08028610126e4804e0800305834000802004454000a801dfb000ee080b9030005f480ec9f4ff40040140664004a2caff8000610dbfc00704e71f4003c0813115000dd480784946ac023c08002510f49cc81421e8bc8006008000ad2a7d58807a2ad90c0012881a8000280801aff011c108054,
  0x8254930007c4801e3605a8000a08171e5000114803e080194520cc18819cc270c004b005a4e0001a1d558c007e080a3e70004308030080d8e90001f0801608001af2cab3480380800377035d048022080e545000ab0808c08202fd00008880060803a5100305c805e080033b0045f0808601b50c0028080345700057c80d808029a1005e14806825544c00340259a400300803eef000eac8002080cb030002f88054a0e6400042080032b74e76c8130080554f00a83c8164411a54003008aec5300005c80400307a40032080006d129970805a080d5970048a4803006cc8c000403e9c4001208052db0029d0807e09b2f1b00000c80c208008e9228d108258080e8010010a082be083de350002cc807805165c001c199e6c002a0b0e3800420806ffd0033cc804e08001f700e65880722ccf1c004408003c70278bc801c0891333000054803c080159b01ffbc801a08001af08004fd008889008808031450047b880aa,
  0x8004fd049a4c827c27ecdc005a081c96d0004b08020870170002a080130703c50c801c080275303216c80123256e0000e080151100130c8012084ecbb0001a0803c08003590764d88058080006b9e1ee880a2080095f00f00c80620802519005870802aae9b8c00ee08000292e680080441c55d8001812d288021c0800d8d02da30822808000c5016f408022457adc000c08000f1080067f0129e500a21a11e000560805713002b1c8022080050b156ab08056031ec4002823f37c010413c2c400ba0767a803602ab91800ac080055d015360801e082f3630000b4801227594000180900c0100003080140800cbb0668088006022fb4001e08005d501c06080280f1050007e05ddec004e08002e708005770088f900300801a110026e8806c05a180005c050758001c08d570003c03613801744e813000c66e31e4005401e15c01a60661900036,
  0x67e510006040c1d0001e80f0ac0030080003b664b0c805a08004e10b47e0800e0933ec00420bd50000161febf40030443f94008415e85c010802015400e6027b9000240824c4f0001b8801c39b79000ae09e051100000c80d4085838700020c81ae080271707a4f08056207d94001e0801079006dd8801c5687d000aa0806d4f00140c809008000f11a710c80a00805f57000624807434f9dc00e808007bb071b7481b8080e8690001cc80229cbbb0006e0339ec005e08002b317e12880860803e2900182c800c08124bd002ad4800408001f7007164809c0b280c0060080055104a2a4803609a4280018080035b037908802c0eb6c0002a09cf14012008108b3003e8c80c443ca94038a080094300a710802c6c7df8002a1390fc0036021fb8005e0314c4002003f46c002a02af28006004d5780196,
  0x41936c001801ed54003a03d2f00032080114702852c805a0805fbd000928808a0800a3d01555480040518f400363c19b000ae269f34002a318f60040a7d60bc001008017cb001e548054080a397002f4c805a0802cb7000810808408066e3003228804408003d700e0008006082122900007480ba1d3a8000b20a794c00680c80973000004801e080e243004f30800c080024b080038f012c89026803f9a8006e08001af0646f4800a083f4f9000168804aaf3e14006408013f3003bf480cc08005d5002cdc81220800dfd2c11008226080013302e74c8024869cac006e590bd000a6b11494002a080045d0062d080240801499001218802c15c8f0003c08013eb00d328812c080095903d58080345b95180012080152900d1948038184e6400660be70800360804be9007e74818401eb3400d408fc91100004c80a899ec3c0246080539f00254081f28239240016,
  0x8005bf0bd6c8800a0ba75c000203e500004c0805a290042d8800e0806e9500ea8c801605142000a8080181302cfd0800808003b900ab40800c080078d20bbf8809c080e23d0020508060aa215002ee24b5cc01f208019c70c74508034080a2310013f880382b6b2800de0800e5d00d21c803abaa51800b4080006d572880801e05571c0008084d67700025c8006080395b00d8f8800a08001c1080044500b635002404383c00360cd4a0002403a908004e080032b08003f500984d00660800ffd0dd6d08054081f183000138801208009d9003eac80140511dc0078080043f030484800a14d6480042363dd40024080817f0069fc800608018070058208012213e1c0042b93118006c2faa20002a35319c001e08040670006f080b403d00800b00800b15015dd881900800059080021d14485900d408003fd00ac408124080177709b4a881bc08011d139f4808092080685d003f04800a3e2248001a,
  0xd24498013803c08800640800f070045308024080116302fc28800203b54c003008435730002b4806a07fd100120080205f001470804e080316101faf4800e08010bb025958806c089671f000040801e10217c003a08000bf03831080120a8dd8300000c80320a5dbf300000880060806511002f54801008003f13cba54813e08000c7080046902dde10048088b84f0000f0817608000499f7ffc800613cf180346388fbc03482242d400780806965002e14802c08ae40900001c807e080015101ba18803408009e36abf30801878eee0006e08004bd9b969c80540806db7000e0c800c080564b00125c80dc080269b0006cc80366f01e00014d9b0680036080ce4700055c800c08000ad0583f4808a0aade00034080002908000e5092569005c080007f0f74c0802a064e7c00060800239116de080166666e4014c7c6804011806bb1401140802a25002454802608013ed0057888070285d9800c808000652adca88078,
  0x8000c508002e302c051000a0808b2100939c807a029b5800280828363000bb8800e0807ead0010b4804c08406bd00003c80360800ab56ed108802c11498000282223f00020180fb0003aa8f6cc004a081c8df001628806c080a22f0055f08016025ac4001e0c54d8006008023f900d3f8801a068324000409e8d1f00000c8002080118d0034a8802a0516ac0114623abc0036051c40007001ae20003208012df005c7481120801ac901dd188002b20214008a06adc000ac2b38d800cc087a8f100009080860c850c00240808e7900c374801208000a708000c5029769002a03dd3c0022080050b0036c08014332788000c0800107015e0080300800025142de0801808157450009d0800c08001990258e8802e080069d006504802a08006d9003018804408002e70051e08034099bc3700001880320818eab0002d4815c03d70c02e208000b5064cd8814e0805f470012cc809c08054a900b814821e,
  0x802c0f000ad083fa04c17c00aa03a918005a0284b401de569898000e4e211c000608005dbb4aaf08034051a98000608013bb01d1e4800c080008912816c80368f749800360802b6d0062c480066be50000600803e3304614081047ee1b8001c0802a9d00060080060815bff000c0c801aa30ac000120801093035eac80240801b83000b44804212b0b0003a08060df0004a482b2078af805a60cbed400260801105003820800cd2f7d8001e080485b00061c801c08032a7001524801e080370700af6880500260c8003a083030d0000b4804a10c6d0001211d854003008199370000dc80180e19040028044d0c0042413b3800624be21c00280a1715f00000c80020801b25001e50803606a4d4001c08002390a2744800808023dd000bcc80220808bd501129880bc02e5a0003c0804f870002d882a4080365301c56086600c6de00008,
  0x80440b001f1080062c752c0012beb1a000240815647000158806008000a701f2e880180246e8006a23436c00144d2de4001c0800f4f001a1c801a17eb8000420813cbb00058c803c0808b090003ac803a7924b000b4cc87a8000208007f70484f4809a9ff45000143afbe8003a0802b1302cae4806e0e57f8007808013670076d8810c08020b1097590804a080911300095c81026f47c8053206e04c026c08003a91669b480340a347c001807710c00380c8704005a080114705b160801c08020ed00097880120929dc000c080a475003f54800c059b5c000e080055700627880400263e8001416f0f0003a080004309bc1c80182d2b2c001e03201000140801ddb0f051880404d98c800e0038ed8008a22d1d400c608000977b237880460800de704e8ac800c100008b1a9f64800e08020fb000db880820801849006f3c828a,
  0x800b7b52cddc800603496800aec7f37401dc08000e927840481b0170e64001083df0c003e080b5d50001b8805e08000b316c5cc80504d749400120800a614304c8804c08008efc8f880802a093d14006c0800101080023300fe3500360830b210000a880ba72387c00060738180030080063d00a3088044239d8000286209d0000208039950099748034093907300000c800e0e7a28002e08000296ed4a4803c080139d2829fc80f604dc880068b363d800220806253007b24802402670c0026563fc00006025b44004caff65c00062c8350005a1d1a8c003c08017bf0a493480020803ca700ea20804e081f37b00017c8022080040904938082660813b890008a4800a08004eb09fae0804806c75000540783d800f608006fd0051cc82640802239004f4484260804369000888801a080217d010504803c0800fb3011e5480040800067080065b038ab5000e053c380024,
  0x9740801560a812400a8080236b000734800a750888001e080ce4d000cb480560504e00076080534703632480782ae064000623bae8003802c82800040801297002ac0800c080e9d7000348801e046f14002a0800c0708a948805c080f65b00242080ae04d79400880800043080006d05b2b5028408122e7000b2480fc09f953b00001482b60814d530001388008398e58000aac08fc0006070278000c08004fd11bd4080840809aeb000be880320800de7004a0c804808008271fe41c804202e040031608012b901cc8c8080080048b00ccf4801801e404001e080b40d00087880280803c6b000978807808068bd00268880aa6b7cdc001c0818efb000d5c803010d364000208146a500048880280804aed01fe7881440801c09008a60804e01e5f4005a095ab5900003081be235ef4029a080108702ac20801cdb67380032046c04003c08004cd0056b48030080609d0020bc807c,
  0x818ebd000530822e080067f0982c4807008002230178bc81881861640022080031d0963608018032df00008022ba0003016cac0003401bdc80018080385f00346880600835fe700007880140800047080010d04e5c1037e03144401ea080102b000e70800e02776c000403eafc00060800337116040801401aa98007c08001af01a16080d202d81c0092019e98012c08006c500f98080fc173068014e8c952c000e0800407015550806608036bb03767c800a082888f00087080780800fbb0258008008080167500397080040802065001038807831a7a8002634a06c004601d2e0006e081f5d9001004808e0c71b800c808009a9017078810c08110e100438080e60776b4019e0819b8f00038882e808004cd79a818800408002832e1520802a197c640072080397d001fc880ba2e03d4009c019b540008080025701e61c80222be348003c081f2dd00057080ec,
  0x7cea7c014802ff1c01200802dd302055c803c080228507980c803e206a70007808b38db0000a080f408028db003ac8801e0f0c0c00540800b3f00264c800208005150e551080160804fa50361ec80bc08009ad0191cc81d40806c3500037c822236878000f602c68c004e0884e6f0000388010c711780024059970001e08002812ecb24800e084b29f0003c88006080a8fd002b84801608030b9026a00800c08003b91909f88014a0354000d20831f7b0004948028080020b080041901d58d008c08028bd00b68c812a19692000aa05ecc4017a8e8a7800520733a4009c086b4c5000024812e0800a630038e080fa43bf84001e094110002a088cf1b00005481ec4d3c4c025e080002b0bdd08803e108dcc000c080619300028c80240807e6b0018ec804004395c0060100007124b79c800208dc0800060753ec006016f22c0012080637100074880966ec75c010e,
  0x80016f08002ef0548b900260803ea10033bc80e239ff78014c08005170f0c80804e8689640006086e0830000f8806a0568740014a37e4c0016080040708004eb008fd1004e1e68c400b608000134864b8808a0817f40118a0781400b40800e5d05f67c82420824995000188802e042b040018450e64000682ad6000080813f070004d08028653b8001380b34f00012ae46a4001a08002e300e288806034e6c800540801349027f5080482015c00130081fadd0002a0801e08000d3039b94833e080020b142bb8812a2482140038088257f0000d48004080690d0010148050083b8b10004ac803c022aa400280800397090e4c8074080789500f47c80900802d4d001c94806a0802fab0852d880600805dc70011288044080055d00455081541e9c480056080ab73005354800a080107901282880380b581ff000008800408001af0104108036081bc43000594802638c4f800ac0803c8501f02080e6,
  0x4923c0030080037124f7a4805c092352d000014800c08141370013dc80424d2fe800060803517001e7480600801051004c7c8034a38684000608008ad433e488038049cb80022080a039000dbc800e08018c11938e881020803f0b0136dc809a0ef19005a8080089f003f8080e408018b30afe3880720801139004a8c8114872abc0046b63fa0000e13aa1400403a8024000ed53968000c54223000b208016250ae60c8014080328d03d91c8058c4631400120210f00066080bc5d00021c80321956400016161d6c003c080b5e700426c805a2441e8003c0809c4d0004508084080228700a6c8801a02d97400666689c80006080a26b00085480669056f001ba0803edb0025a480d40801d7502ba1481c008002a12dd40480320800907043c90800a05136c00243d18d4000c481b9c005422e45c011c0800b1b00187c82020685980048,
  0x852f63000098801e082bb1d0000d4805a080d9810026c8810e6046ac031e1838b003a008000e5080011b1aadb1006e027c7c010c0a116c900000c800c190e9c002608010b100690880de34786c0022223a880024348e100030080368b003e70802c08044c901e5f88030242e58007208002d74e00c4806a01c5c0001808d7b0001802af6000245f131800d80800083398208805408147310000c0800e0b7b48d000004801007b84c002cb3c984000c4b29cc001208019ed0016f08096b4f18400366af3e801c01cbb2800fe080397d0113bc82680349a40458047e9c001208015d700570880a2023624001c27f63c004e08033c100b82080740c1268001808c4c800045215800038080026508007e10067d1000a085e2cb00027c803c0802135015174802a0800c415273d080ea0800089080008b034c2d00a83a97dc00aa08001bb5861188076,
  0x800025080004313ec0100a40803e29027bf8809408098a7000210805c08001a30c78b880d01954f80134153830017a379f0403060800a130019708034080346300532880e408019b506822080380800f59008e108036196744001c08001393422f4803634746000320bb108f000004800401efcc00e0080002b0b3c7480a08a015c0066081881b00139880060803401009ccc80183328ec0014087565500003480a6215a48003608008cb0913748042080009715664880800801a69008e788132080025934cd74823e08e6c803f82d8f68004c03eee0007208015c10b1384800823c63c003c0802da1002d3480dc01fadc003e08008ad0061c0802282248c00420804e91037d28801e0fc9b400080243ac003408018a700bb8c8026078a5800580ff07800180821857000198803c214e6000f60800fad365d6c800c0aa9adf00000c80621537b8008223a5dc000e,
  0x2725b0000608013c30ff41480720800043079140809810af900058b350e0005008004b1003440814e029b2c003e08002f9172e288100080411500043880860800c61002f2483e2a89f7802728cb27c006c0623e4005235e938001e2368bc00083eb5f4003c677f6c001608016130021a880085c0c0800a00801183002688804808005bf02da688012084a6a70003cc800c026b1400267858a000060803b5f039a4c8040aac4240074080027700ec14800402d3540014025964003a34d20800720aeffc011c0866e750000f48168080e27900027481a85a28bc0146081adef00034081442c2d18002a0974fc00280807b9b0002ac80bc07b56c000c0805f6300055c810008000bfbabc4c802667886800340800175177690803c3d9668001808010af0031c88080080022d080037301370900100819d870001f880180813c5d0001c8806c,
  0x8003cb01fae0804e37807c01621cd0c000640800f59001cf88062080548f000adc80d0b4ac8c004a097d0001ae01e62405f00851e40042069c4000280803a310024f0803c0826a97000198802008ca55500002880160803623063b048002081f111000518804601f95c001803540c002408003f124a65c8060080015d00a71c8026080c4870020988022081e4c1000234807a08001f307da4080f60aace40078081895f00010480465a6888006c0801a7b00b280802a0a9b3c013804d67c002a023148006877ea780024033e900088659dc000aa08109c900044c800a08e2349000078801201e48c002a2b16a0005408067cd000b5881be03f67401ae566760005a080144d02a9cc831e0833fe900027080668c328c0008080017b0b92dc8036306878003c033050000c0807ced0004288006080049d054f4c801208030fb02bd9880dc,
  0x801b9d013bf0801e60a19400207e53b40034080247f00b46c80360800a7f124b60803808004eb36e350804e08024af002c3c805a08000d30800755015aa1002e0a101c002a080686b006f90802a08013df00492c80143dc4cc00c00801d9f00586c80360802a01015b988052080010100efc4801e082e2710003488020cb70f8007608016d300210c80ae0301e0007210488c001809df8c00aa0939c8004e080546d0006f4805401eaf4000a0800251080033502112100440806295004bf880d0098b98055204b894021c08b2a9f000054801a0645380028045a080032c11c740036080844f00fdd8801e394f6c002401eb240064080009d32e62c80ec08007133ea0ec800408089230046ec80240801e890034a4803c0800107080011500e21500560800a31005c30802a0eb6ac006008008e900514480540cd15c00100481a4002408043eb0004d4800e080035900e05080241813580024,
  0x801fe70231c0800c0ae108001475af0000b2452d3c0060080178d05e38c800e08096d30005c08052081c04500180c812c0803aa502751c80122354a0001a46d29c006405bf7402ca085ffdd00003080da03d48c000a08000c7084fa8801ebcf19c035c08001b70101448016449c28003e046934006c0811c1d000754805808086c5001e3c801e08002c5007698805c080006d080061704ad71401c39e56800f204b814000608089510078088006080098f002654802405e4fc004e548498000a0871cdb0000548018aa6814000608022db01513880a40800a975ada8080283c10b0008c08002590255e88006a2d1fc00100802f7d005394800e0801a2113e49080100806647001290800e080065309c754802e07d718001402a05000d00bd3f001dc080013d01dd8881aa08093ef00214c8432080cf0b006500801e0810b250001ac800a020bb0002a0c0abc0096,
  0xd4264002e080457d026f7081d008037f3045d1080b4094bbd7000038840e0800c4100b17c803a2e08d8000e080052904918480ea0800655002f788052080a31f00030c802c080cd510004b480100818f490000b480180e24c400b4053844000e34d6f80006041c5c008a8372f8001c2c6640001e080df13005334804a0800833008f308022080036d0f2f64800e72dbd0008e76be7c006c09408c0006180000d75ec10801ed52e2c000c6104f4004808003fd0095ac804ea3e7b000120801d991ba1dc80ea08d274f00004880200800d4f00b00880c40800493063e70802a08011f500447c80804aade401c002e41c01a608004556138708118080027703de00802a077e7400120800e570515b880d408d43b7000020801c08002dd0800551011c89004ad5331400ba0537a00186038eb40084029aec00120800337023578806c01b470018cacea78001c,
  0x5225b0009408099bf0007c88038254ee8016604131c018e0854d2d0000508016080075505c82c804804e84c000e08011ab020e48802e080055d005cf48090080004903bab4805a250818006608002a1015e6480a46cdd8c001e0801327007e08808a06282400a6080013700d15880ba080063d00f2f480260803923001538803c09410000480eb81000a8080008b0278e0800a080044f0037d4804408000b308003f5028295003c0804c1503823482fa0808fb3000328835a081efc100008c8048080007108000831003650028184cec004208009fd002400800261e73400400817357000714801808003734410b48078080014b08006fd016fed0006083cd000600803b5f031a108002047e34002404fb1c00caa4943000e004e01001660800ce50a91c480a207f56000a42d81f8002208108110003cc801a08004ff0ae760802808016eb00e250801a28504c009a130de800720804ac302337c805c,
  0xd1a90026c5536e8000408032e9000bd080420803ec50076bc802608000e508001910f01c1006c0805a9d018f88800a0be44c00020800de5004750800a01fe54006208049190032c882320806a3d015d8c82ea080277f006d408100642cc00008080005902b810802a741afc0036020fb000060804aef0191ec8036080021d03f5f8806013ddb80004080366d0066f0801e080025100d5b480a203def0003e9e7e5c0046196f38002a0800409022224801a96cda002380800e2f0031508014080653900047881969369b400da0800047080045505a299002a084cbc000405e134000c080711500120c801e093be800200a13fd90000088030027358002808091c9000618807a0802a8b000d2481ccda3a8402e21043e801982769a8000e08005b300f38c80100805c29029dfc800c0800f5b076584800e01b11800d00b42e80014127cf0000c375ba80024,
  0x332c40012080012508003b90263d1406c08008530057a88020374e780030080059f025d788036080625300d954809a0800c6101c0388018dc024800144ab420003a082d059000744802cc734e4001c02958c0030080014b07fbfc80360801a3f035af0803c066168006208005cb52eee48034080142f06b9348042080024b007008800c0800097476e50801a250354002e08095170018c080068b02540020b4db44002e08ec50f000018800605d81c009c08001010e28248096080003d10dbc8821e3c177401d89d9314001a9e784801600800101027288806e0ee59401020b3ee8035a08068630003f480b8057654000c08206f3000c5480141cbbec000ab5d6d0004e09f7ced00000c801408011c500214c801c2c23ec0044cab67c005a080033708005810050a9000c0801f4b00cda0802a0804dfb002e0c801c0800c2f862a7c80300791f4007e080077921a66881a4,
  0x80112d3a0344806214a340000c08027e30d35e881780814521000438801e01c4940048080492b00039c803e0803095000b30805a08268ed0008cc80e2080006d08001c1070ff90054080059f014c10805a067e84001229d048000210ddac003c027c44016e08008e9493d6083d604f4f4005c0805b19000284800a080041b0485b880500d4fd8000a0942e40056080a52b005a28800c08279cb0003b0803a08002ab03cc6c80500801eef06a0f4805e114de0007e080aee50013748048080727f00753c801a038320007008013eb05f64080c60800313012c9c800608037ab009c78801808000d30619388098080ca9f0003e88064031380001e080ace700a44c8158080184d1ee8fc80240800b517e764c806c0814b5b000214800a080013d0163e0801e08011590b256c807e08003370886c880bc4761b004200803335007ff08192080066500404c80040801a7b004ecc801e019e78005408001c101212080d408022e5000e388022,
  0x8022a30b0728801e0800805009c4c803c0800955019d7480460865c35000108805010f89800109c5628002c1959200016080de6100030c801e3ce538040a0808c5d0002cc80ae06855800340800047080006b2fefe100360800101030bdc807808000e92975f4801a81dd50001c080059909b32880e608029030014bc808208007c9354d6880740802b690027e0800a0800017080028d0c5acd0092080267b0011a8801c08f99dd000030800c080010f08001e70ba799006e080ea4d0042f48054080092b001a0c804208093dd007490801cdb2508002a06435c000808045af000fd483aec3755800821809fc00aa241e40001c080015d063528802009349510000288028069ac8006e03be84002808000950800107019885000c080047f0944dc80300821137000a14808608011a5001c2880cc65ae3003180802f4106158080ea081e9d70006bc8006080545f0276a0801605187c002a08002bd0c0960807e02e5cc0084046584000c,
  0x808281001b9480460802eb1075a808012080e63f006d5c8054080d2e90002dc807e080005367e2e8802409401430000308024752e98005a0d3a7c011a0800347671640800208010b10a13d4801008008a5085e6c80120847b61000288800c0ce9a0008c08000bf08002cf02573900520829da3000264804e08001bb11fc88801e08035a100102c804808015050a550480420c38b8003e080179b00850c815408002e30bf34c80125d8a30000e080028700b924801c093f67f00003c80021a9f18003c077020000a902e5c01380803c85024b34833c0826f0f00009c82e208058ab000d20800e10000a32b8e748096080044f04ea88805a080038b0114ec801208106c9003a40806a080038f0a488c806808c13150000a4805a088214b000088804e08006df005a8c801c096804d00000c800608c79e5000018800e04bea4004c0800b03a36bfc800808090b9007f248012acfee000280368d000200a0f70004e22cd74009a1ca9400284,
  0x80166f021a5c80201957cc01b402d054001e0801105004fe0800e0228ec000a08192bb000150803e080036d0800449007d6d002e08000c50800125068719006684f0cc006ccb67540122051ef0010e2d69dc055c0802d89001a1c800608004493ebcb0801e029c94007e08444590001388006086897100003c8078080033d080047f008125000213f23800285064d8000c0d75b0000e08017ff00593c802a08012d10788c080660801997018494804608028d504d0b880846d2d2000e008005f31bc4a080ae2ff8240046085655d0002288150adfd4800d4096f500018021740001008004433ba7e080080754300004687258002408003d73d7040800e08001a503edbc80ba0801b4f057bf0809008407f300013080283cabc0002408002b30a7fe882360636c400120802e97001c5883cc8f5a5001c808001f701d9c0800a080253d001824804446ec94000a0800c0787e8b08002,
  0x800b1b5a896c825c082c4230000548014080ba250025b485aa08064f90007e08014032fa80004324ed000500dcb70000ab3cc7c00320800649c56248800a07e294006835bdfc00068c6b18007808009a97a2018802803a6c800386d2908003a08009f704065c8032080042d0057a08052080e753000864803026f154001e080035b22a760801a08725930000ac80483b0f2400466ac6b0010469c9b800400377e8006e0800c9500136c8010080006d0dab74806608058f1014e8080a80a8390010408149e1002008803a0802a8901b0cc82de05d60800822ec56c022402b1ec00360805e690013c080427b271c00180801acf00190480c41e576c0026082221900023880a0340d58005c08001bb0413c0809003722000048d091800d809965cb000018802401b8a0000c08133f70022088032080009d0800101025b8d008245d0e0004e,
  0x4e0d800ba80520c003601d898000c048450007e3835ec00120800115042a5080140801169026dc880160846fc006208007c30117f88070051e28003008009ad00982880060af92c008a08412e70001f8802a080141b1902b480120800125080016700de0100089bf23000940c7bd800600e4bb80050080037300e9688072081f7c9000ddc8070080089f003f8482660800853435938803604c5740016024540003606f1d400720802cef0065d0802a5d2154002a31e678001a08091610003ec800c0702c40018080df9900013c806a08145f30028c8804ecb02bc0140091f4c0048081c73300008c80282daa64000c08004190af1ac804e080023b00769880321818d4003a0801a2d0815d0800627860400240802b33000b7c80205b9fe4000c0c7d2c00240811b310008fc803a0800841373d2880560acdfc010008019ed019dac8104,
  0x5d03a8003c08177b30007e0804209bd0f700000c809c4c9bcc003e36cf38001608002ef0132b480725883a8000e0803703011e3c802ed5c060002a167844003605c2e0000e2b81b400244827bc0024119b6c00520801ec7036c30811409a3fe1000018828a02376400160800de7038838803604f44c00240801d87025ecc8080925ccc000c09f644b000014801e5754e000a809dbdd5000010802a0801ca300f104806608002e702731080641266d8014619aa5c0018090154001608076550006c0803808006531a2ed08126080019976c70c819e6f647800280f5ec8005441f850003008001f7503bb0805008047b10171b08058080378d016aa080b6285bcc00f42a711c00744a2004003a08292010004508128080253d0012a080100800101052f8083b00805b490007608046387fcc0044126824001e080391d045e508064,
  0x8010033a43ac805008029470079e480040803ebd000a74802610ea00002a08025f70a13cc804e77b4b00004080006b080021d1510c90030080a423005718805a0810efb00011480b408029e900708c80d20800757003528808008bbc800e408000c508002770252a1001608057ef00675c80181337f40062080011b702d0080820800373252414814008009438792ec81f22dbab8037e080d9eb0057c4801808006adb3cbf480340800e6b00288c802a934dd00024080044577a82880380802419009c088042080047f008fd4802a08337eb0000e0801c08007cd8cbf68807a1e448c00100498e4007e080055715b028803c140e20007808011ef12e6108042080035b0ca7c4800c41b59c000608000b5067f38c12e08039eb00260c80520d5b28002608017e10023b480ca080147500451880241ddde0000e0ba1591000004805a0800397003dd08006080080f00829482163a5e38001e03f08c000a0274f800e60896e4500003483b2,
  0x801813005004808c0c5b4c000c080189d019a74800a095a00006809f490003602bdec02b00802f0500102c84760865e0300003880dc05bec0003e08005d50f313c805e080904300022880200352780018080138708ce28804c8de28000ea073af400140c566fb000004803004693c004e06f6580084080002908003d7056f8100063128fc000a08004b100666080020ee124001c0800dd501a36480562464a800462b4c9400320415b8002203a1ac0018080044f00ce64803008068ff0131dc80140800623016544800c5122ac005a43b7c001d2080326300183c877c2152cc00c41d75040026080040f08007bb003cd1001808000e5034be0802a0800151080017f08153d0010088a34900003c80080800c0703386c8016080321d00e5b0800c0809e8f001368809c08002c548ab6080200b1ee00034087a3800260827df90000dc801208f1fcd00003880060800fd11a644c8004,
  0x1fbfc8003c080017f0101b0801e84eb7c001208020ed0054d0807e131f9c00fa0803b2300f9c080327522dc0010080ea6d004f1480f00803c0d033d4480eac97128000e08073f300a7cc805a672478007e081ebed0008548024124d6c00640803be100063c839802483c000608001eb210bb0801c0802773000a98800cd1556000b4080006d0cded8800209930bd00001c801c08029830c597c804a0804e5f0019d8804c01b99000141af428004e08017f320538480ca0c0828038c080010d00d2e0805e374214004e08018f502302880080801597003bc88022080229100435c80140806779005a1c8006080002f08004630bd6810018083f4ed000590800c0fcb0800120800a49016d6c8006434d98006008027170005a880c45a6540005a0a017c00180806d3f001d04800e08b917900004080180805bc9000c108016080292100ab84804e0802897004c3880800800a21001838801623f19c012c,
  0x807e550035b880062e424400120804429000e288036083739700015c800208000e3164ae88054074c8000a2080009708001bb265f8500c029059c004c15d4040032082a4c10004c0804605681400920e1830008802580000080a69d000040804561000948803c2b569000140199580052520be40024080cbd50007bc8008a87624001608004a92d79e0812602148c003010001cf01175480f208496d900011083760b0acc00620800233168020802e086994100009c8018082c71f000594804888665c00261847d800ca06032402fc0801dc507879c805a080247f001358809c08006fb02d500801c0807f6300c3d88006081267f0005c4803c092d65500000c802c0b9b695000004805e08018c10072308062571214003c1291ac003a0800647003a80807e089f6400080801ba7017204803a0800557014a0082460802a7300053480789ddcc4000c0808261014e148032,
  0xd67e0002a0aac8c00280c963c00440617ec004671572800180802cff001038803c4c0980006c0806f3d004668805a2f26ec003e08552a100005880be09ab63700000c82fc39c694002a0800c310d1150805808021950bb20080180800137c7e030800808df400036080017f08001cf00a715005a7b1520004e0803a63003e8481660801e0111b278809e3a4794030c0800e3b00eaac8132080aa470080808024062908003a080703300036c803c08002c504350c801e080146f22fd7080361b86ac008403c75c0038080195b0018ec803408002e3bd624c803c021894003c0372cc00b41742f400c6d8f7200008c6847000c4080056500ab4880a401df0000725da10c004c08017e10103d480de08007db0aaf28800c0802eeb0ac590806208289cf00071c8048082e03900052c808a163ac8032e075a8c041008013f30037548046376740003c,
  0x818af9000dac80b408002e70448cc80540627bc002808005a70035648030080561500036c806c6e6c34006e080045d0098a882500800aed0db1088014194e30003008002ab4f033080a2080020b04819c80ac1219ec003c080b8c1001a948014085e20100010c804c35a174008c0800199011a1c807c080ac8b0001d480cc08013c300d134812e0802c870a9a38800c049240006a28b894008c067ea400280eeb54002058163c003c03983c003008f0f6500002c805e080166d03f6f080e417d97800e4082bd5d000c6080e6080141b008cec803c2078cc053e080635f000d208002da4c04006408006530126cc80920938900024bff768005a08013eb0a06c48078026bfc006405df3c001208002a501e198802608364c300058c8016080010101c0e0801a08013490d456480060800df3001120802278f3240138258c6c00260c17e000b8071d300008,
  0x800283006858804a0218740048034724005a20b84001da0801b311bc5a48144172f94032408000c109eb1c822e5901a0005202e7dc003e03bcc00036080377f0019048022080004f08001f30e63d10012081e5470004ec800c0802ba3011a5480120804021027150800e6d297c002407c9ac005e08019db1d0430809008013af017c70802a0c6f0c0032080115f0ec6a8800a080025700cd14805408012733e733c805a08104bd0008b88042080079d2d2364803216e860000402047800060800ae799d284806c094a5b1000024800c08005db00468c801e08001b18b9020818608000d3017afc80f80800eef0452bc817eaac418001206e34c001e08003e50044b8800e23ad1c0114041164039a08006410f4dd0806c1130b8001e0806b3900081c806e08033b9004d2080d608008f900270c800609ad88001a4be8f400180800b470042d4809a2fbf500038081505f0009a0802a,
  0xbc58c0003e7fc1140018080055107d68481ea4eb34000f80803ba5031ed08256080edf50003fc82a033e25c01340802e970028dc80040800a6f2d69e480540807771001ac4803c4000003bbe0b4800ebc001800960838dad000044804608002dd044100804810d9d0006208034d300174480a806287c000c0800abd004174804608bac3d00001880120b8254004a02330000180802669002a10800c0800da31b5d28801601fb24000602b080005c01a01800b808001f300925880562d6cd40258593b8401f80800ac10238dc832e08001df00ec7080e05e1ed0002e08034970751748006080163919b858801e3517ec003c081fff700080480da08012cd00112080240d50f8000408178e7000270803cb5ad18001228b144001808000c5080017f0e297500a84e04a4002a028860002c03b48800fa08001cf0800269007efd007229a150000808caa00004,
  0x6031cc0382080569b000c30804e080074f00fbac803e080293f0031d88030c897f8000408005770144908002080152900ac3c801024705c003209f128002a080351700158c801c07461c00f806355c002e0804fbb023310802c145c4800a208003f102d244809608017e9000ed88318080546d017cd88010113748003c025560000eb1d0340034080028718c90c81044c0e9400d6164f58001808026270941e880ba08008416a6014801a091b6c700001080608e2a1000c008000972b6550812008005e70545b082a6b1f8e400222f7900000c20b8d8000e081999100028c80040ec064002a080078d005d3080140802ecd0154d880940800305888d208042450edc001e08002570800283007921002c080963d0006c8800aae176400060802ac50089e8803201aaec00400819eb300153c805c021284000402d68400a2080003b03cf0080840315a8009c,
  0x8001b706d3688092080011500f0948010080121d00207c801e082d917000378800e080f01d00168480660800f0b010c70801c234318000c08000c7080024b023be1006c0b5938004a0800b11118aa4801c080af9f0007bc803e360bc0000615eac4002a23bea000724495cc0046081396700027080a40870c93000038800a08002dd3180b4803808003e505799480be0cecb803f008000bf3e76488204081d1430000c0827608003cb30a5cc80ea08001eb00d680802a08078790006fc80120474a800081dbac80012171aac000c08d8713000014800c807cec00245151a4008409a4b0b000014807833e3d4004008004cf0051fc801a0812b99000190808210386c000e0834e9b000070808a02635c001e04ff40002a081b87500119c8010080059f00648c8026082899d0000808048080010708001b1076cf10072037edc00ba41043800160804ab101f50c80e60800251018760803c08010fd12d858814a,
  0x80403100351c80c83822c4000403d56c001808021a107e8f4800208097370020c080040804bf100790880540800e6b680190800c0800fad5f569880c2080821f0018a480c428205400d20414780198081053d0001f88020289988004c080011b0eb8c081760800a1f00241c807c080064903756c802a03eaa8007a0800dbd003934810008c607300002483c20829875000230800458b558005a319a7c00d80209f400020544a0001e08057070319b48030085445d00017c80120800665043060801e0800d690191fc80062f0bd8001e45bbe40082058ed800549a5db0007818fe40002c4b3e3800bac5bf24007008000ad08003df026afd002a08000b30252c08038080481900059080400232b0004e08083e70006cc800c0821fc1001134847c080185500a5648012275a80002808095b900057080600802273001410809075039001b20264ec01cc0800fd90aed8c801e,
  0x80023b00d580806c0800b1b018038800408015f710fda080800809e810045a0801008003b38db880800608101810016148008080166f0e3354800a080bbdb001b90811a08006c500480c801a0811989001b5880ac457e90005c4d7778001008000bf012a98800c01c920001e080365904926c8030374e5c0014080071319021c80d0080015b015f3c802421de9c00b0083ec3500015480583ff3b401b004185c07580292ac00401b180c001a0800409074fe0801e080444b00922c8012050a400016080040f00ef4c800e064c48001008001c103ed78803e08f1f9700004480240811695001574804c9825fc00c67d4210008c08006b901695880942f1750002a08003d1080059300599500021fa3c800040800167080022d00a8f100240800ae50194e880061e666c00260ad5f0002e08013690045fc80b429f6ac0050c887ec00180802c1701d8ac80342ecf5c0032080aee30002308022,
  0x80006d08001b1290161008a0800871a1b40480688924cc00a60cea900008081a1b9000220811408099e50001e880ea04a9740004080011501041c805006508400100800a7b002034801e080010108002cf01bde1000c0827e95000258805a060f5400480ad3c40032080aa3900016081b0080166d00a400805e08004ff32a684800608001cf00aa58808a080026b2c91cc800c08000c501f9d480b008018b3000974850a1b6fe800280800ce502bcc88014080103f004420801808118db0047f080c416fff800480801d231c4b08801e0805683025284801ed819200002080327b00776c802885499400ae080fd7b0021f080cc080179f0018a88062155fcc000a080008302904080f07a03a0000ed90f6400b208001af035e20803e080138b001a14801e1b12b80018040978000a08de94002a08032f9000e108020085c900016084958f00045c8092080010104970081f808032ed0007f084e671a0ec0162,
  0x3442c80018080629b000fd8801417c770001808000a3080013903ec81000a020c3400620477e8001e08006c5039d3c800436123c0038080332f00341c80120801d0912fb9080700800151775dd0801408008ad03b5888028027588002a35b8cc009ccd7214009808cbcc00ea09ad6800060801565003fac808414c674024a08028750273c0810a08009890059e480880801a9301d754829656af100064b18e98000202db14005812d56c00020800257305650809a30378c00061676d0002c18a468005208112cf000294802608bb24d000038804c02be90001208004fd008fdc80661810e000b40800be9005e08808a0a4bba500000c8074338534003c1733b40054152684004e080058f47cd40816c3f9c78015e0805d3100ed34831e084328f000130819808003470d1740801c0f97f8000612b91c001a03efa80034,
  0x8005273b2fd482b408001a397196c802e08000a30800757015d39000808003711284e8802a04b6a4008408119e7000484800608015910a5890802a094c723000014800c2905dc001e08006ad00c488801008018c121ea48804208001c10094a481700800d3f0bcccc801008021d70020dc800e6bb7480006081d9450005e4808208009fd01651880181449d80014080028d73024081f025a52002f40801ec70010f88218082c5eb000118800c0800a4911077081d2028944006e03fcb000520e34cc00440c7aa4000a0801c4b00a3b0805022d1500070080335f001d10812e08066eb00088c802a03c5c00006c4a2840012c712f0001608000e9031bb4800c0803653000f9c801208625eb000168803c18ef7000140c41080028080023908d5b881d00b8bb8007c08013910146a08032417304013c09d9b4500000c81f202f8e001e20800869041dec837608032b700b8b0802a0801d87000aa4802a,
  0x8ef64500001c803605a7a00016902e14007a0804b590004c0808a02371c000c0837a95000314829e08028610072a880b0840e98002a0801a2f003f3480300b310400780800c9500dcf4800a080003508005cb0b4cc1003c0913897000048802c252f50007613cb6c000c03153c009c0800a8b411d5c816e0805d410098e881a008017231841d88148427a2800ce45ca0c011e0802ecd04d0d0800e081f8cd000184806412f03c001a080efc5000398801c08000b508e020809808024d700bf9080120c72ec006a0ef1480062486c4401ea073020003e468d24019e0a7858001882436801de1db5b4007208016e11f65188014803cf0004204cb44000a0800337007f08802c080004f45190080220800b932a522c80060c51900008080112700a2a0801c064c0800e60813adb000334839a6c67f800840806ddb000420801e08308210003e4806c,
  0x80025708004bd01956100360800cb92feac48204c36abc015c08013572179a48062081170d000f50800403bb0800380801bef0015b8801c080038f026d00801a06bd4c00420800035118168804e0e04a4004208017f50ba5388024112e20054a081dc210008c4801804754400021cc3e80018080cf79000188801208006cd002464800c080be15000254801208094c300389880241196c00070080063d34c1a0807a0855dc002408191890001ac805e974b3800742e0e8000181965b0002a04b304006c027d9c001e0802bf900edb8803a080064712ab24801402581400360807b4f00ffe080100801b2302814080e40866ee90001c880200800049080021d0fd229002a0802ccb00297482081082dc001e0393d8008c080074f256d00802a1e54440010034224005a08000e50a4358800c890c40017008002cf039260801c068b68001a16ba54004c0778440248,
  0xdd7240098080441700035c803410017c0006080011973d478801a081c2890000bc8004081723d00009c801408022b7002444804c08003b3006a74800e5680a000545a28b80010080206301d8988020686b18004e08008db02359c81500818f2f0003c480ae311080001608013eb0065f4803e08002410b3f088042085f8e500005c803c01e544052e4793800234557e88000408017bf0018f080060818d9d00041480067941a8001a08001f700841c803c0800301991024800a746058005a08000e50129e48078080049300846c803cb12e5c005a08000fb00ecb88032080009d0eafc4803a0800f5b03b91080541f6d88002ac9b694006e08003df0a5f6880ee06944400260212f0002a4ea54c00120804735000e38805204695c004808226450000fc803622435800240801387001cb08044043c4801360808ac700222c817401e5f4000e04d888004c,
  0x49552c00b80803491002eec81fa0817b5d0027e0800a13b09c013a08068e10003f880be1b9c9c02c0652234002e02eb000038173cf00006081893d000ab48004082982d000114801e08029a10032408032052eac001c03f5dc004408009f707176480761c9c5001040806dcf01cec880248aae20000a080041b01302c80060801543002940803c1b5aa8004a059b1c00c40800029080004f49aafd015e08000970492508118b877c000b4a77678000e080254b0e7e5c80040ab753300000c801a080101f0df580801808024d901ab908054a519e8000608000e503017c820e0d5a80048c5060e800200800c6d001ec8801e08e99b1000014800cd198fc002808198cb00039c80480809e95003024812008000fb080026503c805015080358c0050945c4400fc4d16c4002a1abec8000608001c10800463008c8500101ce63c002608012c115071080660800bf502f72c8004,
  0x800e5d0085b082c608011693ff7f48022080004f7206608026080049d041ec480cc080079d009bcc8006080a693006a9080789228400058adcf10008408014d500214880980822af3000178824408001e722d7f0834457bf7800060801c2d00485c807e08005510409c0803a01a994000c08000f1080011504f52500480729e40012080048b8d2700805a0800a570e3274804a0b030800301eb218007e20977c003687db5000f00800d2b4c0f70813c0800b032a829880500803455005b5880160800b9b1093d4800c08000bf0f1c2c80120af410006e080289f019ec4801c0801d2300105c800c06d524003609613800740800737184cf080280aadc0006e08c269300008c800a0800e2f00177080205569d000280880be50000c081861fa01c0020b576bc01002d111c0158,
]

theorem S0 : RSFrame.seg 52065282000000 52065282997756 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100504100010454540545514545154144155555005555551155515514155105445151455114155505545545155550145555004545555555155145145144055555505154555555155545155555555555555554555555545515455554144555555555555554545555555555555555555555155145555155155555555545545555554155155555555555555555555555554145555555155555555155515555555555515555155555545555515555555555555555115555555555555555555555555154515555545555555555555555555545155154555555555555555555555555154555555555555555555551555555555555555555555555555145555555555555555155555555454555555555555555155555555555555155555555155555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065281991808 0x0 D0 7638 = true := by decide +kernel

theorem F : RSFrame.finOK 52065282000000 52065283000000 52065282997756 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100504100010454540545514545154144155555005555551155515514155105445151455114155505545545155550145555004545555555155145145144055555505154555555155545155555555555555554555555545515455554144555555555555554545555555555555555555555155145555155155555555545545555554155155555555555555555555555554145555555155555555155515555555555515555155555545555515555555555555555115555555555555555555555555154515555545555555555555555555545155154555555555555555555555555154555555555555555555551555555555555555555555555555145555555555555555155555555454555555555555555155555555555555155555555155555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065282 * 1000000 ≤ n → n < 52065283 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065282000000 52065281991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065282 <= b) (hhi : b < 52065283) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065282 52065283 RSData.cov b hb hlo hhi
