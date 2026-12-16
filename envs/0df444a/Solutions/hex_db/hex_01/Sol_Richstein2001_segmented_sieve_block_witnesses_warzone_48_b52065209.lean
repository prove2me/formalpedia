-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065209
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:39:13.114283+00:00
-- url     : https://prove2.me/submissions/1a94f1ff-9285-43d9-91cf-782d84127823

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065209. Every even n in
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
  0x804d5102a198801e08aa78900003c800c5c1ce4004e7c9ae800a25c9f64004e08006070036d880120f1fd4005c08138eb000ab48016028ce000aa08004b10397fc803c04a4c401a474a0ac0066113d8000ae0484ac0046080e35f000eb880065ea814003808034af001414817210000174f6ed8821c080022320ee0082a6081e64007e6563e800ae77cf9400ae080006b08000dfafb301000808091990009b08078051400000c0800ae503e66880163ceb44003c0a3d64000608016d30060188036668ea40014081cb710002548006081f9d90001b880360800503080059f007e8d0046400e6000aa6598b40036080049d027fa08028b025300002080016f01a144804615bd000014091337100002880761f5f3c002c080051b0071a4801201d6f0005203ff5400560803fe905d32080421d690c00180abd34001e06fe30155c,
  0x80028708004070120dd000c110e64001e080008308213080a0587010002408007570d0908803621edfc0014080445104546c800a08016450022208026c19acc000a08003f1018000801a1e565c00360a8da0017eccef1c009008bb1f500002482ca1a96100368072ca00012080181d001994801c08000c7080040f0210fd00020800955135280801285dcfc001e120ca0003a080062f005cdc807208000c50c5118803c939ab0003201cc94003a08003291447688050080051b02901880b413b5f000702de61000b0080055d57f1908018080155f010300806660f524004e6b0098001003f9d8003e080abbb0004c48004080018d01203c8006083ec8007a0805dad00635c801c75204c004e0805453005ca080f20575bc009608000596d41b084e4695448015e021cf4002a03dd98003c0be1c0001e0804021001124804c0804b0b002ae4805a,
  0x80363b040a9c8040120144001a08006fbc91e6880d008070750001f8801e0800139012dbc8020080033501bb5c80520809bc50004c88008bb94780048076f58002e0800059080012502b0a5000608002dd00def0802c0801345002138801e2664c4011408008bd0054d4820808002cf07f86c807808005571a1834801408092c5010b648208518afc0014080085100447480ea3d156000400808e15000360817008069b3017840825808001df02549080121d7fc4002e080089f009390803808000fb08004cd0199610016d45ac40012080030102c0108008501ac000163bd4a40030080f5b7002784801408000df06b1448006081200001c056ad8002422db8000ae0800a3d0423b48326080059911e20882020801b5501751480422b7670001408085b700d1488082080049d06b37c80e60814855000148825022f308011c0800cb3009b80800a080007f080009707b48d001805aef4000e723aa0001203f50c000c,
  0x800c890700a48048081392d002eec803c01d96400300665c4003008000291e0744800c932d9c0062080022301f090812408025430830588092249de403520801d710080a081d0080022d0800257053a41002408001370c2848802a06a504005807b6fc0002d56dd0003a080281b002cdc807e08013af00b880800634d2440002021830002e08259e100033c807a080b0e9002da080f0080042d0a7e40803008003730090a0800c02672800ae1d26ac00460988200042059754003c0801d6301a52c80480800139080043f01218d006e16b6b802a40800a8100945080200419b0007c080834d000df880080841651000068802e3b97840018043b9c00140802bf900af9c8046823488000c080f763000150838a08001df193df4802c04a854005a09d0f00072080033b00836c805e089efb900003080b00805da9000350827a0800e176683c480800800f43003e44803a08013873c2fb8803e,
  0x9434a4000a0688c8001201b3fc008008030d700cf1c80540c94e4001c08057130134f4803c02eb8400620cb72800ae080130d41401c80420ea0380058080051b009318802c06e1200010100006504fd40800c0811e93000168804801f7b800a808000e5033d3880680802831002e78803a2c799c006208008510bb94080280800b99001ef081a60800ffb0ec33c800a1de3b000780853711000060802608000c103b70480ca08000bf06dd4080120802047151fbc8012080157f00352880183868f8003c0960900060081da9d000750805603935c014808d7ec700006c831408011470280b4806c0800257015f5c805a0801c730497e0802a0d217c005a042ce80126020e84000a082b9cf0001f880680800a3927c218800a080011b080013d237e65003c0292ec00b4080099b01ebac80aa0800fd90070a0800608003a101550c80a60803865079158809008016d909feb8802c0802333006f70805e,
  0x44992400c4080036d04f194801808032b704a97c8008082774b000154805203bc88007a01a1d400103f9b340026089800f0000e8800a082238b000114804a0801139001990808e08006cd047f34800608000b508000d30797e90168080001f0aad4882a6193ecc04020fb7a800083d4f08004e30387400040b397c00360a31e8004808005bf009d08805c08001b1016be0803a04db5c003001e9fc00380801025044c2480420800107026368801208026cb004d84808e080dc3f00016880080815dbd00050880ae08035bd000f948174080055d01333c80720801b31001460807c081258d0011b88042195054004a02a4d0001c0804409000348802c0841873000040816808032f3000df084c80e0de0007c0a28880024085f653000060800208066b5010004801670da90003832f0800016030804008a080a5a9002ac08020080013d06ef00801801fb70003a080335f017c4c8020,
  0x7a3160001408bdf8b000058804008058d50088f8804408012b300bd10807008001af3d19708060080c7190026108690080181300093080c2ce42b4006011242400100802cdb0a1424806e047e9000240801c09002ff8804e080624b011104802e081eb51000210801e093b04001e080099b4258f8800e0800515011734802a0802267003e0880180804165006c6880286eb1880080083410f0000588010080167516ba08800e0800b2d05843c801021c6fc00060a4820001e2d912c0038116f0c00c608001392bc2288018245bd8000c0be720002e7191840014024ff4008235ca78002c0808bbb006d00805a088c63300004480b4080062306147480e4080ae4f000374849c080048b796e248050082fe61000574808208059f3020f40805c03f3f8006a0808cab000c6c80bc2cc1640096080002b0a21f0802a080a4f300a6cc808a07c7d80016080207d002634805408005774627bc8008,
  0x800185051ec480600486840072034518018208005bf0081c480666cc45802102a465800a031c338004e08008f500618c803c081522100051c803c08013490051b4801e638070006e55c55c0004080d32b0018e48006085e7ad000060805608006f10153048024080d51f0008fc80700802429008544807a3ea938009c27ef2000cc08006fd0066e88100145578003602a39c006e080031300d7808010080029500aaa0804407c688008214790c000c08006a100f12c80800f7c6400ac0436d400c208002f9c4bb60806001e0a0046c08000ad019cc8800c080a7570005d080360803347006474801e0803701079578802c083e917000310800c100bc8006408000a70800191058831010a93182c001e01d6000054081ddbb0000f8808a080263f092a3480d0080092515ea3c80860804273001be88004c06030001e0a36bc0006055548001e080035f0afbe48036,
  0x80016f04c9a0801e08009890e5844800a26d270001808018f500b8e082040809b2f00025882ee114a2c01b2084289500008883343f7ad0004a03632c003c0800d010777c4803c08034ff00b2e48024080253101388c801e08090df0002d8800408001af00cea080780800dd50bfeb080069b8cd40080080eed500011c80240818f5500032c8010056064004a083e9b9000098803c0a03b490000108022080244d02bb6c80080800dab025094801208017a5018d7880ac02f3a0006e080122b01ea3c80b40800a93a6230480040803ba500126c801808014d500efdc8036080108500544880b0281fc80016080010703017480c014fff4022408175eb00044c819e08011c51391188448080177b095f8880081a7d2800340805e07000d20801808014b707fdd08012080096b003e04803c08000ad03e9dc8002085cc590002b0801222c4a4004c080867d0011c4800e080037100c44880600800509003218805a2478340036080395b0108f88016,
  0x800ec35e769c80220800f25177108800e080048b064cdc80b2083fe9b000348802a08000f1080019108103d0038a77f4400d8994c6c013208049b5000320806c02ec58001e0626540016080391d00f1e0807808013f3020fd080500801ad5078730805e08077410016748024080085d98abac80189454ec006c0fd0a4008007aa1c003c0803e05018ca480342cbe0c000c08342df0003b480540800a3103d1f4804832dad403020806557001a90821408002a50181f8804e0d38240086080047f008180800a080008b03a3ec80068615a00050080049d10504080123c899c004008015c501b1bc807801e6b401e608001df0e2e60800e080006122271c801e2318f8001234826c004e0801a4d0008f8809c46ec50003a07601400ce08005e7260900802e0804e37016cbc8060080c9df001e3c800c08086e9000d7480380800e595e63e480483f1a9c00160800185273ae08062519dac001e,
  0x8021af00a07480e4086eec009608008330135188084213300005001ba60010e08002230800337008415023e08b92b10000188018088908002a01e96c00420804f7b000b4080140800607092ba8800c0800251087080804e150a04002a135fd0007804a5a002a60dbd6c001608021b3002208802a0800f170020ac809c08000530b070c819a1d0df8003c02fb70003a080017f4d9c94802408016cf002c648024133404009661ecc000480b6f70000c080a33100130880142b32500030cac190001233cc640130080089b013cd4805a080006707c78880263cd60401a2080033d457c9881440800cbb1bb4c0803008000650800097025561003e01ad7c002e080127100151880185b384800321aa9740018085d43100011c8042080191b000f408004080d531000858803257a8740264030b740184029a9c003c58de2c01b80847d910000348150,
  0x65e700076034c2c000c0801bbf007ee480421b55f8000804b058002408004438e2eb08010080134304a1f0808c0802d6500066880a8080026b30764880180800dcd00531880b4aed19004920896fb500004c82643e4c4c002e082635f0000788044080afab0020c080043ca698003e080137b0011248010080055d012c3c802a040c38001208116a1002b5c8078080049314823c80660c5ef8003c081b9190015f0803c100e4800240efc10001403f718000608055b100b674800a43f36800c808014cb043808801e080021d0078c4813e080170f0020608066900ba402d679fa68001e06f4b400708065bc0030080f047000a14801208000e3013ba8800608f0dc004202131800260800bdd01e4b480520341e8013e080051b03faa480de421ad000260804c1b015604800a080101f38c6d08024145b78002c08001e75a06b0801808500950001a08052,
  0x25e90003008030a302a750804804d94000f2081a88500061c808e5c7e4000240802af10a88b8806e0880b130000dc801e245720005a0800611099d0480b4080013903730c80280869be30001a480480804ce7000edc82060af898006c03388001420800ad90024cc804808059b100063c808c0812bd5001c54804c0206640096080020900fb10801801f26000140807ce50005f8805a08017330047e480a2226940008808000b3026f7080a404a0c800041141e00164910cd800ae762c7c0016041730005014965000340399a8005a080006d02811c806c08003b3013fec80180802e9d01bcb48486d1ebc000da2d72c4000408004c1004e9c80ce0800089080032b092c49003408002ab08004630081010012a3256400e00ecb5400040800755005124800e047ac80084080159b01f0708012034e74004205e1d800340800557018ba080180800371b2f0508050,
  0x1c458002601ff94002208006d9457e188044080b087000500801204576c00040a9d11f00000c80260c6638004045edd80014cc2c60000408000671029d8805c0800ec3009e2080de2b48840010028ddc00383cdfe4001c08004270397a4807e0317a0001431da98000a030984005a08110e30009908060080247f0677d080120800abdbf73b48048080640301a31c80a408007bb5d10f4803c0802bf3011bdc8004080b6ed00435c800608022390021a880140800815005440830c960f58034e02532400ae0804c5501069080061bfaf400460800ae70ea64880180f34380002085217b00017c80400992c9b00000c80060e0bc8005c04c460001c5d5778002a08006a30a73ac8012314bb000120800dab07ce6c803608005e7009ea08044646ec8001c080e1250031e080180801e1701dc1080241a2e1800060804eaf001df480e408010f3005cdc8012,
  0x8001eb0640ec802608097150027b08084070318001e08002410aaddc803a02a8280026080b249001cdc803401e65400020803bd7003aa0801e0270ac001e0e7aa80046080715f00e70c806e046e40004e01bbd40004556b3c000608003470bc9d0805a08505c001eb09fa0002c9e3d2800d001d148003c4cc0b002c408008a5051888832a0814f39000fb4816207cc50001a2cd38c0082080013704f998803c080002908005a70794a100ae0cf4d4002405c7240020080240b0d7fa4801e08002cf28a5c0805a1a498c0006080010708003d70605010004c63dc800749210500036080062b12eedc806003c4cc000c04d83c00220800eb70013f880080800443016388804c0a9c200114080094d0054a88056080017f080037103014d006c080153d0073ac80663f2528001c081d491000090803c08025d901e4c880388cd8980300080a7950036988418,
  0x82fccf00008480aa09ed2ef00001080ae26c65c003429961c00087fdda40012080033d048008803a047c640060080045d005acc8026d47a28006408002e308b710803c08005f30030d8806c080015b08004bd00b041002a080564b001d6481ca0802ec3055f2881cc0808c17000b40811020356000e80800935004d10808c08007bb02105880ae7483dc0036060fd0008e454dc4005008015b5000d64803a080003d0d98c0807e0800665007914811a08005d1010ef0800202f78c00464a730000aab35fdc0034026f64007208004b109afe0803202645c001e080092b0052408004081311500031880260800a57004c04801801c18400540854cdf00004c803408006fd05876480a2080a52b00b718803e1b274402040ef8940486080002b18fab880044df01000e60811d25000fac8016020a78000808096ef00389880b408000df080015b014a21000a080150b005cc4804e08003c70ad7f0802a,
  0x8001f355d57480cc0800815004794820a081ab010002d0809ebcdc0400660801741028e88801e08d1ca100001480280801a2103195c801e37e6000068080229d001bb080400800aed780630800c08013eb08c5c880360818d150024fc807e0802f11007350804a023a34007eda7fa001b6080094302ab2c82b608000c70e5b18808a0d8c0c002c22186c00dc08035090097ec802c0800e6b0021ec80100808f4b00294c806c55cfa40060080052702898c803c01ce0c011c596a0400121aa2c0001c0802c09004c988024050f4000a808026350038d0805c1dc558004e0c1a9af000004800a08013810a1bc880440800b6500f500800c01d0a80048921158001c08015cd0ddfa08224079388014e731364004a043a68011a375d8400ee080684b000b88800e321bcc000a0809e810004088066059acc0030081967b000ffc8092080050b127d08805a0800241014f0c80a0,
  0xd8b8001c008000610d8000803c0802f51000738800220240c005208024d70007e080140800dc9002fd8800a026454006c226b540080080310900055c80ac08011050071ac83660802f090008e881bc0800f250015308050083fea7000170804e0800f4d006994802812128400560c8e48004008011ef0094f8803e026e340040107b5c002011fe04002a089b58006a080a55b0007ec801a0801e490b3aa0800602272c0058024bdc00b613d0f800ac08004a300396080c00db1e001f4358d08003c0824fb50000808004080037102a3d880020891e85000064809402d5ac0014080631d0002cc80067b9ed8002408022a3000cd08052080032b0dd604801208015b5004b7880300801c550023b88074b85d4002ca08155930001ac827a0800f4f0032888006c11b4400240801247003f5480364a9508000207e914000c203be4001e08021dd000ee08052,
  0x80050901de2080086b9750025c080039702bed884080805293005c2880ea08011c501644c808408001610c132c802c080026b0208f4802e9da5080068043298002e081b4e700189c801402d76c002203bd60000e08b578100002c80040b39f4003808000c10daedc80900800b8d8316f48016080217306cf008012a1dd7400aa080032b024fc8808a3913cc006c449a0400663a29b0000a08047cb001f2c803e0801343006ec08006080015d080022d038ef500240bdc0f1000004805e0800a991c8e7080980800511c9860081c20972e8500001481980c035c04147bcc040010415c14001808019fd0063b480120b26b000120802185083484807208000ef080026903409900080800c1101821880dc080021d043260801e0a4a240002080574d0033a080420212a4000402bd34001a3e096000040808eab0002288042080132d018f84800e054c580010086005f0000a8810e08013072ed1fc803e,
  0x9526840184080002508005b3090dbd00fc0635dc016a080013d36a04080e2080085f01eec480da081193f0007b88100042fa8000e44682400220844b130001c880120800aab00198c800e1351e800540802a6b04ec808070080003d099a20803c0800e871622b8800e057b9c001e08009592000f080400806a37007b9080140802921001fd8800c0805aa100811080d01fbbd001ee05177c006408000fb1a88b4826008139870001cc82ce67e870010a06895400ba0835cc900066880309dd798000638f30c001808026ad010f3480161069e0006c3d8138002424f300001e083f9eb00027c804a84f3b0000c1c86f8003603341c004614c6a00012080179f021bac802a080055144c2388012082f3bd00009c80240abeac004808043e100056480f02b3be4008c080038b170534809408017b900af5c8032081b97d000098800c057c10001808002230800281019de10100,
  0xbbe10004208003ad0381f48064080061701308c8044c66c1c01ceaf0f600046080157f03495c808608025cd000788802891ac88004803d608006e080096b008d2c80582c742c000c1ddb34002a2500b0003e7f9e940064083be2b00015c81580800dbd0024748084080089b2be3dc80160800251c3d9c880080801db30007a8801808027730312388004080d9eb000a8080903edba000420a9ddc001e0810ad7001620800c019a2800c006d368006653400c03bc0800fd31a4884807208003f1080720804e0816a6b0006ac804605cfb8017a082197d0001a4804401a0b4001e0801d95131600800c08012370e73388076080538700192c800ca6c41c004a05e9d0004008003d1080050b0065110014080be25003cb8801608003370056f4802c085705b000094803c076edc00d60800ffd08130080d80802eb10222f0801208038c50006b4803202ae38000a0807fed004ecc8050,
  0x80c18b000e448058080080f11ac9c80120877e000b00800a67029380804c100068012e085ef2100023c80fc0a08c400220cac50003cb078e800420246cc00bc082caef00089c805208001a501e3a8801a48010c0004906504005008022870e560c823429ef5400de080008304611880463f2eec005a080013906de4880261160cc0010095068300000c802608000531e194080280821100174083767900022881da15e3f4021c080009d064c5c80541727ac001a081c7d10002c0803c404d98000c0839f0005a0801bbf02040481260807f15004370806008071e1010c7081ba080169f007c2c807a080cc19000908800608058ff003ebc808e2044e0001a0823b1b0001fc80100800295080033500878500060801afb012c0080181aa570004e0800f53004104804e07483800080802b2701127880546a62a00060080040700a8a0801008011ab0c6900818e020e4c038a,
  0x1c8440094080703300062480aa080013301fe40c08203387c0048080106900165c801a4502680040256a880024080326b06a590801e0263f4000e0373180018080028100e1b8800408004a908b4a080140807d9f00ff3880160983ac00500be5a40054020e9c0004230364002a0373f8000e08014e300facc801e08011c33fdf10803605c16400c47ae05c014c0803cd1001004822608004cf2f9dd88062019f84023e4aa558007e0802e6f003774806608183f50004b080081080a0001e037174002e0800aab021a0880680800ddb0051588088758928001a08009250062d48016080a10500031881044214000024080033d55b0e880100a24980026c984f4002a0800119080022d035699004e0804e37000cdc81b6023870030a37e00c002407b6b400120879b23000030800808001a308001a5009ce1000408278830000a880fecfce2c0054,
  0x824f5f0001ec808608007ed033cb8804e03532c005808022090096e4821c080f1fd0048b480420800d0f20ef80822e0800fb305880c82b403e8f4001c0800e1d0b802c809208034190882a0802e080281b0b30dc800608000c5487f38c03e025d44000c08cecc009008001c1155764810810613c001e3382e800340805219004e308074080003b03fea8802a08025e100610480c6424a7800344889a0002a08e719300002480120800fbb0579788056080c8110001fc806a0258d80036b3d6b401ce04ede002f00801697001580800a3c3234001e022a7001920800ffb001404804a08003d10103588022082c4d1000114806608006831a40a8801a080485b00139c805a5a1b80004e01b70c002a08037f705ab9080be081774f0023dc804401c12c0040080da29004764801e076dd000b6870494005806948c005004b56c010257af30032808004c70032408182,
  0x6e2b40036598870006c080866300075880400800427005b38801a0804e0502bf34802808009890141cc80080801c4f070394801008114eb0000e4805a2be4b0010408001b11a3ca881c020d5b801220b058400880801d230c15b48078080246b05f7b4800c080729b003e94801e0800cfb0022b08030b4b9d00068080013d359c00807e0800d2b02f68c811e0827dbb0008288050080205f000aa8807e08e5a0500001480401736ac00420bab580020081ebe1000428802e0c72fc00183680340012a6dbc800440af430007e5afcc400466304c800b06332d800940800065080006b067fe1002a6628440230031b640408030adc002a0811b67001a78801c080576100111080204f0c1000a608084cd00111c802008006a3cf0a3c802e037ab80006080100f13479c802404167c002a0810127003d80803c073c98001208004191033bc802608003fd00bcc88082,
  0xccbd7f0000048006080036d896398801808666e9000088802e0800e7107287c804e0818df700060080489855f00362080017b080020902554500ca175cf80254662cf00168080b75500142080e214a5040018032a0c003c08011812a92948032612e9000180ff9e00012834d0c00160800137026850806c139f98003e080052702fa64801208074e7000208801e02f314007c04bc24009008009e307f01480660803b2103a9f880300803229002538821c080019900e52080a40802cad05e6e88012080040901299481240802bfd00f054805c0800bf50119d48030080059f00764c82143d73c401280800acf0038a480340800af30136bc803c081c73900018c806c080d12d0004ec802601d078007e0802be7001184802e080006508001fd02aa810054bc5de80014080160904009080826c2964007e08030d7000ff0809e080021d2ebaac803608011d120256880a06912d80026080e6210002bc82c84e8b8c0038,
  0x8ec38003e0995a4000c19e74c009c082d7870001f4801c4ee0dc00780825b7d0000e4800608001d3015618801a0800bcb007c24803c0bf57c00ae080178d241de0855008007b503ef40800e5a2354007c45f9e400bc21f23c025c01cd940008159c8c0010080043f0073d4800e37a65000640802327002dd8809c0fd9b00048080001708000970d9da1002601e2ec00164d785800686fdc48008208d7d59000024810402b12c001c0800d2d01968c80140802351002084800c08062a5001bdc805a617ae001000801bd9002760802608036b907979c819c080091d00281480d40882ce7000074801008000b575b9dc807808018a70f150c8048c9f39c046482e9a4002e2fe7700050072f1000b402cfd8000a1ccb54008a07b300001a0d6b0400760803637024c60800c080149f3703c8801a0810cff00035c8012024d30001e,
  0x803d9d009f0c807a129710005e0800d79269484825208018551b195080fe080a649000274801208004a3003c50803008001250618108016080babf000bf4806608001850931f880b60800e87007fdc80dc0800f59005ea481040814347000164800a6d1e98002c1bebc000644ad67800504ef448002a084d60900008c808e04baf8007859f8c800488925a8009e05fc5c007e080018565dcd0807221ee64004604374000809aa240005209403f500002484e00809b63000564800c8ea82c002435b23c003c0af83c0002080013302008080160823e2d00048c8032080076108008db002091000c0827deb000928806c58130000700800757aa0a60811c0ef0c8002208023f9005e1480bc08165130022248016080038f5e7a008008100a9000946bd8b8000c86a33000486979200062040ed400120800577012238800c0803f6500f0a080c6080122304c3cc8016,
  0x37848003c0800035098940804a0808f2300fa1c801c06d3740026080274d002648800a08008719bad5c801808010930629dc801207d7c00006081e5270001d4802a08003e505f82080a25422a4005a080032b024198804808006a10d43e8807808030370032588024081c50b0010e0803003c6c0000c0801aa700160880960ef4fc000c08002bd02eee480260b34e800480801aab0026a883ea0b5424008830d6bc00960f3e58000c080609d009ae0806c07b0480048080069d7f5c18801e080065300ce64808052ced401a22933e800b60800fad00701c80dc0806317008a8480180803c4f016fa48008020f140006427dc8002411b64000a64460c40008aacc8c000a0802c3903d890801a0240bc003008005ad564d548034b8d6f40042080931f00087080ae04a6040054026ba402160814a2b000120802002e8200046238d4c0018,
  0x6b0e8000e0802da107ed64808e0810963000120803008001d33ae24080e62be61c0034080397d023e5c82120800ad9598e088072080cde7006b548022080017b03d74080e6082e49f0004ac815c08001b702344c812a01d778004a056dac00120c4bd0023a02ae2c00ae08010690122e08004080675b002658800608008a502ba648090080067f00dcbc8024072924002408110810030fc8048081a25100054c803c080006508000b3025cd5003c08c4b6d0000548042082f1170000d880742f645001e601f784006c080058f231814815012d904004e0805453001490802e095f7c000c085ada300003c802a5283d8001e0846f43000114802a356fb800c6080298300234c803064134c00300800293080047f00b91d000608013f910c6e08018080096b014fd080321e466c00280807c8b0002648146042650001e053b3c001808344a100016c801e028738006408004550ee44080060ea39c007e,
  0x8023450014f880300829503000518806a08052c90067a48162080ba2500705086740800d85079df8806485a22000380802ee70016d080fc0817b0f0025e88006685744002e0603900006080cca300909c803c080007f094e6c802606b2c00018080080f056e30800a080067901830c800208016d3005978801e0770cc004003dc2c0002080045d04b2a8802a08013871d494c802a646d90001c073068001e3a833c00e40e7c8401582f7734036a02793000ded68774036008025cf0044dc80060d0bd8000e08004eb0084ec802808004270298bc80440806403003bd4802e08003f5005c2880244721700014082071d000718804c08000e9080050b00f87100541574e80026663664004e0800577006d60802a080020907e08c80460800821001f80801208001eb376554802c0a781c00120401e0003c08064a3000ce880120806e8900026c80160619c80002080363b0070c4805e,
  0x800b9b3603e48066095bb001140800f0b04f368833097fed800b00c48880012609a4c0130080815900621c80e40808587000384806e0800e87001040801289ded40028043fec003208073e5001b288006022dcc003a08060730002b8801a029bfc000c08001f7007c4c80120a0e28002a080032900ddcc8040080077912ba3c8062080988300206080340800ce5003fd8812c146820009c0218b8002c052cf0006c09a258001e058e2c00600834dbd000274804804a4ac006418072c01b228850003600bd5c0000c02a508001e8b7644003a08005d5b38ea8801e66dfbc009008000c5139cec80bc6dff9c0012045e800018082ef75000950801608052c300042c8056108a88000c0800373005f20804e0800ef92fc61480b20807eeb002ca0801808672ad000030802a0cf18c001808049690029948066080018d00b9a0802c,
  0xcad28000e0803e1d00086c8054080004f20fe0c804c0a23b7d00000c8092080098f0023788036713bac004c01ce6c00783c675c000208005e75b9340803a0800257370e9c802a832128001a0408dc006601aa68007c080085d005e80800e08015d7000fa4804604fb18000c51d740001e5175fc005a912f30002602e4a40048cf8654002a0e82e000a6083a9c037a0802eeb0231208270088a80003a08001610800199021e1d003201f83800f40e97c000384eceb00066080150b120a7c80640806d99001e9c800c080035f08005e700c21d009008001150800239097bcd000202e180005e0800edb01313480060360d8002c27a5a0004c080e01d003228802c0800067080007124ed110036080240b0034348004080560b01ab7480020802bbd006208803a3e7a5c00381329f400ba080013d0671208010080065500438080d20825955000ce480de08003d72a55208102,
  0x8073930011c48036080078d00594080381cfab0001041967000320802e01001174806a74d858000c0ed1e000204e88a0004e080cc4d000284800c83dd0400220800b15023718805a190584007408005cb078ebc800a087465100019880060800d8b0016bc80260812aaf0013a080100800007080000d228001007e0801f3904ccd48096080013906b238802c080051709d88080a07a40c004680827e5900063082a8085ee530001a0806c080329f00f0288028bbd6b800440935f2b0000108064080236b001ed8807e08000b31de044804a25fd18000629459c004608003f1018a8080060800115192c2480c6081e8b3000558804234005c000608004270968e88050033068001e080051b00341c800c080089f012134808a08015252b92108028222900001e08000291da3e4802c052f84003608002b30f340080dc08001c18e2e88829ab05e9c001a08025e1056fe084a424779800421b3454002e,
  0x800f0726589080180800b8d0016e08018080017f080047f01eb1100600800f6b00efd08006080010d02aa44803c080028d17cdfc802008016f700e1d480160806d5d0057c0801e68706c000808013af14aa24803a080035f00f0008002080ade700038c806008027af0007248052098c88000208004cd008c74800c0800b150a42dc804208300e50002f8809039edb805940825f1f0000708030080064d052850c0340800071080026b02cdd9000c07d6d0001e08026c300e634802408000c7012da480da537ae800f608006ad4c09f480220800371004ed8800c08039af036e7080aacd2134001e09164000169f486c001a223e200052086481300003c8066639c90001208003f100c7748050080018506787c80580801c2b000cb4802a08000e322a268800c05b7d000086c4300003a080092b0177fc8020080026505a2bc80469342c0014a080f193000e4c804a08018eb0039888132080077959e64c84bc080a0f100029c804e08030fb00e7e0803a,
  0x1c02b4000205d7a8000a08008ad02bbe480d80802e9d01a7248024080074f6b3d3c810a0801693009c6882c8460c9800021465e400300811ddd0007ac80300831d6900026c80b80800269007914805079dbf400040910d4001a4e8ca8003a06f9fc0012080051700ba90804e032b5c009215bb3000180800115080024b012d01000408029c30d741880081107380028080044f080051b00c649006808050a1001e98802e086934003c08f034002a0539a00026080c1150001f48166080373f0005e882124f17340006081ecdd00009880a6080213500bbbc802003793c00160800959725760800eb701cc001e08024a1080ba8804206240401c6080f4a300037883c20d3324000c080195b019f6c802a186238001e0803899002974803c08052a5000b848006080042d672b1880220800b5110506c8008334d740048080014b080025902ffd500400903e8b000024801403430c0016,
  0x1c3200234215898006e01f03c005a195248024403c72001a4430488003c082384f000ba080500800f4d06ee00803008003d101d5608054186538003a08072a3003144810a080116f00a4508024080bc23000ce8800608d74eb00001480340803b2300086480c00804c1b001d64803c112cd4001e0801ebb06d6808026080667300d95480700801ad70017f4801a03d9a0002808075250002d08062089fdbb00004480240800fad00976c81ea03963002609103f0003c038498006008079ff000478806608be0490000648054080298300559c819604a17800125c534401140442ec001e093f9000300806d3f0008d0803808012cd0a990080480b1fd000120801e890038bc8028057eac000cbea85c0032080894500848080be080033b0049d4806281e3c0003c0307880034200000784102080d4081ab9d0000f8806a0803b5f01596c8392095140003a,
  0x3817c013c0a185c014052c874009a08006fd0096d8809001bf1801be462b2c00c4781ac40060080b5ab0006cc8044081e36d0006ac808e04fbf0005c088657b0000588016080059f007c4480141641a400c40896a0100003c805c0670cc003a08032c9004bf0801809eee0007408012af0160588066117f1c00ee0875f890000f0806c025c98019a0f7e5c00348e63a400360800cf1002bb08014080fb1b00014880b23b394c00f8080051100382c80960812143000a78801c0328500054086cb0f000108803e03ed74014a7c4fc8016208020b1052b94815008036f70151cc814a090260001001fa40007824405000181c01a0001e0e59ec0014080051501dcec80903fd28c00340800137032424805a080293f000f008050081e7b5000e60803a26d09c00aa08308b1000238805e270d74002a0e82180054,
  0x800871092584801e4f4a50005808003772ee5a080aa262744038e080055705f370800c08006791eaf98802a080c1c00180801583002c7c801a0af66000180800b8d005fb080d807aa40001ea360ac00102f862c00081e96f4008208004b10e6c10807eb3043c000e080076101a3c880ca0220740012080077300648080782419b000c2059dd400fc08050fb00031c803a0800295080035901c1a100de0388bc035a096113500003082dc031f98003c080058f2e6e00800608003d108005e700b16d000e08000e9015a28802808002b309fbe8805608056710012ac801608007cd003870806e319484002a31af80001008012b30162608002080060d418c4c8010035b14003208053150008a88006080247d00a054804013fd040002080009701ddf880223c95dc00c220c48000b443bec800540800bb9272e7080480805c0f026ce0805a14f444004e503f300006,
  0x8043250016e48018308944005a0802c770384088010070ff80068080899500f74880307aa3b80016c0b25c006e1b96b000e2080979300021c802612dba000de08024b500cbfc833c08001a308006fb00aebd000c083748100008c801e0876bfd000028801e0800c893e7664801e3b36200016080079fa3e5ac804208023f30007508188032320004e15caf4018608077ef00027880044c83f000300802a4f001d1080546cf3a80012080009d0e2f44805008f5411000044807e0802089000ba8804608005931f7ed4803608001c1009db0803c08000c101e6488066085dbcf00027c806208010b1127ce880100800665013878806087e7a8003608032cb00243c800e080025f03f880801e27a5d4003008167230000dc80404e41dc0054196ee40086080016f03b2f0807686c3c4018087de0c02060800eb1002ea880580800d3d0f4a88808008019450054e8804808008691936d8807014c3e800e6,
  0x64b0fc002697731800660802e57020a74802a080dd0f001028801e78c94400600383ec0082176448034857b598060608004bd058a948032d0cd08000a073a3400065d3258001415b4a0002402ca5800281c37b800140800557d310608024080b3a50018388064107f700020720190003408c861b000048803875686800400800265007128800e0849c93000034802e2dccc000420710ac004423a7cc004c0d044c003c0400bc002c022d8c00720490d800480807967001178801808033f100abf88108020cc8001c08001bb0b6ee081a608016d9000e2c81360800f5304009881020820a11000744804a08e4ca700007081ae895764000e08003ad00795880cc080007f714b0082920edf6c006c08000890280d4802a0800fa30168f08018039480002c10a4b80028080038f08003a90045a9001e08001bb293db48098,
  0x814521000ef080160800b23036594803c75f50400443e44ac007eb75128002408083e700a8a080885a0870002608000e96b249c817831ebdc006c0801edd01260c80380823d7100046c827026caec001c08007eb02b2b4800c02c64c00380800a85018d3481800ecf14028c896acc00d80f6054002a087cf2b000090800601e71400aa093730001e1f1ec4001803fc34003c0801ee3023914801c081a7050001a480120800a21004b90805618d3c4004208030bf0535c0805208028c1001ddc803c025e3c003e06fcf8002e08026f501539c804408058ab000cc483166203e80540080092b0d05788042080026b08003fb019a7d000c0800e4b1fb684806808020c3088d44804208000b30e6fc88034082f15b00024080080800151104c30801e05f12c00300800c9d00e1ac80720800b2903425080a80a2b20000a34dd0c00260800293080057700d101004c38c8c8008a,
  0x8002d708003b30068a1000e0ab094001e0323a8002208019a9002064804808005d107f17c8036095c365000018809219b9bc00420521200016c879b4003007a79c000e7b486800300800209029be880488536e800600579b800284e865800128c50d4003803eaa4001c08000c58894ac800627d3e00018080036d0052508042028044004a0801183069e68808a0800dab0461a4805864c9d4008c144e240118a2ea24026408000a7155c3480120c3420050408009c700367880268d4c9400220800773382248802c031570000a08001a37ae8e4802002671400369856d000280801b83002ca080424ec21c004a08000490800175069b99001c0801b2f00093080504c0ff000062eca9c0042021ce00012080425b000a7c80480294a4006a094188006e0802b970029a480300829b630004548108080ce7d001b04801e,
  0x803be3053e80804408195130003088006080bfd5000a94800a0969a030000188068d48bf800ca08039910054248002091aa8d000010839a01b1ec04a0ca7cb4000c08001cd08005b30177dd001c0a0ab8100000c800e0800805354110803408004190038e8806208103e5002bcc807e080145900353880340800133218400803c61cb78007abf3cfc00100800b8d00627c801e08025f7048ac88018b01c48001e08001eb03434480300801ca30007bc80aa0b9e8800487c839800660aae9400240803121001874802a08001e779ae60803c42f1e80010081228005cc44e10008414bbe8002808011c30014b88032211c64002e0649c80042041f7c00a83d90bc00a208001f7011460809c0848709000258829c43ebf000b80804997003e40801e0800d85002a3c800c0800bfb03d404801a06ed9800180802605023368805a0802f5700a87480a608003c70174a883aa081286b00020c806a,
  0x8002d7007d0480420818e9b0002e88014080065306d630812a08024cb0064a482c614fb70003408014bd097cf88014571600003608c702500004c803c08cee9f000074825008720070000b4801402240c0034077f64001a04aa6800060800d3f0f891480c40804165053f34804872b1b40042082357b00015080c01000035161d908002082a2400e2080008908000c1062b99003808005db005a58801020f5f80008030518001e0801b83000cd4804008000490734ac802408005ad10611c8072267fc000080801edd0019f080d208008e944f2b4843608000a7401520801808007db05b83080300800db7011850807208548f90000fc832408002ef02becc80b04bb78c00882c79b4005a3e9f40002a8f8cec001a0460a8002826884800020804a6b01f8c4800a08000bf080038b071d91002c08001a3016c58803c08001cd1404808024080027702cee8804e033fac0010080291102417480421e0bb8003c,
  0x80058100da10804e08036110079a4801e087de43000078804a643484000a08018c100d83080140804eaf0136a8806a028104005008025310007e480360809f370013788064c258600050080081501b500801e08126c008a0833f2900011080824082f4001e0204f0002a0800abd00807c800e02a4000018140ef0002e080230b02a6cc8254080080500697c8306522dc0000a0804bb3002f0480ae080332b0009f0802a3e63dc0042269e680002080195100425c805834902c008c080042708005cb00427d020203c04800b40ff9c0000e775304002208011a7003f60804e08001df1b68f4801811e56c00240e4e94000c08030d10206dc801aca9a80002a069dac00342429dc005a080069d1f5c30814c9bed68007208558eb00016c80040800eb1110004801a2d6e080034080738d000ff08002084481b000364802e1a27d000d4067a980166,
  0x84153c00664ec870000808008410098008004080002b218718808a4fb30c011c0831b31000374804608000a31c49a080783e9550001e08030c7007a04806208005cb1a48b0805808006d3234d808188080cf550054d0802a080187100164c80400816f1f0000e4801810000257036d480320801aa7000ea880ee06c62401b883395c02fa0802ce3002428801008003b9011ad8800605b0ec007408001c10b1f4480a805dca4017203e280001eb45f1c000e4ee6d8004e080026b2cfefc8022020118003008010391c81c8801e08087cb007e24804804a424001e0802ee7030c60800802fc30000a024e94002088483c00580807d59001014807e0750f000423f4f2c006806362c012608011a5144ef0802e45464400ec080065b08c5e483700d425c03145413040006080b587008258802808058a90004c880061208c400420800053077448800c,
  0xb60c8001c3100200066085cab5000054800e8f0d98003408008330143708054c9dea8007408002cfcaaf808018080244d008270802e0e48f4003003117c00740807bf100261480c4080d34b000924813e080425b03c918813a080335f00070c82460800191039488822c08000b30cb9d081980801537056fa08050031a80001e084b9ad0003dc800a0804c0f0055b080b608026c300b554805a0bf810001e081023d0029a480040800f67050394801208a35cd0000a8802a08046450006e48006149bc800200804e350140688012080c3010002bc80220802581006d208024172fc8000208078fb00c2d4816e080a24d0002988244ad9c700020080006b34c3d0805208000efbd821480203131bc003608021fb01076080ea080094f07315c8064080008b08003ad03570d002a0800907006f30809c120228004802ca78000c08000bf08001cd013711006c0800a57007b78803e1f8cec002408018c7013eac80720808245004190809a,
  0x801505008afc8012080006708001a5073e310006a636bc002c0800fa11d01a4804046d57400741de9f4000c0822c15000604802843c614000208000c701c9d88030042dd800fa08089cf00864c80e6080405d0016a8804e85b7e4005e0a0200006e037ff4001e080668b00176880120e3d140022083d625000480804a0800265006c2c805e080b6e1001c508080080352d00131080ee08063b30018cc80d40b31140034086133100009c80b002af4c003608024d700374881a2080006b114f5481160835ec90000e8814a7f855c000a0805bb100a2608078089982f00003080180287400060bb1580001408000a3029998802208086a70038ac800c1f5a44015c280b24001a0a2b0d900001080044df298001e16c1c40008082c26f00006480407a61e401ac0811a1d0002248048c8903c01d4080310300275c80e40803fe90008d4803a0839e7500063080ae08022db009564803e,
  0x23280002a0800a97004c8c80420800b89987828801a08054d1005aec806c3122e400100801d8700267c801a147cf8001c70a79000844de3080132080004965769c80440801d7d0322ac80160803e11010770802aa402d40012040998000c0800ed11285208006081833b00089480aa080107b01790082b8106ed000dc325db8003008051f70008b8804e36bab40140063704039c080125f07927c803c080652f0016dc80067d6ea0009008039eb00958080724f1b84007008e4a5b00003c800c718dac0030080f137005244806e4dce480004084b03d0004208008020c30001021add0001e2f75f400b408011a1002cf4802c081cc7500040480d008004810032dc81980800511012dec81c808000b302b5cc8068080501b00202c8004080139100588c844a5a1c9800145b66c000a8080011b011230800c08001f7693188800c03bd400066124a9c0010,
  0x848c1d00030480342f2a04001e0801c4f00517880360224f4000e0241f000300801db702aad0807003f990001208006833a78d4800e080a6930049d080b808000a702b740805c1c2118007c64dc7004b608018490f56f480180820b3d000d44801a05fb40000c033fc8000c592b50004e53ec7c0006080150501f2c88006082aa91000164804608003d1019b3081c8080a5d90003c081b6080d28b0054fc803811d9940018080766f00e6cc8018080ba29000164806a037890007208002a10072cc801a8218e8004608136490002f480025b72280034080032908004810083a1001a080a72d00037480160801a2f0012c0802a08006230b3694801408002c5d6451c80300ae1b400a2024320015603da6c00180292dc01c6078d680062212a1401ce081f83b00069881aa02b5a400460839bd700055880485d7cf80002082529b000d0480760800af3001f68803c,
  0x808867000b64802608009ad002900800608003df00d1cc80beade638005408019c7025770801e081b38900039c80020e22b0005e1990a4005485e81c000208000e90805d880120805e130243ac801e0801147005f48803c08001f706d370801208041bd00d28c801c07adcc006e08780110001588052080143b00cbac814c577a84035401bbcc02e2080008908000ef52ab31003a080038f170304802608009714806d0810e08001070183ec805434228400165cba4000560807dc007006bb2c000608001df046278802434fc20003c04e9d8001203a29c002a08007451cb0308006088cc290000b4801408000c708001f70284ed005e26b800001a0801c8b0a1aa4801e086ab0003a08a024700009c812208002f5035798803ccefde001cc08002cf084ee880fc37587000840c2d1802d60a08e7f00000c80380b08dc001808060df006e2480483b6bcc003c0e4124000c,
  0x1ee1d800183d5eb8002a080a5cb008e2c81620808cad002220801810467002a808bbcdf000020800a01e2ac003e724910004c080dcb50028c880b408463c10002d0809008000a7080017f01bcf1002c3269380018080f0a300515880300801ff306bb4880ae080d19500034c801c10e7d4015e080279b00396880941e1950020008d7f0009c08091f9000508802801fed80020b88c38001c7bbe5000de080149908b25480c0c0387c01f4931ab4008a0802011049d18801e0800d69001b1c801c0648b4003e080654b0048588094080658d003d80800e01cd0c0016855ac800140804133000670804c0c66d8000208004eb00c6f4801c26235c0080345bec01a808002e7031824820a080008b077058807405e790006c1e62080070080055724e98883660800e2700cf6c8002547348000a039c3c0026084788004e054fa40010,
  0x174d64007608003350098b880720801d230e166c802a0803cf7065cd0800e8bd114000a0803ba7005580809220772400fa215298003c04707000500800511002c30801889e8a00010d140000024080392302df78805a08031ed07a904800c01a19c011088440400121dc93800600801a0305f7e885a0080251300b8e880180a8608000c08024a1004be0801e30f5cc004c082371900021c800c1e1884009e0e2018005a28dee401ce08b009b0000588060b546f8002e0b91fc00060807a27007440801806d770002408abc47000078802a082bcb500006c804e08001bb18dd2880ae8a810c00060807a2300b4f0800c2d0ee8000c0800a9f0dd940801a568a9c00820800257063768800209cd04001c08019151fc50c80622c1538000c0822a09000230801e080022daa2c4c807809077c00ee0801625141138800230730c01de,
  0x100000bda77bc8032025fd000ca08025e10157bc808a08000c105bab8807a9f4cfc01960805e07000978821c080048b00411080c22d4eec007e05b2d000160233ac00184413fc005a08015172cec80800e89d8740016199b78004a08067190003f4807266b14002b6055b6c00b40809cf100159c8134072b1401d805b1dc001408006cd07e46c803408007c902703c80080800a9944963c80ac080078b003e048036081fc030001b0805491b528005608006070033bc809a08005ad2be798806c080004f08000675dd591006c08154b700100880500814705000c28804804ac680016abc564008a08017270019c8804a37534c000a0810d3f0020a08104399de801aa08011d726d0f4803a080025f536610813a0806f850011ec8046086ec4d000030803808de257000020806a080446f01d49c82bad3ca08026208008cb0de264801a01b1a0001e080006106563c8010080074f01f83c8038,
  0x80012508002cf0404ad013e09772800380805a4d002f1881660802fd10005f481280365b400669f11e0001644c304005a08020c509f300803e039cf40010080010d080024b02010d0014080406100da0c801626a330000808004b100e60080d20803a5b01938480220809a1b0002b88024a9b690000232803c00520803b390019f880120807e0100890480020801b7306b500806c04451800a80813fb7001b5880660cabc4031808449dd00011c8006080012528ca30801815f0a0007c08000e3013b4880483c0618002a08005953ca9d4807e080062f0fa518802a0809e810001a480e60478d8010e1c2ab4001c086e65f000024802a09f60000180ed4b00008025f40000623455c007c08bd4c0098080949f002fd480643417cc001e044268004e08001af029fac822401c80400540801e4900d6cc8054949ba40016362478003008064ab012438802a,
  0x9520803bc5b9960007601e8f400181db2cc00121dbe60004e04b8dc00380806bbd01724c8064080434f0015e480085f79c4000c0800a3d01213c802408015650512fc80227d7a380014080767300151080220808e7f00054c800203fae8005408004a90078808010080075758b420800e544b7c005e0800b992c0568802c7120d00034048e2800c8501368001e08019cf00098c8184080032b2f92a480620f1a90021c27a178004e0384ac02a0352c94022e55aa400004080003d4f4a18808408000b5076fb0801e0286bc004208155f50000f0801e081ac4700012c800c122cdc0012080214f157ea8804a732a84002208001c900d260803cd2424800380800d790ac018801e0382e40018405a54005208064f9000ca8800e5866cc0144cbcb9c013c02bd64006808010af1f150481a80bf0ac015c,
  0x4105680024022710000608136270038948026a1657800100801d7501fb48807e0804879011004805608110c3004f10800a08166c1002db4808a03781800185786e8006c08013ff01d2e080b608104530015d4802a02bc60006a555744004e054630000208007370124e48130080003b08001990c1a05006e0800371084b3080100878c550000f0830008000e300fd5080740800b57143108801e067654012a662778024c080125319f50080085e6f3000a20801db30021ac802a08ccd800100801147008148809c58740000a40801307006118813601bf3c002c3c7874003a080026bcd668080180800b03020910801a0807a4b0064dc80580802ba9006534800e01acb0000c8ab348001e57c01c007206e888004814d0e800b207a5a400320800065078d4082140803ebd0008e8826a0843651000204806808050ed00ee64803401f65c0026222ac00034,
  0x73a924007808008291743dc805a1aafb8001c08214ed000180809cb91be8004e08075bb001164803c044eec001a02dd000070080029531b1e0800817c57000240800dc90bfbd8806409810001465b7f5c000426eadc026622efe00154080014b01db9880de68f13c005408013910014ac807416e874000a0814def0009d8804a92659c000a019ad00080154c1002ce1e4614006c136914007e0800097037380800e80105c00180800d8b013afc80066c32a800424b31e4001008003b301656c809608000f1045df880140808909001e508064082ab1d0007f8800c08011c500def08024023d18009808aef9500002880e4125350004828d980036008002ab7a9d4080640ff91800e004d1f800540802bf90019d080580808d910049208054cbedb800260806295000b44825808e4b4004e08005bf003f208034,
  0x14014800b00801183015658803408002a1012300802008003d7080074b0047c100d6188f640002080143b00343081745cdbc8000a08005fb003fe4805c080a4d10061f4804008019931b13bc802a080290300dae8800c0d80f0001e080dccf00339c803c1864a4006e0627e0006008002ef0bde6080280e36d000f0080006b051150803e466c0c0324080023b014044801c19697400120800061161250801e0802851002d3c804a0ba2000004080025110d3e8804ab76554005a08048f70047b082442920f8017a080170900a35c82000801e95004c64805203f81000080800ce54772808006091e4c900002c80a00b04cc001408053b9004b348040080189d007ca480f60800515061c208002080132d0cc3bc80761168b000381918c00010781fe00012031a1c00920810ec100041880100f1158005a968dcc001e0804ee900a39881884917f802220800f6b00194c800c,
  0x600858000c0803c0d003930807808000a706144080023d67e400760370500062080474d00446c804808690c002a080050b53e6d8802a08001fd01b91c807c0813c01000bac803c08038d5003144804808018eb0010a4801e08024d900c0a8802608031f70039ec8028084ef91000054803e644b00001604107c001e080c763000d68803c0800cb3001320806c03d9c80116080123701cde48064080946d0001d4828453ae0c0222080264b001f28816c080374507a1f080425e041c000c2d20940066032688004808001b703f6488060675f4800026e4a8400a80800095029f2c806608029210007d8807e082869d000074802e0f06000014d3406800781b7e5800640801163001f20804e08ba8b9000024803e08003df14574880220807b3b00090c8056080c5750009088054086a9930000b081aa397ad4029a0c79e800be08001c905bfa4803c0c8eec00d40a0d540142,
  0xca1a27000004804603ebc8001408088eb008d10802a2bf91c000a080050318db488096022344000c100001108000897e98950020080179f044a2c801c0800d3f0cbc34806002b77c007a67a188001e12965c00701dbb840122a44c880598080005908003fb03ca99015e08001e71d57fc80b8080082902c10c801e08003350e88c080140cf3b8000a03d2e400320565a0002808152f30026d0802c09b4580010080009d01ffc8805402a270007e0800355080db480482d1b6c002c080015b06d004802808410710003e48060b50eb4000e0e8de0003a083a795000144801a04dcc8001e04b13c0088db768c005008316250005848012abb67800b21e803400b66605c80046217b840260080582b001234829422d044038e0306d8004808046270385f8801a02e31c00540810d350025348006aaa710002e0800427080060d0043ed0036,
  0x804e8502267880160758ac0062080a3c7002a08801608010fd001adc80a808000470a52948030080066500de9c8006244bc003202e0480014808008e1045930804e3703d4006e042338000a080006b0800133023fdd0098b89ed4002e13a5080042080244d00186c8006080049300e80880020800d2109319480a807c36c000408004eb069b1c80380f7594000a0353b8003005e18800a20212dc000c0257ac001e080373f02709080080800035048760805a0803d3301570c806608002830855a0802401bc980022081426300090c803e2d8128006008001eb8b8d2880dc028e600384080299b00868881d4080b0e9000210804a156f34002422fb340018059aac000c156844005804cd94004408007130c9a04803c0804f63007184801e02f120000c23c1f8008a01b5e4005e01c068002c0cc0a00064080207707d83880aa,
  0x960808005a08006112c687c8036080c5d7001778825008002f9052f98808c080e4490010a080100837bd7000780809002eb600086080dfb7000134809a0803d3f00ca20802602227c004e082f9ed0000b8808407b9d000160800a6f00296481e808069a3001d74816c093e34005008023c5002e4c8012083eb1f0000b8801c138c60001e02fcc40030080cf55001f5c805a082714f0001b0804a8d3c1c005a01de1800a00801021005a48821e0b0bac0006080128f051a4080b419f208001ca2e8e0009843f490003408006df4850e881ce8655b400da08007ed04f61881f6089730f00002480500800abd5258d4805a038b1800120800757005a94801c61047c00080c334c012c080564d003f648022100001735ed70802401fc38002a44bd94003c0801fb507cfec80c20814b390004a881c2080673701ef94809608007370063c881a808002e3582678800e6f64240012,
  0xce428002a08002bdb7ef3c806a103230002c08011a12951788010020bc8009608019cf0e889c8054080881b00039c803c0804eb3002f34800608001df24a44080180802cb300057080c808086e9002200805a08057af000d24800c01dddc02da19968001b2919c9403ac080116320cd248048180000552812c806608008cb03cdc880800ac23800164f533c00660800f0731cdd080500802e6f020d10804e08494c500013480060805aa101a3a88018080022301da58801c080003d080006d039e41000808002c5080034701df3100481b03a000042b15f80036782dfc0108029f34003008002ab0122dc800808c522700005c806008016152b957c801cc642cc00320fe710020808020a1000840816a129bbc001008010250986ac805a08032f30308b8801208020290044dc806e01ac1800d60802e0100051c804e01d5b00032080016100a7bc80be080138b026f70803c14af78001ea4829c0062,
  0x5796880576080144d117ac4801e08001b708004a901ee61006405cf58004e080031314c3ac801e080085d1c0440800608005c90114fc804208000530fa9b0802a2d28d4005002db1400760806c29000a50805c08002d701a6c88094080003d08001f3076a7100801154300066080063d005f148018d31d7c000a680fa0006204b94400a2187fa8003c080102509d8e0801c08001cd031968800602294400240ad5a40114a88c34005408000539196ec81ee040ca804020800805c7021480400813363001e6c806005ea0400380800c3104d06c8018139c4c004208002b34bc940805e080194900134480146b6524002208012713f64f88042082088500015c8006023c58000e0801a17000b148004080008b08004d5039d2d00186f9174000c02b6440024831bac006e08025bd03da18800c080ae2b0006208034055248007208037490016ec80060801b37009e88808c1d9c30009c,
  0x800139407f4080fe0800e4b49a36c8078329d74001cb1861c021c0ad49c01e2044c20002408091130004d8802871f3b8003c0f8610004e08127bb000f6c802c01d23c001e0394a0002a08047230003bc80060812c1f000a00802208618400780a2112500000c81b608035650007e08062080100f00dfac8012034178009a097a583000024815608014b1057b28810e0812d9d0002f48006ae26d0000e08546d300012480967f8ff800422939d4004e17730800660819d59001b44804e0954e001e46c0fd8000608362b10001bc804816220400142896dc01022643b001b408475ff0002b880ec081dfc300019080be0824fb50000b480020803095011090802e0822af30002dc8032128210001603b13c005a037f50000201f1fc0048863c1400180507f4000c0807efb007ea4800a08013eb034440805008034af047ae0800c,
  0x80040903abf0800608002a5048b94804208001751a310080200800371322640800ad0185c0008b6a4f4001c1fcf4400200801d09001cac801208003b900c4008010080003d063c608042080214909dbfc801408000b3d8d2f48016080073700e2f8808a080006504070481f4085994011208a385f0000a880067292dc0036082a2ad0001b0802602c62c00480817dfb00013c802e08004c12036b881ac0805d7900452084b00a6d80009c0806c7700023880900800b7b538538800a1250f4001e080f6050001f88020085d2bd000028805408006a10800755003ef10010080010d192f3080360867b1700023480240800119588dec802a09deeb90000188006080b57900033c800c31707c003208050710265c08070081286b0004e080b00c7a0001bc08054190062a8808238dd8c0048060264001408038b7058894802208ebd8005403a26000da084b3b500006480400f25ec003601cec0000c4adbe800b4,
  0x23e0f000883887a0006807c1b000a6bf640c001a1f71d000720807e43002e3c801e08000a708003fb07e7f10034080ef930036d880327ef824008208077b900c4e0800c230c88001208089630003fc80180800eb7027e0480ba12e1c0009052b4e001768888fc010e03663802460643fc00180800f9500455c801c080222b01dd54803c08fbd4005a0803b810037388024080834d00111080182f9100005c0e2678004e084ca830003bc84206467ec0052092658000c1bcdb000140804f870004b88016080d20d002124805a0f5a18000608006230688bc802c039784004c081fe8500012c8050080ac1500080c810810706c01aa080010f065f688016a6da54006608067c1008fd0800608009a300846c80c00801541004bfc803808039ef0032cc81ae0800ddb00b41880c006f88800bc080086900b62082e60241bc00e62400b8001c,
  0xb5770006848f9a000400800a6700bbe08002a25774000408000e3019bfc801806405c00920801a0511bf4080047303c800020328ac001e0803979004a38806c236da000720c8de4900000480160803a6d03a350804a0802395000acc810808000f108001d306c3bd031c08006d900e46c802a080062b0088e080020800b4705c90c804c0896b7b00006c801431eab4021c092ee40178089f6400788002a4000608040b1002b9880322c8954001619b4680008080062f03c3988036080276b00645480d80a594c00160800c77088f50809e0800a7b39a5bc803a0800955028560807a080758b004e34805408012fd01ed9c80280805aa300027c80060cbc280008080be8b001ad882b6080075709cccc81ac65cf8400766b71f80024451f20006808000e3017ad0802e053d9c005611cc6801b008025b1003dd8807e080481d000394808e08000350a5c3080140802ddf01736880fc,
  0x820bab00009c802c111bb400e20800757753c00802ca19f9801c2082d9f500007c803408129d90001bc814a3ccf780042137e8c010e94d838008c08035b700b1d0803a0823bc100048c805c03279400160802dc700199880c64e438c024e080090700541080fa0801ac905a3fc806223abf800400812fc1002658807408001610868f0802202c2ec001408036bb00052c808206c4e000380802719000710819e08006fb00a784806c7ef28400a208042070032f8800c08010f340bb80809c0800e4b2d2c3880303fbcd800344e6d80001208d624000608001c100d23080365938d400f60976069000018808002bcb8001c0800017168b40804e08006f70027b4801e0821c31000e58801e080374f004eb480320800b15011cf880482f04b8016c0804d8d0330608276080253101baa4828e01a2c80018081213f00022880440801f01008de080de0801139002f3c801c08009ad01ba44801e,
  0x14017c000a3c4ce0004802f4f00024080421f042e888054085e74b00012085d8082ce450000d0801e08035e7022964801608000c7027fd880020801fbb001514800a0311100012080178d00c06c803601abe0001abb10840004205764004a08047fb00049080a00815f97001bf082042b5ca80050288178005e2ceaf40066082fd350001e080c204f7fc00220800053080019116da49000eaaf19400063906b0004202ccec001e0801d5d000850802e0bedac00080808cb10002fc80108b3014003808005b314d7dc814211aed0042c080017501411880da7e60c400b401d4f400ca08000d308001f7028de9019a080b1b900049c801208da70000408046030011b880660803c010287c48026117350002a1eeb24012c0800f431bd09c80280808df50056c4802ca98f2c000a084722d0000488002096cf0f000014801604c3680060080df3d0010f8801e,
  0x800653003c08800635995c00d208009890042f8800c0800c83191d1080360800907003e5c801c0800e1703930c80140804325003fa4803a08005d10e8ad080a20824163000a2c804211c38800062afd44004a3489e8001605256c00680615a4001c0800f0b004ee480060800175080029500f5e900208d00b800d01ed758005008040430025288810080094d0038f8803a4f842c00029ced10002e08005ad00e544800eb2a158001c080010d0800185032a010012081afa50006e480020800f9505e62880640800f43007530800e122354001e080101f082a68801c0800a57109680802699bb3c000a2b3c200012d68ec4001a0554c8002248bfc4000e68e7a8000c0806a93000d10800a0800dcd0095f4801e059d000032020e0c005a0800d212051f88036080020934128482281e350c00ae08001a3011770809c08011a51b9ce8803a074fac004208008bf007f208056,
  0x8007510022c08006022834001e834518000c080067f715a2080306000002a8e122c0480802333086330801e73d804002888feb400a2b0e1a0003808337ff0000d08004029028004405ee20001e14e9fc00184ec43c0004a2705c001a108a58007e08005cb5c777c82a6147af002fe083092f000714800e08008bf004898800a53862c002a0803d7b003750804e08025e10012cc80360804d83001c0881680831ff700073882fa035b140018020ba4001abd23000018080012500cd90802a0388240046036330000812e1e00006026b6c001cc3a854003e08103bb003ce0801c323e9800082cf8a8002288c26c00b00801a6b00490c803c08000e32a556c807208099bf00716880e25e239c000e65bb5800360b966c020ab70a4802bc08000ef080011b1a7c01006e02c1dc014e0810a33001ff88008,
  0x69924033e637a1800121792cc00060800a13001fd88018080008b08000df23475900060483ec0036546c20001008019310036c080cc1528980060050b08001808615e30001c8805a040884000c7fd0dc00140803a6d003304801cb0060400201952e4004e0803f0b015f5080de080028700e5c481ec0294f40114080055d0029148010080268f001c4480140242bc00220805b2b0024488048080250701ace8800811a86800460833c830000848006080762d0005d080620800455d5cf2c80581d8b8400320529b80016bd7014005009612db00001c80100811651000a7480420800fa72ab748805a2d7ac4006e253d78006a17c2bc02c437bc24015e08073c9010c4080be020a54011a0806fe30013b081a401c18800ae0800eb1139f8c804e08311f9000150807a122a74000408000a7080021d0d8f3d003850974c000621c2f8000c,
  0x80024b01305c800239193000e4080375d001508802e178a940008041bdc000a3ad6280026057cc40054ca444c009a024d800006080cbdd000a5c806008070ff01200c802a084951f0003608050080336b0004c0815078e620016c1da0a800080805323012cc8804608022f7003cb4800e080130d0026f0801e0e0cbc00460819a4d0000d8801208010f100327c80144b9dac0046080006708000b559ff7101a608021dd000bec806408001eb0146648440080fa25000634805208029bf00b9e880060805f350004748048080b8cd0031bc803204bc680010081d00f0005e88038d00d0800ea97a1c40054080013900ea14801c0810ed9000294803e08019b5011588801e029f24001608009a300e250809c08000bf03031880a408009ef01165080100801d230984908030080079f2e1e508032341b0400a60800209036c6080680812f9b00017081f608015c1005a3c80a40800fad02576c822c08c1540168,
  0x807b770018c480462cf62800cc080279503d830800e0800b5728810c81862f165803341c6440002405a3d800386319d800180e17d80028b660580006080025f23c9f4800c4e80dc001a04129000902dfc50000a08032f30674c480504527ec002a1723a80012083582100047c81ec0817240028080008bb57e2c84c2153bb800480966a8003c2e8f300008ccd4200028080036d080037700a831003c080014b1077d88026c0fb84007201d228002e0801d63000c6c8026080004306580080360403f4004803216400189e18b40066080048b14c918801202545c00786ce2ac002208028d501c95080c60800e4b00bd24825a08044a504a3b0800c138338000608005c9036d1c80900825dcb000efc801c256af4002a1d9a60008a081a77d00192c8080080044f07a42c810652c9800218080189b0012d081ae,
  0x998ce9000014809a080064900d53085220819c3700222c81920800a3119eb28801e08000df2a29ac8026035320001608011ab01ae8c8044080024b01351c800c9d4e3c00640801cb502a9cc802c080015d02c1bc8042080006d07f490800c12f398002409d54dd00001080c00867c25000050801608016d9007eb48014080526100401c806c17292400360b2bd1b000008801c080069d007ec0801202bc8c000e08277c300070080060800757007c4c805a26b4c0001e0808af500d91c807c084a16d000354801e080293f0432f08092080833300d69c80040563dc02a239812003d6082a5b30001a4802009f11c002a08013810c712080300806a6700184080a0a4d480004e08003770080348014d1e91c0064080062b00cf6c806e5f63380112080181d00188480120800257024ff080020f9aac001e742e70007c080013901ff98801808000a303f6a8802a2cfbbc004e088aeef000048805c08011472554c081e6,
  0x6ac8c00560811fc900079080b808001f3049620830c080011503700881da0800c0700fffc8020080771d00022c8028034e3c006808017270d2b3c80066cec08009a0800d0f00516c800e08029e3087b38808407709000b45836d800540316c00052080246b01c32c8134d4f53400182aa5c400160805003000b88804e080728f000c54805a4a5338002a0802c1700f4bc80240801bc512348c804a5567c80054080e09f000130800c08024170174f8804803d02800949bbc2001ca08009a9adca2c824406a29c0158021a94007802574401ec10498c003c0c2aac9000004804c085b54900003c8044080b5990011ec802e1286b800120f036c00440a0eaed000014804033116400780800e6b2283548054cc543c001a09a22000100800293199ec080082de7500048095920006408003cb005e38800c08e140004202571c005c,
  0x2594c0034080112d001f8c8006066cd8003003ac0800b60a04ea70000148096035750003a08004fd00411c8002080059903cb18801c1103400002080af0900184c802a089707b000068806a0807fb5003234801a03e92000f00c4000003608098c3000fbc80e2479bb00018080085f0f4aa080140802285001088800401a43000389ebf000054176b88004c08000b308000df03594102ae080fbb1003de48040080c7bb003e6480b00201bc00d007e3840104020e3c01fc0800e7d48fe048008894014008405bc34000a080015b0800283016f0900365af48c004e1e1cb0000208109d50018d4802808009eb01479c80566b9f90009a8b9fa4003006506400c8081234100073c802408029750021ec804c01a4e4013e99c15000e41c9b4800260800469005344803c10e754001e080181d07fc488016080c893004fec80681617bc00b8,
  0xb61a40058080b11d0079a480501dd2ec003c1c537c001e08069d3003908802208001a508fc04800e08014332546d8804c3c48000006081381f000474801e0801feb0016088002c37ed400ac0804b770004a4803008111df000174804211f4a8000c0804ded0302a0800ca80af800a2080065504aafc800808010af001c0480160804d590167e8801e15a314000e5855f0006608044f900148c803a08000ad0152d083ae08096fd00d7dc804a080068539fd40806445d2a801c8080017b3b81e8830c0611700014030db8008484c520001e0818f3b0006948012080016f093bc0800408014cb006318801a0800355005bcc80120800b1b0045e0806008005810134e0800a754bcc0014d0015c001814185c00160e17f8000808009ef336de88042027ecc0076059a78003c14dc3000da0d19fc001231688800360801741000ca4804e08007cf04d530802a,
  0x22360009608178790022ac803c0813d2f0027348496080fe57000cf080de0801163054054805a08006cd00e5e0806e0c0ab4900000480060800f5b0017988012080399100086c802819518c002008000830a454c80b4080064184a97c802a080b1bf00018881680800a490aeba880c4080eb810007508018080098f385ec0807e0814ea50000cc8006080187f01b588801408049ab004c3080547e212800600258580004080001f08001b14cb721002408053e90205c88248891cb8031844b448006408000351347f0808c7af0f800222b1f940006084ed55000168802c080079d004f70802801bcc000140b9a3800240997f00030044d10008208b8fc3000054801e095d0810000308002080175d0191a48016080001d08000291c8001007408355450000e8805208056ff000834802a0829a3d0007e0802a080a3a500078c806e01a7d00058080008b08000e302f04100d40802f6f000628805a1a8724007803b9e406fa080021d1167008002,
  0x82bf010005a8801e12925c004c01d3c4004408004430da6d4807008011c330ddac8080088563f00004c800c08001c10084f48040099054000608001eb12da88801e0803d3301710c802c15927400060800b9b03bca880122b1c5c00a20801b4101ffd0801808003f1020c20801065184000780802ed301f050802633f82c001208000e9080017f0d06610016080016700b91c806e501fe8018602f0d400fa5acb88019a43b9ac04181a9d84002a0800cc7901920811a080033b008664801a0800295006e7880220804b1f019554800808013570015c4804c094c7400240c43d4002c34f6dc00040800dff01b84c80060805beb000378808c08b02990000808072080010730304c803a0800d0f39109880960812bd1000384802a08046b1003348801a02c66c00160800043bc824880622e9994001e0800137033f98800408002d718504080020801669001e5c8060080068500305c801e2498c00030,
  0x1824a400100808dd900027c800c18fc5400260801ab902c7288048080de590001b8801c0800dc9001da0802a08007570724d4802c05db2c00300800f250013fc80d25805d001aa08004eb170cec83c002896403cc07a33c000c080042d5fa3ec802e0800095258810802413aaa8001e08008714150ec80060800a49936fc080260803139001d2c800408093c7000b94804e2da7d0003c08003d700f8e8800e0802923039e8c800a08013df00a4b8805a0a1d840014242e04002e4ded1000662b97ac0030d9ac4c001208002092a5460800209840c300001480189e1eec003a93d9c800420801421000d8c803e080b9d1000488801cbd95400006080e915000144809208000e303d270803a08001a508001eb0092dd003208014750051088052a5137400d20803775012b10840e06168c021c036774013804a1b4006c0212c400060803f7d000a3880441617400024,
  0x577d0000a2d8364004235d108002c068b60001e080016f03044c807622ab38000c0b2260006808332d500053081d8080055d009f60813a0800977001e1c81020800bcf0e0098831c080024b0245d0819a082ef030003f480fa785d78002408022f702cdc080620800e270328b4800c2436c4001c0803a6d013eb480667079a0001212d53c00062a62d000741757980036080015b034f4c804c08038e10120e48050322f84001c689364001208012b3423d08800208013d91b6efc80120800cf100b4a0801c08017d5015408803208866fb0000ec807cb3ec4400080c538c003a0801c4b03a758807842dff8013a08044bd00e5e482da342ff000842e8c7802725df37c00160803419002d1880d21fe1bc002a080f1fd0028e08006092dc1f00003c800e0950780018080004908000b3c470c900240817eaf000ac0800408011a503a578803e01dd940048,
  0x80010d0181e8803c213eb00048078640000c91dcd8001c0c6ed0001408004cd0048088004080b33f00024080e483ec98001208006f10035ac82660216c80028080024b394938802c0656e0008809c210006e080092f06a92482ca080dc9f0020e08232080031d187284806202b98800240808771000e9080220a7de400240800cf10026948008087b73f000134802e206c58000603b3040008080373f00c344802a0b3f88100000880300800125080015b0198c9003a08002f91c26cc803201c1b0000c530ca800340800209011cd0800608010e701d22c803c08003d1973e0c807a100001ddaf2b88190080008b08000d302755902240800b2929f9f082a00802897027c70800c1614b8003a0d1e44001a080009708001fd0bc0b10010028a70003c02c92800bc2861200030080003d080015d045101000a08004fd00bcac809607d6400084080009708002ab0284590060080015b00dfc8803e6f5be40036,
  0x8672e300020c8016080017508004cd0224110006064f14003c465294003e08000e5080028704de3100580800265008e808026699d4c00047895dc00ba01cd58002c263aa000120842a5700035c8016081cec7000bd0800608f6f4003e081e31d000ed8805808005f3080085d002e3900240288f00068080080f005a40805e08087a100777c80127e4aa0028402f5e8030a0803ebf00267c802409f0cc001e7424400024019e1800560802069037d5c802a0801ac9001078800c0800b5100b8a0809a08079af002cf480c808000ef101bb480dc0800fa762aa1480020369200036116a7400068f090800a8202bf8000a080384100087c802005f17c006602049800ca08158930002ac803c14eaf4013e080029300aef0809e080141b000d34800a15b760000808019a30099d080660813f2b001cfc801c1a5fd4000203086800b4026020005e080a09d0009e4800e,
  0x80003b08899080820801da700195c8006048ea0003c0e25480074147d40001008115eb0001e0802c08d4edf000038801c2a74d0001208003a106a82480aa08001f73c8368812408168ef00273080080805d1901bbc080640800d550072d8801e0801b3b010374803c0800685006edc806208006c50051808024080047f81e698816e4cd4d405040800175080033d0275b5016e05b1f8007008000610d67888006081b7d9000aa480320806d270008f8802e0800cf73b328c802602a380009608008210b653c804c184d34002aceb5a8001e0dfee400180809043008e14805408ecdeb000054801808005170141248002080c3bf0003a0803a08029c304926c80a80800241083c34805a06c4f8001408006a1077d80801c1b81a8006e08d314b00004480480810e89002a448048a2428c00a062919c00da080075700917881fe0800b65aaea2482ec04002c00a2080005311b5c080bc080071f0028b880102eea080026,
  0x84fc33000354802459a18c006e0e22e800723e7bec00240801d87001874808208028d9034008803c080044f015540802c03bdc8003a01f8cc00060801a6b01c8a8800208136f10015a480480802e030009f480100800eb90024e4803628af580006b241cc007e080202d014f4080c2080dd3900013c837008010a500618c83bc0804bdf001b8c802e08007cd0327a8801292319c00022a0b20002a0516a400ac03ec040086181f8801081679f800065092fc00100800e75008b2c800602922000200c45a000160801fff038c4c801e212a4800360a4a30700000c80aa0800eed001e088004080013d080035903b911000c7bf648005a2f8f74005a862530005608008dd002a1c801c080008b355cd4803e193d900028080001308000593f804100b4086c1c1000168804a028f5401265cb50804420800e09227034815811294c01360817fd10000a88014,
  0x1f5418001e05248c0006064be00306081db09000a948492080cf190003b0802808032f300066080f8080346d0039b0801c080c149000258804e9276b40006afbb70007e0802e7901f194800208bb11d000070801e0800c310bc4a480580cd9ec002a0927a11000030802a52de2c004a3665980054039d40012c022c58002808003fb008148803c081f4cb000ba08006080045d004a6480060800ec3001a588018c9f618002a75e5a400800800cf712ac04802e0802e330008588044027220002808003052d4950806292983400120819009000388802408002c503c8e080a004dfa000181191f0015e927b540180080276b00782c848008042050003f480720802e1f004d9080040800b23009018804e0800c9d0e2fa4801408008bf049a0c8004080cf0b007c448024192e0400300808e73000b1c800ca70a6c0032081eee30006b8801e080003d1d054c81a208009890238388006,
  0x80292103cf6480cc0807c490038b487bc082543500037c804e0838bf1000610801c0879d800120800e71001c8c803e039b4800340800ffb0012f0800c05f9b800420802479001af4801208318b3000150802a0800407005d84800e059a200004029c8800240823f15000090801a3ae40400185d33040006080091d20c920801603e85c00421a4b70006e0212cc00c008615130001048016080108506dbd8801a03472c00700800af3015dec80d2080079f0377d0810e85ae44012e0821941000188814867324803f0081c231000d088360080078d026118801e0c4ddc0038080366b006754800606d250001c08005a7011088802a0836649000114809e4e79580012041014000a0800449553c50802c0805117000c38802e080020908002d7018985008c68be4c00280832c45000294802c8cb984002408085db002e7c800a0cc60000120801b8300135c80020800de7053ae88018,
  0x834093000060816e2bf254000208006d3012340801808003710e7c108054080707901b99880460801475000d8c802c6a1b04003429864400bc08008150065b480122b13800004080010f702108800e0800ad9007054801850b714007e0802ac503eed0801e283f6400403699b400300526d400480811eab0004448056081212100041880240801327133310806c0806b0f00059885ac08004490274a083060805f35000f4c800a01f8c000b620f594000a08173b10012c0804e080037700f354800e07a168001602688c0006080472f000870800c6302280014080398300d670802a08000a32e0214806a0800239032898802a4a1c3c0030080003b0800047066b35002c080220f04299480040838aad00011480240805ffb0124d480ae0800aab00153080180822e65000180801a1a1afc002a063b7800220d995c00a4cda2ac00360800223011200804c1005a8000c08008152abbb080aa,
  0x2cf94000440806e7b00ee888010b33b08001e87417c009c08053fb00069c8078083935b00032480fe0808dad0008f880340701700072081aadf0001d480363efb8000020800a6100f17c8036067c30006a0837b2b000384808c08bc69b00001482e208005abca26208066400114000c08018df04042481ea0803ee100c4c880081b4748000a080534702cc04804ec65178007e080161b0019ec809cc91ddc002a067c20002608580400120a5a5cd0000108160081ad770000f0806202e88c00c408008f500200480180800e592d0024800e6216f8003a080001308002c50e59d500480c9e040026080012503b678805808005e7017c8880241e921000fe032da4000c0801ff3003c8c8084082e1401b0071cbc03b202d0f0002660a10c006a080005908003f104bb71001204104c00064a4c60003204c19c000a08015cd0026b8807e0e8f2c00c6,
  0x3a5c9c040408082f9000dfc804801e1b4006a0678780014062740000ad7e31400500804d2f00452c800a3d83d8000e08007130b96ec804c1f76f40056085ee95000188800a0b7c24003c08001cd03a0448012080089b07cc088056032e34001608000651c8810809e2020840036b2e1a800be10e08400da334438000a080157d2bf854802608084f100942880f62d6ee40148081736f00084c82b208092f3001c38820a23589c006208010c9194260808a080f017000244800408023c500132c80324d7ee000180553d00034025a580008033178003608092210096f48070080619d002574801e08008dd011f7080bc02a89800a80800377027268807808009070539a88046080050312dfa4803c093b5ab00003c815216ab3000de08009a9019474813608041f90082c8806208001391f42b4800608003a90d7db882c476d8d000c4080095f3dc4288024,
  0x11cf58001408300230006b0806a0803cbf00153c80b6080006508001a30ec3b10016080247f0010ec808c08028810050ec80240800acf00403481d829924400f20e0bd00208c3eb80002008371d700004080a0081534300030080122b6314000255ec980024027010003a083052d00005480ec6ffddc01c61ebda800068dcd8c003209e9265000008804e01c3fc002a019df8000608027370270c480169e60a00006080c7e10027fc80d223ffd004380471000036080578900b28c8092019bd000240800aed6b9c38801c0822f870000908008083059f00032080120fa394004807aa94008e06519000140800f17093218803a08003ad08009e300434500ae0647880024080019108001fd018331002004d650000c08062530015088060082012b00011880900806ae10153988030051308007008e593d00004880902eb0480164059a70004008000ad080017f0153f1028e,
  0x8e2ded00006c800608016190c10c8803c911e8000020800959039a1c801c070a4c00143a637c005403e71c006a08036f701c560803604baa4001e08007cd0cc6d8807a0832bd900040c803a100005902db7080740b3a08023e0428f404ec2943e400380859f8100002c8024080081500243480048e1604002a36bdc000300810b89002160803e083b86100017c803c080436900503c802a020f3800780844d8004650bee40030046e9c000c137b5c004e0ef358003e02a1b4001e05e3f000160629f400c23652a000ac080e2fd006d38804408005091b2fc080488c159000b4080045d01f1a882e8108b6801c20843c8b00048480720800a8b00737081ce01bb0c0076ba0e8800060803af3007074801e080014b022bc0805a44abac002408004c799e0948066080044f0222d8801e0801a8701b3fc805a0805b4b008b688078,
  0x8018671dcb20802005d620014aa1e1bc001c087862500002480840407640018050f7c0024047634001e08df48900001880800311a800d0092dd80012080060d00bc4c801408050ed0010fc804c44ffdc00180804f6700839480423cada0014615997401f6100001f2556a8c06e413adc016808088670070b480d8080035917e2bc8028080245f001e6c80b62d3d9000040800f3101a358801e1c416c001856e944014090794c003408002e30c6a5c803e3dd368007e08017a500106480540245d4001c0801a7d0070bc81025dd5a800244d3430000e080201d082414800c08477b90000dc8012080031d007a48801e180a3c005e080bbc9001b0084e2163c4c0052100000782de38c01a080016f08004b100a99d00360334e8013e84ae64004e84c560000a08001cf0119f480c6081ac5f00024080aa62b1bc000c080464300035c80e8,
  0x514c5400844ec884004008001cd012d74802c14b84400a04045a4018c080428304005c86bc188bf4000a080130d00c6d88002188c74005897a55c004a08002cf09c82080160800665008c048006080011b00f708802c0805701000710801e0800b9904b2cc800416f17c00241159ec007809dd6cd00000c801a08004cd34cf60807808103a300019080480800175080035b018aa100100868eff0000c0802401e738002608a0b670000ec801c0806a75004614803208005930043d0802808005d500dd40803008001f70b382080a449de48007e773c0c00fa0a16b8009027a2a80008080061f1a23b880186342f8003cae79d000463cd0bc00a80b5aac0014059a2c0042391fd8063a0c8ebc000201b1100010080095510f1d080025b274c003a08007bb1bfcd880624cd8cc001823b034002a080ac37003cd0805408009f52050e880f4,
  0xad30af000008801231955c0064080009708000f1818f9500320802fd1042d88803608205750003bc801002540400080615640046200000b4388408050080080500f02082f808003cb01ca10807e11db1c013e075ee8005008001f30d50f8801209d90400ea8bee60002408018c100eb28805e07431c000808ce040024439454001036ce4c0092080022d1a1f8080700824dc3000f60803808023bf0c9f10807039ae900020af2130007e08097510004dc80d6080dc7500439881560800565038ab4820c080035b4532848046080082100cbb8811c096b1f700002080480803979000d308064080027700a308819a0801a23003ae4804cb1fa44005c2a5c0c00580a323c004a3595c000460800f5b0046ec807e343578005a080f5db005d0c80087817240034080150b2c336480b4091f14000c5de5a40008080038f0088cc8018085245d0000c480060803071003ac0808a,
  0x8002bd11262080de129e4c00fe08027b30013b88150080493d0130e8834e064b04006c50d7240036310c88002a01de64001808001af18b1c4804c201e04001802397c001808052270028ec800c788364005a419ca00008451a3000dc0341b80062048a94005a0800aeda884a0801608008050d2dbc8020080018500ce5c806a0816ab90001e0806c083ea310000a880ec8c0710001008075f5000690803e080591b00028c8076080015d04e13880d213d88c000e087fc2b00005880100444a8007a0803a03001d3c8064080362300402c80d80800a613bc24482e808006fb043e24803802698c002a08fd6c1000028819008003010103388144080009713c3e08056081a12300042480780801aff1f46a480121026a000180804a6b00305080a0025ef0003e1fde24003c1b304c00183b7f64007e027350000608000b502d2bc805e0804b310013c88008,
  0x8000ad0800665014b2d001e0801807069c308054039ee8001e08005770072e4800608005950a1f4080aa081ab090003d4800a08002770373988014022d300054080016f00d2088058072a9800080808d0d000578800a1cbf9c0048081864005a08000c1225990803239222400120886e85000028800a08064750013ec805a04bd2000f00806fcb0030c0803c080069d232c38809008000971567088044bbc9a00066080095902aa7c803a085de57000060810a0806dcf00092c8048080b33f0017d481901000017146964806201ba88005a0800d0f0014a480900820257000a7c810624712802ae2568a4002808013bb04c28481220800a93001928801c1e759000c2080011964868c802e0803ed70030f0809613f464002a08005cb0fc03080441b9b38002e080a32100a65c804408046030003c480460929b0f000018801a14810c00dc0aae37100000c8018080cfd1000624800201d24800180801ec500b1688004,
  0xaaede800240bb0b00042080006b2a414c8018080195b029e44801408108ad00023c807e109fa8002e08016a900567c805a0c415800121cf4c4000208016db0017c08028293d3000180891e130000c081a401c518011c3e9440006405eed8002a08012b5000c6c80a4080357b02221c804c080433303f3cc82a80410b40072b1e53000100801bbf02e3b080848208a8003c08001250b535080260855ff90002e480cc08070cf000fbc815c033994001c080548f000384806e08161a50008c0801e01dbdc0064675c3c003008050c90078cc80183ff81c001408136f9000fc4802a0c0c5000100804bf7002df0807a01b934010e0809f8f00310080ac08001c90331988096080036d0b3ff48128080801d015f2c800a080178d0c7d588338469ac8002e16fcec008402217c002a135270001a0814fc000a09652800120ab55db00000c800c,
  0x800287087028801808003b90072f881aa080112d00b284801608003c70a234880061a3ea4007e65490000ce266984024c083659b00082483d8081cac30002b4800c396394001e080229d03c18880040879c000fc0801fb5001158802a25451400600803a67020afc801a0f9580000a080011b02963480360800ddb1d7f00802455aef8002408027b9088ef080121a595c00205aadfc008208007c31621c8805408002dd6659a08008080374f0006d0806a080207701493480e608003a141f51080240800fd1000e78802e08e314001e080002b0e565080845d9948007a2eeefc022e0802eeb05bd08800a080254b01b75c805a080f3af003ab08012b2302c001e278c10004808023c500e1c08006c7224c014c0800329019b2c80b80846c9f00036c82240819f390007ac8052026dc000180800cfb0886b0801401a1880060081ba510000b880240800dff006860811abb6a54000a,
  0x80061f0040e8800a08009ad00aca4800c080b76d00024c8018080846500ec4c8032082edd100068880ca05ec2c0002021df0000c028fb800583a1b38002a08a715b00005480441d5ab4001c08000e50115bc802a08004070152408066080582d000d148008070234000a08003b9011af08006069f24000264ba4000220803cb500968480321337780030056ff8000ac026f400800961047000014802a08c8d000600800ed102245080fc01aab8000409da70032680960c00349e3f1c00509d8cc400fc12e43403f6b956580010080003b08002e3310c09006808008c3008168800a42591c002a70788000120806d0d007f748074b7487c00040803e090041f4800c081a44f0017ac8044093c609000034801e0e68f000700492f000083ad320000ac0531c005cc937f4000a02544000de0801c271089b48026,
  0x82b87d00017c8046035ac00012366d74004215fc18006208021c7006e4480120e6690002ac3ad8c000a08003cb016428800c08069b5013ef0800e02b1d4002a08001df00dac0805e080012503c1d4802401e7bc0014080017506af548048080eb3f00511c80a008000fb080033700f0fd00320805cdd002aa080b40801e2b0174388304080015d0e5ad08182900efc03fa0558d8000c0803f9101cb6080180809e6f00dad0804e08003fb017e748050a398ac000a080aae90007208056080a75700046480220e0430003008004ff013fb0804a0a94e4001e08045f701b2c08064080247f000c1880381b6598002208009ef03afbc8006bc4af8003c08009a304efc080120245ac00020800c833f75c8805a22a68c00280800c4104b8ac80260800ce50031b880220800a3d00261c80ec178bdc0676080052f1716c08024080006554385880060863ac700015c802608007c31732a080bad674a40072,
  0x1b9bac000819ec940016080637d00b3d0806805ab60002e0807a1b010d04800e082a72b00015880183fde38002ac5d0a4000a0800a9f1deb90805008005cf1bb4b080760ccc6c012e0f3ff8001e3c0c8c000a084f1ab0000d882520807ba10003cc815801cf4c031808045e300624481320808edb00ec90802822b5a000f801e850002a081857b0009ec801c0ee794002038827c001e4a4e08001c0576f0001861ef00001208001cf03b13c801e058f20005c080069d016988802e1ca67c00420c9738002ca39270002a8e79d4003618edb0003a080153700d2fc804208009070d4268802404b7b000083d10e001200433a000401c062005ead6828401300801cf9001df480444f0d6c003c08002954d2cf4802a080009501e80880523ec28c001e08210df0000a88050159ff80006,
  0x801223117510810244b944002a080215b0e5998809e08053fb000344811808000f104a2bc82f00761ec01ba5b8f4801280804f810010e88004080285d004260803203c22c001e038780004618bae4002408001070117cc80a208010e7025c38803e0fcf1400a208095e9004c888006080059f0069dc801ea659a0006603d8a4009c027014000a080107330d4e8805416f02000380e04d00064123138004201f80c00120801a171122c0802a18a764001e1022d0004201fe3c0026080092b0124a0802402b9d8003a08011d103fef481b61a3808015208032ed00b79482325eab500036024e7c00442260f40168080052f01234c8066080253d003320811e671c7c00a808015bb0025ec803808000df65b0b48004080011b0d5a748006091d3170000308008080c137000f80802a0805713002a5c802e08003df0800611008d91006c982db80006,
  0x8010a301c8d480a06d1cac001a0801e490e179080160804307028f14803e08075bb001ac8803c025330001209accad0000148066087f6c30000e0807008001a3056a0080360804897004d7c801a01b1a0001e08a3dc003608440d50001a88054080155f0c86308034080010d080010f04720900e00351b8010642bb5c022a08017cb0e65a8801c080090510197080261dc464001c08012d119e294802008013eb000d3480305062e400540d7fbc000a0963e77000030801a16241c00d615f0300122d8637400ac0823a2b00039c81943eb32400522b1cb8000831f6b80046081019f0002c4801e05a9f000680802173003880803c080274d01328880e2b5a64c009c16c6d4001a9b9128004608032ad04d1fc80140800fb3002b8480540807cdb0005e4804c080297500ce04802c056804005e08021c10067b080b4080ed590028f8803203c9ac0060080069d006f4c815a,
  0xac2dc4028208095b7000578800a08e1ac00180801a6b00615c80140820eb7000574801e023e70001c08da08000682e69c01140807d59001b0c801a080004f080007f02cfb1000a08019fd00909c8018080221b00f2dc801882a25c000c0801a87012264801208585130002408048080229d0202b080680800b6f013d60801205131c000c647494001c083cd8d0002f4809c0812c470000e480fc0805b6701d8448044038dac000c080b83900169480ac0520a406cc0800e2701aa0c805c080263500b06c8022042ab0001a2d356c005404df5400060843c87000218800a835584000e0811fb3003ce8807c019ce0000208012df32d7948036080156b01c0d0802208046430303e4803216a4c800100d6b18014a1eeb5c003c08037f1000cb4807a080d06f0005788004080244d00a3e080560811f5100015480402128ec00ec08000a7258f8c800408035e7004c1480f00e90940008,
  0x1c5d0001e102d2401980806b3900a6cc80360876b3b0000b8808a08000250800377091865008ecd58b8004a0b7bc3d000004802884dc7400ea08f2d9500003080020818e5900010c80a6cfb70000120802b3d0273b4802a0800371026c2880d20802c93011bd4800c080c9df00645c81b60800f0701a220806e08002dd16fabc820a0804d9500071081d40800cb301e1b8804602664c0020bad24c003c080059f44165c80dc0bf85c00620806ff1000578806c08028f7007870804840dda001fe0806caf019244800c0802735000fd4800c0800b470e00fc805e09afbe7000018803c080492b000540802a01dd6c0036181080009008006cd29d4e0801e0802af1098d6c809608008a51f6278805655bfd400d6081be1500066080361ef54c002408008ad01d1cc80de08062db000e10808012e8d00072c92a74001208006d3423f3882ee3caa8c00222dc52800420f1464002605df3801fe,
  0x3af8c00500804ed100040c81c203dad80300080011902cc68802248171c000608016130034088012080422904788c80501589cc002813524c002a080327703b97080620c8678b00000480a2681e380328080010705a46880c008005f3051a68800830f2980010080091d009378809608149ef000204800e08065570151a0802803807000140b1c00f000008806a100003d56ceec801e633e58001e080037700474c80060800067080044f04a1f100547c23480008371f380006080004708000b5223895004c1c0ddc000808006b929747c8016091d1af000018800808006a1002f68803c1f8f7001240800d13003a688230bbd5d80298080098502011880c80edf88001e0516ac00ba080061f00a148800a0b1d74013a0feff0000abab994002a08000f1080fe8800c0804b59009930809e080162528cdb480160827f3500010880141b8e00001c080c34f001ab8803c080fc65000c308020,
  0xc7d5440066080042704f728809c56a7b0003608018850de534807a0801d750f09d084b095215002101c56500012216524000c3a7944009408003e50cc7a48048081e2bf0000fc801e08007e104e0008066b999dc0018805f44000c0c6d2c00020e4668000a1a31240008155734009003551c000a08000892b5510801a08025f905b7848016081201d000210801e8b596c005a08265810000c0809608010850012cc8026082bcb50008988076080079db06bbc804208006d306211880060800e2f010f2c80660f8580002003d9400022080096b02e674801808058a30005c48008080180700ca94803c46f474001c08842b900005480361531200006080a79500995480ce05204801bc081b5510005808160080028304fec080c2025f0400beb586c000424348ec0066080069d02e4d0804208009a902ebcc800e0800239080045d00e4d1003a05b11c0048,
  0x8235850010208002100003d0ddcd4806408005bf2ee12c8084521a6c006208009d9004df880be08033d306776481ce080026b00777083e60800a6f007f1c813e0814ecf0003b88006927cf40004ccdf140018202884015c09119eb00003c805a0d5f48004e080ca39000144801a0800bcb246e08802408092c5000aa0801808009f529a4708028088a93700012080060778bc003c021bc4004a08001af03db9881321145540004080e46d000f54804a21d288006a08173f30013d480c20308f00480080006d08001376f559100e4566df80072162e3c002a1599700010080444b04ffb0804a0ffff4003ab082d800120814cfb0005dc801e080010d0c95b880720803ae10469bc80ba15b490004808dd800026075b5c005809bb14000608599450000d8801e0800ac1001fd48006031bf0001208019b501a2ec805008008f500e3ec803408012b9022bb4802004ba7c0058,
  0x352044010a08017630024b881d40803c4f0024a0802208015650035c4802a0f0df80024080022db4ec40803008003971df460802c081c9d90007e8800a081f54002a08001d3036a2080bc01df180016080045d05c04c801e082c8ab0000c080d20800199188eec801e08005f3007560803208023a703d15c803a082bbaf0000a8801408043070017608028080683901a79080420891639000054803801bc2c002811640c003c26df24027e0af8f09000008805a080205f031bf4802816c47c001a230ea0001ed94f84007001d04c00540801231004fbc8068080430f00296c809a08006b900cd3880e607dcec036c02ecf4016208125650001d0803407a1180018167778002c0800241008a808024053588001e3e7b540022096e33b000018801208025270044ac80140800c61002bfc80700800b9b0073bc809e080035900f370800a08033730379ec80183fc57c00067323000030,
  0x807019000914802a08004a90800641006d2900040800167080027700b5b1002c01fe68006c081d9cb000be0808e05846400a808d370500003c80a208a49fb000030825a080128f0019f4802e1fb8a00012079b9c002a0802e39009948805c08052db0004d08006087ccbb00005c804203fe200082080fb4700204c821c080033d008f648116d2d02800a605e1ac00f0d570bc00020c816800760f6f6c006e055e8000c06f4a00001c08ac9190000a8807e204d14001408021b3046c04808861c7f4009008001f715ab8480320800199080061100e771000468ede8001e06c954004a0701080030080006708000a34eccf9003a11c46c000ea4ecd80060371cc8002e0e4a2c00ba9e30b8018e08011270016ac818608aa90019c0801837002148820047cd58001e0475dc000a0800175045978802a6f2e74001a0800059114680804e08003fb09760c80c4,
  0x812f490003cc80600802429012114803808134510000c480b808046250044f4800e9b1b60000a0800dc7001fec800608000e50ac38080240800cb50011e8802408011ef276c3080080800d690770e0805e099e7c004e08010c10df908800c045390001208002ef02cb14802a525c48001a080e095000a34835e0807fed01489881e2080475d00df9c82280397fc0090063fd4001034970400742ddc3c003427882c00080821e890001548082080017f00b130801e08002f90051cc804eaec228000e8e78240012060dd8007c080049308007d3005041003c0396d800181b6ac800600807a9b019878800608360110000b4801e08030fb00e01080863269d4005432bb6400e2082ab6f000b288080080380500482885b202d244008e080ee63003c488020080c24d000608802e08032ed01746c805a031b78002a080028d049104808422c80c005608006c56bb3408028920e500002,
  0x51c22c001037137c00ec0801d23000b9c80125be808002a197cbc007e0802c590151a88022080015d00df8c80080662bc00340800257007e9c802c080fa5b000ca4809c08069a3008aec80220800ed504705880140800ec30141508022082e12f00009c80740801ab104dfa480108716ec005002968c0006043e680048080146b079228802a23950c00ba0af3c001360803c3500137482be0802ee707bd38801a771e0c00e808000470af794805a17c0a0008003aae000060608d4000a0828f810009008026235d5400640800139012504800601b36000c84e3e900084123e78003601cc94003a082ae800240ae8a0000208005cf191f54800c080fd990046cc801e2357d80078a885e80156081e34f000e44843e0800097549110815608322cf0000ec8006080ac9d006c5880be01bb1c005c0800b93086a74802a0809409006b50800a,
  0x8018c10e5774807e08019331eb900810608003591a5884800208077b3007010804009369db000030808cc9a4f800a208ef35f0000148016080035b080051500631900c60801c33000a14801e1b26a0027e080163900b29482d612fb98006a08000e501f554800208009f70080e0818c175f28002a08024a1001bbc8004080158f190ddc8006080010708002570140a1400c08016e5002598800c2e86300062506d6400280806109011e74807e067da0000c083018b000078803001e5880006ba0ec4000e0806f610002c0800408004d5016ed880140a9370003419cba8018c08000f12a9bd080320800aab09275c8052080980900f3d880060800c61004e3c803824e3cc0022080184901e0d8800608021f50f417c803c0807d75007254806c080042700a41c80480800071040df480b48087dc0018097157100000c801a0800be95048b08046080124100305480e002437c005e0802e9d0540488402080904f001e248024080692f002f4c8044,
  0x810751001590800c2e8cd80020222b48001e1df93c00183b9654000a0800dc9009be8801a026d34001e0803ae5036fe88054080006106ce00805208009ad0648fc80080808015003cc4801808004c708e354803a080161900c468803c08007c90278d080200814c59000110800603865c007c042ffc006627b760005408005db0065588038191858008a16845400660801cf3000a18825808055b10042988592282c24001e0dc2a80008084c1bf0000f8802a0818de70001f4803a080005308000ad0e94c100de08018d9070bfc804e9cb958004a116fbc004c09124b700002480320800359037108800409dbf0005a18bbec0026080035571813080c008028bd009e908070085dcbb000090807401d498003c2837f000040800f5b08ee48808c083e39900013080060804261000a3c8064c5d65401025ae9280006081e7630004bc80380806901002fe4801e0801c730efba08072,
  0x6cd6e8003408003290083408018025a1000740801d530114b8801e080028da866dc8094080330700045c80180801105002244803e0808c0b000688807657960c001452684c002e01cab8001408058a900c50080040803b7b0239588048038898000803147800ca057f3c041408003c7033cb48362411ef80018080010f011218800ca406f0001c081a77100010880140a6e04f000010809a03213c001a08006fd0022a880ac080448302c97080080800161089360804c2d67c80024080001708001677f5a8100260889ebb000094800601a138005e080a6bb005ff4800208000bf0184488004173be000140819680024019a500046507a440032284b0000360d0ec4004c21924c00449a5994001e081d0ff000a58803c06c740021408374f9000258851608017950015e48074a8868c00480800577d310bc806408002e300819c80140800ab50027c4800a,
  0xbb1c8001c08000b508000e306db010044083c78005a08040b700b15c801e20b498005408002571eff20813207234c00cc0830eb300004c80ba0802a6d000cb0804611a00c0002cef7200064080a943005988806c1842c0006001f98000e0080015b080031d030ec1007008005151c99e0800819c1f0005208000715d1d948054080363b00699c8060965514000208beb0d000040808a080b32d0084bc809003275c000a080298f04789880a82f4f78027208b2a4100004480ba080993b0087b0823a080198100337481a40a9904000408032a700e52c80c00807db7006e64801e506a900036070f8c001a0412d000400800c8905a5d080180800097091b00801408004cd02f338801608000c7044cdc806c080664101df9480181252a40014080038b00661480280938f40030080de19001dc4802a044388001e01e1d40084097ca49000024801202e050001e0a40e6500000c8056,
  0x119598049e096f5a100000c80360800125076aa0802a08001e7007b84802c027c34001008073c10006548014da1ed400f0396944001828ebbc002207f728003202f01400240591c400729ffed8004008ec68009c08025e100063080200796d00096622f3c02800800779afdbec80a2c00d2000320801ead00086c808e0800dff0064e0800ed33f540042082362d000b80807e08045f5018844802803aaac00d20bfa9000200802ba30090d08084080d4a5000ad8802201fac4003e081a4b30001b880340800af30095a080b608076b50141ac80885efca4017601c41801c008006a30053b880200800bdd0036c88006024a540048083f3d90000d480520c2928001e080089f016cd4804e04686001ce31998c000608008f90ed0a8807a08004250ea54480840802c9f007394805e0800281427080804a83bc34003c080af9f0001e4801e,
  0x18e2a80012464bf400de071078003a08033f1007aac814003590c0010080147100a95c805a1010a000420802f11042ce4803213a54800184bba380010080501b031de8800e080f8710023bc800c0800e8710034c802a088f70d000020802427f0f800c408062e90019b0839655ee940308080063d04166c800a031e00001a0cc4c40010b558c400c258e3b800100800bf5002aa880020800a1f035044803a7fa49000b60a35640016049c680044370db00024d5c9c8000c92eff0001e08224a100125c80340800e6b0045e4801ac7f86800ae33850c0030080a1290001f4801c0800e3b019f2c802c3eebac006601fca0007c5f28a8000c0bf6d000663be02c01220852f570001008028c3c5100032c80c840076146d60006c16efd8003ea300ac0118136b54002a,
  0x802fd108b780805e07557c003c081037f001cbc80600814155001ddc8002080b105000c58803a4d4e4c000c08599990002948054080025f008a5480ce0a6388003c0800191d6a240800a0800923010af4803608003a10087c0801e64fb240006187c9800300726d800480800a6104c51883d2080079f047c04821609c85801b8109c28001e08d4eed00002c80160f0060008c080221b023ea8803a08000c105cd84801a080629b00356080060800cfb02933c801c8513ac0038081d327000394803466501c000207ed00001c08000179e69e8c12279050400300802c69000d9c806a080024100e310800e0327f400ba0814e0d0005c0803a08014d50d5b348008080456100385480301c21ac006a08001e700cd68801e14277c050a5c81880008080e14f000c88801208005bf0237bc80a8032ac400f68f45d801000801999024b58806c0198900042bc46e40032,
  0xe5cbc0018026ed40036080769f000480805a6add540038181a5400542db80401a4bc7d24026408013d9003d6c8330080266f000794803c028a8c014a11fff800ea27c47c000a1578f000120c435c0032080451300fe1880280e542800020801e71010dbc807c1ec264000c080004f08c604801208003b308003c700aa41005a080010f08006490131f5000e080050b004c10803aa3d52c00660804e9b012bd0801e02d174006e08005031f3a1880340800a6f0387908072080055d11625c80563dd96000ee080015139aee4802408003f5122ed48048080062bc8553c80300281340036081dacb0007208012080028d04f074807a08011f5004418800a3b2b2400140b6644001e08027af0a9c308094080026908002e700e26900960d805403fe08001b14d9d40807e80b15c012c181cb4010819039400e4141c5c00183297dc0012080015d1030408060,
  0x805f11000df8806e08e6db300001c801e0712400046080013d08001bb07a125003c02cd3c001208001f303a4288048c27eb800140800cf7018d60806008043e7000be0804008000590800065047fa1001202ee6c001e2afcc000320801085008c4480b208032350006188030331338001e080009508000c7088c45001808058f1003924801208030370a237880ae38fb2c00420fb2980032080439303efbc800a0800035067890805402353800366f8d3c01d0b4480400821a32980014099e2a5000010804e08231250008d4809402c5a40018080f5b7004f148170080070935b4d4851c080524b00f4dc8004981edc0030048abc0078080007f0211ec802a02cd480044080040f0075d08040081b16700009080320839ceb0005cc800a0802e7900c5e8804a08ebd2700001c8042080001f4642008010045f600054080131900ae488024080022d9df17080668105ac0024080015102fab4801408ddfc004c,
  0x1c46c000408013af225ffc8012045d5000d43de3b800a60804be9001284804e0801aad02eb608066123f54003c0417e4003e02b06000102e4400000e08203400ba0414d000840801981002ff880400838c270000d88144168ea000060800647002604808a081da050002408062029fa4005838bf14009008003590d6c8c851c377634002629c698004c0804b6d020d3080da080a29b0008b4800a0818101001098801a7c615c000c393dfc00401f131c0068078b5c00045fceec0024080a24001464f3f4007e080238f0100a8801204808c004e204dd800303bbfd800540800bfb00425080581acac0004e0804aef01f404803804759c00360804ab10037b8800c0807d33005e1081f86bd2c0023408066eb00a10881b07f2bc8026408000f103ac10801c08004c70161e8801208007e10e3bec807e,
  0x80010f08003fb0284110368080091d001a20803408002230800295036cd90032083b8db00029c80b40816ff90029ec802202c1a8005678533c007e0800a8b067fc0805208017b3002cac8026264350019c07c8d800060800167080039704d49d0006d13b800008080c77f00313080060e68c4003c03f91400040368c400bc4e235c0012080004f2d6668801e036424005e081b9c5000450800c080472f0006d8802c08ac31b000020805a0802b7b00322480e227cca800bc0258d000a644ca0c000e0801e0b05c278806a0810b83000354801a026680005e4a5c7400900800d8102fc7c804e082b44100007880f2090234300001c8102107660013e0cba05d00000481b40801fb5000d2c805008005fb0d3634801c0805d4100174c800608018d1006ac8801408064c70021108024026b1800882cac18008a08009f5094164800e0800a39508348802e897c6c0038080060700d39c83a808ca8c0078,
  0x25b480062045c5c047443ff7c0054080ec7b0004dc805aa23b20001c08019ed0fb748805403030000260800eb9077504801c01e12c007808202810004ec80020804337001b88802a0803f4100088c80180810c9f00041c80640d4e44001e0800b23a6b600800e7f1914002808005090041f4802a076740003c0801d6300595880620805a5b00425c8010080560f01623c807e080046306a54880362bd604000c080dc5100012c806208003a90349608568c816f000383c85a000282298f000321cf02400660b6c60003c08001c908004250246f9006608003fb03e69c8046190b30000c08013ff00178880122aaadc006c080018501449c800c080031d0580a4802a0800b6f00777080ce02d10400d60807ded0026b8812c03b49000060802737000b04804e0bf7180050080125317057880360802b33002354801e080e01700020080480800c7301909080d20806811004144820e,
  0x3bd9000240cacf800140c496000100800097025e0080300807267009de080244008d8000c06054000020d0bbc00640800049080040706942d000c6ef64c00cc080051502ff34804a0815a91000a7080ac01eee8003c041160003c080113912c1c880b4080047f420a8080fe08027350023fc800c083a5310002e48090d6a15c00040415d400180802dc50227348008080064101016c801e080577d0002a8801c08027a7010a10802a080015b08a0fc8020675004007e0800053080015d06610101060258b400c28d8930002e08002a508532c805a080000b1e366080840801fe704ffc880aa08007610044cc80a6bcf6b8006608000a7058c14801e028b9000f00a2210006c0824cd7000198801a080096b18ae7c82403fa87c0078080151f000bcc8022400e30000e9aae5400280887edb000054801e0808159000408800e04b4dc00480818e630000ac8046d526700024,
  0x80060d0800653003fc900100800151080032b03e4d900140cd2400054d6a078015a099c6c01bc08029d5000b94801a02ca980004080042d04c8908014080305b00ed3880520800be91b4fa4800e01ed28005aa1774c00460806efb0165d8807408010390f0e6080300826db90007c081060801433001cd481e0083f4810003fc800e08052150005a880400804f7b0011b8803808166a3002e28802208013370020c480b617eb98001204e88c00842f858c002a08011e700162880284eae48001a0d2c7c009c08000a30a3c8480120836215000088801e08492a100011c80660245b0001e419714002e080002508008e9061b4901703060c80138080f21b0043a881260812be300022c807e3855e000040800eb9035c588068080067f1224288034080c8810001e0802c46b628001c183330007e080033b02006481d60803a310003f882dc01bad00004024348005408292e10000c0800c104c58000c,
  0x80003d08001cd2e6d79002a06a06c00a62713080074080065510ca508100080001d08002e70a16d10018080006d080016125c801005a03b814001e08024bb085f50801a08009359ee0e4801e167920002808932f30000f08012080044f09af8c804808cbdb900003c802c080034794df5c800636fad800661df2640070036edc007208394b10003788342ce45f400b4426ccc01107e45a40010081737d00021c808c0aa564011a0870ecd000130803003f8900004080095f020bc88042080017b0107ac8090088e79900002482fc0804d81000c2c800a76b558003204273c004208055d9000a308094c24e88002a3e30940026080023b08003370092c9000a03b91c00140800745581e9c807e08000c101f930801e8689e40028081a95d001d7c800e4ea53802ee40d7dc008205eb4801683cc348003c12d620009c9af758000208001a32988948036080026b08003f5020c690018,
  0x103aec002a2481d000a8023500005808000a71b67b0803212701c01142136340004967ca4002a080042d0ba2e880c8080139f00ca58821a080010f0208d4812201d7200042083286700004c8028925b840032020e5800400800649014e98800606017400620484a8004e0803277001e8c803608000d3074e9080882ca24000e608015110053fc807c4d6cac00501d1874003608004cd2185308220080031d017d30807e08014a10022a4805c72d97c0004080060734116c801e080067f005b0880122a7974004408004ff002e5480a24884680010080157d001308802a027e3400020804bad0007f0806c080062f085d18807238078c009a08006f700bfa081dc0805ffb0078f882d4080002508000890bdc0101105259e00048082dd0d0008b080100800511269eb08032183f5c000496fbdc004808666eb0000e480080801777060a3c80420845e00174,
  0x71ba5400221579e00024080156b32251880060845f4f00003c819208027ef06fb8880120800043080005946b2ad000839c5d4005e6e2cf8002608003f507385c85b60363c0000c0800e1d004398804409842970000208010080046900bd00800c080083f01a838800208e855900001c800c01eb8c00820822cd900019880320df154000607be08009a4546bc006c110bec00140f99ec001e080118d002c0880be29d264006ed50550009418eef80030080018503634880200292e800540804be900536080543d8c08000c08000d308003e50245e1007c0805999001cc8856a0929a6900003c802002259400469ef5c800020801915000a7c8006080052704db488076080094d002d24800cab4c44005008006f1002774801810cf7c00362044b8007c0800b1b06828080da08254150001cc80f404019400c6034668002408004b103a0b080200801159000cd08096,
  0x94fcbc004408018e50397f480524b43c801525a05a40048043b2c05c2080195b0cf1b0800c731b0800682c40f80006023bf400040515c4003c457adc001208003713a0f688042080adc300141c80560c64e80004029fa0002c09bf263000008801c08025cf0040b080aa3b82c400dc080065b0d6bb480aa08019311e145080b40833cad0001b8805e0d4f4c001e0a2ab0001808001070cac208018080281b0409b080380800aa913838080420806421003f2c808251ded800540800f4300705080744abd18003c248090009aa3f224035c034d9c00521ff860002a0280bc015e0803199031870816e022e4400160a3db8004a0807aed00162480600800869cea9dc803a01fc8000060680f400ba396c0000266f70f4010007c764001a0800043049e8080541815b8004c072240000e,
  0x3db54005a0801aa70d7e9884342fd7000390055fa000180800d4f005d50801001b210003223b4b4001208009a300ce98802e31281c00960804645007c8080081322f00016398c040018081003f0004448018080d8550012cc803c08003e51dff1c802a5cca4800d80712c8009808024f7001cd8800a18258c002a08045e30011108050037f700022080035f1948d480020caaa800280808fb300061880c647f31c0014080052f020614800a0800239010230806608497ef0003fc81e20800c61004540815c08016e1000c0881ea29160c000c26f064026008015b5072de4800c0805453005eb480dc020d6c002408037df000fcc80a20800a6f2adc8080628747bc000c08029050099d4802a5d1a50001008037490760b080360802f2700170480300f77c400025b75a0002e63f3b4004a0825ef70000708084086f4f1000068800612bd940004,
  0xb278140006079740003e0cdd0c003a0800b89014c70819e0c147c01e20803f7d0182f08018d9c160004866b570003c0800445004f8880400863e800121c6044007e08016f7000a6880a40802a890044b080acc52ae80014555110000635aee4001c08016250b3f6480747f3e14000a0ce0700036080018d04190480509717bc026e08011d73e5698803608159cb000e1c80300802e8500188480429b8968005c0800c83002a80819203d26401140801e250017ec80e808001e700a4c48242087f23b0000e0801e55889c002a044930000cb5cd7800580803635000ac8803e08038d7003ed480160805a010003608024080013700e5388002080ec21000b44803a1465e0005401f728005408005cb00bf1080661c7b2c002a082c189000b70800608006ad004f2c80360805d4f0130088008098135500002880e80758580002284c24001c,
  0x7685ac006c0d9a94006e689b60001e08eef4000c2a76e400100231b4005c0800dbd00175c809aa1f700005405f0e800060800071d4c78480b0052d3c0034080157d023cac80122210a001740805d05000a08813e019884002c0802ab9003fa4807e08295670001b8803c067070002a08031450016ac804c08141290001ec807e0801e71005ef88038418c78003a020424017c0801ae300302c80460800859003360804246fc74008c080214f00092c802e088ba8006e084ff9d00008c802a03fd58006c08000ad2e9fa080185d44b000300801ea102ad70803c03657800429450a402d00846831000094814a080031308003b3005621006a08003cb004d0480aebfe710000208003a108003a900c79d0052080130d027618804808865610000a880ce0800a850050b4803a280d28002476a6a000321ceb44001c0f3fb4001208001df0079e0802a,
  0x8024af001af4805a080010f080028102b2f1014a0803c5300e04c8216080340100fb10801e15f12c001a08079cf008f2080047e52f80056080007f08002e30b1db5001e0893f0000408c448002401ed20000e044e0400720903200096080040f0df45c808809f474043e080238f0fa39880300248e8000e5d2b3c00120801ab90099e88046080191b00f30c800e02566000a61c1a2400540800065080019919dde50060080138b00198c801e080004f080015d24aef1000e1fec2c009a080001d098be08020b38ee0001808019a30155b080300d5df0002e0800e2100204c802c080b1d3000aac801e0978a00030080021d0e740080540ab50b900000880124016e4001202927000900812ac10019108024080dabd002008800c08370d50000b0819208000c7080f1482ec0640a40188080118d452a3480f05e5b2400b414edb40004080285d007014803c0800443003fe480240800bcb40f7ac8030,
  0xd3cb40126088e7f900002082a41b6fd8024e0801f9d0017b4800a0802bf90013f880120815b6900057c802401d27400c802a16c0004080041900a47c80262651d8005e9e2554001208007eb16c2d88060ac62a8000601d7fc00262ab8a000300800595097b80804e0800f070636348042115720000a09d3b3700000c804408017410e2534801608008f9004668806e1e7c6c0082098b3800540e6430050a4fe24c005408003cb007be480084f1974000a080474d025710800801f3a0005416cdc8003c08008215ea000800c08003b301f8b880409e32f8000208d23c1000014803001f5dc005a04ad50000608164c30004ac8024313094003c2c6d5c00120912e00024290228001e06864400960804633038b70800a08001b10800373008c4d007e87f5a0007a03e3cc0024080065b004064806608003f50374d8800a,
  0x17e09800f601ac34006e03c370001608e674001213b1e000020857bdd0000f48006b5e1f0003601a24c002403598c002a239858007208000e308000fb16a75d005808afcc001a8e31c0005a0199f40040080826f00039c8026080015100eec0804008002e31608c081020805d31000edc80b0081027900173c8042080279d008068809c08c03110000a080d2080c853000b2c81b60803c5b004eb082ac0802e97098218806c72ede000180428f0001c0905f17000018801e08021590090fc807e08070570006c0800214756c008e0f282000200800853004ae0802230e73c002a080241700124880300845e23000108800608000bf08000c182386d00300e5ddc00a21b44b80126019c2c000e08000353e1f108034059f58001a08000a763e67480640801e0114abf481220800241080049300fde900340252c000083c5f5000222e805400540801b0509a4dc80ec,
  0x475780006306434002a081097f0015f880b408005d5002f208082080074b3f19ec80bac6caf8000c1fbf30014008003fb6bee50826e0800b5d621444801a0804717005680816808004fd3f73f080460ab774000201e82000043214f800740325f00016080006b0800097024d1500240800c25010494800c02fbd4002c5040940072080d405003f388066081b8750001548052334818009e54121c03ca080044302cad8801208000fb021dbc801a080010d188ff0804601d4cc005408011d70013a4801a08046d50009e88064024060002c08014a10047f8805203a5fc007818e19c005a0800011556e00c048080010f00f030806e08014d50c09d4800c0801aff0032848004088854000c09c75c0002080351d014bd880305997c8004e0802e3704bae4801808008ef02a67c836418818400a2a8e6a00002080173300f6c4811e083cc3d0001e080b498e5180360,
  0xba32f8007808003f504019880a0082162f00013880e62a042400b80c21840396081460f000d20800c15a188006608018c7000a74816edabce0009606813c00a41128ac00120800347051e18802e08034f102a09c80020800841001b088066033c640034060e9400380801f0d0009ec8012080b7950005e0803408000d303e328804a88226c005a13811000240800611015bf8803c080079f00b59080300805f3300247082ca08003e500c14c80f64dc71000840838a190004d880580429d80024082cf170005d0802432f4d8011c238990032a024634006004bc94003c0800aed00152c8016080c64f0003a880241254f000360800b7b382254802a90b4f0010e0801d2301a754800808001df1b77d4804c207b4c003208017f3002b8880040832387000120802413399800ba01da8402c60800c610026f88004079ad00024081780d001b488050,
  0x24a4b00042089583100005c801c163cd400480800a7f023cf480260736780006034bf4002e079110006c031cf800422529b4000c080221b053c648026080006d8e00f0802e08023ad0dd37c802c0800ae703b5cc804661d2500024080059f0430988090862b7800200d8ba800780802ba300548880400917f8b00001880081c2e98001c08001e702a3f0801808000290800827082b6101440887859000048809808006232cd1488318023b4800420207a4051608336ef000578800a08002871bc984803c080010d02e3ec8068a9cdcc000a08016e1000cd8800e0810be50004ac802e0800805247ce0805a03fb64000e0c311000163bfa24004408016db005594808e0800d87014280802023dec0001c08000950b5ab8803c026f7000182425e000860b407c000a080024b08002f5025141001808001bb0858f0808c080843b01571880be2a3b9400140827bbf0001fc816e,
  0x13c454000a73f81800360800833443d54804e3b88f000180599a00096099155b00000c8024071d54008a08002ab0071288264030cf000680e4580002208008bd0094ec806608001f305faf0802008204bb00011080424010fc005408096a7001834800a08000b303e73080b0080c8cf0012b0806027b45000720800f1705528c800405b614003e080110500e828829e08aaf0b000054813a1450b800820abf84009c89898c003824424400460afc80005a10000476609cc800e034730004208001c903df7c80661ff8e00052080829300b244805008019fd0ba19c80b408024cd00065c80880803c710005dc80c808003cb0098bc8084082ae6f0009a4800a702318007e022dc40014029fb400166414780008082afd10002c880040802c93087930804808fd00015e038f0c050e0804efb0067c8810a080156725b9d4802808e7ac004a,
  0x2f0b40090043534027a0803cf70004f8801e080330700534c815208006a30e13e8801c0811269003090809008017e90cb490812009bcd0004e803574024608003fd04fc68801e0841b21000384807a264488001c080289f0a9560801e22d184000e0415d800128243cc0006080006705c1288040080038b1b9378801a1d2904000c08001cf112d6c81c60d1f4000e6bd689c024a6d6e600156080149f006a5c80b40802ba900974480567a36200052080013d00b964806e4598e001380800c0700aa90813e08061cd003a0c803c0bf6bc00a83ef72c003c08002b301b424800a080123701926080240809e2d0001c880180858f0f0001088006082169d00006c801418a28c000a0801a11083160801e23ea1c001a022510008e08252e50001148066094b6c3000018808c9b49b0000608038e3001e64846208016690e3720801c20abe8006c08b8d9f0000308032,
  0x80086900c7e480120d81a80028080019938551880aa081865300080c809a080061f00828080080802acd0011b0802a08009eb8a5bfc804e0801c4b039980800a0399b4002608002a1078e608018174470002208002f5012774809c496df40042034cb0000e080094909f2e4804e550018002409e030000c28458800400800419023f5880a408260950005b08060050030001c60b80800807da1b800de0800a8b001dd4800c020e3c0006042158008a0e553400dc9e56bc03020984f801ce080a76f002b84806c0809bc500dd748060037f7c001c08000c72ac23480140bed14004c26763c003c0801b651e491480cc0801d21062c94802608005f3007c608034080756b002fb88008080015b18689880040803a8700252080420c321c002a080475d0011b880140f47200012080621d01ab6c8016d87770004e054d4400b4081a57f0013ec8068,
  0x8f5184000c080430f008a4c80c6080204700726880100800ffb1c69f880727f854c00420bc82000b40802dd301111883021612cc02282cafec000a08000950575d0801e080e56d00012c80aa0801f67057d00802a08002a10207d4800a0801ab90b0d18802017ab68001c4a2b600006588d140042080f7910062108030180001346d1f0802a3b41bc0024a022c40068085985b00013c8004080098f0018cc809c080031d0b9874802408325990000b4801e08001af090600802a08006a120226c80120325c8002a08074b7009ce480067d1a08009c080059301e090802408be2af000078800c08741890000908002080099b26a00480fa038ef8001a6d54ac001e5cb3b800362a3cdc003c080229105f3a4804e08003e506da98800c082a791000bf08006080025f01084c800a08124b10020d0801808000892df8408096416a0c034208000d309147081a408162a900088882520f78e40014,
  0x4bbbc4003612f1a8007007e64801b80858db70000588112adc2a400e014e37c001c0800b9b0828fc8012080110b044c88803608d63c0038064844005a0800089023a0880be089ef5900009c80740800295bfaca4818a080134f0118b0816401df9800180d75b80096080109303034480160800161576fc0802008ce0000280fb3d00024080033784f8e881100816d53001d38804021a21803a208001c103e69481200213b400ce08053db0095a8800c08009f70ba59080220801da704c8b480265437000066144dcc0022080f241004ef0804a93449c009c167c5c001808b3dc0028083127100018c82d60804513012e2880660801a211f8ccc8026076b2000225496fc007a024278004e08017f310d8dc801c5e149c003ea1aed8002408003d103b7d080162454b400440bebbc0006591a30004208455bd00008c82a0,
  0x800c8921a160800a08000a305ea4c803c080341b003a5c805008024cb06557c80960b38a8006c081d9530006b0802a9e627c001c08010b105a87c803202a700002e05820c000e080348106cd88800c0983f0001e080059f08006df00305d000c080032b009e14801e081af8d001e20802a2494fc0018080bd4f00016c80d8ac2124002e08002f928311080fea250b4026a084de8d000380831e0a2cc400ae0712a8013c080205f006f90803007131000380835a97000160805e0e8dc4006608038dd0219a8807ac6ef74002a080d3750012b0801cba94f80038080025100bed88010080004303d1e880260800821109dec802e0801d7b0c5d60802a0839b33000384804409b7dc007808003292d41e4809a08016d326a1e0811a080006b0e295c83a22ac378003019e70800b6082fc4001e080025f02be20806024cf200016080290506b5d48026042608004608011473faee48044,
  0x8003590800511005f21009c280000795d2a8c02813b2280038214fb8005808000950f0048803208474d9000074803a08002230f8160804e080082160a31481bc080187d1a526c800c08015bb19406480501bcdac002213fe9000b015b77000040802bcd000888805408010c907efc0800c0b3f58000608029870795548032800728000c01a920001e0805b97013bf4802e080275f0ce4a8801e0a08b2300000c8072080235301fa2880060800025066b7c80060338d000061bee8c003e247fa8004e0226dc004818277c00520802113003ac8805046740800a0295db80080062d58031631055400de99af5000cc5ff14802e808590cf0000a8806c0808065009c9080080933f33000020809c01aff80088080017f041208802608007c9010b7c8006048ac000247a4b080030080ca4b000998802222031400060800cf70123d880420800943957c248092,
  0x2981c00402d08dc003e0826a55000068809c0805897001450801c09488fb000018811a081fb65000294806808030bf001ab485c20801b2f1e4b3080c808051c1009ac080040984d80030080a0ab000168803c0a5d20005a231dec00125a8e38006e2c7bcc00a6086e5a9000060801208001f72c492480382e69fc0048119644001c072d5c0038080044900415480060802abb026f488016753b34000802c8e400300826d8f00072480520800b2903aae880b60801241000cdc813c57f0b403e40802a130044f481b60800233006ff080120800aed1a8e84803e080263f08cd10806008035d50195d080700800053066d508002436bd4004808012293f83cc802208000670deb28806e8d634c00f008027b306b6448082153dc8004808000831559288020069c68006c0813265000190800408276e30004f8805611dba4005a08022ed00368880d2080ef4d00512c819e08003f501b9e882c4,
  0x35084001c08004c101e87c8036030d20002a0802903009e4c8006080006b0800241023dc1000203388c00b2080002908001eb397c690180080120d15f498818608006b9221ea4855e08051e30113d0803c08004cd0237188024146cd000240800c31027ee88080083933500018880280801bd9001ea8801a01be9c009c08007f701552c80360800b472d4d20803008008c30449008012080023906f4dc8034080245f00324c80081f6364003008033eb00377c801e0812c49002038801e08012b3012b8480280800d2d678dbc817408006c50028148002080089f0720d0800c9e1b08006408001992beed0801808037a3066540837208001910a2f6c832408013ed076f448026080c8db000a18805802b63800623b3f14000a083d4b30000c0802005f0000018027e30004e0813ab7001744800a080102b0beda080260433dc009008021af000a0c808808000970b9ab48012080156500288080329d72dc006452be6400b00c25640018,
  0x806e45000c44808404375c000608018e503bc008088080160f02901080360801e07016374804208001b10132008024080043f2791388014110cb000520801fa5023ff4801e2130f0004e08121750025bc80200801169016964802404a8fc001646faa0002608023830322fc801810513400be1192c8003c08004bd08bd1081020800a57024054805cd9fe7400343654b400420a1a18002008001eb080023b00dd79000a08001990202bc807e08009fd003a08806e082f8150001dc8066c8d1100076b5fb24003e09c7e808460cf8a401329b5cb800280c77e80054080046312030080241efa3800241ee5b00014066b98000a0e0ed4000e11045800120825b5b000224802417377c0036022640001c08001c12c1e888036080018d47dda4800608004e100843080120920d51000024800e169f70005a7535cc0066086f8570001108006,
  0x2db40001808002e395721080900650d00014080892d005248801803cdb80028265cf800086aba580040095f580012084309f00006c80780802b13000e64800808040bd01c4e480ac2c0004006208011a7006518807c0807f87003f00806e08008c30203a4824c224c2c00e80b2344001803d3bc003c08004eb00351c8036038ad80038193748000603fa1c006a080071307ae68814008004bd08007cd003e0904149dd95000189d6d8000220a0f5c0024080045501c5e480780bf90400ba085e69900003080420800679021f0c800c083f1b700045c800611b6c8001e8da88400683013240058098f1c010408010790032b480ca08071fb0144f080380488600090080312d001000802808d510002ab85cb400180803145025434802c4032f40010080166f0141848024096c9eb00000c802408000a708000e50182f50026081e8b90002388462,
  0x8fca24004408000950b6f6c805a04fad800cc13d6f001980deb80000a037d4c001e0800035115590807e08033b90088d48122080229d028b1080ae54d694030a080161500168080c60804f8700bdb4802a080f4ed0001e08032067e9400ae0283a000d001ac4000a2093002100000c801a81c428004005ee1800ae080026917c73c800e0b6090002e992cf4001408002e7019e7c800c080b71d0097cc80480800a574d06bc8016080065b0a7958801811830800481d58a800840801871132ab080020811f0b00046c807c080bb1f0001448038087b15d00003483b40b90857000004816808603cb00005c83181d1b8400580803cd1050f1c801a0ff128002a0800b3f06223c80280586ec005008009350029cc80580801e01006b04801e0840a230001c880060222e400060c90900018033480001a08056ff00042480160802a65001920801e08000fb080015b03243d0012,
  0x16cfec00aa08b958d00005080fa080015b06129c806c080074f02c37c8122080bb2d0027208268036210004e0801f4900cbf4803808000c157a2f480064f25c8007c0199800054654fa80012080085d01babc80140803901005744800a080033d00f16880860a94740012232448006c2ef8b0002237b24c015e054d1001f008001d3009c90813a0800b9b00aa6c8018747d6c00181f628c002408007cd0a7b24807208005775335f0800a02694c00620876aa5000028827a403d0402180cf31400124091300022da094c00244eb52c001e0805399001698800c38e2300020048910001c06ae78001408002d7015e50801c08000c703ffa881560830e6500074481bc080c8a100026480440298540030080136d001b44803408003b909224480060443e800360839f4014c1299c400120801357006d70802a082420900023c801c,
  0x9c34a8011a0502540024081e92300008c805804c2b40002080dd9b0040d88004082ea7b0004e08024ad59f80120a6e6480078080108501a32880540810c69000900807a080069d0062ec808a0800283080035b02b619008a08269f90002e48028080f8dd000294801408008e10033a4800a080564d02398880140b92d00078080008b0ccec084c808011e7000d3080605f7fd000340800b9b7d9208801a08205c30009a4802e07ca580006082a2b10003fc800c0b80d4003008000b301abbc804e0801bf7005f58808414a0f000020317d4001c08009f50276b48044080aced0046f4800a0aef7800840800683004fb0807207bd8c005637e560016c089db0500004880120804ffd0367bc801a080264b009350800a08001df30bafc803608002690158d080d408000130800053d12a49008808000ad03f408800203586c003a08000470a0c80808413a2c802d00800cb30ad7a8801a7b3e740024136d24004c,
  0x330f00030030330008012ab10003c1e741800660801fff10df54803008002770694c480760800bcf2145c0804ab0caa40042080e72f0005d88006282c2c001008003473c98948008032be40060080026902e87c80220800059080020b15faf9002c080135d0ce750803c08000430b5438802ad8fab4002e2876e8002c08145070000b08094087085b000198865aa20dbc00b6235b68005a412cc4003002e97c00900804c5700430c80060800f0700186880240800abd00754080062abb4c000a08000ef0800665019321001202df2400241022c4004208000e9080062f01f3b10002078efc001c044c64004408d92c006a28c9c8001808002ab0763f8801a08002930057a4801e080aea7005a58802e080368b00a9ec8032d19a98000c08009d902e3a080240d39d800527d0244006c080808f000abc811a08025f707c7b880d2080008308000ad158d6d007a08043250040f0821c,
  0x81f29500086c80e20803c6b000ca8801e40b5dc00020398a8002a04ec94002840e6cc004208001150c12f0803608026d50016ec8006080332f00787880026c8c2c00160fa12800380821563000118801810725800960826711000274806c08053e900148480c008022ed001d5c801cdb5cac00c61f6da003680a322c5000010839608001012e1b8480466487c8000e0968a40040087aa400069afc50001e1502f400260c0ce80006080024b00b4bc802408047170003f480c42ec7dc002a260ad8003008000470589f8802c01a200005403e7c800706cc528000c2414a0008a08004e1041eec808a0dd028002a080059f0a26fc800802c5dc0046473c2800960800061050f94809006cccc0636080bfcf0057f080de01c4c4001a1ff5e0004e2cd52c0018029954002e08000490b62f88024,
  0x319fc0002ad2d3c4000c10decc005a0815443001160803c0801ce10012688054187e80008208013bb060bdc802a0800dc90ebc08802a9ee374002668af880154058b60002c085fa801020800f2500e74c825603fc7800d408000bf080014b02321100b257de2400540800115080031301c73500860380080204081fe790000d08096080024b0173fc8064080155f000e7c8090080232900354c80180800e7d00588c80448343d4005e4ebb98000e1d27b4017208012b3002b688002587104002211b44000180804a39002010802a08000fb080016711cb150008080014b02551480caa110a800fc080429104f6208032080092b10c7ec803c1e9b240316031f08027c4a856000022293f4007c0800a85001b9c8008080b39b007a1480100801609020c7c805608001850ad2e880ea094eac500002c8004080b46b00024c80f80802ff5005834801c41c52c004208015050399c08032,
  0x800443052f60801c080371b0515588030c9b23800140800139080017b093b21001e02998c00b80802f410005ac8056080011b024b0880541440e000a00e1120009c0801b730243d88012080015116e47480360800fd107003880060819787000e7c803608002b3022860801a080a87d0025dc800c08007c900a7e4800a3fb4c0001208001fd01842c80140805e3100e41480ac0ffa8c002a0800ed10c757880f208100c3000284803619695800cc79066000ca0801a6901b27c807204de3804f80801d9f0b9d4882b208115930026ac802a1c5540001e0cbeec0044080bf390009ec80180801a4d198ae480043cf8c4008c08010510149d48036080565d0028408034080194900a99880081d92e800240801d7d0ffb00802e080166d2b43c4801a3bd710000c09d6f590000088006081c40f00010c80360e63e0002408012df0bb47880d6080033bc5663480629c0248000a080efc30005648072149fd00038,
  0x80eae50033ec80040812d7300024c8056080035b1a4ef080160805567003ad480120801a031cc5c0800e59157400060804b0700dd0880c0080a0b700dc7880640800e0903a890801e033edc00264eccb80078080156b00329880ba08059b3014d7c809a0800c9d00fab08146082135b0000bc830a0801e010034b0815c183288001408003fd08005510037f1000a09d0bc008005b24c00b8019eb400800805ed9009614808494e05c001e0800ceb00f7288094864fc0004408008bf053428807c57dd4000380800295006670801607335c004821d404005608e4f8000a12368400060801ba7000d38802c7daef000360806d6100f37480340201cc002c0822255000f34807e080127d005828800408c3400018080005308002a5045cf100b41555380008020828006c080359b00094080165afc6c02844c59d4039675aae0000a0297cc005a080084100a788805c,
  0x1ab180090047308003008044bf0100b88004080041b047850801808011d700300080500802e9702cde0800c080016119bba8803043c28800d259395c005e0804aed002088802a0824feb000a5c80a808006f11698e480f808001b70d28d4801c9c09fc001e080010f0800151029581002c082021b000098800c0478f0000a080099b5fe97480261591d0004686238c008c5c4c4c001c08005a701ba4480300800175182c94801a080028d00d4c08024c64cd80040af2d380164907130017a02bc7c0586089b8d300009080480800b51002e20804208002e308271c80fc08085fd0008f4804408006a100c56c800c08000c10148b4801208065a1014e60803ac6a254000cabc3540008,
]

theorem S0 : RSFrame.seg 52065209000000 52065209997536 0x410400000110500114000114100000414410414410104114551554151155550115554515514415555555555551515555514514515514515514515514554514454514555114455554555555515515104515555555555454515555515515555511555555555551555555554455155555514555555555554555554555555555550555555555555515514555555555555555455555555555555555555555555555555555555555555555555555555554555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065208991808 0x0 D0 8025 = true := by decide +kernel

theorem F : RSFrame.finOK 52065209000000 52065210000000 52065209997536 0x410400000110500114000114100000414410414410104114551554151155550115554515514415555555555551515555514514515514515514515514554514454514555114455554555555515515104515555555555454515555515515555511555555555551555555554455155555514555555555554555554555555555550555555555555515514555555555555555455555555555555555555555555555555555555555555555555555555554555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065209 * 1000000 ≤ n → n < 52065210 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065209000000 52065208991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065209 <= b) (hhi : b < 52065210) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065209 52065210 RSData.cov b hb hlo hhi
