-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999818
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:03:26.237919+00:00
-- url     : https://prove2.me/submissions/7aede0e1-94fc-4986-9be9-82c183ca87c3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999818. Every even n in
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
  0x80b3f90009ec82084f8d14004a080279b014750801c0804ec1000558803208009ad01bc1c80244e0c3400040de12c0012080028d056220800202ffa40028cf8afc000209fae800ba08019b1001f0482340392cc00546582dc002a2ee23000e8080153700396081e833e230006624f9ac00345a28d4003c5232b400260802ac501cbf8801608054610086f480300804c670004a48008080010f08001f70ad0fd003c213bbc005e020388004e0d1bd4006c01d04c0332058790000408002830b0c8880662d35f4006e0802bf901b340801c0acd5800380ab5b99000008801e0a1e54000a03cb88011cadfd70001e0802683002924800c097803d00001c801e08013d90e3780805e08003c7018dec80021000025320140801c127458000c080006d08002590354310014080006102e748800a2de13c002c08019fd008aa480640803581077004948e,
  0x84045900003c800808159e3000f7c805a080285b000da0804c09d038001a0800d4f34943c803408002dd2c1c848002285ec800d2289a6c001c1c1b5c0030061d6400320806011003b388084080260f00ba80807008000c509c4e0803628347c001a080013907fc00801808000670a705080240807b7100687880780800e870080c8804e08c1db70000348052038f280152033e2401389f21ac017a08007f7001c1080c00b2c100036cd000400dc080184301b5648042819498002c0a3d50000411a8580062282ea4001c01be64000c08047350387fc80266e7da80268457878003005311800ba01b3fc002408003f106b07c800603057000780802a25065b808012080348b02186480022b35680052452c64000c080207d00de0c80360800fd946077080d42db33800b807f2480056080052fcf40f4803417a3fc00f8,
  0x1f998005618572c001608009a913f08080200800a498cfd40801e0769ac002403ffd400286f39fc00d208000111de90880021fc744012c08007572ebfc4802e08051170005d080244672f800322825ec00c62a48c805c40284f0004c0808b210002b880144bc5b0002208009f500762c805617e060000a9f096c00309a5fe400600723cc002c08009710c211c80600804f190285bc8006072a18000408027af06f3c0800e0801f9d00ced4806608015f70a5458801e01dcbc006a080089f07ce48808412e6400012054b6400320e6a2801240803d6f02949080b46850c80042080011508f25c802a204db0012c080335f000f78855832155800ae023db40002083a939000068807e080050b00c1ac802a08000c102198880240a36f0001e03638c0036080060d0f28d88010080041b1c6758806e49ca440034,
  0x38aa8c003608063e9000a80802a4e87e40038080f5630019b480221477f80024080015b7c5ab08018080002f330000802608274a5000074805a080c59f001700800c51db68004008499db0001988006094e7c5000024801891e51c00181ddaec00500d4b7c03d20395f8005488871000880802987003c008206079aec000a233220000c084deb7000348813e0996cc00ce0801619001df0804c0fdea8001e0803fad002f948014dad5cc0004a31e74003802f06c0084b0d50c002a3906a00004dd78e800064a7abc004e027270003c0809025002298813408307810001908328080195b053d0080180498f0001a08ae8a700001c80220801fa50040c880da08032b3006874814816587c0018073bb40140089431500001c803a0800b15017d90801e0801a2303bcf4803e080060700cf38800a080241900069c8050080263b00338c8016,
  0x80074f00328880ce026194000a0578b800060803cb50030cc8060b7d98c0032087f709000028802a050d64001608054df007608801e0800d1321bd3c80ba08000a3209658807208ca2e5000024804407d02c0136059430032608f464004293a900013e83bc3400a00d9cd4000211cb40001208032e9003dac808808001b75df29481222f3998004c081405d00051080267007a400280e7a5c000608054f7022878801e0827c170000cc8038d536ec000a02293800680800e6b665038804c08001eb01212080600802d1d06dce0800e083eac00644e495c000e89f6e0002418822800060803bd1057274803a08001cd2626f8802c6b9d8000587e2070002a080706300051c80b60802c6901823081f213f0340336032240017a133ab4001208016eb0277188028080060d0080e8815e08003f1d4588c801edb1be0003a,
  0x800737111a44803008012b5198da4802608002d70163a880a2080085d85f82c801c01ae2c00b608149db0008c080f02373a00004080079d2942b885f001be08001c08001fd03384080149ec6c800300802c1700674880660c845b9000004800a0805dc70045a88008080023317a7788036bc051c00240800c1123cfe4803a08000e3bb73a080200800955015220803408002dd0070388084080235900ea3080180836f8b0000c0804203603c007e08001077821c0803008007db03bfa0800e0bc9cc0016020538005a080009d06b69480242853fc0044019ed4000a1d2800000e0de44c001608005cf139128801432039000c44d938800123eb56c00f613f458006e082dee900025483300806e8100107c831e1631800016080006b07d3348048d5c96c0002080060d22b940806ac1a8a40012080204d005fe880480818ead002328806808010a50010288040080044f84bda88018,
  0x800b15098240809a01df640038071b3c009c0801e4f000974809a100001308000353ffe710056094f34006cb9bb640004080183b0013148062081cfbd0000a08028080004f080006b8b5c91000c0805cc3001ae88062081aa5500008c8022081fa2d000510809205457400a008000a701be7c800c1f4ebc0044084a6c002a3003c8001e080058f641e04800a25e0a8002a8e539c0092066710003a08049e5001b0c8042037e480018081e83300076880560800de55305dc802896753c004a08001370368d8807c080214f0239a080a80800dc70feb50809e0800f072a8aa48042084e3af00031080b22b6b5403f21347f800603f8ea8002408aec000b808008cb01da30801a080317300ebe480d20800f25005f38807c0800185ceca00800208019510039bc805a0807af9000668803a2b407c000e0813d81001f788064080014b18b4f0800c03943800aa11e60c00280d4b8c0030,
  0x80009d1014a8806c0540f0003808007c3005200801607d0dc00720800647179a90804a08025f90009d4801089066400140836b390000a48078084b0df000074803608001bb080022d00ad69034c4b2160001acd910c002445970c00280812235000264800808007c9149cec801668f478000608006fdc6d5548152080137b0046a8802e082250700036c8062294e7803d0080006b2f80f880c20801b65000a24801c423f9c00120800049037ae8800208053e9001a54800a01ec30001e10629c000e09ddbe700000880880803b39000ca880323bce6400c00807ba100e1f4802e47a258001a3ad36c011e08001b10dae08804a5e71ac0004080712100213c80c008058a900396c80140804e3500033480a8080c97d0001648018021a7c00700da604001867020c018c0964a402fc8260ac00066b616800280498a8003c4ba260004e081ab810000cc8002,
  0x8004e10066d0800a7d1144005008001fd00f85c80cc05658401c006a74c003c046614001e08cc7000143609c800c67ef43c001e15f0e0009a136c2c02220414d8006e081a60500071c809a08056e7000498813e0259ec00620d3bf8000a080016f0f7c74805c080d939000214800a08140e9002b08807ab83f54001c0440f400ba08cd9af0000188066021f0c000e0800209025b50801e4719ac00780803eb900073c800608bf30f00002880f01ef2a80078129c88019801a5880034080443f000ff0805c559688001e08010910b18e481f6080006708f1f080c202198c004208007bb1ff3a880600800c95004cb8800a08002b30a6644804e0815f430000a8802a080aa83000ec480680dc454008a083c8b9000040801c08004ff00b568808c080143308f11081ba08000f108001eb0103a500bc0b9b540022080130d1886408006100f2c0036,
  0x9db720001208000d30c42e4801e08006cd5e00808020249d40005464af38000a1a89ec007809de3c00020ee1b0001c0bb5d8004a03ad3c001c037884006608004a3042240803c020ef8006e08112e50002ec801023b29c001a08050470028a88030842a58028c0b046000f0080317f000540802c08005d5004d7880360805a7700032c804201e18800180800209023a38800c17bdf000a6080078b0682a480f061641c014a08000b308002a104da31020a087049900009c804e080004908000592cc04100620806449001424802a080abfd0059388018121348003c080364f0169008042081611d000e248016080106920979080260800a630166fc8070080a20700017480f60800449bc5398817c080189b18a040800a08000c104c344802c239c8c0192081ff8d0000708018870f800064080065ba99d88800208001758f63e4801e0237f800163a2a74006208000fb01f5b8803c,
  0x67a83c001c16487400aa08029c30038188012080b999002294805e47bed8005c08003d1015e908078080585b0004c08168080010d01c5b080580800083080040907b24100620ca06c0016a2b9100044080316702f28880700596b80074443c8000540800ed553d638815a09c942f00000c81e00801a2d1f55ac800e106678002801c7e80012bfb29c0086080077309b0f8802408007ed011a8080b408010c900e1c8804e08010c10c97b48078052cf4000a0832acb0001f8804a13a47400100885c75000144800c080d99f0069b4801e5f50500162080009d08001b10e00f50006081a5df000960800e0805f7b02591c80cc08007cd018b84807007f1ac007a080349100347881a239266401ca0800277007fc08046566dcc0038b561bc01d2080085100b9a0812e082ae530000f480e41601fc00589d4844003c4a648400320800edb00967080160800943002a6c800c2c6a240066,
  0x802eeb0006308054905b980002080c1400dc1091f4002a08259910005888078019ff8008008014750d7708825008005570585d8800801ac4800341e1c500056122df4000c627fdc000a081e199000078804a08179bf000134801c08395270000fc8084080010f18605480145aea44001cc80fc400200801b59002a5c80648cb134001e2aa500000809b8f000420800287abf79480f00805fcf017e4c80be08039830056108014081a3cb0000e884de081002d000624804a0801f7505dc38801008009ef02b3c880262eb95c006408028df0009fc80742b714400462259f0007a079f04003c080199700cdb480900818143001ad480040b616c001a08017cb1de148801208155c003c0807d1d00308c800a05d37800a8080096b5bef7880320800f47000eec802a0a9b70007601cb2400540a3f86700000c80262953f000060ff5d40018,
  0x28b9a800080842ea1000058803c5d5440006606136c022608219790000d8802409e8e0002002e4e0004202a784001e08013670ba6e0804608004d500b814801a9dd8a0002e07911c005002df140004080a94300d95c80120824c3b000378801208007c3002ea4812c0849a3300003c802615a73000720eba440096080139d0fcca081ea28b954026a0805c6f002148803e08002595b03dc804617d0f0000c8f14f80018644d48003208e45870000348022080013d58800080740bd7e800420ac69401500711c400160579d80006dd6cf400723315180114080295d000f908024117be800680801a1108b7c8802252449c004408001cd018fc481ae08001912ec4d0804a3261d400a6b0fc7000080800fef009c80802a08055c90051f4809a080833300efb8811408073ab0002d08002b29aa4012c07a54c0232,
  0x802e9d062700801e076764008c080285d0015f481b60725c0003408000830bbc38804e289c8c000208000b302ad78818a080085f4e1f8c81ee082b1890000f880340800511b7e760800c41122800b608172b7000e3c804c08018a7003e1c80c608009a303640880384d649800280800db7002ad8807e08000ad04f86cc068c4925c005a863368001e3803440028031f8c00ea08bae8020c0802429085d8080760ffb7c008c5cb214001e040c400052b0cbbc002408003cb8d26dc800208001eb048c10802a083827300022480300845599000154804e0b4e0000040800df3005bc88408080058f04e8e8803208001616a0bdc80120866df1000160805a33ff1c001e081e5b700013080662a0d24001c080027706ed9c808c083097900046c801c08208c001e0800c8945a560800c080ad5d007fc88002080004f091864807e08003d1015388800c08001b101a530801606876c001e,
  0x54ed90000e08000c7925eac80127f3150014a13f7d4002e0809a0f000240803c0b947800140800c9500ce20801e0332e40124180000b295b6c80840800a990116f48120125a0c039208027b30092b0809608004cd297a54807208004eb052160802e4449b4006e08193450004b8801808008bd02dba8800608028750e9054800608001c12b6060803c035cc8005e08011e700cf548006080754d00726080720800f59009414801e02e5c0004e080006b08001cd0280d5006208000e32baa20814208028d9064434809e5097e000403895200006080027799f5ac80ea080035f7143c0823a0893a7300009c8078193af4006e082282f000080808208254290004d4800e08d8b6b000020800c410578000c080268100d670806ad3da3c008c080028100b23c804c0803f0b01806c80420803eb90008e8805c10000a701555081543b6fb8003e88ab04004e09b750002a227dac001e080130742c5608010,
  0x432f180008035db8005281b7cc00080a17e3b00001480120810c190000e0800408006a3010b78808a0801d950013ec802c088b04003a080073727bce8801a080018d00f79c800cc13c34006c0f871c001008029d7077bec811406cb4c006202e3b8005a19d75c00ea0800a7f12c400803c080e85100023880580a7508003008020e300c9a880c20ba271b00000480120800ae7016030805ea014cc000608c6b8002a09941c500000c80500801e3d007eac8066990b1804fec5c414002e3a869000660800821005d84801208001f3014d00809c0801357213408800e508684000a23d2b8006008009c70022c880560328fc00347fd4fc00081136cc0022080e995000210802408009897f7f88800e84bdbc0040789c3c003e0800329198d90801c0800ffd0010f881260dcc140008080016f15bc7480280cd35c000208f6e4d000038801c,
  0x8003d1003ba881561333fc027a080037100c1c88020091fc2d000028807c0808717011fa0800808016d3009c70801c0800dcd0061f88044082556d0000d0804008241a900063080b408a6b43000048801208005a7086de4800e0816f37002a98801c08019b10261f080740802ce301c588806a92309400ce0801b4102ca38800c100003dbfbd8082940800bfb03a79880700800cfb0562c8815e08009fd6fc704800a0800137080021d023cb900060807a0f0038f48048083f34020042fcdc00580804219003f3c8080281414016608007610027908014080038b00a4088028088834b00010880200800be9046e888054030d10000a6bd114009025cd4c004201ec48000e082fa550000d4803408007eb02d7bc80c80547f4000a09f510000e0b404400be79c4e800c8080006d1b34a882ce0800ddb0082ec80380804dfb0004b480660800049072830805208151190020ac80b04ed064009008002d702b324834607fda0000c,
  0x80137b01ce50800406cac8001408028d900acc0802e0825f150002ac800e046cb8002a0804d2901abe480220806b890005108198080033d00f180805608001df366bd480dc05bbcc002c0587a401368b060800e420000036fd470c16a086624d00004c8150080145902e96c803602b2b0002404bfb80022080457700090c80260800b1b01317880840264b0007e0800527996a6c806a0801b37000900801e080062b004f14807e080102b05c7d880029489c4004e080017b080061700b2e9002206eff4005608000e902de38814a2b0bec01b0082a9eb0001fc801c0800049080006b06c1ed000284f99800100427c8003e1c546c0028045dbc000c3b51ac0078bd60840006082b2d10004c8806608b344001404f04c00360a268670000088004080010157942080c2080083300b3d4812adb382800e40800191080028d00cf0102303b07a0000c42fc98001808000b51048b88030,
  0x325c4000c84f21400300227e4004c0801f1b03a47c803e0221000036080510b00499c800672bbb8010817765800100801c2b0857288020591db801ae080061100479480c80bce7c024608f79f70000208366080794b004cdc802411e414003a0801093014298800e0822e790002fc802e080c8ef000ae08024081ef29000888803808084af000c08801c080002b076dd080983059800070ae5be0004e0801cb71437b4800c08236c300054c802a085b36d0000488030080028d00f0a8802603a8040018080440902c734806008000b3082ce4801c1a5fd4001a18241000580388e00048080af750029d0807804392000740801813004cb882ac080078b15e7e08478080013332df90807a02b2dc001cc95034003608001250800287066df90030088d880002080178d002084801608011050095b8803008579dd000048801408220ed001280803a1aacfc000c0805ae5007d4c8002,
  0x80657d02447082da080036d25467c81461ae8d0003a0804807003564805c1c6b7c002e4f03f800c825b548003405ae70001a080a46300032c8004080510d000894805a08000590396008002cc0a040040080285b008e8c80cc080008308002930bbb5500502b8fec000608135af0002c8800c0800e8f0317e08070023c40000201d2c4005e456180002a080082308a69c80140869d4005404765c003a08021c1002388806008013270012a8800c0215700002081b005000164801e71b130008208013d902c9dc82460800251b2bfc0852e08003fb02b944800e08007e100daf880300b64ec7000008801c08ba10007a1a5ba400169acad00026080015b0909dc803c0536a400240bcc7400101f808400240806d27009f24800c080ce47008ab4805c8b5494003017858c002e116850001a0800c0b00406c800409788ef00000c800ca1c55c0098,
  0x806dcf011bd880300803853001af8801e080076115970480120800cf70031d880be17f91c003008030a3000c9c800259eb88000a083b97b0004ec806e3d9d980070080815f000a3880da50001400f40801a7d00219c80080871fc000608056000b4208fa8009008097d900c278826808001b70d96c880f00800be900208880747ccd80006c201208008a10edfc01085fb5ac0010080222b003ffc805a0629d000ae3d218c004e0801f3900b9e8809208155830017cc80100a95fc00ce2a767800820800bb7006dec803e0c9f38001c969ba000180800b9900bb508018118740000c0a6068002c0b3270001c0800aed01a86880300801f4901e61880360813f69000174806e08005bf099eb0804c0800de503eaa8803008001bb0f3078800e39c094001032a68400021a3d58001602de94003e08005170104b080580801b9d001e608218,
  0x816ee300071c800a2fe7e8003c08000970800107420271001202f70c01d008022210210c482ce0800293491d30801e08155d700030c80127d14b000780800b1109834080660800e570053ac801e080202904fd58800e08000ad037f9c801e0801fb50b2be08024020d28002842f5b801ce080016f00ae8481d608028db015a00800c080030500cbd88028068f58008c8fb480002e62d234002a4fa6d0005029fcf0008a080040f09fa4c81c00800955009b7c802401a6c4001a075760001608fa54004e080040718d4b8800e08013ff000c648024943c3400125890100088590640024801ec7002a40577c8014408000290800043137fa1000e04190c000c0bcdec008866c2040048339fcc000c0807ded00ba6c8026179f9800120800287006784806608030bf0017688046087c5d1000054808c080003b088544801c040b3c000e0800fb30047c0803c,
  0x3449000400803f370035d0801a09fd6c00b80800305007bb4801a3684b8004e047fec02d608060530025f080d0080a759001170804208032e900e3dc802c1db4bc007608002a5006018801201c014001408002410d06048042129b180022c9e55c000c08010af00c15c803251858800940a773000480801bc5006ae0803c8e384800200508a80088080076d05da08805a90822c006e08004bd0256b8823408008bf0792a0801c080680300250880540800dd5085c80800e0805c4d02304484bc087cd7700006480a805beec007202c10800280995d8b000018800651bde4001a9c6778003a12966c00140393f4001608b1bdb0000608096080004912605480501e540400040800b896f593480060800c7700b8808078080da5f00015080121aaf84006c08003d701d6dc8036080425500046880120a233f100000c8026080b43d006b08800c1ad9e00012,
  0x4191c00420800955db2cb880422e458c00300801f7b10be34800e0805a9d000368802e08002930062dc802008c58fd000014800a0800337491da88014080003d05654080ac0e2b48009e02ce340022043428003c082c153000090801e051b4c0030080166f001e2480740801c73001394802243bfa8002a26859c003c09c1d401800309b40258082e52f0002f4803c082e01500011480024bb9f0009a0819df90024b4803003b604001a0806f8f00b188818a080decd003e4c822e080425b000438801408000c50214d080280800065420900802003d1c00060080950900980080b808005fb013770801408756dd0000f8801e151fc400240bd9aa1000004800c94daa400489eca1c0052084f1f9000198802608039250011d480a01a628c003e089e100082080079f03a7f480e008018f500353c82022d7ab800e69a5ecc001021b7240042339c780074,
  0x49dd880118057eb8013e07cc8c002a0df728004e080538300033c808452f65c000c080033700b934807e059b8000063247bc000e05f7b8002808034e1013f9880140801655001660804c885e58000e05852c01621bca1800fa080076d0a19f4810a0800683017920802a08002650080848028080004f08000c1083a55000e021aa0002208d592f00006c80180804e0b000594805011b59400105a5b14000608006cd0ca02080300800b572d8400802a04961400067df46000081132f0008e2fb944004a040de000400802ce9001f20801ea2230400aa080178d04b71080c0058b10019e080b5df0002ec85b2083c47b0001d0805208033830535ec801808007ed0e2f5c802cabcf04001608109570004f8801e084cc9f0001148012178cc8000228b06400b208021950f53108048080043f009c0080360800de50086348014055fe40028,
  0x800b03001d4c8030080007f03e664810e0800265006af8805006fd48007008004eb20f9b8804a0f826c005408001b700bce4803608018ad05fa70808262f57402e2080046301993881e289db14000607ad68003c06f2e00138080002513673082560803b450014ac8050161b040004080025f07755c80560a0a9d30000108036180094005208012b903eca0800e0800dcd11b5f4802e08130990014e88032102cf4008208078a100738080420801aab18144c802608007eb003350801808080f5015080801c0800593a6dad880a808000f108003c701ab69001808022db014658803ecc542c000a080bb61000b2880e40803f790005d080967cc4ac01e20801ec104b6808012a164dc015408090401461741880034080004704d1c08002b93984012a0839a25000438803eaa890401f2080079d12c668807608000c5026ab48024164c940032152fb0002eb927c4001e3004f80050,
  0x7da7803ba8a1a7c00060801279001ab88012080052700555c8090026544001a0da5d00028080003d08000670eaae100320806b39002e6c802a085a98b0000c880cc07a050001208009ad016444800c4ab79c003c08013d90017e480720b100c1000008801808a03a900006880468d97d4007a0800ed504fc58802403a480003c18b9380022080443f0004bc8060080008bb720dc800e08057050005088042046b2c001c1af064000e303a70005a0806607003be4801e873560004e082455d000244811a08463c100007082580802b33009460829a06328c00be1fcd70000c080051b03cbb8800c08008f500c9c08026065b6c00520801d210308108008083260f000140804603ae6c003e0800551002f688094080025f09e430801e01bfe40012080024b01a430800c0c181800d277a894004e36895800140802969000f7080040802d610007988074080119b0063408016,
  0x11dab4003a0801aff06e250802c1ea288004207fff4001e08052c9000a1880420800b2939c01c801c0801d0911721c8014024f140034080035f01410c802408009890026ac800e080b0fb000778802208005d55e797c80660801ef700e35880e6080166f00328c80160800199223920812e080ecf500086c826a96269002f455edd801682513a8004c0802635016aa080260806011001474802e08050b70005b8800e08097870024d48034b5c464001ab1fbc0007c0f88f800120836043000054800608000d30398e8804a986104001ccb81940012a2b388001a2cc1d4013c080021d00db24806c1232dc000208005270f55a0802a4debf400161000029c39ae080ae09de87d00000c8096029b68004208004c7007bcc8032080074f4ee590801c080276d01a0888006080540d000e04802a0801591078f78806816af68008808c0280078080e005000258803008368090002e882a0,
  0x81a993000234816a0447a000d008002ab00b64080c219973c001202d5c8007230da840094082533d00078c803808002b3080038f0067cd009cc75e9c0060088b94500008c80280804a7d00111c801ea519c800682c4c98003601dd2c0136080b83900039080546dd448017a080035b05f51480a20800043080009d0f5d91007e08003a10151a480480805fcf0009248242080004903c380800c08002ab03234880480803b3901cf288046095b32700000c8078c1388400ba09bba3d00001880c2634a2c006411706c00141cb26c002404d564000c4e703c000a0800e7107da008032080933b00d96c803c2cc6e400188d874c00121034b00006080ed3d00400480280807c93001b3c802a080010f543c6080661b86ac027c080710500312c84620800c2f2a0fa8800c0800bcf0a27808030080009d08001150342610026085ae27000044803608000df0effc880c0080281b001c7880060955e21000014803c,
  0x804393003200805a01fe14001e0801a03001c70802208003df080085100423d0038081ac5d0005b48040188fdc007208000c502a858801a2a028400c40800125080048b00c6850020087bacd0000ac804608000ad057810800814546000be0254f400840800abd0228fc807408010390018dc8124080010d08001391103dd0296152380000a08011a1012edc807a08075e5000ad880243cea10005e333a2c0036080388028a21b60c00ea080091d0188e0800616d07400340fb2d40072121bd800264e284c013e080007f08d40080580800443080085f004d71001418f5a800520801ab900201c800e0dda38002837f09800180b2998001a0777ec008808026c90185c48158353bcc01a26ef6d000b413ace800140692e000a808000890aaff080162fc67c00240800059144234800c0961a40078080087108ae94811a0805293002fa0804e0807fcf00038480a8,
  0x8001f3009a70805a0deb9c00160812ca30001508006080f2f9000564808a342bd000780d30200054cfe958000832ead8001c0890f6700003080a2080838f004344801e0812fe90000f08044192598002a2793f40018080015d38f68c803003b264001e0818ebf000958801c08000ef080014b10b7b1030c08001150c92e884400800259026f78800606fddc0012088b9c10000588034029520000e3da6140018c7eefc001e0271d80076080028162a78c8032080008902d988800401b000001e081fbfb0003b4800eb7b9d8001808434b90005688078081e2e3000278804c080148d03f9f080f008004554386308048871680000e081230b00037c8040033354009cc7fa1c017a04c4e800f20848a870001b480184acccc02f402e9540010049fd401b2b2aa28004608008db0fdc5c80060302a00030081ec9b0000c0800208e23e1000014801e,
  0xb81f40038080305b00061480be49d538005408061b5001fb081920a710c006c2c9d3c013a066880003a08062ff0002948012073e180020080013d080058102843900660ccfda500000481c00808f5300030c821e080029506a4208010d0e900004a02b5dc0012032668001c08114df0041708056042c8c002e0807163001f68803c08090c1000e10800e9514f4000405f1b400380830aaf00010c80d895b21c00ea08387b3000128821aaf08e40048cca134003603e1a8003605442c001e080388f001aa0802408059e30002e8801e080033702cc4c802c7b7b44004e479bb800220756e4001a08000c50164908198999b800174038018000a0848640036080177b236418802c08000e50dcc40804609ca17300000c80ec21c3a4005a8f19580244080b37d0020a0817c032018000a0837f810000548060081135100486c8002,
  0x80122900af2080120802ec10005dc8068080815900980c805408024bb0eb9cc801608038990107e8800c0800c3101dac080140805b67006418803408005810030f0800e02269c007cacbc2400481d5be400060800095aadc0080da02197c0022077e68006e08049e5008e3c803c080a22f00032c806421990c000c080b7cb002124804208181810000f080300227d000c0080015b080064d01c6b100d4087bf800f001bcf8038a022c3c011a0800de500a1e0803421241800660802db3001164804208005f30217c880e008b418001e08014a10019cc807c080023308004fd008f050032264b9000700800017080033720229100720453cc005a080018d010cf8801e27a3ec001a0802ce908fd688030798398002808087770036a88018080cb17002e38800801a3d8003408019810a6530803801dae000a21f29bc005e6225600024080085102d528801e08003d700459c8018080089f481c5c8054,
  0x53f7c0008081497b000c04801c08002a100693c800e0408c80046080062b0032ac8036467e800074150c0800060d9184007039cce400623b9318000408004433db66080260b9894003c0c932c002e080476f0303c0803e500bcc00a80807a65007624804c374f1c001e08001f7080020900e9a1009204450c0502056fe8007e080ef450000fc804a035768003a086d7c300003c803c22a5740020080003d05ef1c802e080e1bf000ea0801e080062f402f248018097bbd1000024800249841000b4080524b0010588088080033d0cc49880c608005adc56784801403e1dc000c081bd45000b54800ccef01400160e33e800182a3c7800320801b2306061480040800a93005f4c8078080092300324c805608018b9000d90802808005a708005cf002d610066c968dc000808000bf080058f01757d004010212c0078113cdc0038b84ccc039008090950010f48232,
  0x820efd0007f8803608004fd00471c80560800a9f79f900800a08012bf0084e48018af670400080b05dc00100f1df40014b56b64004605c268003c26772000200803277005d2080760800a750027e4800c05a654004a1571f8008a081f15900010c8076925428001e082e5bf0000b484fe080d0cd00489080240803ab7003eb88014180000b9b74a08004084f8d90000a880960800101025494805401bb9400240bb074006e080795d007ae080c031d4e000900800c1100ae4081622c374400360834ce10001108016b83b3c0012081cc00026b765ec004e08044170107c880663d9dd40012085a1030000388004392760009c08216890000d8800c08167b30000f0802c0fa4780012287d7c007608064f90029b8801208d984037e0820e85000e28827e0e45fc00640800c0b6d464c810859672400b0953ecc0030080232901c6f4804c,
  0x13de4802380830c310001388236119c6c000a08019970a0e78807402f050005a02044c01660801541216d5080f80d35e0003487e98800308d10f8004e08726850000cc8018080148d00adf4803008003f500f0b4806e085750001e3f5e6c00841a70f40006044e00007008000ef099de083c0c646200134078ad800400800cf10082088002083387b0001348036416cd800109798a800140332000006137fcc00222945d000781b90c00068543d700018678440008e01f494004e0800841007f98802a0839b630003cc80aa94276000763c9ef40150127314000c081702d000294802608000e935dd708006080285d00bbdc80281e3954006c04a8ec00988f4b6c016808007cd1d3cfc82340800a8b14652482fa081573d000e60800c38b1d8001c0805f7701aa90800c08016af016de88030,
  0x8006df013888821a08011d1005034804e0806781013f388080ce285802ca09337c0012080016700e740802a080a91300241480420803571000fe88064081a77d0002a08014035c480022184f7400607f65cc000e01ed78002e080fe4b0000fc806680e8f0002a03afbc001a082956700078880040254a0004e0821f400540bf124002c02b004002803cedc002021005c00340859c690000fc823c138efc0076327048008a080089f4c181480f008003fd76d52c844a0837ba100066080142e27b8002e08009f703ed548090081cb230017c480020809a55007468801e081004900143c802a080565f01017880760801bef000b04800c09a48ef00000c805619da88000c0800eb900bea0801e0f440c00300420c400ba0800a99b255f0801e229bac0036a90138005e084bc550001ec800823448400a208926090000388052100bb400e6,
  0x8000fb16872080180c8a90015e081097900020c81260800a3d00446884202ebef80132a3d0e40036080c6130031b8800c0800e4b02e04080460aa2bc002a38fe2000241565e8000c08003771f7e808012080624b00c99c802a0800e9b5688a88012080ce9900203480023a44e000780800c5b0162b0800c0802b130027b8800a080d321003234801e093a2e1000018803c3f8790009808d253b000020801008001f70cbac080e41e8cb803a20329640042080c71900057080320800d850024bc801c0207b4003099fffc016206def0018c03121800681ec1880006bdd7ec001c05f4e400180800209080033b007d050002047b100010080354100087080180813427000540800e080986b0007c4805a08032cf0005308042259a9c00820802f4d001f388062059fd40012080132d25288080300800821009b20800c0800e3b0014c88064b4564000f208002590ef98c820a,
  0x80030502557080160802ec3022a4c80127b5940005c080033d07a5a8801e080480b00af3c801208529f7000338802a19a474003a0801f750172e0800c0801693015798805c08023bf03725080106637b001140885d8000e197b1c023208000c501bcd880300aa448002a080007113bfb4805a173220001e0802717000b04801408037a9001a5480b84593840060080029500945c80120802e85042138807a080070900c1fc802a83c6e0003402e758008c080024101b520801269bb7c006a08001b78cd558814a236574001a20a2e000ee0800be1009f6c803c0800d6910761c8102033b58000c6f7950000c080442303f918801a08002a149a584801e303c980040080416500d1288050085aa79000088800620344c00280800aab8a474c803e259990002414d0c800186511b800300800a814a1a7880301a789800a00807243005b08803201b49c015a,
  0x80ce93003c5c800608035990006808270100000da0fa20811e081af8f0006b4805a7f1370009206b65c010604068002ba36a22c003a0805cdd0003188024022b30000e08bc640036080089b001e38801e01ecf40012281978000a08008591cdbbc80a80800d8b003d5c809602ed28001837c12800120803e290041648050080006b08001d307475d01920c68c0013c06a6980056b5cbdc00b40800287012d9c801804625c00162c27e80066294f84000c0800503255d7481b20804b25000d308054032e18001e0806b75002084803406f02400260591f8001208008f5010fcc80300804f67000394805e080017f04a7788128082951900032880220801ea100150c803e0801e3d038128804e0800871002d34817e080d495005d30809c0801b4705b6f8804e1cebdc0006186d5000606e9d30001e08047c3001734805c0bab9c00960800dd30046d08420,
  0x80040f669900805a63c9b400a87bc78c0006080093504e5d0806008006a10806108030080023304be708068088899700010080280801567079f5085420801bd7001c9480160800493a3d40080120808f9f00072c811408046e500051c801852ee340042097b0000380804d51031010801e080067f0cffbc80221168b000920800f7f1951cc80168fcf40006e080156521187c8076d515d80096537ec4000ca79a3c005a123f0000200804ded004b40801c080068503769880124c7fac0026080181d0e088880420800a7f005e04801208331cd0000708124080009d08000c504e439002408009070b1120804e2dc264001e0804c330009a880020802185030fd4801e080006d0468e8803c04c4f0000a16227c000c06ab84002a08005bf002eb0807e08030910034bc801e0804739016d28806c08032ad028d40802a12744c005c04c9e4004c01d904003808002ab0d720480420802fb302db18804e,
  0x2df71c0012090e4210000108006082436b00016480b80800c9106450c8036030168003e06a7cc0088080288100c7ec8030080027701e8648038096c8c00308ce18400460800ae5005880802609f40c0046069258001408000bf017980803a081a6810002f4801e44a030000c080a5a7000348806e19dfd4002808086b300056480120917b8001408016250109c08016215b74002c080286700782c809008003b318567480d22e43a806963fdfdc0004051bac004a0808dcb002810803408002590186188012084557700006c800808026dd008a5c800aae7680004a05b8a4000402073c00840ce16c004a28a698001c0803a13001e30801a080193118727480040800da333a83c80420801cc90a941080060800c07001df4801e40f81800320807b55007de4804608000d3073b48801a0824e1100010480d008001d32d93b4807a805750000c0804c4b001118801c,
  0x29ee0001a0931fc000a080003d0405d8805a12bf4c000c0800a9900186c806c08300a300056480660800ce387ec88807e080007108001750ab5c500d49fead4005402c3d4001c080081509837c806c2000005100002931a935006c088e46f00006c800ea1a1b8001c038d60003008000f1132fc0801a0809167000d3c805e08021e9002cd08002080189d00b2ac800c04c2ec002e080017f034c98802a04815c0012a5696001aa1df0340056080001708001911333a1014e1ffc440288080163d0095f481640802e5702a58480460800139080020900eb21006e080668b0003f48036080397d015f98801e08001753fa9ac800a0805b4900088881280dd758007e84c0f4001209db9450000088024338c50002a0800455146a7c80360801bf706b330802e08004490de2c4802a1963200008037690003a1d601c005490723c00660e59f8008cb7143000287d91c005cc05f248002a,
  0x3e5c800240801f67000960800ca9db38008408009a9001bc0801408003c72010b8800a08024df0022bc8044021b4400824fe9480050081085f00428880122f9374003ab9d6c0007836663000240801ead00085880600801b0504ae9880de292bb400c608000a310b300825a0d7b0c04180acc74002608032b30017508034080015b0aa7a8805c0b47f0004c080218500a1288020133be8001e0800a61265124801ed8f4a0000c3968a80028080007f2f1cd880480b7ac8001e9acca400d22068f8001408062830002e0803c080928d0003c88012089843d00001c802e080006106fa98800203e24c003c080035b007684800a081f73300007880c2080028102488c806a08003a9080041b004381002c083278007c08021970052508536080479901cf54818c0b7c74002809fd740002080570b001d38800408000e507a0708026080644f0049c48012291ee00040,
  0x80025701b31882343c8fd002be0906bcb00003c805c0316e4001e811a60000c08358af000268800a083b6e70001ec80124068f0003808021f100586080220800ffd00264c800808001d390d8dc80180bca7c0096080285b001210803653a7240052439c20001e1ff6bc003e08020b10009f880160800611018b7c80540801bc500366c803e080018501bff8805a08007cf008ee4800a189ed000b608000470843bc801208011e7176600803408004b1077d48806e08020ab0013dc80d8085bf3f00005c820a209b5804920802a13045484802a67dd80003a33444c001e0800089934d1080180856e010002a080600800455023820800c33c198002465aa80007e03507c007208196610003608018264a500056236c440024080016701d924801e037e40002e080565f017cdc800c0691bc004201dc88002c0800a8102ced080d8080467b0100c0800c0805efd000d488040,
  0x8000952b9000814a836d44008808080cb00212480ae0f3300000c02f298001a0b6c9c003c080f40d000334802208016cf053088800e088218300002c801008008ef02b4ac8092697aa8008403b7d00052c001bc00a8080052700b06480560bbcd000042a8b3800441014e0008a0c7ff401748ba18c01ae08003fb86350880a40829f5d0004c0801c0875b8000c0802b1300a3b0809c080007f9a6cf880480366d80062080033bc5d014825208027b9003c4081ead6e7a4004208000710390a8803608753850000fc8060080018508001c904214500440832ce30000748004080310302dffc805607c180005204f43400020800ce500fb08806008002c5417638803c089d0c900002080482f03f0005e01e51c01260ac12800b6042b6c005e080580f001b6080e6080296f00160480d0080284900d0bc80260800593a61f088004080565d000360804e73d1540066,
  0x80062b0047c4800c08005c900993c804a5499e0000c08007c901d3a880a2080110b1d882c803408000530b5dac805a08f0367000048800808003fd008888806c054b000018028cf000640800709005dd88014081c9f9000d60801c0823a670000d88132080103d003d7480380658f4003064f5c4007814fbe400300a759403ac0800d1300650480320805d47000de8803085e488007c22eff000120802beb08774481c408107b70002d48190080084100c66c805c080673f012e548030056564002414ce24002402a2840022023e6800b008002099040b8800a175e54002408002830157d4804808031b10043a480600800ce3004194800205c3c80018080534100e398806a1d6514004e02656800549942000050082b0190000e080d0a9d1c0027613d9f4000803eccc0054080410b000a7c8034080391d00b6dc804a080023b04e860805a0808a790034848036,
  0x58a39c001008003a900747c80bc045eec000a080003d0a9890809604e414001a0800a670033b08040080083f017130801e0d59b4006e184f280108878df800100879e95000048802a0801de100acbc819e080052902164883a8080180703595881f208005ab012144808408010c91a55cc80320800757002198801e0806c5900085c80460807a9b0004b0800e07a2840054080038f01e1fc800a119aa80108a70dd800306d6b18004e08001a3dbb784800e080bb97009610803c0b1d88000acee6440020c077bc0018107654000c088b5d9000064803a125b6800140b32c000840f3d1800d60d0c74002c11881400480c0f440022967ce00074218b58002a4ed2f400122e0b80000c71466800d00af1b8041a15f144011a080071301a8e082780802231012d1080a66ce364000808004d509442c8004,
  0x811d830000dc803008002e700a82c8024054eb4004e078e90000c081188d000db8801e08016af1f31a4800410e3e4001a08221590000e08054100001308000a73a32690022080009701b6cc833208077a70048d080120b19440066102020007c9d6698009c31605000120c09b40032080553d0205d8807808960800280803dab00112880200830d5700011880188e707800c6464dac002e1efb10006008003a10471f080500804c1b0004308198080f6790022c080f608021fb0022dc805e080bafd008e98807808008bd004818800608010690036b4801e08005c9127da0801e0ae1d40020080c9bf0077ec80400a0662d00000c844087726400fc0803b0300040c80065ac7600016084774700005480065dcb28005c080038b0059b0800a63e4e40086c987d000060803623008b2480580808da7000e1c80420802069058e90801e08354650005ac801a2bcbe00064080089f0162d8800e,
  0x29b464008c30902c000c080055d0b126c801226412800588f464800680e28f80024021f20003c0813ea10021e88070786768009e100006796805c807c02598c00440800b475f4374801e050d50001210a644001c08007d308007eb0023350020081e8330008d480760800059080015d06c37900200801231001ec8807c0935df90000308018080040f0dab20803608005f322c674805a235f8000f00968a0005c08009ad0f0808800a01e09c00504e5c54010808042430036a480c00801ec100517c80340806745003834807496a5f4005a08000c1080025702f56100609665200022036e7c0068022684008e08003d71f4c7083e40800cf10028c8801408002810427c0809a4a6e5c00123a150800080811f7d0004d8802232a57c00380801a23006a7c80180712040046080007f6eb098816e51a3ec01e05bb24c004e0800dd30051f0800235d284003c,
  0x8145cf00113c801c040ca4003608003730cb9a0803c27ca0800384b179801d402cc50006a0806b590004a4811608014330df030801e092a20b00002c824a080049d080069d003541001a600f8c003a096b88021e080008908001af0cc83d001c0800d0138fa9c800608002bd00d0c8800c032a00001808018b90381f08014699c98007c0820d010007b080184606800038a14fb00010086689f000150803808008c3047180808e08006ad03e22c823c05de0c0090080116901335480e2080013302dd38819e087c84001a0802beb033698800499ed90000e08005e71363b4801c1e111c003c084743b00003c80121b432000206be360002a0800f25002c84801e0dd15000d0080020b0bf8b0807ad4e86400647a9064007e0805213000b8880740292100012040ab400240800269021374805a08019811ea210804208034af00261480a6080017b739ce08014080bd6b005578853e,
  0x803b2d008fac802c0e4cd4000408952c001a0800329011720802e02cfc4008441f6dc0012080062b08007d30037c90014080187f006c708028080082700fd20808a058cec006e080012500f4908006198284002e080285b096708803e0c00dc000c0229540028c8b254006e0806a8701a078806aa685c4001e08153b9001608804e087f4b90000fc802a08118bb000348800c08027c10c2df0805a04c4c400060ce610002a50e16401ce0820e550009c08008080003b064190805a0ee96c003ccfd2bc03160801ca30125e880f2080673100199c804c0d1064001e08271fd000060813a7f91fc003402d7d4004a043a9000400801c7300255080b60803b2301b934801002a9cc00d208007e10070808012080065ba10ae480140808ca700065c802437a3a40046080e61b000120809208027ef003d7c8012d387d80090b648480046115c2c0014,
  0x158b04002a080abfb004408800a0800509008f1c801825941c0024b8f8b4006008000ad054aec8068080015b1ce964800a0255d8006c1b22b0007a0c0a64002408024fb00094c8036080acf700078880580346f8003809e4e05000008800a04fadc043e080061100a24882ee0800067045aa480ae08003a15a66c08020040600002aa53f7400060ede20003c080518900054880160800acf4803b4808408030fd0161c480500259dc0024470084002207ced8000c08000e5080010701bf9100140781780036314c5c000a08027b902962880500808a77009158802a08021c100d214803408000a7080052f026ae50038080125f3610e4802a08049e50044488040080175d083c88806008018370ce0b8802c026870004c080005308000710360d9005c08048cd03bf00847a0800cfb00272c828c080038f027f2480b60c0fb8007e3b0fa40028081ad11001434800608004690041708018abb4000066,
  0x800a57022524808411ee9c006603efb80012a88994003c6e73840066256da0006202660c00780801c81009c8c800c08008bd00ab94801008003131af07c803602d88803f80815b330010b881362cfcf4002a08199bb0001c880206b23e80004031230006015c15000122fd02400b608014712b678080cc081807d00047880781991080034080468b00b13080a40800305005a0880dc08048ef039db080087a52800006080075700fcac8022080004303e1f0800c0800e9b01555880180ccf180006a47534008c080279b0ae79c807208008232cab60801e0803bd70069ec80e8214a94031a08030d704d92082ca0814a950006dc800a3c079800246120900014080406d032ea8800a0802d65034014802408018b3067674804e42b790003c0802da10006a880b00801dc503e5d8800601d614002808004bd1df39480800b8c24000a6025f8000e,
  0x8039290019b48052a2c36000b00f680000400800f17001f8080420567cc000e2e87a00042026fbc006a082b17b0005e880a8364ab8006e08024430006dc80584b2c4c00900800f31001314802430b9ac00680c2b9c0012080dc85005110804801b8c0005808001b1080038f00c451029c0801ead072f88814208b825b00002481a6080cf9b0063f880a62f3b2c00140804409025e04801c03b424004808163810006cc801801d4cc0086082483b0000d080840805723000488806603bf5c000c01d87c004c081686d0000b480200800a6100561480120f3db8004854671800160805dad00771c8042219dc800cc07b030024cd21cf8008caf94e002b804c19000420289dc00a0071f4c00860960c7300002080240801087042cb880421cbd1c001801c1bc003a080040f075c30802a1c8dbc005a0a52280006,
  0x883855000078805a0800cbb001914805a021b10000c302268006008046450097388032522ff4004624e3880066080038b1eca4480d42f31bc04a8080026b00843c81a008000a7d1d97c80160801f750296e8804408007270070d0800a0801ea100927c801e08001516ff9008018080021d36861080684daa000042083b1ad0000448028083838900057c80080824d070003bc80340800241450f0c808a0800067031020800608000c708002331673ad00321a54b000780415c0002a0800c730025948018080ce470005448036082afaf0005b0811e02e32c000624ec58001e08001b700a8fc8054c2fab400060815ec50022388078080033b09580880d408025e1064b80810c6d837804a40803f7d02ece0800c11acd80062080085fdbd9dc8004539d840050080061f0087f4802a047998001c05f6700030080002f08001190959710050080095500bd1080460800aa900ab5480e0080c0bb008984801808031b100c3448048,
  0x805395003f3080560bb4e4051029239c00600803a2b02a0bc800408001fd008d0c800e0801b55004480801008003470e8e60800e32518c009c08073c1002084806c0800bdd0db65c80ee06f1f8005c081c489000260800a089d0e5000024806e08038c90017f0803008000c108004ff047451000a080052701fa04800c540744005008c435500001c802e07e8280048080460302f058805c5d7a60001c0b29f8003695916c004e0800ce518b16081821d47cc0442080004308000890ae379002a080340f000b04801208004275e866080180803e2900ae30803023bb30000281c47c001c46b324001408047bf00d00c803c3eb444001cbb589400020805707000d4881020816e5b0000d480f049f9b400540bcc281000004812008b65e5000014800a0801d53001ab8800c0801e890054008002080006d0286c4800a0800e090025988032080552702771c804c0800a3101200c800cb1c57c002a0800cf10013808024,
  0x801597100db8802c0805c8900347080481b7cc0004c0452b800140812aff000280816008006df217d4080f00755a00032080955d0018ac803008009590260fc8034494cac00060800cfb011cb8801808000953e8008808008101ed000208803a080952101116c800e0aae5800462b797c003808014cb068a64801e08a59e30000b080fc267c0800667936940082080008b08005c9023a49003e0c8a04005eb6dd5005ca08000e502817c80ae0800b6f01a640802408000c108001fd045ee9001e0829acd00038480d41e2e4c0046082c6cf0005b88062374a74001e397da8006603d2c400120806b95000e3880220804e4f01697480320362b0000465bc68001a0853c2f000044804e08090c10026f8806a0200040086080020b009818800c08064c1001660801e0876cb700002c80060800a610085e880280801733001e788008090208002208014590c1e84802a4976a00090080c83f009b408108,
  0x25921802d808001eb080040f0184e9010208114490004ac801015ed6c004a081ee2300040080ac080010d44f1d880b608029e300cf7c807ece8fc000700d9620006c0800fd300871880320801e89092a94802a0800a7b009470803601d56c0072080b15b00c6808024473638001c080037110d400800c141e88000813d7e800880808bdb0001f880740660a000b408000a308000bf051ad900d0080481d03604881980f89580294083243b00078080180800a9384381080440813ee5000a18800c080a11b0013f080240c78f80084080d715000ce0808e0aa16c00860803a5106bba8804c1fcfe0003808287000121c51dc00820804c99002e0880c202423c0060588dac00c0b56abc001e543b48002209758400180806887001adc806e08025f90c0ec8802e080e2cd00171c80543a074c00d40a652c005e08b39c900003082b2370554013e0807e410014708024,
  0x87c4c300010080280801d2300279080320801c8d0012948006117bc0001c08012b30271f88012829c2c00320d7780001204332400400a44e4008c04dcd4000608001b700ed68807204da8c003c4eb7dc005a0801039028948804e0800cc736dcc48012109858000608060e90184548004da238c003808012af0555a4801e2740a800300aae93f00000880160800b110545048212080034708005c9004739001cd250400020080046906c10080540e50b803c608012cd01937c807e081da17000230800a056e8c00cc0803ed700158480440806bbd00380c8198144254002a6baef800344396b0002c054bd800360380fc0046080017f1ca3a0802a080166f00c29480542f6c4c0036080006b0800511046d29003041b7e8002a0a04040044080e4a9001edc80586a31ac00180800e6b2d462c803c0db6840174080009d02aa2c804208001512673488048,
  0x7f650c0012058740005a0800eb9009bac801a08000c1028c8880300834a87000238804608073e70030cc8074bbec1400061bc27800583379c80042080051707c1048024080137b000bdc803c08107fb0015fc8006080009708000ad19ae39000e08bd240058080005305b17c8050b16b54018c08000bf08001cd02690d01ec080dc51002d148282766b980246a84b14004e080428900941080a67eb6f40006151368001239192c00205253ec00063644f8000c08085d3005c50806409250f9000018801208002d708b7f480660255480042090cc2100002480360801ef70dd778808a8756040062321050004008004c15eb51080140800b9b43052880e84d7f78001eb28534001e08008210fe760802c080006508000670edfb900420d727c00fa08208e700009080420801fe10193d480780827f5f0001a4864e02b2c0004e0802fe7021aec801a0809aff00649080467492ec0032,
  0x7b6a440032023d80002416658800182e7c680004080128f32ca0080240800dbd451008803c0804b6d00bac0803808024bb0379f0805a3e453c00040801e0100acec80060f0768000e0803b7b00088c8016043440000c0a7c2800840800581278d60812008009490edd2084343aea78009a05667c00c81ea0fc00a6080f079001038807e080188500228c802c0802e93000fa480060801085012038802864a8380042c1bdbc00020812b110002508058080dcb5002d00806c0951d8002408017b300b0a080240d19e800320800bb76c898c80a20800c41101570802a152f9c009001bb6c011a7082f801f808049e7031408826a080993b004b5c809c0800a8500dd9c803408016db00279c805a0363300048080dc39000660801a8d6ff4000aaf1bc8001e0800b290057b4824e080079d001e808040021f0000080b653000161f56fc0030,
  0x8da8c003eac4ce000100c3780000803889000400800053080007f0d30b10062080141b0a9ccc800a1116d800660802e0701e3b48026022600001e08005db02470c804008040250082a4809c129e0400c0033024001e08089c300a29080f0080c54100015080121e3264004e036d500020080244108d590828c0766f800503cd7d8001c080006108000bf71868100660801d1b0047c482243a378400b808318d70000fc809e080611b0007c0801e083680b00057480120c1ca00018215510002e080cc2b00585c80300801855001854801e7ee8380002080017b08001c90b4ab5000a08002e704a6a0806e36dc4c00462070d8003602ccac019808000a3071c1c80380f6b740018082737f000e0c80640875e2f000024803e0688b8004e093033d00002c827cbd60c4039c084616f0001c4802a084e61d0000b8803a08588f500014480120eda80002008019b1006ac0802e,
  0x80003d082a348048080059f7c7cac801e087f780014080006d1525c080160811197002ba48012638df0000e08032750040e4801ecfaf280030077bd8008e08005db1a3bbc801a08179db0001b88012d051dc00460800295040a58803606f954015e0874b8700007082040822589000368802e0803eb90080dc803608003adb5a34081c4080fd0f0025a88216080d603000fac800a0800c4101a02880440809203000310801c080016f8464088018080d855000cd8806c080002508001c9373231006e0800eb90186ac804608003d707a47880240810ad7000180801a0801fb516f43c802408130eb002224807c08017f306af74801a0800dfd014938800ad2ae240048082403d0000cc802a0803b7101476080140802fab03705880465a4cec017c080aa15000bd4816c0827905000084808c9916f403c07b559c0108655c7c01200808cab0037b48016081d869000b28801a080ba7900a2ec80100975e4005a082141f0000c080060f1a7c000c,
  0x19ef000020804c8d000694800a080303b0257e880321ca83c00040804ed70002f4800c2abfac006e080079d447a288058020c58006651b9f4022e04ffe00270a19880003211ea44003a080e8a5004a88802a0803923056fac80260800d87319e588018084325f000088812c092980003615d9b4001802698c002a39f370004c7db24800620824d2b00010c80e8080860f001d4c80440802bfd00066480820336480038080368b054188807e08006230027ec805e9708900018080011b030780800e080041b53c524801608162ef000b28806008002a5035d18811aabac140302c0c44000582692b00044080133716ac08802e1a90940036080116f0048c080141a30c800420c1c0c004e080008b080033501c509006c08016d900122080780257b0001e37d32c004e0804a23018de88178080028300c1388086080438d00037480d213f9d80082,
  0x2dae800040208e0000c080832d00034880620800059093efc80c425d73c004a11cf9800cc38bc70014a10005e700c7f48042038b880028080d4e700535880063304440060072aec00440800b7b0015bc8016082dc290008e880a408008535fbfa08004080326b00292880cc0a9980009808003fd90d81080940800ffd007488800201fd840064100008934a46c82ca20000072ee1c88186050ff401dc08005cb00895c80222220c0000208039950015a480701c80fc00200801ecb0011a480040850f8f00005480063e0928003808184fd0015b880220847f2f000114803c331b9c0026080035f4fa5d0804e03a0ac008a0e3ae0002a08025e1000c44805408052b102c6848042100011b4b1360808208154fd000384800e08485090004408046083c39b000174801e0801c4f0089b88170080199900ce988154020e500134082b2a7000118801e0762640018080336700352c8076,
  0x8085a30008d4813807a95c017406d2c4005e57586800380800409b82f58802e177dd4001e19866000185fe41000740804243003098803c08074b7002710807008922b7000090800608169ff000324802a040fb0008a080295d004c7481c4080044511056c815c08007f700ae1480ea0803103002768801c08785470000f0804e09eb64700000c80e07cc034002e0af3f80006087223300006c8054124adc0038081509100153480109127ec001e08003b316f3c880a80adce8014a030c9c0098081a95d000e7480d0080037302ec4480060800593003ee880a408002ef24695080060d027c01660cfbb8003c08003a900d920800c1c8ca80050074758011e0454d40036080110b000fc08080402d4000eea6d2a4000e02cc480046081a0c5000774800e0257e000520803c7105607c8098084c1c50000ac804e08000f101b8f0805a08029c3000b5482ca,
  0x4222c017ea4157000cc080071f02e788801e03c984007a1dcc9800280800a991352b8804a080188f000d04802208000c10d5900803c7d4ac8001e3cc54c000e0511f000a808000c530d9a08052126e6402000819edf0003f4829a43b2c8000408003a1008100801a410f1400460800011080007f2d3841002a0801ad7001b3c801e3afe90001a0803bd10112dc805208001f31d4e5880304eca98000e0807a11002edc8042d02358005a0802c23000ca4814a08005db00dc108186892ebc008e319098001e08019ed0024cc805cd1af44004608008e1003468800608004a3080052700590500b6a5ce900040080323503f6f0801e080254b0190d48006080074b1eb838802a08005653e966481041469fc01ce047e10004608075b90021e480087bd9e4004c080417b00108c8006081eb7d00009080601616100086080393d005e94802e11dac800260800a670016fc80c0,
  0x80745d018384803c0815c23002cdc804808042f100119480860801d3f026bf0804c322d28015e08027370007e4802a08047510006e8800a0e05bc00124f92f00030081e9c7000450804a9d5b9c000a9bf9b80062080529701bf1c802808024d700a53c80902800003b95964803802515c003c08019b102856480280801693000f3c812608029f30858f080380345800118080006b249690828e4695e400240800a8586efd4800c0800d8582de2c8002080094d0b2c9080600800ffd00efb080300800ae500b0b0801601a96400080891897000034803c034964005208007eb268428807a08011d1000cd480060801a1701f948805e0800d1f0bba6484581a4ca4004c0800ae700387c800890460400100802921028e54801a080609d000b9080361b9b74000401ea44005404155c006008607c00060809e33000af88026080049d174efc805a0824403000088805208016070064a48080080264b07b694803c,
  0x80eb390027c8805a0800b3f0022648012080014bcf0730801c080038b00b47880360885c090000e480060802a6b004380806e0802c7707934c80340800be10203f4805a0800335004698802408013190138c0801a3236b40012cc3b3800f00800cc7001b98803c153c7000461e72fc00089c19cc011808000b502673c804ab04e30001e1920a400ba08002a102b480802201d544040a08002e30085a8800a095a8cd0000248014086f59b00014c800408247f10005ac8044042e8c0084080f2b90014ec803a0c5760001e0802795005064800249c5e00012da267c00a00897cb500003c800c3ba4ec00800885a400040d727400f6091050002c08080150004788006080b3a50017d480301b58040042080e98f0039c8804e041f2401de08000c70348f080c6080048100d28480860ffaa800fc01f00002d0080f4c300016080060801ac90015f4803c080166d263b6c801c,
  0x8002e78b5fcc80840807c19001ac4805a8a3a80000802e8700046055d0400aa080003d08000bf0f4f910006d0cdec0018081b1f30003448048080574d000e1480104b477c00620801ddb00a2208022071cac003008002656f237c800e0c47600040080074f00e220804a0311bc00580800137014b2c81da0800a6306241883800875a57000028800c08214550003b08058095a600044083e1b500005882be0800db700bd4c800a0641b800263a875400400801faf10e174800608013930038d0800208002a50800359009cf5003408ebd4100002480c81b0ca400064f6268002208009e30104ac8002035360004608016bd04b534809e080a475007cb8801033058800140801d9f0157f08022089b5f700002480265000002801d30c05a0801df91070fc8016080587b0031e080b408151750011e8812c08001df13e9608254080094f078088806a08eea69000024800e095f980024080a44d00b980801c0875d9d0000a88020,
  0x3d8e4001208d7689000078803208000e3070364800a08024af010a4080320a4f9c000a080141b2cb848803e080346301e47c802848bcf400423c1f08008c09c760053404e8180028080009d080022d01d539005a085c78900012c800c081f697000414800ca8bae400180806ef9010b5480b44d2df400960809faf00138080380805897000c708042080841100878c804605cd00002031d140001608158c50002f4802608027a700086880460800c8302418c804e08007b5006ea08014082eee9000668805a030e44000a02d2d0001408065210032c8801e0800abd09fcf480900800eb962f2cc808208002090205c880a808910c70000a88014047890004e080003d728bfc804608001b7319db8805402736000380803419001c7086041eccd8004408002090177e0803606af34002e080019100a4b8800e0834ab900086c80064d2fd00004081f6f90002e880080e3468000c08c79190000408082,
  0x1adb34002050d73c001608010a50072008002db562c00060800a13009dd080041739580012080164500246c803008018df193aac8036047da800607c189800022f2eec0016080051508006a1002d19002c08002a1080035b033df1001e0240640016086427f00007880080dc6a80046080041b1b90b4800208026290037288034081bd4500144080c002d840004a047764008206ab780126082fdc700032481220a9c83300000884a803376800380808b570037788034080060701fe90808a08215cb000294802002e2c4002a0875d7f0000f8800a080026514dbf48024081c01900021c800e05381000240822531000118800a080f2bd0004748012080016701bf90806608007cf0068c4800c08234e3000aa480f208151970001e8802e085b39d00003c80500800fa741f1f4800c02479c004206c4100022080083f00d2e480120800fe90043f880300a807800185e1ec800807153b8008e,
  0x807079010694812c09154a1000014806613d588002e0febbc002450b314000e7f2398000c0806e9f00b090801608012c103da4c80200805d3100b0b4801c4658dc00784a58b4003e1cf54000040801115120618803c3144c0014c08013bb1be2e880d211c68c021414d99c0002276b38007801bab80010227298001e080096b08b8e4816a0800529024d4880e408000490a3b10800c099cb80076080006123f154809803ce44001008c1b4005422faac004208b473100003080480800a8b0139208002ca8364000a0800883001f388042080328d0040bc805608005cb008618801018f3a8013e9ce13c004820f90400900810dff0003cc800608001fd01d4c0800ea1ea24000410c194004a6254180048080279500f7e88022080013900c69c803850c25400780b6f3c07ecd8619c00700339540018,
  0x703170006c13ed68000e080024b0cd45c805808031db014874838c113f3c03dc080da0f000504808408016d9009b64802008082d5003a24801e080035f0fa0e88016cbad8c00367ba800002c19d488004805d02800b4099790002808006550026a08024080006b15b238802c0802cb705bdc0802e080e1ad0016bc80140801de10011bc807c08003f1ab927c80140806065004b4c80400803feb006d4480020e4db800340814d31000510800213ec44000a412098001802eea800ec4c51f0013e22d68c00481e037404b40800fbb0399e4800e08003b308003f100fb81000c080017b23d2a8801e08099bf000c4c8058085acd7000114803008008bd061224806608002dd027c3080561ff60c00600804285000ed480040801c7304cf5c801a0807a9f0009e88010082367d001158802a4c53fc001408362d50007b480460d338000244f462800380800869003d8880462f955c0038,
  0x84eac700009880280800fd3548958801a08006fd00ce2c80120845473000040800a08010af041e44801a08025b10d53f8802408001150800139095511001610eedc003e90d5680012080134905883482fabc077000100fab9000180807d1b009ae0801456f2d8000a080877f000aa4803608004e1002fe8803e7b27bc003408449c9000174800208fcf4d000010802208135890003e48032080011b08001f3019499004c08ba70001e080033d0e77448006081f8c7000258800e53deec00601fa41400344b77640008080dd5300544c80be44bd580180080150b032c8883bc2786c0013656429400bc080327708ffa48052a2dfc801160801a5100119c800a0801e2f00b118800208003cb3ff73c802a02b46000240800779bfc3d880423e1d94002408d536500006480044376340072080486d0029a0801a28574c0006080004903f7a080340800aa901b7f880446e4a10003cbada380034,
  0x63ef9000a60800185110cf480320801ad5000f20801e0ef824002a08001cd0081b0804e35749401620801499009a3080c43140b8001415910000b821c9f000d80800061718da08398080fe69000130804c082c93b0001c880920711ec00160800185cc4a2880120800c2f01458c800804223c005e080039708003a9010cc9007817c2c80014080035b0337408012b6321c0022080065304c818800e0802ce30129c480660803119000550800c0806ae1009c28800c080269f05d64080102549a0004e9a93ec006e08650d70000688034080092b1b3b4080fc08006df00973880120872a1900003c822851d11c052e080c577000648803ed8f16c0030115d0c007208d1009000088803008004090050c8802a239abc0048054b54002208001a3afeb70806608002a10058d480260e73980010080008348fac880420803f79002cc48014080021d08002230270ed40045b769400384ed7d40036,
  0xcb8554018808000470800095189395002e08272fb00045080480e0e20009e080a8d70004ac80f00e851402b259f6200078080044f03f8f0804008086b300021080260801003007364802211af60004e04ba74003e080009d08001eb04c599000408008334f1f40801e091a4c002408d604b00002480140357d4001e75bff800960a1dbc00766450c00008084bcef00019080580800095277f80801a08038c500259c8060080013903113c83a0080013d00c87c80180958a400300f3444000c0803ba70043ec8012080024b00f780801e0800773003f0c8300080025f04307481dc08020ed02e21c800608002d7005c8080127fca2c007004743c000204c828000c08311170000e0804608223a50008dc8060030e1c000808016ed0561dc800608033b9010348801c41f340001a082a1c9000074800610be8000240a5cf8003008008ad0028b8800410d1300066846aa400da,
  0x2a9580022d32c54005a082ec5b000240803c0830f8b000888805008422ad000098800a080096b0392dc800c0806efb001194805a080eb3f000168802a0d098c00620800fd30446b080ea080856f0085048040086c4a9000054816a0822c5b0002f8859a08002cf04166c80100800b3f0bc64c800c0db4140060080022d1030148018080307d005fac80125ce6f8004e0800e5901722c80560d09c0001c0800a971dc2c88038132f08000c0800b29007d00800408018370083e8803609f1bc00240800419030a148024080046397c05c803608088930001b08056080149f10c124801c022cd4001e086f385000090802c0a8d280010081746b0015d88020084e6a30002f8800408001cd00bbb080129b709c007808000f110488c801a032d68003c08007bb008d5080040623580006227d3c002408002390296dc80ae034f68003e13310c001e08009f79968808034080011908002cf0111a900380a284802e6,
  0x80071f003ed0800c080aeb90064388032080076100383c810c0814c5f002814802008012cd000d5483d2080009d08000bf072809427a1f1994002c080006d080037102d0ed0022080017f02dfd8804814353800563ab344003a032358009c035b20000e0f70cc00522a0c60003e08083b100100c80100f3ec40014060fd40016133530000c1934280032080546d0022b480465077f800440800259859b208004cf9e8800bc858020007807cdb0000c080098f005698805e020424001e547260002a05c72400200800e7502146480a8080061100bf54836a03742803140809d2d00b3808010080035f01a820800208216af00085c800a080079d055488809008013af000fd88038080089f00a9d880360818e330019fc8024031394003c5c37bc000c0801b55001da480340800265005d54802c08002bd0119b4802475109c0022081399f0004c880200807ed30002088018,
  0x2f0c0002a268fe400240800d5500125c80120800407003b80809608b94c004c080085f4114d4810408fc37700004c81200800d1f002e3480be321ee800600800d2b002778807841ed88000e0203a4003408142b500063c80380805bf10003d4800ab142c0004e0801d2104983c80d40825b0500010480040803f5f00113480306a8fe4000808000f1080030107f4a5001808021130441f48006103a3800160823fc500008485fc08120e900022c8004060eac004a08d278000c0802ae300fa90808a08027d101f24480100810a75001044802a08275d10002588026080042501e904800c080033b0ce5f4801608038e30014b8804e0801fd3013fec803e080539f004940802a21b35400be0802467008f10802c03f32800362b98f4000a060af800380808351001508802e0b376c004415a5dc00780868b3f00007480304842ac004e3d9238009615788c001008003b30049ec807e,
  0x881e4000c1ebf9c01ea08000590462d8823653954c000c0a57e4004008be50b00002480440801fff0c32ec80128231d8007c2b698000600805e8b0021c082760801999007f4481d007b49c001e0800049045f58801c08000710285c080440800c4100d2c8801c08002e728bc00805a2cae64000c08059ed0012fc80e008126a700025480120946d000587abb6001200802273036720817c0dfe38000a0bf6ac00b414d84c002c2fbfe4001e080042502bfa8806c962f80000c0819e31000788803c0800a8503221080660837e3b000094802e081d7f700025882bede00cc005608000ef06b06080221563cc0096080080500a8f0806c02e1580014080015b35fc50800a0d706400aa08002e70800337028bb9001e0800869045d1c80fa08033f1026958811606fb14002ab776b800ac0838bf70000c080262c4fd4001e08009ad033ec8806c0808675003d608090,
  0x802875000588808433e0a000900803e0500b1c080080800b5d008c9080ac080010d0634c8802608003d7503a64802a13100800220800419080058f006d1500362f8f68001e1d4654007e08002cf019350803c0818fd70001c8805a08a825d0000848036080332b023178803e080faed000634807e0802fcf05dac0816008026810139808006d6041c00200801d7d0048bc8030063f340034080002f0800071264fe500c2c14438015008006a106a9288018057958001001cf98005c08028d507cb40800a0800115016e2483f808000a3080016f2bae050004059a3c001203fcf0027e088f13500002c801008024af11b7ac801e080402100ac68801e1707e4001408037a300098c806447aabc003208018e50cd28880040803a1502fa6080200d9ee000040801a05002c5880f6080c2e300378c803e958cd001028de294005801acdc001a65e4f8006407dac000360800257005ff4801a0ffa600006,
  0xb9cf4003208026cb006be080104a43000024080028d00e238804a0804d0f00c16c80100ab5cc700000c80900800d0303bfac806608002b3013a8880200800b15028da8801c0801d890b9be0800808004810365f0804606843c003e1f0748002239ec040038080089b00ac9480be080022d925ab8806608008bd00414c801202faa8004e07ab44000608004e1015e40820608a6ddb00003481020801bd10023f082fa05348c001c80a804002609da180060081e3ef000418804c08001330aa820808ab43fe4004202f988002408018fd000f008026619b7c007c03a254005608003fd52c57080060802ba3000ecc8018080082701f04c80100800665004b548018060294001808023a70083dc802a080003b079200804208002570066e481e20a6a24d000008801008007c9006858812204189c00ba0454a000ae08005bf00ff7c804c0800c6100c9b48260186efc00d815afac000a,
  0x800737335a18803e080b30900a19c806c1bc5ec001c08072250193ec80ae5617e001ce022944001208011fb115e60803e0807673002df4801e0629780006080004909838c80846f577c00120802d4d01081080820e4534001e0c099000d410a0a8010c080062f028f5084320814ced001f74801a23d688001206f83c000608000c5080022d06e0d90036080062b01aa94800a08000d302509880902049a8008c08015f70a49908028086afcf00012080440800097039e688054084f51d000070805e039204001e1ac8f800140802b690010f08016d11a8c00020800d5500206080880806aa3008850800ea719a4005808000350800557087a8d020604e298001806fa58003c064610000607c814000408008ef008604800608003f1004b908002080083f027ca480340409ec005609d4d1b0000088438c6e03801bc0800e4b059ef08048080100f2058e0807e0804625030ee48070,
  0x9419bb0000288018080008308000a739e54900c6080576d0003648030082f85700044c8018081989500050c805e4ca550000608004b103f7748072080dde7000180809208008e928c4bc807e0b6da00370107e80028840f950000263d2c400401053cc003008012d1061e9c80fc085a4f90000cc802c6804bc001e08022210907008028086081700009080983266800058080030106297080420875c6100006c800e080208911e21080520814cc90001a4800e0800bdd0132b080120df96400d2029438000c0b3e30004ea17d94001c097464002a08002870337f881a6458f0c009c03733402bc0e31fc03361a760000140fa598003a127adc00841278cc00080919d9100001480400800653003dbc8036080da710001208006080008b28598480240bea64002c0800d3d001d5c801c080088300cccc807428ef14000c08057ef01bdb480360829f6900029080c4,
  0xbb77c00600225fc026c10512400c4083d7e7000054801e0804bf1009e58802602b21c001c057864004e27964800200803f0b009128804629e5b40068203be4002e799b90002610d99c00720800d870e860081200751c0005208001370800251016d7d0062188eb80004080050904c5f0803608001eb2c169c807208008e9137100801a08029d5002d04816c03fdd4017a080008b08000fb0af5010036241fd4009008021950093fc8006080002b08000f16a1a49000801b2a8003c02e5a0002a0808acb001db4802408000e303cc94805a02675000340800259080028d0148c9001e0801cb51b1d4c80ec05bc24026e0801e0100fd98810837c6c8006208168cb001604806c0b127400fa5a53e8015c35c3a0000203bb3c0066078b30001e69edc4001e01a9f800fa0801d6900f72c8092080334707fe80800a08001df01599c80540800e591cc4ac8026,
  0xa60c800362abb4400020a4d2eb0000088054117070004c0309480024080305b0098d080180800071080009d30ace1001408005cfc28bf8811801d988011c01e3d000b808021590055e080de49e2dc00d8080076d00477c800208003d72fad70800c0803979011f68807c0859ad90002a0806e02b6840186080524300080881960800b1b006ad4801286b548005a080011b05b1ac801a080406d009940803606aa6c0046a8b2c8005005168800600e6a5800045239e00044d9f418005a082e5e900080c80640803d7b000dd481fe1000e000981aa17000a254a9240022080c3e30004c8805c577010005e083f035000054803608028970011e880480800773007968801403d810000c0afbc800de0803f7900505480fa080a693004e188308c795e8000c08049e10093a0800a0800abd35ef2c80503a69c400240800125080028305528d00060d74e8003a,
  0x7e1db801fa080031300c4c480520801c19058a708084080009d040d28801408029a10b93e0801e08594bf000074805a6462b0007607128c0012080013d5431e080720800a3103bd5480740d760c04da03c3200036092094f00001c809c49b2cc0058081b0370001ec800c080023302754c803208002e7005c3080460f61bc00020800115028e80801c080020b017958803007db380006080007103006c800623f910001803c8a0001401aca8001220b0e400240623fc001608110e10001e0804e0801223001f74806e08005a702903880880800c5b002fe880c2080083f015aac817e08012fd1decc880320c58dc003a0800611008d00802c2204a8002e081589f00255c80560800161061ea0850808cb5000b008030c7086570801e085e27d00014c800c083378b0003d480520fcbb80008449a08000c08001d3028e70801c08014d50755588030080ac7f00259880060437940072,
  0x6e3fd00092103fe40132081ac0b0001188280068bc8002008005db0475a88052047dfc008a08002ef03fff0805c332f78004e252c44004c7fc41c000e0800ed51881588010162af8000e0800dab0012dc80a6b69d00010a9402f401de07c23000840801ad701cf08801206b67c002009b5cc000491569c00560800355064510801003c4b000020800c77012e0c800c3a1374004c02cb14003c080277300ffb48072080788b0006608030044b80006e0303bc006c019ec4000c055f6c001c0806d25002bd480a204ced8012802cf6801d2141a74000e48ca780022080b31d000174809e08001990be9d880de02c0fc004e1155d000823b2d4c003c0802ba90214bc8018080568f0002ac80aa01a69000100301b0001401c4f8003c026390001e83b0e40016,
  0x43278002402b8300014044008000608005d104d06c80400800dc70039248024057f6c003c0802ba300ce0480ae206f40000e0a81940018285704004808011c500fbe4802e01d08800480802be70473288060080c385001968807a080159731f6dc805e080786d00dc6880620806a3d0094e4802a08236710000b081c20842dc100004c838e08003d73db2708030acad90000605c6f40038031fac00220335d0000c08000d3011058806c0814f390000c08086080d60f0003a4801090d2cc004a039100004c04ea38002408081590004e080e006b02000ea0833c4700025481660801675025bc080681068b00036338dec00a2080043f003ac0800c0806dc1002608802e080038b50a69c80d408004ffb7ba7481bc1fcb1c00460800acf39ea60800608005ab042b94803008061790110f4801e422e9800246ac5300030080048101b330804808000a30231c08018,
  0x80015b45b1008092081eeef0002248060081bddf0001dc803608013df000bf0811208000652369ac8006080d9f100018081944ffaa803ca083b37700005480440ef89400c617af50000408021e5058d88805a08d4a4001418c6d4000c0800a9300907c802e08012af008e08801e080049d06b544804408001f702ab74805a02c860002e080069d1a1504803c0801d890ea8ac8050a6003c0036084b757000100804801c93000c608059e90014cc803647af98003a08003f102bb9c802a084e1f9000210801a1ee53c00900800fd3009184808801d82c003e04c090004e080043f03c22c800c548f44006602a610000c75c3e80004080177700cab080240830e8007408001a50dca0082b2096583300001481e44a5cd40072088ca77000030800c080001d15cd688096080017f0800407010465001408096a900a76c805e1459c800140809a1b002b60808801b7b000e60a07b6b0000148076,
  0x2030400300800eef007404806e295d38009a1c62b4044611f798001e1c21ac005201d808000c0804091003e4080666f04bc001a0828c6f00014080b4080042702c768805e09a94c100000c80062098b00026080413b000b0c80ac080af8b0013ec806c082d54d000054803c0359ac011008000e503c67c806c01a6740028afd2bc003e0800175080023b017189000a09f894000e2e9628009616b4cc003c0361ac002e0800257292cc8801808179ed000a38804a0f77cc00062bdaf8004008c4de1000018810408001674e2570831008001750148508002068e3c003c0800ddb00b1ac81e608017f5018358805a080b8190001cc802808034a500623480a43c4b7c00ae2ee940004c080366b0011e880140ab28000768a61d40026080ecc3001bf8806402418000120c63b40060081c4390003cc80120f0588001208009eb3c1d4c802a,
  0x56cec011a08a2f31000070805a0e2a5c003c0858469000164801208005c904dfc0811e0821a8d0000cc80ba080016f00bd90809e080061703568c80060bf758007e080160f1e4624801c1f371c0078064e0c01a608017c901cc4880940802bcd0103508020080110500173080b21b3b6400381179f40006121870004008030cb059d90805008062ff009350801808153d1002b40801c01fe7800260801f0d004994807c83fb8c00120800ddb073aa0802a080001f085a6480980804ed700034480b408006f70036a4814402c7ac0072aecde8002e03b46c0072080023bc6cb588078080a079000f18805008081c70042f8800672d3c4004015942c003204ce98000a0806ac90222fc808c6dc36c004802f624002e08002bd00f0f08008080195b008ea081800832dcd00086081560800199902224805408066b50170a4801608021f1004560809608000e9461e8c804e08001f3080025f00e9b90072,
  0x912c370000188150081e8b3000108801824ee680002147f7c00282fb7ac010e1be6e801d0089e48002a0c38d4009a0aff8000184207b0004a269674004c72a53c000208036ad0509608046082c03f0003fc8080080307900778c801e05b8e8000c080025702e7c08066080d7cb002464802a036b6000ea04c334023eba9b10031e080003b243dbc8050158894006445522c000208002b31234e8800a08048e500287480060800a850b8e788024080003d06834080540804ecd019f388072d529ac00ba0a284000180816e43000db0809e0800cc72da0dc8072097f64d000010807806de80006408008f907aad8803008c903700001880204e7df8000408006f7842d908054033a38007a0803b7b00316c801208003b3015070800c080013d1ae378802e080038b28f4c480720800fd900d87880560803bc300044c8012120d5800420bae4750000048030,
  0x27f14009a35b1d0000c036888003c080002f08000a728bba100620817761000454817435637400c4080017b0b0cac800e080026b08b45080907cf2100022081834d00009c8096080014b05220080f8080001111df50808a080574700c1f480642ea9f4000c08020770267b4804e08011e7000d8080180804855011250801e28aed4001e0805617004db8801e14a8dc0024623544001e08077f90043c8801e0803707000e04801412b69c005a04b1000046080972500023481286ca6ac02700800a67038c54825e080047f00a978804602aaa4001a05b1f800522f63ac00a80802e5b0121ec802c387fdc0010080001f14c9f480b604cd900010082cd1d000090802a06bd3c000c08d0c67000024801e0803299002ec880022f40ac00be08002f903b1a8808c08372d700077080d808007ed007120801216cd0c0040080b2b7008364806208031b100372880b80371880210,
  0x80049d006a00819002262000242e7fe8000e0822ae90006ec80240800161024cac801e08079d90170988048583c880046044f4c03f2046388003a08002a500549c805430c0cc006e0801e6d086900804c08002393e7858800808015970f25d880460c540c005408007450eaf6c801a08f271d00001080360c685c00640801c1900168c80b0227cec008e0a35c00048240ed0003e081c427000cc4802e080032905c6e8802c08013af005680809c0818a8001e080017f2c149c812606cf40002e13b21c0018081b00500009c808a170a60003c0800a1304789880960802bfd0069fc8042080282102e69880f20800c771b39ec81da02cc200040080026512ada080322e0bac00100581dc001a371c480378080118d035d98803c05c8400040080041b0084c0801a0c943400480803749000d0c80163f6c30000c1562580012080060d02d4d48038,
  0x3b7cb400069c00d80036080033b67287c801207f1e8000c3db4b000080803e87006c2080340840d800080802cad064d48809008029d500d768811e7db89c0012080158f02c41880389614980100080017508004a901a479015c080254b001740808c09ef713000008805e0803bb700546c82d20810c3300060880540913a0005e08000bf018b7c80ceaf6b98006a080043f14a3e48086739fb8004c0ee71000360ea084001403ba1c00462027d0000268e5d4000c080051b00364480820b0490008a0cd9ec00f2040d3801c8080f4550014d8811408003353e85208006080059313577c80040838ec70003b48090058d34000c168f3c0030067e54000e0896f61000098802e08000ad08001610f7f5d009c081ddd3000534803c0800fd300b4e4803256468800040291600006082b7ab00020480180812a5100107480e6086938006408007cd0035d08128,
  0x8071d1007e8c8306080094dad28e080de3afcf4002808005110115ec80188c646c002a08014bd09c9f0800208146650006ec803a06c7c800c808233fb0002a880d0089329b00004880420802cff0035c4805a2129700018080101f011b80801a0a007c001c0804bbf00072c809e0800dd53fe00880280808357007ff8801e080026b50643c805c02e7ec0010080bafd00048c8084027c54000c080030504b3cc817c8b4594000601b77000ae882094002e01fdb80066082a65b00021c80d2080065500ca08806c08143450005d082a801d5000304080d4a50007f8806e5a6ff400360593b000120234bc00e40800581afd1c4801808019ab008f6c805808043f100090c800c06380400060800ad900564080720801aad00237c80080801d35005fcc8012081c4150002a88004c93120006c0b30b800203bdba8006408011d7002c4080180c19b000060802bf900147c8030,
  0x6aa58002a08174550003e4805a0cdad000060c34ec004808070a50048cc80f608004b1046698801a7157e4000a0802b69003c60802c080023b08002a500fef9000a080038b00665480061a0d180014024ec00096bf989400a01d8794003608022db002cb880060b9e2c0024080e1610051548012080152b0028b0803608053fb000cb4801a6c7750009a0425640198a3f23c0062080d7b1001738801e0801c550df60c80700800449003cb481ce1000011772fb081ec0800dc900b4a880e039c158004210bbbc000602cb78005e080041b8bfe248012475788003e08006852574bc80f01592b4003c934624001c080241901ce9c802605cf300012063cd4001608001d30a3d40800e05e70c0058181284004217edd0004a027b5c004608002bd4c8f9080d4027428003c328f90000a35714400c28db7e80276,
  0x8003f100e610802c0800b5d0674d8804008003fb14f0e880120373d400a8080e875000324800c08723470000b48050080451100157c801c08001f33358a4819e809bf8000808000d3080032b062c7900c0d85948003a93759c00860803923029b88805a08013670960ec800408000ad086b5c80960fb1c000567056f40198048d4c024008021b300177480160968e8003003da880048083e9a70000788012080b5ff0001bc8068d8161c00ee08007270e620881446910b0013a086cd9d00004c817232b278002c080024b008740800a08003cb188c9480624951d80022963d14007401bfbc003c08001f308adf4804646471800149899f000166f23640092081de81000a40812c3e64c8019e08000f1080023305365d000a72496800480202c8018208012af00224c8214161c340020530594004e4ab3000034ae72a800064c011c002a,
  0x80134f057df0803a08013f3082e6c80020811a25000cf8805e080078b097e24801e080139f00126080420c0ef400ea24f3a8036e084a3bf000044801c08004070038048026091ec80006081d839000844804c7437cc0048080159101671c80bc080cdc1003e6c801e08001fd0f4c408040080002f08002dd04fbc10126026694000602518800c2080e8e5000394821c0800d1f01e3f480f429856c001a082dfad0000b0804008036f702f370803e086915b0000ec813c33d8e4007a0830c8003010c688001e08107ab004114800c854c5400a047ee8400e60800bcf0459f881b60875140036083e0bd0001f080060847c8700049c803a080337900e430807e08107a10018fc802403af5c003c7233b40054080013d053bd480360800133030240809608030d70010ec803e0800283012c2880d00804333036e8883380872511000038803068ec780018046558001e104aec000a080385306f318803c,
  0xaf674001e0800af1367dd0801a0800aab1dd4e4801e080224f0067a0805401ff58002e0801f9901d34c80300802a4f0dbdec80080d2f8c000405c37c009008005cf039da481c2082ee5b00018082dc080028d03c34880320805bfd00f35c81604a873401460824a250001e8801803dc28000a08011d712660c8008080281b0021d48022080071f3d5a80800808004e10bedf0805808000b309e340806c080002f0800043092c29004208009eb1342ec801a080002512abb0802a30fa6c005a080889300311880b4080092b0046408010089b57b0000608092ac5a9c01440807e3500553481920fd07000c009f972f00001083220bebb4005a022398002408032290991b0801e08009d9042dec800e60a4a80010080b9d1000348800e08024b50016dc807c14a5f4000e0d0a08002e083ef470000cc8048063aec006826b334011e080004905a2d080020849d7b00025c8024b5690c001621aea80014,
  0x5b0b10001e0616240028080f25f000b64804e08001d3007e18805c7bf23003180805ca7003f408028023f1000380800cb91b3c80809406b598001e086ea950000548060080021d10dfdc80320818c7d000dd8802e86b88400020802d71000518804609438c000c3a6cbc0030080275f0032ac801208004a3013fb0802a0bb8cc0014080c88100093480640809c1100270c802a08031090011b8808c0800a670040c080360bdbb7700000480b82bdebc0062080ce4d000460801224f1dc002a0806ff500bc988130080055100bc58800613770c00b60807cd5001970803001e550025c0800a4900a8a880740800b3f015e50828003aa700020140770001e0cdcb4000c0c69d23000004803a08016f7003ee8804217af3c001a08001eb008030818008451f100017080f60800de705bec4808208205bd000120800612519c008c080684d00049c801e08003e501e8c0800408005290131b88036,
  0x52776c003ea66eb800040805fcf020460801813053001402425900136095111d00000c804a65f05000280800355a20d20809854913001c020a510031408009f700633880760816541000d44803226c798009a50675400083c1c84000c05900c001c053a840032046a000028080003d3725d080080264e00006080010d01bc04806401aea400f8660f7c00dc04641c008a0800d81006630801e0231cc000c0800d030053dc803893578c002e1000049508770802c08043c70082e880b4365ff0010e079fdc004201a39004ba0800f0d28fb8480c8082ff9500089c8030057dc40016080028d08a300801808000d301be10803c276408004a556c1c004c0838eb70000e4805c0860fe900008c801e495a4800126ea73c001808141d300194c803a073d70004ea1e194001e1bc52800a4,
  0x3160000460803cdf0479dc80300809ea10001d4800c02010c008008093e5001454802208002810809b880380818f250022e882a00d6d0800220d6eb4009601a7a800e622ed94003608037f70248208046099bdf9000024800c297bc4000c082bbaf00008480300268a4002a08015170017d0800c084ee0b000048802c97358000180cf2f00058080132d03dc208018080006b08002ab0871b1001e0929ed500000c805008192c00120802f11005e70801c08001330ecce880b409b73000d248a47c00b625a54000ac0801fd308ff288128081f3730000c88070080029310cf3882d0d09d58015e08fc5c002a02e59800760ff27c003e3f652000100802beb04dd0080440800e1d021b78804608005950703ec80022b8298004e03d31c000408001610d0af4805a049a1000260814c8100229c801e1800005080006bbae849001c154590003c025938005a,
  0x145a70001a08383f500004480ac0802821008ebc815208008c3026ea0802e0cffcc000880d5ec00521d7f30003c1b940800180801733051f788036082b47500033c8002081bf3d0011c8805a08042dd03940c804e200ac8006a6d37040060082e7690000cc80080732ac008a08001b70178908054080472f0030888054220c60000408000b3022e7880b687b5c401c60800fa10e21a0808675cd3400820800a97003ff081641a57380280052848002a03e88c009807bc9400340803c4f00101480622f54c800ee08021d700189c803c08002770e05ec800c081f8a300018c8002080b6ed0009288022080359b007d9480246858b400387a05e4001e0800e75023870802a02b6cc00304e2a140022080668b00064880e0dacdb800280807151011ef8800c08002f9088950806e0800133015554816224a1f0022e2ed1a4004c06681c003e,
  0x800b29342268800a6714fc0066512aa8005a080416b0018cc804e080047f015018805008f2e2500002880c64322ec000a08003fd01ee2880064a5b5400960803e1d01e930825408004a302bfe880540869de1000040803a21c63c004868ebfc0026039d9000103f1230002a14a294001e080004708000711da241004405607800cc080068300b060808a445d2c011a080131912986881f26e4a9c01080804fd9000f44802203d9e0002a080103d1320cc8032020828003a053484002a2cc2200066300b040050080033708003a900509d01060811f8003c08050d5013710801a080023b556b9480640800dfd05184c800239ed5000429f07240046cfb5e000a208003770b3a9c8098080280703010c801e08fab000880f70e0006608001c9042d74804a50cf0000b808075d10007b0847610000255d5fd4800a06c570009e08012fd00c8bc8022,
  0xb77550006495da08008c0801e71004150803608159b30003a48184072cb400080807925010504800a79d8080018080008b146538807e0bd6b400205d002c000ccc735400045dbdcc005608066d1000860804608005c972588c81d6083be1f0003b88082080040973874480720803cc7009540802002da00004808013910025f0801008001f3302850801eb2d58c001a080026b04cba0805e0e9e14003c16debc021e084605d00041080c0080a41d004a508084be137800a60a5a14005a0800f250425b8802c0866b000100b5770009608085510002948020c424f4000a08131cb0041d0806250440c000a080204d0baf1880140802203000730801c08045ad000d6880920800be9122e1c831e08004550d4018807e0800b930813dc80226be8a800420800841005fac800206a8100076080016106873c80240800b8903e1e4806e0acb80000417aa380020,
  0x8000830600cc800c0800dbd00216c80080e3e7c004617be48000e2917fc0064080033b0637bc80360ce8f803d808014bd008808809c069750000231a6140016080011b0a87e080021048e4000a4e99d8000604df9400b6080050306067080e80800f5301de8081d40e683800080589a8002208093b5002b7480aa13f870003c108de8000407d430001a0807d53018914801e1658c000128a4564002a16e038001e02b4a40042223dc800348365e0006223dbec013608006df00a410818e0800455007cdc8016281478006820c848003006b068002a08023ad00438480220800b150097208032088098d00005c80ae0815d9d000f2081720508740056081933f002510809a08048b900f62480660813f1900027082c60816bcd0020cc80040807e430030cc801e06ad40000608c801d00006c80720dcdd00020,
  0x81cd83001d648042cde9600050080006110a6c0801eae9bb4005408a6ee30000c4805a0da1c8016808013f300195882ac0822a1b000e0080fc0307e8001ed5af9c00180bd949b0000048016080673f001b3080365e7dcc00300803a79016c44800801defc0022294150009626f81400188c220c004203a7700014082d19d0005f8816e183e54000a0802cff0015188086080402100c76c80220f95b800180800ab50682c880601934b800a477b7f0002a0bd54b1000004800a08351d7000048801ec0ac2c0096080040fccc000816e08011ef0078b481400800419025f9480340362ac003e0800a97017ec080c60808d85005ecc80e808061b500027c80680b09bc0130080134900732c801ed8370800ec03eba001800c5f2000b2100004908000e904304500a408031f700f32c8006080207701c86880160809efb0006fc80320a4de3100000880d2a6b484001c,
  0x53511c003e08021fb028730804008008f509e67080140814033000278804208022f7016b34808a0b42b0002e0800e9b04bad48072080044976b3f0800e040274010e08024b5007f48848adc496401d408035330065c4801a080009d0579f8808290abfc0048080aaef0015cc8012080ba7f0027f08006093587d00000c80560842b9f0002088018078308000ab16fb4000eafab2800a28290c400ca08008a5060660804804bb10000614652c001e38c59800302147b8001a02884c001808002a1015fac823408007c9015a4c829208ca5e300007880aa0801583005bf48036086ff610000b8801010000e5845f588072080aee90002f480140800bcb0089248162bd363801300800a3d0095b8801208002415acef4800e04a968000a0802065000b1c80143c5a040072080011b040e6880040800f4302a240803e1b36c400580804e2b01206c802a02cf4000720216e4003c,
  0x800ef9000fc0800c0800cb3170838807208020770051b480504e0154001608003b91b0468801419361000183e88e0002e08d8d5d00003c800824d154000603ea38004608053b900a83c80740800281316f3c805a08001c905b180803c8ad1f8001e2f6f840012632a38000c0803ad5000af08084084748f000328804c0230d0013802238000da0807ed300115c805a030ff8001008008db03541880445042f0001e01e1e4000c083be1500010c8040022884003201a728000a080017f08735480660805cd1004218802c0800373080038b005301006008000b30503c080460800eed07d3ac82b4080022300bd648024080e837003164822c080003d2f6a548056080062b198700809408a72ff0000488032080096b01b55481c2080786d001210803603e264001c084d14006e0800fa100b3b0801c04a4d8006e0800a7b026d5c805e0391e00006080279505aedc8090098f07100000c8024,
  0x8007eb0617a8801c0dc86000202d53e0003c0800b2d7883d88012073e1c0060067e34002408005c9009944803a515b380020023df8000408029f3040c80805c0807187002648805a0805cc3008cb4801607eb28007a83701c001c080335b00b4fc80260800649017570804008005cf23ef50801e1296b4001e08001159fdfc8850608013692e7e6c802808000d302da14800e08002f900c400832e08024f7000aec801807299c003e07029800a808004bd0429b88028091649d000048804808111b3000c188062749f5c000645890800180835d8f00056880340ccd200008058ab00010b414700066080008b1a769c800808152bf000184805e0a0188000602cf04003601f2600002080103d000ebc801208b4f800126a5964005a0800053059ce0803602719c004e088062d000058804cadaa8000540800905007a88827c1910a00450,
  0x2b79c0018085a29500004c800a527d4800f6080dbad001fbc80320e3d5800960ccd3405c408004bd007354805a080152b166b708010080026b55a550800208008bd0ef08c80582d5064003e459b80003a0800029080004907847500ae026df00026080234504de9c801c0801d23000c6c800c5a6f84005602705800d6081733300011480240911641000054802c0a1e94003a0353b8001e0eb1040044081df4d00011c800a026790000c07d6b800120801b6503c09c801e046f08001808001f70ce598800c042a5000620800ddb6917cc803a0804f0901a0b8801208074fb01175480180819b230019448042080affd002100804a0809ba700f97c800602fce000460807f3d00b12480360800a496e4e2880a20800e1742996c80800800e210144148562081636d002ee080a20801df50a5c3c8138084624007203e088000e080040700a4cc8006080019914d3a080101780800014,
  0x8006530e9860802e04e1ec0026025b080162080c28f003c4c81b6054bc800dc08032b30040b081a4084a5310000788014943ae0000c0811339003158801c08012df053bb0800808048b9005e4080227648a40056424490002204b75c00147cf28c002e10d2f80020080063d4b2648803408856000c062c5e0004e080eac70030cc80620831171000280801808007c30599b080a60800529007f44800c66965400020802f81000b788010080004311fb9880020807c1900e8f4802a0800ae51cd3f0801e1005ec002214871000ea08046d502f2a482d8c8099c000a08143e1000d9880aa0801ca3015af4805e08015112b05d8818c08021e9019f50815e0242d400345a3ef400200804c33001114801c080004f080008b1db6d50032058270002459b148002208073810061d48012080010708003f5016081009009bca000320800727003154801008015cd0059c4800205d9980006,
  0x37c1240034080065505ced4804e08085a500042082c601f24c0028082a0110002f4801208006230e20e0801e08000ef74a05480bc09b594002eb0b5900018080c487000c60800643de44000e080152501223880069a779400a04208dc00ce0800751dbad3080041a36580042080031d210084802c0311a40036080049d63824080540800805031688813203acc400220c417000ec0804d650049b880ba302d8c00780800295028ef4806408029d506f9fc804a7182b800160a54ec006208104ad000338825201a174019c060bdc004208a659700007880203d3be8000608546d9000044802808005a703c3b48018043f8c00b61dcf3000820800dcd0097ec80600295a4000208020fb0099588034236a6000f608361c000c08001b700abe482be080023b0d64a080240800e9b02fd78801419d2f000521c26e400623bec280054,
  0x8ff4c00720800f5308560880321d0b040064080043f198fcc813808000a31064f48186b08920000c0ed858007e0800d4f039714804258f2d800500a042f90000088006086a4530000648040080035f02e7048014c3ac240040080619300242480fc0800fa300972c802606bb90000aace29400560808fb7001ab0801825eb00003c080048b008c388018065a580042030a1c007808c6b6b00001c80880571a4002c4d7a3c009a022458006e45e3b4004c0c7f2c003c0801693043af48308081025900061480060800035080009d3a5ac1001e08002690099d480a848c78400280800089070b54801a59c3300060080002bb12dd0803a06278400fe08001df30cd0080c60d6d6c012a0801c3d000ba080480803023000a50801e080071300bff480c010289400d8062664007419c144001850cd4c001007b86400420809580002,
  0x1efe8c020208021130be3b08062ce16ac0156706640000c329bd8004008002dd0efc28802c080215b0097d0801e3969dc00a60534d80084078b400018080710500b43080f8252160001c0f4c68000e02734c001208045a30006088010084b51d000408804202037c00a8b9331c001e0800cb50011e8803808002f9006098801803350800a008008150a0128800c080912700408080122323d400c80981a400120803ec500057880a808016750cee588004080260b00d530800802a440007c08148e7002ad8803c1263f00006080c11500102c803c0806a87015fcc80785a9f9c00627f88c8000c080238f004d80801808137a10000d08024080163901592880e409241e7000040808e02171401ee07e14802f80800a6f0884e880180824be70005588002085f7310001548048153afc000cb69fbc0018082057500016c800a0292080006,
  0xade6c00fc08002bd00712480840813091001664823808003970bdce4807e080163d1805a08006b53104006809146e30000348010b567ac00120c4440005c01b98800a008010a3039348818207150c0016080125f09b2c8806e080172300845c80a608002830d3b908074080006b025c78803a033e94008c0854b51000124818c179ee4004808063e901e8fc80945633c4001a0804511032e78800a0802f2700c1448026081dd59000a188070090fbc50000188102466f5c00c815faac000a080adcb0008d080ce08066410016b4808e08001a5019398801224ebd40096080334104dce8801e826e2401ce2ee4b0003c4989780008094147900003880421086d400644b318c00d20801d5300a9c88038080009701c778802808000ad47a1f880660800049032d6c801a081b1010000f880d846493800540802d1f039b60806008036590081a0810c043ed80060080254f0b1df880aa,
  0x8325ab0004b880060814a1700218c8004081881b0000fc802a08001af080031d0220b100902ae730014a0803d1b000aa483c00800f2500717c80ec08009a90046b4801e08066b5004498802811a3780002081468d0001fc803c08a1fc0046080116f0059d08080080531500451080160805a6700027c802632f438001608001a508004630128950096080545f0008a0807a0d9f9c003c3a6fac001c0800a571b126c8014080089b043004805808005ab03602480a808068bd01740c837e0800dab79dec88012b619e40018080c17b00024c8030086724000608d3f99000018805c42e320001808009f512a550807e0800f6717b664801c18a08c00020800293055208800c8f34e0003cd9da08002ecd2eac002ac13c9802b216ec840062080079f022a50800608001bb08002c50099f5007e08016ed004d08806c0804dfb0013708024186248002408003590483a0803a080029304593c80a4033034006008005e79f5084800c,
  0x73ecc00da47d4c0000c08182a5000b78804201cb7c005408071ef000284804c08064f10005c48032080025104e500803608190bb000314801e083e4ad000268802e03003c0002d2ce6800821fea8c001e0800059179508800c080033d092b20803e5553a4001208003fd42ee008052080007f080028307347d002601b890012c0322b800e40809ca30001908076080bfcf00465c81c405b41401021579780072080303b03c7dc82dc08297b50003a48096080afcf0004d080100857a270000f0802a0808c9f0082d480080822bbf0000dc804670c920000e0800c897d5954804c080006d08001cd1d2eb5000829e3b400049a44cc001e3d5ac8000c08005810de780800608079ff00029480660802f7d01039880080800fd306f658800a08004d500675c80120223e00014039b1800c40bedd0008c0807fcd00dac880d6080bd1700024c8090080061702d98480061f3a4000f20800cb910f1448012,
  0x8001190605b880440800653003c7080340838465000078800e387d1c005408433bd0000bc802a08002d7006590804e2e5104000c080094f001b94800c743834002418a2bc0040060e7c0006080139100c090802a08000c703e9f480e68ef4900022080568d0002dc807807554c00a408021490040548318b566fc000c860a140012da0368005208092b900efdc8066080074b029bc880c60802b3300d4ac830e57ef50010808031ed00e6e0800a08706c000208001910167d8800a053afc000808000ef1daa348040081c6bb0002c48008080e03500044c808a080040f00608080227f69a40012d72a580018080070903b658801408e3e570000408010303ae0000e088689700002c807ea69d98004656331c004807e11400960801ab9133d40830008001f700834081b6080060d0052d480320809ce300025080d2992d4c00160801247097fe08096080276d00dee480c0,
  0x8bb30005414e908002a08000bf029bbc8048080033b018da48008ae40fc00a2152350004c2b4b380066870ce400444a836c0072080143b002d8080100801c8d003360807a0855f310002e4800c03d9340042080108500b930808408007bb00cb4880480800eef0208d88250080030500ad8881c8080005303874882fa01ea2c00420801feb0170d0802c080af270007b8806c445660000c0a8a405000008802a069274003a6c948000300802fab0457e0805a100003b048abc8072507c18000e0465d400400efe440006080958f000420802c0d8b68004608076550006e480380800a6702260c804808000f101778c801208141ad0009e88022082cd550005c4812e1fcf28006abac174011c0815ba1001994858006a8fc004e080009d080011b0397b100184211a0002408002ef0bc3b8804a022724004203340000042d379800360825add0004d4802a,
  0x832987000054803608c949d000018805c601a800034080612d00a968801a676f9400040801a3f15927c80380461ec003404d36400300800761021e34804a602b90007e7625fc005e0a91e8007463e2d000420801b4f0069a48006098260004608013ff219a4480200805a1f00031c806a0802f570411c080860814cfb00050c8120080595d000e2481da0840e35000040803a080017b1f4e5c807e080062f0a26308132187ca400c80800a1301c16c8132084995b0000c880deb3d4dc004c36c4ec005408000fb080037306042d004208001990800463028cc9003c0822c750013808066036e34001209f270002408000e93accc880068b6c44005c69d244008e0800de500649880624e4bc4000a8181f0002008006d90025f08012603c4c001618a800005a09ee8c00260800977003b00805208329c5000894806c08009eb23cf7c800c0802a650bd0cc800608009ad00ae608018,
  0x8000e30dc35081520bf5f4000a5377f8002601b034005e08012972919f081fa0835e5500007c824408025cd002b1480f60687a8002401f0e0001e980f1c00620806809011aa080060c507e7000004804603151800080802467000b98802808004193fec28803e12fbd4009c080023b4f47dc800a081cce50005a08078080377f0087f0802c0808e750084e8813c01c3e0020a084722700008480140fb8f4002a0815e51001fd080120690ec000a0bc7a800b40800517003db0800206808c001008022e50052bc805a0801537003b888084029cd0000c080f34100049880140e8cf000540800067038048800608060cd003d84800608000c76a09f0801c081c49500166880140b8690005a080283d002764801825e154014a04f19801ba743cac030206b84000a808004eb1acab0824a0806ff7002f7c800c1a6bd40054beb69c00180803e1d0144cc8024,
  0xacc31800485e80580028080003bab4de8822e142d9400021575e80066080c6590092248010088d5b700009c8050b511c4007847b12c005e0806947000f30802408087cb0001f880b406abc0003c2f5548003202cffc0078039a84000c0f008c00040730bc009e08006fd007718809447adb00374083e411000388804265fe3c0070080023b0070d480260800d1f45f538803c034ee000280800e3b61a4908048080549d008d00803208c42b900007c80661f30d0001202fefc0070080252702dda48086c617c001360809739000c24806834a57c0012068060005408076df0011d8807e0800eed3769b48046100002fb2e3f08012080091d00207c801a7eea680010023e38006e04fb8c00360802335005350800608005db0174bc8034080004f576054803c08016af0369b48032080652101dd2080160801cc90cc48c80f008012b500a74c8102,
  0xc5d05b000004803c0a8e24001007c074000e1045b80024088e7c3000050800c021428001e044e0c0024080215b00149c807826f9140054081191b000efc800a137ef80038030058002408783590000d0800a08017cb05199c803c081bf2300008480541ef90c00180acbcc00ec0800dfd00232c82043d5ecc035203b3e8000e08003290adf6c804019cc2c00261a8f60001e01fff400820800025064320801e08000ad08003df04c465002608081b3001768803c05d56000540ab67bf00000880940849b670002d0803e085a73d0002cc801c08005570a10f4803208d428001608000530a284c80605b2b940024b9e6a4002459fe5c001208086b70032b880320800d69624c3480400a91b2700000c80a24027b000500800bb92760b080c60802e3f02393c836602472801420a7214000608009a300cdc880540814aef0015c080120801387001c74801a,
  0x80009d08001b1016a5100be08010c90021b4801a0947000016bf38d400200aad4c0018080329f000cec80220801f9900d6e080420800fb326cff480360800dbd00837080026bf09c003001b4940058080055d02b3a4803208006fb004f88804603cb04011a12a66804b0097968004e01dcf40008084a4af00005c804c44fd9c0062129b300030080546100ff5080340804bad001db881160806305011a1c808404186c001c080031312d20c801e0807c930009608032080183714d854807680d7b000020800d3f04971480a208000ad11fc78800c12bd5000102c9430002c086098003c08ccd510000808036086b65f00007c807e0b25f800b80652c8005c02ee5002aa02abc40020081a75b000364801e380f20008aab2b04002a3a2e08001008003cb33ad888096780e4c000c082004d000084805c080181300255480400800fa10010ec8038,
  0x8019fd00a824802c08002d7018f5c8034059454012c0801d7100150c840208095090014a083360226a400c816889c001c08004bd78981c802608d3e000400802141001260805008020690f1a80801608004c766566480140803f0d006184800608001372676e0800c1a7058003c97de90001608001df08b7dc80140803a2702d914801cdd2f4400082d088400300637340042b4511000100e097000188d2f4000680800133080025f01de9100180200c0000a0809203009aa480121000011bbc998c0500800907002a58801e08003fb01dd44801206d8b8000c080008311bb10802242c684001a0801cf90354f881086f422800540808a6d0002c08028080137b0052b083d40807d39002c6880a60807c67010164818e080018d05cba0807e6de0c40016080232700c0a880902e3488001a08383050003d480f0bce24c00280800071033fcc80180801345129aec80266c3d580084,
  0x8009893939988186817a74002e080006b03c7e0801814c370001e0454a400020809221000410805208000b508007eb01f1650002080095f001d688024080024114fc808028025ad0000c08067370008b8803c080006108001a312f5a10014031b38004208005090a716480280804b77000a2c804208014330071a080120829023000ccc8050096b44001e03eae00186080385f0396f4810675bfb8007e8bb6cc004e039ab0002a081f7d50004ec8012083a7fb000678807a0385cc02f8080a67300065482c40848c6d0001ec80b09ed1c4004cd0cbcc008c5b5824002a081548d0000b8803016d9d800540800e4b001d2080301b6bc000ac080b2810054a88042086bc6300003c8018502f740042080183b07e27080260800d4f26e0b4802a01b710003608ddeed00003480240800c77001d24800c0c74bc0028084c9e50000fc801413be0c001608008e10421e08068080023b1fd2f0800a,
  0xf213000ba06156c0002477f28004c0802195032160800c08225d9000168800208c93a3000074803a1295d0009e032494001e0d59280036080138b0088dc802a08003f53f0328806a080010f1aa504800c08230d50001bc800608006f71bb9a0806008002b34235a080a80f7a70003e54bdbc02b20800265014fb084d8080016701e900803008000df06ee2080480801079027c30805469cf48000ca1fa90001403a0e80004023b20004a7fcdb4004608000970330008002080064d08096c802a0831c8700009880300816e2b0005c88034415920002a08010a50016a4800e02a070005e04abbc003c08006a300a11c80300823657000384801208832ff00004880321eda2c00460810007002868800608001512981c480e0081967b0000ec80240800b650028c4818a04746000140a928800101e4458001808006bb18b538808408002ef0f94208062080015d00cb9c850a,
  0x10c7dc00aa08013f316f7d880160800653007b3c80120800347027ee880485ad3080002082706d00037480045e67c40066a6167000a4584fc8004c08035a100c990805c3bb318007029dd9800aa08259e100014c80041766ac00380803af3010ab4801c3309fc001e02f958002678922c0004099864300000c81080800529060174803609dde8003e080109103f68c804008027c504eb048132080529d0035b880807e9f0800640800f47005b80803201a78c0012080eab9000118801c080095f04bcc080140800d790051c8800a7a601c000c0802a83012f84802c08013bb00914c8040080026943ac3480560a7d105000008801e08036e30007c4801042480c0096287ee0003e08ad6c002a0f48500126287884005e08001b102572882ae41e42402fa0801a93000f2880a20351bc009608032d10052d8809408000712e04a08014404e580004,
  0x80bac10012b880781a1998003a0800287080031d00fbf5024203a91001f80800095080016f08ce41001c7880e8001825f6f80008080477d0220e880466f087c009e0faf00000a08000e3a90434806c080ac1b00096c801404c0fc00660800329b0a9a080780c6610001c422148001e08004c1009a2c801e259f80005a0800abd0acfd4805608114490003e082e00802f090302a0800c08004251d5848802a08a2a750000248038080005308003710be2bd006402b41c00c0083071b0000e48080080095f00295480966053b0007205fe640046080b8af0020a0803808008e10162b08004083d86d0003d8801a080115f10403c8016080044927b928801e02a4ec002603c6400102080022d00c68c804831f63c021028d2040084080783500760c8034080164500171c802a080457f01a6b8806c08007793ccbd0802a080610900755480060805a1f01743080680470c000240282f800de08b386d0000bc81c0,
  0x80281f02a898809408008ef43a1c080200800641050800800c123728001c03c9300098080011b080035f044681000a0803b5f0268ec80a80bc61c0014073b44003a080006d080050b0868810020080f79d0041c08120082c293000a00803a411d1400720800125adea288012034f44002a080074b240ff08030080015b013830805ad67a54000e808100003a0838a1f00006c802a026c5800ea0804ee9004134838a0800611002f70824c0803173001f08805c08004552150008006081415500256c80485215e4002a0802fcf003790800a03cf9c002408004cf00f30c800c43b8dc008009197710000148036080efad0001f0801808011c5022300800620f53400360dfdf80010080032908003fd00496900540800e8f1f01408050080085f01e92080d208370db0000c4809625b4f0001817cfe0000a08002ab005484800c082189300024c8060080028d08002bd007ddd41440800acf22538480ce0800269088e508046d07ba400b6,
  0x8eb20000b8080057703f630807e08682870000b4805009ec1401f204177001bc080a88008808000bf08002cf03652900182ad0f800200805b87000698804205116c001205111000280f73e0000613cee400240800dc7001554806c03605400a42eff1c0042323ca800c008012412f19088058080025787c018819408000c509c7d080760800f0b58f6ec806c081c61300057c800c08780950001a4806815337c0030081a46500056c80460809c230003a880b402fd90006c08004b1058818806608002a50198e482ee0823e57000c9080b604f7e40028080098f03987c8024080018502ff94806c09756a900000c80147a32dc00ba0ccb08005408df500018080001d080025943970100308b02e0006496a2a800a206c03c009e08006cd01e988835e080085f01f35c8014080289705b6cc808408003f1006a3c801802a11c007e08138730007c0804e08000e919c874801e,
  0x12c1680002080250700d724804808006cd0449b4804e081692b000aa8804c9348c0007a0e7a7c0028133ddc00323f414800400817b93000108802c063dc0002a08009eb00411480360825a630000808040080024b06c0008020081ec001ce0802077040a148082080110500afe0809e05a1540022080010d9661e0800608013d90fe5ec800e08005d108aed880244c0810003408049b50016688030145a2800209bec88030c0803ffd00b110800c080a0ab001898821c08001c908001fd090ac1000a6bbe84001e220530001a12226c014208003cb00f37880303b4c78000c08003d700abc0804e094d7c003c3ec8440116041300003487ecb8007a08028210f2f24807608007d30503e8801e080024b540ccc804aa6d428001c175b30001e081127f000534817008016bd05c42c80b20809d5b00033080660820b5b000bf4802c21206c00040800edb32079c8002,
  0x80ee7b004740801e08005a70d3be4801eb4c648000c823830006e1e6a1c002a0801d9900d300801c0bb458008a0b133c002008906c70000c4815a0c3cc00240080b31d001140801208063e901e774800808008db004754804608002bd02238080201da9400060024c800072080c655000674804c08001f74275e480ea08153350007b0810a0835eeb00007480340800a57003084809e19c1d801d8081f66d000168805a08005936571ec800e080092b00f958807e0866197000104802222b9a8006204ca9c000a01c860006001cc20001a08000c50221d4801c0dedd4007a0802c5905d940800608d9de3000014813e5dbb58010608142b10003fc807a17b4a8001222ef3400160800191080025900c229002408fef210000608060095ee0002c2161a801e4080016193a5c081c8044fd00252042684002608025b10e614080180c6eb00006042be400be,
  0x8084230012248008080749b00739c802809f39c00aa080136d044cc080c4080102b0b9ec8806e11936c001eb8d1e0003405002800022a602c0006082ece50003588024079ba0000413888800363586d4001e3a44f0002045b2f000124b74b4003405fa540014080134f17be74804e080022301f0a080280ae930002a3cff54004e082bfa900012080320864d69000034806609782f1000010807e080078d012afc8468080534b000d2482d014810c00660860d80012679dcc00160a4f88003c080020b007170803604425c000e032308006028bf38001c045ed000240dcf08000c0870beb0000f0800c080fb8f000cd8805c080033d2dac0080300c1d2000580802cad00843080540817d2f0029288024619e00006603e1b4007a080107b002140816804339001985be7c0016e08011ab0b22348052,
  0x18b404004008000c504b8dc80b00801d75000fbc80460800b571245d8800c0800bc3077e20804a9123a4002233b478022a90ff8c004602c6e8003e080baaf003754801e08003a119b55080040800469011e988002080903700193c8018943744001e0800611017978804c0801d7b104be080200ab3a000482c8c30006a080002b09aa4c80500801edd004024803005a7b40178082bd4d00045c831408025cd00628c80460800af3004788803008a843100007880a20808f69006c9c80020802c93018b9080183917c00028080a85f0010508018080bdbb003240808a087d5c0078080bc8f00828c82341885ec0038084883f0001f480120858c9d000040800603916c00065b6558003a16a46c001808221110000cc8020080069d0988ac80181bf6f400160ff168001463b8c000180806553009a3080d82ee320004e61de3c000639a8b800940c48f0058e,
  0x8007c3131f00809a0801bd11f15a4802608017b9062180801c08004d5004d58801e0808eeb0001a4800c08064930023ac80200803d75000454800a08197e10004e080540211c8015009e65800ba08005cf01f73480180316ec00060e035800180d74a800302dca380024080020908005990146d1000e08053f500e28480340434dc00080809a4f0058dc830008006d30484cc80b808005170de20482fc026a9400046747840050100bac004e218f90001c080728f006d68803e080169f016f1c80040a638c0072086cdb500009080180800293097ec0804416ac3800400a47d8001a08024f700d00c801e08002695e440880be023c94001e08003d7613d708032085ef490002448018391f04003602eb70007264ac54002a0ceac800360836895000094800a08000df08001af038e3900ba09d374003808168ad00010480d21b1f70004608062210137f4828e080015104f09882a2,
  0x3851600060080035f10996080580f57f0000c08000e308002b3080fe9004a3d94e4003608004cd03fbf880105d4ba80026c288bc0042641fd800c408017a5000de080140b420af000008800408005c9007d10800608001f709cfb4803c083779f00075c80561592800126026efc04ae0ef778010e0800175079944801a0800e270b4c8880282d90a80054ba0690003008005ad035f70803203bdbc00640807e71002f9480500800b2d0016e480540c227d9000004802e56e6e0006c08000f12424d880fe0b1fac000c0883a9d00014c80100804c0f005f64803208024bb00cdf0801608002ef005cdc801e01c0f800502ee218008e0809af30011648006bfe8c0009e08516b9000164823ad0841001aa080402b00370c801c03e5ec00080ee71400660a66eff000008800a161a24000c2e5e4c006831e1b4008208004bd3b93e880920802ccf044d348042,
  0x224f800780800d2d04c0788006080060d00478c8042c27ba8002a08015cd0334ac80240802b6902c494802e08001b701d9d080180810a4b0013e080d8567330004402dd78003a08006b994c6a4805c081957900040480640843e400aa2c212000ee0800fa704c98c81ca160c70009c0801639079b288094080194501c1d08026080222b01034c801c11f064002a08003d122d41880720804a8f0134dc800e0803bc3015ae8808407d4b000300808fc9007a9082fe0800f4f006ef4801a08009fd00442080400801c33003060803008031db0081c0802a08ef8c003820e57c002a21f808004209cc7c001608000c50800191015f19001230f51c005c08d1645000014805a0230c8003a59967c009608001a302845880a40867b89000200811e08b44450000248098081f2d700067c802803744c00a80800dd30041f4800e5537480058080257302bcc8801408000c15e4c00805eab98dc0032,
  0x24e6e8006e0811aaf002adc800a494ec8003058c1b8003213de7c00de0adae95000008805a06af4c001e080434f01f118805a0d8c1c00c608004b100ca58841a0800aab6ccf148052a2b490003e08168110021dc80400805cd70096e4803808322f10001848046031e78001e0800067080082902f25d00124c3878001a08795d900002c8040b31ad40014083487100007c801c04ca7c006c0ddd0c0002080033d0db808805e0804b3100054c803c080986f0002f480063c74b80036080063d01e87c8038509d1c01ce1f387000f031e29000ac0986b8003c5a36c0001a08021c101106c806608fd4ff00004080460804cfd0007a4800c085192f0000fc802c01a00c002a4dac1000540819dff0005f8802808bbd80114080027736e610808408000df020e08811a0800de50010748036080356f02a078828208027e3059ed4804497ea5401420927480008,
  0x801a6b06155c81180800e1d00332481d408003f100db24803208306850000c8800a0800281018b64804a0808341000470801e08006c5174754800408001fd00d5b4802c52c8340066244568001022c8d80018069b28001a08d0f8b000014803c0800db70075bc80122a510800060573c4004610ca100086085f55700007c800c0802f4b06bfe4801e7d34d00090054e3000460836905000084809e08001af089948802a02c58401a29a4c7000bc080260f01817883be080011508003470227c501e0080050b0053048002080f2db000488800c0801b2f067400802e08001c908002f900bcf5000c091f33900003c800c85200c0038080b50100016c80183045ac00460800313034d88800203cd3c0036096d28003c04db60003622e3bc0048080017b08001a3016acd003a0945300026080146f02aea4801608003fb1200a8809207e09400e2080a52b005a908090155af000ea08000bf0d7844805a,
  0x225d8000c08113cf00015080741717d8004201d7bc00040805045004d3480aa08550510000b8847808002e30070c8809c059d60007e0b103c002408006a303eea480440818df10002cc8006080041b0fe3c8806408005cf008d0080082c2610001c0804f630007f880660800061080006b368ba50026170f2001082842f0001c08004b100cd38805092283800b4060910004e02482400220439b00060080005908002650b7ed1000c937ea8001a080085f31a8648016080024b06aab880504de3d8012a14ffc400fc080353b005c9480b4021d2c02160808d9b00121882f40801ebb1659908008080374f0269c0801e0da48c002a081a23d00145080402ca870000808048470003e080060800a5700286c80bad976200054ab7ee8003438be90005008007bb024a90800a0808c1d00210c804e0800b93001740803c5c28d8000211e3c4002a051230001e,
  0x1603bc002031928c003c2213840016080015d080017b0c8419001a080094d28688c80100800d1f0030cc80380f3034000c081f0e7000b8480160544e00042081a101001c5c803002b704003c0a06d5b00000c80aa08027e3001370800a08013d5062c94800e024500001e05b724006035d3d40036100002fc9a6e8800c0801d4103f68080120801b7f005dbc802e03f300003207154c00480806ca9000fdc800c080043f00911c8024092c6c001608009432c8080802c03b81800c63ae1dc012002452c06420a26680030091938700002880220804fa900c0fc80601686cc001e3fdf6800261013440024d84094004e08035c304d498802a01e904003608330850000688010256de800428a0174002a038490002a0801b9d00b99480120800ddb014388806608030e5001f14807208f4c7f00001880322000007668ca4802208012b90a0080806c,
  0x8aef40004286aa5c0042340ff8001e0800ffd00ede48044085a6d300007c801e294db80106080753b00099c811a0859c802fa0802d1f01a82c8042080000d5ffa0080120806fbb000f54800e08046d5002fc0806c3315f80144db166002f409c42801cc080004fac0260806208002a10d4b6c80428898880046991d0400386caa0c000a02fe68005a0801fa50015cc802c080036d125aa4800a0502c80026190b5c000c68bf9c000608003710b7bd88018143c980004481740000e0800dd5001b2c804e063f8800c6080357b0021f480040498e4003802a62c000a0800ae5001e908054080275501e3d8802008005d50128488094088a137000060807a080112d0e4734800607d1e000820a2e04003c27c75c00c2118420010e17e8c4004608036b900181880b0080082700255880e8080010f080012505ab59050a0800d690022bc8114,
  0x8059bd0003408180080175d0073408070081834300282081c808004bd004650801408bad8005408133bb001700800629ebf4001e422ea8007c2d66c0004a0cf49401c60eb56000600800a6100d860803e0801639026a5c8016081f7b70003a880060818af3000114802a0800b290070f880502c5d0800040800acf02db70803c0800209077e38802c1878a000604391e000c608000f106bcb4805808035d5057fe4806e026b8804c8043b5800121fb464000c532b740094075dd400060805f4700382880600834be50000d880180813db3003ca880180805ddd004db8801e08032590005f480a20893ec5000108809e68893c002e405810008408000292334a8802c08001c1370a90800a059724000622c3b00012b2b9b400fc3fd4dc008c080230902114c805e4103a00018167c70000e2dd5f4000c4b5b4c002208009e30094c8803c,
  0x8080cb0018d880729b42640012083145d00036084e8082d2db0001d080100804025000e70807e7803fc002c08019310090bc801c0851737000084801a034b10004c0936c55000018808c03a180000608001eb009074807221fe50007e5a28dc000a0b65800062979da4004203a74800120800283019dec801c080260b000d5c807a080006d080017f0464a90016cc314400aa08006fd0b6548808a1ee99c001008002d7333fe4801e0803c01012c48801808001eb75df08805648d79c000c35f23c003c2b1f74002201da48000e082e5650000bc801e08062830204d08028080003b60e2208092083249d00092c809008029e30335b481241132bc008c080abc100017c804608003fd014550803008001df00b250819207865401880f2b6c000a0819a0b0002b8803cc378900044449878001608000df012a8c80481b28a4002c1320c400422bec7001f8,
  0x26550001a08002e70177ec800a08002ab08004cd0114a9003c08003cb082ad080721472ac000c080127325554c8074449a940048b11fc4001c0c7d1c001208023a7000c6080780801f7b012150800e080276d005c14801c0754a40044080013300cbbc800a0874c710000c080b40f3b58008c02fb4003cc08037c90025a880480bc9980034678f300096114a8c001e0c1068000807eae8000608000fb1277fc80a009347df00000c806808005651d1304809c0800bb7003b3c802802118c000208004690fd750801c4d6268000c126240005a080684b000294804408004630c811480040800b0301209c802a0801a230113e8801834b2880014534a10002208054e9000504803c0a99e6100000c806c081de1300012c80da043388002a01ed34002208022750d5c90808c0801565006178802803a4e8003c0801ca50674708044080397900072880ba11d1dc0016,
  0x4ee0bc03d608005bf7e32108024080ae61001998803c19779000860808885002cd48048081d8bd000e5480ea0801f991584408006970754001eb9dd58001002c448003ec0301c0010432c0c0072072be8000c01c8c0001a8647b400ca08019b50055988032082218f0001c481a25dc69001565f046c01be14c52801f608168cb0003fc80720212e8000e08007bb003b2c8088db7584001e08005810048f08036ceb17c003c5638a4002a1236a80080083d1a700008880ba080043f4c5f7480180800ac1015454803c08204670008ec802404a7dc000405016c009808001b7080038f034a6d0058248cc400360800d3f0e9b80803206131c000c438cd40012080002f10c060807e2138e4018c0aba64015c080093501357c801208008ef00875080fc03477801480800191080020901df89015e0a434400b41a622400ca,
  0x2156c00580249fc010a0c89c00018080031d019130802e0800a930032f480064596a800780303a80018036438006e0b85dc00460800b2d00156080026e4bb4001c4e093c000e0800fa7024ed880102883d8003c059a30001801e60000b608070c3000484800a058f8000a8080031318927080120800c7706237c81520257080114081b38900134081a4080158f1cd1c881f09951d800260899c6500004c802a81fc6800120789f400182921b4001c08008590147e48026787360000608230a70000a480961ce65800100800035141f18804808298df0008288038080013300f788800a05d894003c080c301009c3c801e1e0d800014081b089001be880ae76222400a6080166d0084f08072080019103d68c80a255e19800b00801147007288804e0800b990036948042080050b03f608804008002e716f3f88050080a8550001888066,
  0x135228003c175650000c028488005c0802b1303f940801604f20c0068080017b00b924802208104a100198080420800f250012cc80d21900f8020a080141b0050dc804847487c027caafe440032475d78002208039a1008ba4805603a20800240801aff0c2e608036080124700bdac8048318134005a022010001e0800f4f00143c827a080143b001140807e080b3e10002948008086a055000034801e08004a3003de8800415f3f0001a2b6a6c0040582d8c0032ce9888000c080b0470007408054475868006a20a18c01ca0801733014cb08034085cdad0001c88050080f99d0001588040080175d1b9eb8807a080817d0045c4808a19ade00070080009d080010102c4c101f47c2bf80018206e28001c0800fd100141080780800f0701e300806e0802b5500b22481ec0b740400581b020400080806d930053fc80b804c8e400600cecac002c,
  0x1e23000fc03fe78001c100000d883ce08008082efcf0002908022092a159000024801e0804c8d00165080a808000072b11008080080048b16a000800c0800fa10300e88052080035528f224827c080090700360c81ec080011b08004a902bb9d022a8420e0001002b20000121e423c0020080025f006eb480040800517133254804a0801475008f00804008b980000c224fb8000e0800923005e3c80460805fe300aec080e608034d3089e24801029198400140856c0b0000a480061a31a0001e08016cf054cf48040080230903464480140b915c000608021f1002d50809637b8740084b524fc042c09b26c01b60804e350266a8805e05528400480803d7b05af5480060806b9501a9a0807808073c900c210800e0809e3b00083c802220b590000e080194500697c8034080c8a1001134804423cd5c0016029448003008000c703b778801408263f30000b0805801b120023008000430800095b8bdc1001c,
  0x80074f0156e4809808011a100c7cc803c0800f310cb644806a080da7d004b60802a07f5e400121baed8000c0a2f30042608002ab01e114820002783c00300a50ec000a12a5300020057fb000a003d6500062020c540010058224005008b21d700001c800a080055104a748804a01aa74002808010bb03dcbc800608e549500001880380841615000368810c3cf480008c03c998000a41609400442f3564005810000496b229c805c4f1104001208003f5003f4080340f44e80002080017b0800335019265007e0801241004ef880540800fe9142bd0802e1eaecc00ea08063f5002a00808c555038035808000712097d880602743c801a008016f9006d888018080364f00542880420801bbf0051f4802808001750d4c4c800e08007450104f8804c08002ab0800305018d8100980468b0003a0801ad70d7424802a0801df50131e88026080e77f0059ec8016649d700080,
  0x806a8d00040480cc06c5a401c80808fb70038d4805206efa0002a081b88300009c800809b5395000014800408012d100a0d48024080b82d000564804e47b7d000020800fad0a6964803608000c1080051703622100942864b800088f7f28001c080033701c950807a08006493b42b4801601b63000080801f67017fc080960804c330083cc803a08015cd005d6080c008080650001e0823408000d3113d1880ea01dd2400a203c1e000260801edd00b00c800c0800e8f0f25e48004042f24008a08016cf029160802008065a1000c20800402cdd8002c0801fe7014800802891e2d00050d6253000121d6adc01a40800c7300dafc8318108d04000a08007cd05bb60804802001000380806ae7000320801c02b7e802481412780060029ae8000602e08400288a92940018c1d994002008000e312e864805415d8ac00229c5e20001a0806be10003a48088,
  0x6d614c004a08005ad02d6b08088066d200096b322240060233f34006802f63c001008001df0d61648012402d20000c080026907861880260213d4002e080085d030ba0805a0803f4100096c80300432fc002003e2940090081b9050005ec8046084aee700006080320800a9f0ae64480340800c07112e0c80b60423980082746c9400560a1d963000008814419c79000d8080856d01354082b208014b7125ecc81b4080401b02a2ac80424bab9000440823780006060eec0040177cfc00727ed368001e08284b90000fc8006080045d008a30807808000b3014ac0800e080009d04d6748048022acc007808392ff00007c801c0409bc002a08000a3040a5880240803029001770801e080495504806c803e080170f001da88064058590002a5562b400e605257002e27da1840196080268f08cac0801a080020b01c98480580c093c0038,
  0x8984fd000054816a08006f100b120801e080399503a3fc80220800359011ca080a40b4248002a02e6cc001808051c100244c80b40a909400340383c400ea049d1000420800095368544803c08154d900012c802a4fdca000240b0e38006803bbd800600801393146cc8800a0805ad301866c803c10ccbc00960800449003ff080180a8c60065c0800199103d08807208088430002fc804ca283ac00180800a9357d41c80180800e0945084c801402cfb4001e07ed7800160800d2d1636a4803c083c92300030c800208006474a21c0800a0840b9d000054801ec8a1500012080285d00fc6c80320804e95001fb8801c08019cf000930800e0804dc0082081770d0003908032094c27f00002c8024082b0f100079c804c08009ad0f16148072081be8f0000a880a41b36a0003c0206a800c6080049d19885484500806f11002cbc8036387dd000161d4354007a08005cb003eb08016,
  0x809d1500028881e6024f0c00260801c19001e80804e08f5ac0016050c280006496fbc0014022c3400409ecbec001a04f63000d23d2be400e80800551005b2c82840872f6700004480066cd388003008166370018988004080006b17d1e0802608043c7007c9c801c080ae4900822c802c08125e70000d4802808f5b01000024803c0b097c000c080019108001c90d097500800802a890215a481b408004ff0046a48002080327505b298823e08009fd004d6480320804e670143d880900800a3d005f388028023b98001408002950c86c0807e0b026c0028080115900129c807e0abc48018608039fb00279c804e08035bf024b708050aad0d0000aa8fb94004258c608005a0817879000114800eb4fc680022081aa55002034803e0800259087d2880400806109017b6881040801517002900815a080079d10515c800606324000900823bd50001208074ca6a980096080028342769c80ac,
  0xa4380002808000950c5490801e166b9c002c08bcc400a6081885f000a5080200800be10a3bd0814808002c502d780837808005d500edf080c0080004908004a90847b1001e9d47fc00440802b3d0b0bac800c080348b01679c802a080a80b0044e08006602bb4000608019b5001c588030acef28000c08007550e2ed08030167db0006a4a6754000208001079bd90880a2080377f000d5480e808007eb1ae67480960808df5000dc8818608005ab1bc33c805a0800b8d8384888050af6ee8007219d18c0136083d579000138814c080028d013d3080d201fc0c0030080743f00ad6c802a08073bd0096c8800a080003b151ecc81b0080006703a6d480120f8520002a0362dc00a21549680080080b215005588800a08003fb48288c8002080065b006290807c08004090e0058801801b768005c2017d000600270b000360375bc005a080198100b6f0801803b000007e3bfb6c02b6,
  0x2dfb4004e35245800560a0264003608061930004f080160860ff70000b48002023380000c092168001008009071f0158805a05472c002a080668b000240803208001255da7548028080089f02828480660800de50087c0800e081c79f00025c80044695b4008c1926f4008208001cd0800277012781024c0833bdb0007f880a40801d2100c6e0810808007bb0068f0816008032f907a0d0804e08151750008dc800c23d084000208047c30124e8801208423af000064801cc19e6c00020801fa500c6e880963e3104004e08007371605108064711a9800c20e1ac401729bf1c00050080a09d0013a0826274ffc400de03d6e0001408000b508002dd014be9001e1718cc00940aa69d300000c80240800a9762ba7c80060800035043140802408003ad006c4880020a2f8c004e461518003c08052c90015e08054080136900b4e880461dea1c000607332000180be1700038,
  0x284674005e08016450af728801e01ef5400481651a4000eb3e0a00022404964003c08023e300225c8008b9d82c001e091988004e0800fa3000e8c81cc080450501b984819e08003f10bf26881d408003713701408032080068511a97c802a3ac498005a0805d9500052c802a08006fb0f698081180801b6b0010b08072c4bb94007e080006508000c51c97d100500800b2900143080049aa838002c08000ef00fbf080fc1ac338001e8eeafc00cc2ddf1c00061874f8006c08206fb0016c0801c29b878000e01a17c00040800abd01920c8036080006d08002c50ef5c900080bd62800840801e6d0053e0801e84206c002a08001cd1016908060037af0006601c4cc00342b995c0008b749b40046080061707b9c0802608219f10006a48036072368008a082b6df00037c80700798fc004a082736b00008083cc0e012801b00805a4d00f7788292,
  0x25527800d00800239006fa88056080161500bd648024080dbf7001184804c080023b08004e100adad0020081eee30002b4802a08009490f08d8802817ea28001208003058d153c806c02745c0050080961f00330480700802fa5014c4c804808b944001a0801d75004538816213447c00d003f7d4001208000a301f590802008024f50023b0802e08041ef02f9c4803c15cfb400540800b8d0764f480f8099fecb00001483ae2566e800340800011941400807e4ad60c000266070000240a6bd11000008802e4ebae4000608009230d37708032261b8c003414934c011051bd7400d60773e8002c06eae000780807e05004070801008000ef0216308098026de000ee01a094000605125800960800b4726808c800608002419d0800800808e13fb000070805e08008c302229c801e0e5bd8003808000470cafe88066094bec00160435f00062034ef400e4,
  0x8004a9007148803c50000029027f2c0640800e3b13684880780d2bb800120800557143e14801a080183b000df08006123b6c001e05f618005a08001b7043b34805217e7d0004208133c003c3ff594002c04b73401b60c161000040801613116ad8801a0928c4001c114024014a0844d4d0000d8815808feba9000058801c810420001825f0b0031403b668004c3e817000320da1a400160800d032fd5a0808c17d1a8001e0dff0c001e0800bfb112c9080ee4b107400c256c8f000160800eb90013bc80060b62380008080e2fd000908808203e8740042080c989007f2080060842d8500003c805c0bd29c00060801349004310802808000f14613408002080ece90001cc805e0800b11007c80800e1d71b4004008145030002dc84020837c4b00006081d0d516c0002804bbd0006208000a323f294805a267ed80018,
  0x5af5b8000c1bf8a000bc6b58b8002a3bf27c003016603c0066080002935fb88800c0800239080037700e7b10028237240001e18776400a808001c103cdd483cc4eeed401aa0897c3f000018801e02771400062c688000b028e6a000122b10cc000c08308f300094c80220811f590013208014080152932466880300c07a800960b7e84014208003b9134b9880541563c0001403ef1800060800a8b454dbc80a01d0f7c0032080028722fdc880a8081d04d000148809478807000680800ce30017e080588807d000980800089080009d0315410004dceb8800b4027bd0007e0929f4009c08006d318368480a408002c51104bc810c0376bc004e082cfd10001e08014100002f080003da46d9902620800067031254803c85418400442abc6c002a080058122b0a0800c080067908006bb0031b9001e069a540006081c919000b808054080474b0008c88030,
  0x1cbd38001e5f81ac005c02c8f400dc083d3c00ec080263b0059ec800c080085103781c803430ce94005a064110015e08038e10026b480f092e3cc007c0586bc0050080032b043c3c800408153e5000bac805cdba91c004c0815a1f0003fc80180b28fc00aa0838189000080810c036318000c0800fe90fced0808605626c000608018eb0530d8804008031b101ac5880c01a1af8011c6df00000f4078a38001803d1b8001e0803ae10012b48080052e7c003a0801d950c0a9882000800e1d003f98802a058dd4001208011a7006a4080700800f95001f208230082c7a100008081980b7f70004004a19000140804be50092f8803a0272c4001a0806b2300860080101193a000182d3e10005c08036af025b98807282ddc40022080011b093f908006168c540006024018008a0805c8900039c805614b6880220,
  0x1ddc9c000201b7000070082b307000120804a080224f0b087c80d20802ccb0005a882be08018a70017fc80f408013bb001f448096b00ef800240ccab0001e08001df33ffcc808c080279d0005b4823408656c008a0801aad0130c0800a065a8400502d45a4006c08008e9002bac801608063430061c8802a07fbe40012083888b000330804408000b32af7888052338d8400120807151000b40802a1a83a4004808023830028d4808c0bd5d610000048040068db40006b0ff580062080908b00025c8030117efc00580813ae3000fe48050080085d00271480ca18d8f000082e60a002080800d8b2f5b9081101a65d0002208001f3d4c8a48036080021d55ca40805408003d7012b5880268c41b4001604b4e000141ae3a8000a08001c901c2cc80560845a2b000098805408001af02371081a4081c89100144881de0ac38c000e0a93f00012080b43d001dd48082,
  0x8039a100a020803c080cd510009188018080018d0119888018080015b03b748800849ee18000a08001af03d02c801e08004ff00d18880a409ce20003008012790013c08046446ebc004208002a508006a3005d31001803858000480801fbb00f3f080560800ce300e52480d6080406d00037880d2080139d0011dc802c08004bd005e84800c1d8b3400d208047a5013ba080480f57b0002a0824fc001cae8afc0030080050b45234c8054081821500084c80300e3064006c08006cd009f24844601ca3800120800347092ec480660a1408003a2d76a4000808012c13d93fc80040800d690033e4804a080038b0661d881440940b2100002081c8081d9cb00133080dc480b280006080215f0085bc801e0835071000150801408001f308004a30077f9000a9bc304004e080259f0011888014512830001c1ac0e8000e0804205000d64806a022b7800080801337000e18804c1c86000050087f5a9000020802e,
  0x800cc70437b4804208018d100a6788006067e1c003c080421900080c80640ac4f400365b0d70001802f4600018080177b00ad10806e2213a4002808017e1018b04801e080010d080035b06ac39009e080013d03500c809a0803c1f0665b880a8706c68002608000e50102ac809a08000470425288044080159101fac080fa03d6ec02940806a750004bc8300080016708006fb00b78500080809e8f00046c80180800b1b1007a48030080042d01ca0c803c080e8a50001f4802a29e1f800300802b8d003728800a0802a6d00f744801240f7a0004a080068300500c80a66fec40002a0804a39000a8c8048be2144002008001e7041a04805e2b1d6000ec09ef0c10000088150080032b0106a88034080232900540080b40cc5b801041ebd7000240800259032228804808009fd0086d8807c0812b11000fc0801e06a074001208000a708000e31f36210084033a080086080715d000584819e0802905013b7083481955800070,
  0x15aa8400d008018c712371480380838c9500029c8024081631b0004fc804655d6d0002401a0b8005008127a9001748800a080006b036bdc803c0801bd10402cc803c080002b15aaf4803c0803c970005dc80080801e0b04db9c801e0800d0100d040800a4759a4005608333df00010080cc08089270023d8808823c1780168075e28018c01bb7001a6080076d05807c802a08031c7000530807e0801f0f009c2c80280802a25001374804a08000ef080020b0362f1002408014330070a880dc02ab7001d608001e7012a34808a0605f00016080026b1a0a54800e020f48005e08000a7103d4c80240a8054000e08009a90462688004080d369000240803803c890007c0800827105828809808003ad08005170080d9001c08010af178470805608064db004c4c8222144700003a0836e2d00015c8096080c1370051608030080127d000f0080180ce970007216278c0054028524000c08318dd000084808c0bddde30000048144,
  0x22ac400684da17c000a080138b01896080240262c8004eda0d9c001a080050300347881c201a56c002e0801a2d0e4048802a026dfc000c37e57c00b40802ccb0017f4801a08094e700abe0808282f80c007207993800aa262a2c00e4080815900b0bc8012ab7e08000a080061100461480140803f0b00404c8016154dd002300232f001b60803e4100071c82ac08268cd000074806008009c7088aa4800a8fc89800260677e4002808014bd025eb4803e08000c70611c08016080094f00e3648020080b9a1001814801c3940bc0006a29b70005040a4b00034067728005408c5135000060809c083afb500025880620800107080015d01298d008e080035933ee3880140800119628ae080780a40b0001608024cd00231c8030080078b08a80480d2080039709948080c00b3a00019a0801de10030f482d608002bd03f1a0800a0a16ac004284d518019a,
  0x8001010885cc802644832800180800371022ca880469badec001e9b5680004e08016e12c17bc803c0801faf00899480cc92e7c402ba8c462000100818d9d0015c08036080144d0023ac803808009a30111dc806621117800e82e5708010e1d2a1c00b0082b0330000d480840800449257eac81a20801aff0d8300802a23dcb400188d9624001e15b7c0001ab1d58c0004076dc400240debac00260803b89014a7080840375c8002a0800b898d466480060b07a6b000008800c03f9d000d22e2d0400820800407aac328802a48f0b40050082f8bd000a0480161328e80008752c78001602739c000808a99eb00004480a8076b74014208eaafd000018816a08b0f0b00003480945ddf4401d61ec8e001b681446c000a07b660004aaa759c00060807c69000640802a0231440028344a84006c,
  0x80357d02083480104598dc00060f60180020cea188001c0800925471300802a08001e70800251008ab500ce08128d700065080c018f29001240805bb1009b8881a0082145100009880780800a810efdc88018532658002e0811359000f248006080015b051d8080061a2e6c00322f0530001e58889c007020486400980c8069b0000048022080014b0800337015d810078082c67100099080c808048790007008048080009d02035082da5c91e400540805e7302c2448006041118005c0236f00034019e1800420803841038004802c0800313128dac80fa08a957300001880a40808a2300cdd08268020a0000740663c800348b347000380801bd1001840804c08000e9080038b03f6a900060802d7101b8dc8062080181305e4a8800c08030d101aa40803c0794c8000c069d10005a04247c019c080cdd9002d6c80e001e1dc007e0805b49001c88806a0a74540020081013b000b0c8058,
  0x81a7010003b8814e01afdc01340863ec900017c8022080fd0007e030084000209f7ebd000010802a6df5d40018080406d00121c80ba0802e5b000638800a02a38401ee028498028c080043f0af230801408017272a2f3880280801867000d9880360a614c00120f99a8005004d0d80012080422f0006f48030,
]

theorem S0 : RSFrame.seg 52999818000000 52999818997136 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000005551000400445410550004550400011451540155440410510100014454110450014510411514510510411445455105511054555414411514551551455515545555514554554555555555555555555555514515550455554555554515555115515555555555554555555555555554455555555551555555555551554514555555554555455555555555555554555554555514515455555555515555555551515554555455555555551554555555555555155515555550555555515515511555554555454555555555554554554555554555555515555555550555555541515555555555154555554555515555555515515555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999817991808 0x0 D0 8545 = true := by decide +kernel

theorem F : RSFrame.finOK 52999818000000 52999819000000 52999818997136 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000005551000400445410550004550400011451540155440410510100014454110450014510411514510510411445455105511054555414411514551551455515545555514554554555555555555555555555514515550455554555554515555115515555555555554555555555555554455555555551555555555551554514555555554555455555555555555554555554555514515455555555515555555551515554555455555555551554555555555555155515555550555555515515511555554555454555555555554554554555554555555515555555550555555541515555555555154555554555515555555515515555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999818 * 1000000 ≤ n → n < 52999819 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999818000000 52999817991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999818 <= b) (hhi : b < 52999819) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999818 52999819 RSData.cov b hb hlo hhi
