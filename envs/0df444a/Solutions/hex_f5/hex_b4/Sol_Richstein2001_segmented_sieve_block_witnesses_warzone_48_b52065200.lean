-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065200
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:38:25.45488+00:00
-- url     : https://prove2.me/submissions/598028de-f2f5-4e48-8ba5-380070a5cbfb

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065200. Every even n in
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
  0x492fc0018084ccaf00005480540800c5b05b1dc800208006b9165fe880100800463580cc8804e1af2bc001a1b7f1800120826a790000c48046080085f0159d8800c08036d10334e080620801feb029204801008004c700a314807a08002a12957988058080349d01cc0881800802b4b02cef8812e03d844001e0800209160100806c082bc8002e08000c7021ccc83180a6eb40026587dd0031605ec8c002a08294110002d080800d1cf00028087d2eb000180807408036b9000458802408017631757f0804808099ad004640801e09737c0052121320003c0ec1d800e41cde200008080026909943080225680bc0006080008b4d81408020080733d002200803a081943b00012c800808005db015074800c0800449153664800a08107e70000f0803c150a68000ed0ec2c0012d492a8012416d0d000140810337000ad880ae3d550c001808074e700092c804e5e9c001604,
  0x808e7f0002d4803a080033d2d2058805a080007108001cf1237d500020825253000d008016035dfc00382784a4000a080020b00a5f08008081e0cb000940800c080d4e300089880400d8ac800aa05d83c00b804782c00c20825e41000560801c0804541003b8880121658ac00560e2a78003a080014b020694854601e0480368a3c0b80042028d0c0022080a59700084080440801d23004738804e0843ed3000154800a09b988003c08000ad75a8f0800e080a7d100019480123828b0000c04cdf8008a082f1f50000748006080a28b00cc988036080135d03bf8c800a4d8bd800780872769000198804e080163900cd8c805a0802be700142880260800be902b66c804208023350610d8802208373330000cc8032080184d00af60801008001c1080033b01adc1001e080006d08004b102451d00600d5b4c00080802881034fcc8018022244002a223f9001b69b6c2c01f208001af030f208064080101f0a3f988072,
  0x8010af000ed4804e081cc5b000410802a082a6cd00011c80580800f670857dc80d4c8a6d4008a08046e500131080120801565001ebc800604c8400040b75c4000180867d71000090803008235c70000f0800c038e3800840804c8d00033080260801807001f9486d884ecec000a098400003c139f6800aa1030f40006941858001ec14d14002208006a1178698802408000952266e080300c9f0000de0816eaf001914800e4f9e28001c2c2a10005a080038b036834803c080157f000ad4801e190ff800420801a050031d48020080016104bdac81363d93980062025c04000a080024b0c9780805008001df10b3e080220810645000ffc8024811ac4001e081d059000d68802a0a6194000c5d756c00380cbfbc00840817f400d00800a7f005ed4860e0aadc800540e14d00016080494500252c8030080eb3f000c84804203d440004a,
  0x80028db1b308800c09374f100001080580807853005100806e0b87ec010605d9d8053628f814001e09c830002a08022e50020bc801e0802d4d0468208036b0d3dc007e080bef9000488803c081e61f0005008018080015b01c1f0802408003d100cf08804008002bd72b0b8804208002390132cc80020b5880006c08000a308000a70201e9001c08003357e40b0800e01f814001211f3500016080043f0518dc800840f4fc0046953d7800960d1b14000208c5e25000068801c16bc00001ec853d4000201a6c0005208032150017dc80a4619de40130d2c5c4005a08002590c99c080d4345c68028e1b80cc007e04910002d00fd5a0004c080f2090066a8808c4f8350020a0801a35001c4c8016144f300012080e2ff0006e4800c0809de7005e44804e0800c91001f38807e0800c9d00141c80241381bc0006a2eb08003008210eb000798800e,
  0x21e73c009208006d303c1b8800a080281b00b874800c88989c0056080132d0bcf50805e41b854001a80330000220800d3d1c290c800c01fd94007e08000e907c128801408008c3002080800a6cadf4004a235658002e08053fb000f3c80120802719016308800c080153d0288c080d20495840030080273700186c80180ca59c004861b8c400120800eb9001c688096093849300000c80ce0808d290001f0801e08003d176bc1480100805701002e748042080a939000870808008a564700007081cc080170f01315882be143b7402be04986000780b3d9000a80203a0004821957000022ba68400060800137123f40805a08b2abf000014800408023a7000fcc803211ed200064089ea0b000018806808006856178d880060802c7700103480cc0800a990a489c8054cd501c00640800ce5005db480060800265082548801a08006830a48b4807208077cf0019708028035400011c,
  0x30844007627da580066080a1a5000504808a1fe70800a80801d89003288800e09b3cc007e6ac31002a41642f803000800095080069d01d11902881e55c8000c03d9e0000676343400ce069d180006080510b01034c801e08002b300cfd0801808019cf000bc0806c08004cd227738800c0804b770010f08018d06ca00088022110000808b4833000080800605bf3c000a080062b1019a08084080b819001c98806202c3b4006679ffb8001e0f6b6c00960801a7b0ccce0801c08004fd021c188002bb6c64003a08007cd231930803208753d10000a480066b3240005e03d56c0038c2401c007c08050530024fc801403c1ac00be08069b3001ff8808c0805d050016a080ae0325f4012008077f900116c800c124ebc03ae0827d4f00077081e608129470004c481d808015c5132cb4803002dbf4000e51a4f8013208001a50690148004,
  0x804e350002d480d22e44e8030c1cf40000300803e57002a20806008029110017e080460218dc0032bfe270000c0f9f380028025878003608005bf0035048054784974001e08008f9022fc880ae084f45100018c8066084637b000270801e0800b6f00162c801401e0d4001c080022303b4cc803809d16c00a228dd40001c0800b2d157c98801e0805c05002124802008dc579000014827657062002940c01e801b03946b8005208497170001bc8090bb848c001a080064d749de0802808018a701eb10804408001c11604f88028080fe630046088006899dfc004208010c10573d8806003cd98000ea1ad5400280c2a84004e080bd1d00702080300800d2d008ac080480802033002bb0803c08ee87f000018807a73ddac00ba080650b0009b08004080060db896c8800608024790344f4800208001c908002e3028c19000a080130d004c5c8006091728001e0800ed509972c802c,
  0x1c41f4002a08022bd1284508058080016f75e6a080cc36ec58003e0211cc027c01c174006c08048550015ac802808000e50699cc802475645c00121274400020080125303c5808030208420001275e5f400040334d4005408e14c00860f2ec002f4080130d000ea883ba0b9c59300000480165c1168001408003fd024250806441e75800060803e77001af4802a0b54b80026706cb4007608000c10ff63080240817d2f0009788108029d18030c17ba40001a5bef7c001c08001a3080028303f5f50030081244f00102c8086080b5ff006358803a4430940048066b64005608003970048588030080fb0f004ca8809a08006b93878948026090f20b000028805e9484a4001801e09c001404c10c00883679a4013e08002d70b9568813408012bf000d7080760800fad000ffc803235d800004208779c01d2100ab8000e,
  0x71617000a60814add000804805c080b6db0006a4805e08036e300a6b0806c0807d3b0004f880f84a4d1802a0024398002a2f09840004080d17700018c805003f2a40070029964002a080c1490027188030636f78001208000a316f1dc8002080189d00ae108018080127d11de80805a080827b009d3c82c4020aec01b014d4ac00ae021428001009d4580006080059904446c804e16b6c0002a08000bf01cdf4803e08008ef003a90802e08004d5114684802a08001a3046140800203b17c00f00800067094fc48034098ed4900000c803808012b5004c54802808017f500bff4804a0822b710001608010080002b1fba808026cacad4002426f7940046080086973cce0805608011a7000e7480640463d401ce08000e308001d301959104a401f33800441aa080000a13f64400144f306400660801ec1021ef8801c634440000e047264003409317fb00000c802c,
  0x800eef00221c80301fdd5c00163b0d180018080008308000df096469010e080153d0066cc809002d96c0056062d1000cc02784801fc44304000023fec3c002a1234a8003a0b68ec002a0cc5a0001e080016706e3dc8008080d7b100171480960802cff0076188016080b5e700b2bc813406d07c006ad92fc001aa91e414033c1785e40006058d2800020839b2900008c803c08000430872bc804e080332b00251080a20907f33000014804676110000629432c400463c16b0005a081565b000dec801474cef4001e7f545800180813027000148806a444fb40078081f7ff0001748236081399f0005f8800a71dd440024086a2400e608007c31574308004080020900cb88800808018430046d8800c0845e51000160802408844ff00002883820801f850053dc80fe080040f01d0688034080ca250032d0803208486dd00031c801008006c521b1b4803e,
  0x3ddc4001208009f51e5bb08078024b4000864d4254001c080085d04860c800805b0dc001608004cd016bc0805009826000c008017bf0ba020804608023e30e12dc801e27bb38000208012cd01e8748040078c0c011c080045d01392482e2204068049c08001b708003730196e1000c0b7be80060080031d01f00880060f1f7400505cc644005860d89c001e0802113000b10803e0c6225700000480181d370400160812c95002aa8803608003a986c394805406e2a4006661af58000e08008a503ea7c80dc080af27000144800e8a0a18005408007d3003260800c0504080240035c7800a204948c000a080760f003630803208079af0096bc804c19875c012e357fc8049c08009490aeba0804a117e44005408028670021dc801e0818d31001a48802208029110303fc800c080333500423c80300808cc50026c48012080c0d9001158803c0801997005730800e,
  0x800025080003518ac69002c0800acf0023c0803a0817a010007a480500800c0b002e0c811e0804633001f5082e4080431f0054b8809abde4fc001a880c40005208000a70f6324800209faa8001c080003d23b4a08062080c4c90018f4801e0800b1556d86082fe61764c009208000c508000f10134c1009408001012ffef8800c08005931d26808078080aac500d4d0803e0800059080026902aa8500068f6bd8011401d2600058080ad6500033080080515e0005870ce90000e080128f00d364801c080ed5b002f1c803c0ac56c0014473bb400460815e3b0000f080cc0801fbb0f5ad880300c3e58005608bcef700001c802e08dbc2f00003080060801aab0ef75480cc2b191c00680802a9700fd2481a8080005902cc4c82f408006a300660c827c028dc4009202ad28001213cc3c002808001670104348020043634000c0806253009554803cd33a8400060d2f6800600c6a2800a80d5e48003a,
  0x803c8903a35480c0080141b08434481ba0803af302a048811408002dd01aa90801e0803a5b02682c80480805ddd000d4480ec08000b50369a481960801c2700120080e4647fb8005c080035b045c80805a0450bc00188378e4006a081ecf700031880080801945042e08801c08020e3001680800e593f5c01de30ea7801a40800e7d036ae08156080273507752c80380800a6f00463c800c04e3d4001006e634006e08016f700eb10822601c7c400e60a9f58000c08000294b14008036181d2c005e099355300001880240801f97034dd08030256830000806a720003cb8bc08005e066024003205a778009a07683c003c18083401760801dd700395080e415858801ec0fef30009602b48c001608015c100523880180839fc500010880661eaadc00cc08009fd0022d480380800a670015a480344e2ff4003008000ad4e04bc802608b8e00124,
  0x8000c508000df12f74d001261b8f800120800d55005adc803c2151740054082144003a0860d55000030800c08032ad006fa880c80ba32800640801319001080801a0d159c003c080017b055a8c800a90e340009001aee0008c2a2ae8004c0800c7710bb708026080658f000634800c1ed1ec02be087f759000170801c080276b023d48800c0800ffd002640800608000614ddf9c8042080011505d330800608036e900164480300800727056f34805008113510006ac8330068b0402b62644f800320824575000a24801808008230470e480dc0802bbd000bc48044080151701d52480460800277166cc880081dd118004c0801f99005f10807ec74b74008c08010f105790480040833ba50006e48026c0d8f80058080017b27cc488054024ff0007eb4cbac001e08bd535000078804e4148ac000e9dbee00250080b52d0015008018080933d0005d0802c0a597c30000088066047a440060,
  0x8133bd0000f0800c08002e300e9b8802608015430035fc8066080058100e30080fa0800c9d0019ec80061035000098080074b4f5dd081ae056a5400bc1ef8e400ae08000c701ace0800ca70948001011ec980078271fc800140a7f300136080041b00f12c80180802c2303240c804a080017b022120801e082f87f000074805283c3400014b13a2800840269f000480809d61002d80814808005a735b6b080843d8a680108080077900871881c8080017b01b6d883f24a256400120801e0b14234080480392f0003c0897151000068802401ef500066020504006608097eb0036f880760f0abc007a080eb5b004598804e080023b1c920480820811905001938800c5c5d4000120800fad004554804408002f50c1d2c80280800b2306507c806e030e0800ac2041b000f608077e100183c816208003472c7c6080e416096800201a5bb803340e739002d2,
  0x5d670801d608039a104885c81e6080036d006e3083cc0882e8001602154c001e08000a3142b3080080812b990035c08016080017b432abc80a80800a8109b58c800e08005a700360880100801505001c98803c08000b319acd08026080a58b00306480664689f80004080187f0552f08018080032b179f408018032d90000811f3000076094ab9900000c80de10000d39bd8b8801e0809d2d000474806e0802b3f0517c0800a0801e4902897480a80c28a4002042be0400221362780032080033b00461c802e01c54800260ef7bc000c4ea804001629473800124f2234008c080158f001d748012080002b05e9888018080043f37a96880100800ad9003e888002080005908001a3043815005208010b1001890805a08000a708004a30558e5008c7540b403d0080b65700024c80200800f7f004de4801c1430c4007a049e580058068b980050080a129008068800c08006ad0133d0801e100003dbe5fdc8082,
  0x21f0f0004e080959f010cd4802a0942c000200800335099c808018137f30003407b048003278ac6c000a54e4300014dacde80034155a60008401fe4800f80810bf5002b888192080c6dd0003bc806a6b841000d40a8a5800120800e4b01b81480547827bc0004080150b0ea96c80d435afac000478fe7c003608000ad021b28c05a0800233080063d00c54d006608469f90003488138080101f01300882ba084ddbb0002e4802a08021fb00f86081ce0408ac026a08031ed0017b080760800871003444804e08003d70307f8800c01c6b00032070c4c004608000ef133620801e080002921071480121aebc0000c033e28002608003fb08007550052050022080e027000768801a08038dd02c4dc80220812a000660801d4100fd74800e0808b0d000248805a0801e07001ad480f02cd974024a10b330001a1718440018080b9a70032ec80040a1d3c00ae,
  0x7da64000300fd6a000360801241001d8c801e0f2c180076080032b004a4c80ae081cb3b0001b0802c7396b800162c3274002c09210fd00001c83be08003f10aa26880141df9b00058043bc0005042eaa000ee08004a30e0064849822c41c001a01ca200004080009703ab1880425b1bd40012510d500002084d1fb0000dc8012288238005e0800ffb000f548080205864001c0584f400063d7b980014080dea1000220800a144fb40032082e3f900015880300800fd10198c880120812a85000f8c801e0800ab500444880a030d518002c01c450011e08063770023dc800804d81c0028080252700e72480060808a41000af8801a36590c005a478d8000fc080050908006d9004319002e2df0e400f208057af02dde8805e080025f05a7a4800808012b50016b4804e080052f97e460801c080008302db88802408007cf0517e0815e0832f110003f483fa,
  0xf6af801800800ec36d4b6880c80800f7f00635881c80802eeb01a94882c408003fd0926208042080045568255c804c09b994003c0800ceb00d68c80060800fa35076c0800e0805107000554802808002230576cc804201f3b000540804be5001788801e141d8c0012081a6050000d88002025924004007578c00921ee320015c01fb88006ab6742c015808057050003bc81c00a5744006c080028708002d700e365002a080f8ab005208800c30a920001a08616370001ac803c080187d24e5f48006260888003608133c70004ac8022089e689000048805a080510b000c3c808a0803379004830803e08073e5001924811e08003cb44ad3882ea03da5c00b208002691ae380800239ec14001c3fc3e400066bca1800320ab0ac004c412b24004e50f9a000f808002f90093d0836456c3e800060815ee9002424803208008f92fdfb8801c08217210000c080420800a3d002304803e,
  0x676bc000e04fb88001e2c903c000c0800515011cec80849fc71c007609c1800054082e19f0002e883bc78ece000a8080206905ea9080284fc1400006080028701c6bc801485f4540006502580000c08000ef080037701dc7900c602b034001608002513b11b0800c080991f000a9880180810f190003a8803c080006b0800133027cf1002a0444e4009e02b5e000960afeac002a03bba0003006c3800004080009508000bf1b8b39029020ccd800a6080035b0a1c04801e0800751005c70803203332c001e876f700004043608005608008c31c666c805808261b9000354805c080a76f00091c814804bd740062c6bec0011a08000bf013f54806428830c01220c818001ae28dacc00200238c400e20826b850005a0800c08b42bd0000188038080014b00ad18802e01a3ac001e3c0300001a08055b10002bc800408b241b00009c801e,
  0x800c5b4075e480161669e000360812dc100090c801e088c6ff00004880663382a4007815c8f4004416c26400100808c9f0001d48018080eaad00473480b408002f903a8e480020800e213bc248808a08006c5087c74806408005650076748240469e6c047a08139f1001068803e0801d990092448042056bb8008208171bb00068480f608000430566b880065bbc9c007a1602e8000a02c7240038122f9c001e081357d000818800a084d011000354800e080121f002618801e160534002a047e18007c080062f0e6c408002080128f000e74803c329b64004e080080500c8f88054365800000610d404000a3734a0001408003f10048c8805408034bb00da90800c0ef1e8007201b6dc00240802e1f0016c480360800f291323a08010080011908005a700f541009e08026c900551c8012080b15b0003208094a2cc78010e2f7f6c0068d0201c01ea023748020a,
  0x801a350dac50805e08031b101c3d48054080096b003b648072081752b000d3886f20800dbd012c14803a55c9b0004202f1b4005a3f5448007e57acec0026080034700f85080a2083b74d0006a4801617ad80001a0612440010096a7b300000c80a846a01c0032087b08000c214de00006019a8c003407f6740024080630d00e3c4800e0815997000808806609916c003012247c001208000ad04e9f8801c080015b00c60080cc441a980066a06854013a08631e70001e8808e080700f007b84822a08007f70032688504288d1000d2b3674c000431eaa4003281ca600012080161300535c80184e968c000475f534002a08015d70197d080b61d6c74003408020c50016a4805a0802ff50005588008080163902b538807008503ef0000a8800608007d397c32c8018027da40008b6c38c00b2cfc678001225c374002c,
  0x8ebd0800f008000b308000c502abb900441fdab0003008307ed0001308054027878002e080074b006804805408002a102706c80b60519b8006c0803055002c2080100815c13000600803808005bf893270805801ec60007e0800b1b0eb40480aa080745d0002f08018043fa0002a0ed8e4000403ea54006e667748002e05bc740018080016104929c80180808ecf00041480fc094308100002480ba0800959b5770080660800a7f005f3481e602b1e8047008017bf0ab4d880b40a2320001c0801387022848803208010b1001e44802a01aed000240cb408003408002e38a1980801208acb4002a080047fcaeb288026080f9250003d481020800d3f0032a88078080396b001688803408000fb9bfbe0801208d90c009205eb0800a80807a0f014f3880821b85440008049f840034080359b04869c802a0f3ac8005610bea400040800de500249c801206b2e00008,
  0x8003df005e4c80460800f5b005eb08030127c5000480802a73000b40804e23eb84003c084e34002008e51fb000014818403722400420800cb525a220810e48549c0026c4b06800060800ae501aac4801e0808d01000290802e0805945021c54800808002bd2311b4801c080008904043481688eba5c053008013070023bc802a0806c35002dc8807c08027b3034650800e3065440078044d9400220801421050f408008080051bbe0a5080180807db700038080125dcb9c004c08006a105cdcc800212fac0002a0800bcb358624801e0855373000070803408077cf002898803008008db10bf78805c0849c8d00025081140c3f28010201ef1c0046080102b001878802a08254e900030c803008003714a619c803608000c7080010101cb4900420801cb70259d480d4a9f2a40552068d68001008000a7033588802408000bf2ec9e080061d6064003e082218d000358801c4f5420002c0b84180058,
  0x9fa321000010800a2de54400f60800da3027990801a03a33400e248cb28003203212c00520803dc900e6708012088435b00012c80860bc96000d8079c7001f208004250451948388080042719a124800c0801ad7000954803c08003f1a80b0480420800e3b001608801808f593b000048801a333c7c008208008691edd4080360a678b900000c80ae083acab000138810812e77800120809e6f00459c801404261c00120800bb7002f988040105348007e08002ab1f1c1c800e0329e000840802db5006b98800a019bb4008c088f009000034801e0800257114bf08030088b6450000d0802e080551b0126e48066020328006c080025100e91080aab7654400f606ee9005100807075000af0801243369c00340802e6f00120c80260a113800645a1d7000241a0e080012032e8c00323605c00060080052908a580805e080125302f43c80380802e9d07dbdc800c,
  0x282960003608016db00980480247a3a0c0086080800b005c2080460809bcf00036c80484b4bb4003e0c4f5800de080101f25963c800614f8c0001809ecdbd000010804618a2b40032059da0000437474800a408d68bf000070809c08003e50348e886cc08007d3079580803408003a90322f88012086e0fb000024802408000473ed1bc809e0a4710000a08023dd000984800c08001b11115048006080008b0d56d8800e08179db00019c80d819936c0090088dd3100001c8028080dd1700108c802408000650e4e1c800c654da4001e55b1e000a80800097044070800e1fb0c40004277584000e08000c1080024b0186d100a808001b1011a808082080022d024cfc801409f484000a0802f7d000b40807a0807f39001804829407db4c01d2080085d00978080848c863800da034bf401141641ac001c01ab8c000c093cbfb00000c8012080245f002748803c0576900050,
  0x903720001e44d1d4003208025730533c0801025926007741b8148000609ae75700000c8002080041b007508800416fce000140d7a98007e970f54003a08030290268988002089421100008c801c0674c400420efe0800062c8d640036699ed0001e0801307062bbc804208000e5034cb0804408029a101ceb8801808027550010e880160b5794001208005572855b8804408000c5345f8080b2081653d00090c80020f6298008210000290645b480180800cbb06afd4801e080f8630002b8801878ed78002c3026200034099d7e3000018805a08015d700b49c81ac080040700e21c82da0802fab000b5881b8082e11d000058817810db38007a08006cd0239ec80720800373027440805a080074f0032848078022e9400422534d8005e08012cd04e9fc800808003d71a1424802e080146b0043b080060821c8300006c80420826b3f0001e080360800a81001bcc81160533480034,
  0x80016700f5f4802a048378005c080826f00527080160800b5120136c80c20574a0016c03da28046a2fbb8c001c03c56400bc083e2f9000094801e3eae98011e080078d006abc810a08e6e8003c08136b1000a00800408069f7003078804227d9a40032080174100a910801208011ef162f148004080019906542480fc08033c100053480060800a5711ce2080322ded9400720276080012081ba4b00064c802a0246a00040081d41f0016e080060800e8700d4dc80da080017f02ba6081840808d29008d188462080009708002230236c500600474e4004a196340000c07b5a8001c08030bf059490802008252130001708004080e1b50007c88032083248b0001b48036080c3710009b880120803a4b05666c812001a924003408001eb079af480800367e400d8cca61c014408357d9000094806a080a4c5001f808018080065b1060b08006b34c0c0018080041b00699c80020800af30d6c908058,
  0x801a7b03cd2c800c08001f31f706480800800f0d08a34c80486267ec007e0836427000820805a4b715c0016019b0000140804613001e0880820802a9d0afc2c805c1c228c0030084fd270000ec80fa1594f800c608000d314616c82fc080108500130c8030080cae500012480606a483c001ea7382800603d2358004254b294001621940800060800a49007764801448c2fc00160800c0b001c9880322d206c000a80a2a00054080bc41006708805049ff580298087a9dd00010882f008048f70003e8805a08041e701d09c80340801337000e1c804208022f70232c8800208055d901151c80220800e710790208026080059f0046fc82aa108840005408021f501c1e8800e5fd464001208004cf03054880045565300026080085168ce0480060800355004a08805e08034550080dc805c125b1c002e1ee088006208004c709e114802a9775700012084594f0000ac8028,
  0x8008f5014f64802040dbf4000603d8400036085e5230000c4801e08252850000e88094080018d16f8f08054080244d002358803202488c004208000bf0573a080b207785c00d2080aa57000eb880840805ba301437080540275e8001a036ed4001c9f933c004217db88004a338e9c00180800af3780554801c18d9a4000e02006000dc05482801220800a39034eec81ae0818055000b58802408000b517688080440d7968005a080025904cb8c80428912c0007c094494700001880140f6ee000100cdf80002c0801db3081de8801e08017e9101cb4806a08003131b24a8808c08001c902c90084063b652c013a08002cf01cd80801e62092c0028089a07b00006c803c0803c17000444802c080079d00c26c801008000d304c5fc80560820d8004208000b360efb4803a4abb60007204bb640012080112d2b135880f0080002f104c588198bac0780162,
  0x809127007bfc80da08de30022202363c002e8598f0005a08951e300003c8032136e880016080b65f0004bc80244676dc00980249640022be413000320808ed300781c828e080018d00f1f0800a76df34000e918aa000100800355163440802a0d2bf40036070b0000ae08005cf00ba8480a408095090077bc81562a60d0009a0808d41003f24807209acbbd000018803c11556001643e192800a2100038b00b464801c0803ad500239482fc080b443004e4c801c08050350281f48026088081f0000e0808209ea06d00000c800c3088ec010e080441700205880cc0805beb00405080440d73a8005a34b70c003096b89c00ca080c8e700036080ba0801ec702121c8014bb661c001009eb5c008c08049e100075480a65efec001b25ec55c001e0232a0002e0a0dac000e08039a10003f88508879798008c01c300003a,
  0x803085005a1080f009af90000a5f9a84008c0814ad900277c8006119f0800280800d1300c4c8801e279114000e08000fb0939d081ae0cd4f4003c0800fef17f904806c23706c003c09711c00860800bcf02a380802208015292de8ec8098080060d00323c8208075a4401da5ce3080036080c473002574801a08004e10050488054080d945006200805a08014d51376d4806608004a3998680817e080276d0236ac807e037548000e081eb6b000bb4812a08002571f38a880ae337ecc008613a8f0002a01c354005e080116900cf60805608001b1016814802a188960001009f180005c01cb88005a06afcc007008000e9078e1c807e12b6e800860806c0500361480d20a7f380048262298037e08066b50005448174080265900076c800a080102b000f008002080009d0f8eb4804c0803feb0236dc80140aba3400280800c9500453c800cda979c0078,
  0x81888d0017e88018796cc8000817ace8003a1a5374001808078530039b4803868608c000401a1fc00440806b87013994802a0800ab5003950805e0800a63c1725c803e0fdc28012607d9b40238080008b03ff24824e08217810001008076080191b00201c8050080103900b73480280805d9500056480080802c69017b048028081e143000a44807a2dfaf0010e02d1f400280806d27003a5c8012229ec0008c23c8180024080dc0d00356080100666c001ec08030950856f880020800da302c2dc80126c97400024080c953002248804c08037450136208054067608025a36fd6c018aa5d3b0008a08abbe70000248012080064108e1e880202a431800d00803aa5011328804e08000b509279c802c57b79400a20805a9500476080d04a1480012e492544002816224c00c808038e10579dc806c08002dd48901c80120ca8c800b8829a280134,
  0x80003d153588803032fce8001a1a2d24006c08063eb0010dc803060dd6c0064080084136ea84803c080122b000f3c801408047c304471480e80a311c0042080139d0202808050081ca000dc02ddc800ce08165890000d4815a08009eb1c4d7881341814f00048080052910d560803c08008e1008638809401e540002c41dde8009c080033700535081ec0800a3d06d53882a6081f10f0003c4801008008c300f06c801205dfa800ba08007cd004b548054028ddc003201b388000a556d1c005c2a88e40010080026515dbb4802a038058006c080042700ef10802052e0500192192e6c00a60a4100003008027c50c92a0803607589400f63adc58025a01f52c005208001c90894308024084c165000108805c08006f7003bb080a808009a30049a0827a26c664001a081dd970018b8802208047dd001134807a080097113e74081140802add0007588028,
  0x26ef3401d20505e0000e04837c0034083c8bf00003c804e1ad300005a0800fd9221b44813808001e702f88c80260803bff016db0802e0808d0100045c800e23b43800160800139080024b0be53d000c080132700162c80020800823122e3080180800407017ae08132063f1c00ee1179600134080118d00462880ae77d1c4004e080368f00f80082880800ad9002f3081541aa6a80116032aec00180c7f1c003a080152517905880e0931b08001c080058f1ad4808024080c22f001218808c4a2fa00046080413b00096c80ae423408006c972de000860834c1b0001c48054052cfc00042518d40012730c800030310fe0000e08006bb28521480d208003c70081a08246080253d023e54807608001c106ad28805a75eea4024007afc4001a08020c5031480802208059ed001f8c802c1bce24006a01bf900036081611d001ca4801e0a0a880030,
  0x800841027180800808005d500c2b0803c4cbb480096238b740004a0f374001a2210f0002a08006df00352480a607707000200804307007b70802808081a70001e0809e08010792ffad4801808008e100b13480340a198ef00000c80061759800050080004904f060801e080cd15007954803608004c112e30880a608035e7006a2c82780800d03005224806c0811b6f0001f481bc080808f002d94819e0a45d0007e1f036c000408017bf1e861c8024080135d001bb4804a4c2650001808005b30084a081200800335cc4ca0801608848ab00005480740800ab505f98c800a057a68003c08001992d79808038048050007c080241900349880363ca29c00d8041db400c2047578001c080003508001370549c10048080071f004710801201e6cc004e08005cb43545080240be608003c0807f39000750808c08029e300648880640801ba70012308344081929d000118803a29e5e400c008001fd00a17c8008,
  0x375088001c020be000600341a00024080040900e1d880e0080092f00b9a8811405095002ca08019b10213748046080128f0837f080060802ccb089fc4809608065fb001fc8809e06fddc00061c4ff0000408001070bcda8800c0800e2126097080120808c8100531c800610e1800006080095f1abdf480320a3457d000010803c060668002e09e46c00480843d81000114800c1ba614001ea037580042080010f0574a4801e159ac80030080061700b4a880060c3b940054080982f0088ec81c808038990046748024209c3400180800647064c14803608005d1961ad0800e02fa14002408569cb000124813008003fd0185ac812e0801d4b0bb150838808fa6000cc502cf80062080103f00e6b48054afcdcc0012085376700014880122e45b4002208001d304203080320abcc4001c08accc0074080059f00329c801e080e76700049080160800fbb15444c8372,
  0x80e0050003bc80220b2c68001a02306c008e0800529108d08801e37a244000c08057770256bc809285acb0002a6b45a4007c0804fb7033ad4806c8ac9fc024e08018a70cce30800606169c000c080276d000e74804008b7113000024803840c9b400cc1b194c010ec13238004e82ce740028080036d01c38c8012080af99000ca880440803d3f006df0802209ff9f900000c8006080118d0025208020464ba000287190d003360800b15a95b7c80380800dc900827c80360971c8003a1697340044081304b00037c802e0800151063b708446080028100a2748160088ec6900003c8032080014b01fb808028b98a70001208052e50037bc807255f818002a6ad15400aa084b8f50000808006082e8070001f48012b8c4b0006a0807967001c44800803349c008408005db1f98c48006080008308000c70c83490036080790700dbbc818c87512c01920887f13000070800c,
  0x800a4900e9c080700a9f200030081192f001e008036080069d780f84801e08002ab0339d88008314078004c14d3f0000cb7cf780036080080f006e94805a081a69f000108801208058df00081c809e080007108002a10d7cf900280b0568000c08028bb004ef0803c08004fd02f4a8806c41d2a000a208438401820800823048f2882e809dad801b0084b8030000e880100800251057918805a077844001208008210268b0803208007453c098c8040d5479400c8080507700082482c831461c001e40fe30002c08016a9000cb8801010dbf80074173090009a19193400509740cc005e1ef6c0001e080094d005214802a08002390834f0806e080b105000d3481a242831002be081c54f00012c80d2080013300cd50800c084a33b0000a880740802077001fd080360256dc000c0803b9b00946c8076080b43d00588080080800649002530810808000ad080058f01886103340881f59000048800e,
  0x2738bc000403ee14002c028cfc0066158428001001f7e8003e080020b179834806a2c434800c2160ff400480805fe300061c83460800713004b4880080823d1f0002f8802808000650511f881ce0961e8100000c82d6080017f010bc080020804031019b04800c086a2fb0000c4801e080384b0095a880700ca75800b408005116917a080d808014e71e087080200800c11084730803a200ea4006e63aa60002a080205f018584802a259ca80006080009708001af04df4500120c27c80052080013303933c806c08b82cb000054802a08006cd5945e880660dc77c001402e87c00940802285000a1480142f4a0400a820d65c02fa05357000f00800115047450808a080621d013d9c80d25916c803300a7ad6300000881202283f8000c082c431000260801e080067f0a89f4802202b6e0000c08000610a435880482d664800083f10d800760801945001434803e,
  0x8082df0001fc80d203b5b800521759bc000c080029308003e501dd5500604cff74000608010e72461e080748fbb280046088605900012c801408010910053d4800c344ee4003a293358000c0801c130017a080500392c0004e0800d3d001cac803608004a9071d2880100cd75801161cf21c03b2042438002622a2e404a4b576240018080a55300032c802e0c4248003e03ae340048080d0c100022c8004044d9c0038022d8c005808010fd3567e4802608004ff6132f8800405892000060800607984324804413ca440024080279502763480880802e3700882c80263fa828000a1198a4004a089e2ed00008080a008481c30002408024a22d48001e080632f002fdc80ae07c0200050a9e4c000122b5c14004e08003fb00fd00805a25ec14004208026ef02db48801c0800355020130801e02dd140048032f340050,
  0x801b47000ad8809c0328f000a003eaf001f81eaa40028ad1587400523f8838002008d2373000038801c9eceb00012080a6c900057c800c080006d13b564803c0802c87001464807808471110001a4802c19e1e400d013065c008c08002cf08002f90143a500105d09b40048080c7fd00029480080800239013c3c8084057364001e08000fb062cc881180800925905178803008018a7026298811a7c4f3401342fbd7400b80803dcf011d9c809e080006b76610080660801cb7000d54803c01ad14006021175c00060800313016e70809408131b300211880240800257009180809208182b1000a24801e064ae0021008019fd08e6008010080022d1c3ce0805a084c84000c08ecec0020080057700c284801c2e5b94008a080112700e7d880ae1200b401ce13563000240800a6700322880c2080142f24822480d6a3486801fe2276dc019a051f08010e,
  0x36188000a080e6f300114c802c0801c1303781c80160800f95002580809008070a500552080c2248af400ae528b8002f40a906f9000008809a0800a6300204c802408054410097ec801414282c005208000713c77108030226dd000380800b5d001d80801c0807c6900451880d819a50800380800e7d3598888024cf30a00048040f30003a080002b8ed49c801e04b5a0003c05dc78009608024af00b43c801208045a302b968803808326b700032881186544c800da0e266400460d735802ba080042500689c8214080460102ac0c8056a5a3d0007227867400a808bddd30000148016080eb6f0001b0801e40d574002052a99c012601c5f8006a04c344001e0804b49011da8802c62c4e0001e080343700068c8034083bb3100012c80b4083b19500003c8012630450001e0804fc0054092722900000c806e0804a45000a1081ec0b6f380018,
  0x8015410057548084080067902250c80060802527001590803e0800b57086f44818c0bb294018602e3700108080f6070003408046025b5400960807d750033a8803c0801625005850803c089da80014080a493000170801c0800047064cf8800e097168500002c8004081dfa500033c805008e141300004c802a08001610254e0805203189c0122332d98001c0c4e000002080429700be9c803a080004308000532ddea900d4080625101736084d8481710003e080246b000ecc80ae07634801f62509a400180807a1b016f1480a83b7384004e080022d1c60b0800e69a624005a08006550063808024080015b090da8805a080477d00076c802208b2ecd0000c080240800449d428a8803211f24c000a0800355042180801817f1f000080819afb0001c0802a081124f00499c802808003f101ef84801e080260b006660805602aa1c000a2158e000ae08001a320ccdc835c0805d4700208481000800bdd3c8124813a,
  0x51d4ac00200800067071b64803c14182c00300805a3b00319c800c200924002a208c18006c22ed70003c083b71100027880960800f0b2af964811432110c00de0802e85005ac8803610370c00d8c2dc7400520800095073a58808a0801ec709b8d4808a194580000606f18c004e080009706dea88038122828003c036850002805bb600020041aa000aecb095c00120800c310079a080120c79ac00220867a6f000048800e04bcd401ea08006bb11ddf881142740e000506a9ac000100212a000c208047dd0028c48046089b96300003080c60800c111280dc80060802f1105b45880840800397069ff080c8128ea00018380a50001c02cce8005008005d50147988066965d44040e080041b376970801c5629f80050080116f0014c8803412a4700014083c8d5000058800a08098f9001a64803204db300046,
  0x2c9be000c60800a8107b0e4801a0800d210126208202080015d010b0c8026080040f0057d08016511554002a08302db0006f080380800e350e8c608034080675b00baa8805c0800125018d40808204f134005008000bf0800653012f4d0076080005330dfb081c4081bbd50000b880300a13f800660800eef49718c8022080016f138ca8801e080006d08000b522d9650020028dd4000a08000e5434dd88080080e7fb00159881ae08052c90257f481fa0801bd70ef8b8817808017232852588044031be000040802867000738813807ab3800500800c1100e578805408231250000e0805e080119b0b50748042088f62700006080143cc9f8002e0800e7113740c80561d6d7000d008008230024f0803c54fe5800189484680002088d140024080d3690001f4805808011830b25e4800e080c311000130803c08294c700036880580800737009858809e56d34c00a0080180700408c8006080040704d2e081400800f5300106080be18ac44036c,
  0x80244d10650080140803a1306737880be08004c700857480cc2ff21400240c5e8c005a5d2718000608041bd013bcc800e0800cc700db20800a19d40c001e080017f080037300ec71000c08016e50016f880303e2cc800ae95343c000c081cf2b0004d480925daac000b20594cc01c2085eba90000a881641a78300130080b50d006ff0802c08193bd0015e8800a08021a1064194803c080ec4d000a5c801e08004d5034fb08050136e50022e08000b5080013719d32d01a808021fb01b144801e084d7fd000198804e4cb93c00120800515091fc8804401b2c0000c0800ce5213e78803408003c7047ac0800208007611620f4803a081bb3b001c38800605c85c001a08000df05c5d880a809a3d8062e080b1e500978c801831c4c4002a02a0a8000e1bb77c0036080102100101080060800e7500281c803a08014bd00a11080081c55c000ac22a86800442c48e0003a08073030122c48006,
  0x800b3f516990802008044db013f90800a0800065080017b0dbb1d000c08128d500032480080801b3103c1b480640808e6900564c80aa0814f47000a88804852b99800b2851ebc00140800d7900c8e4802408fd9400181f2d0c005a08077710002f0804e08002b324c494800408098fb000594801e94f65000364e5754001a08000835292108030081314d00367080701811d000445c1ab8004608018a7000f248116080161316db90803408009770037988012080159b001554801808003fb019ac480060404e80026d9b6a40028142e84005409a44c008c076b7c06180915f401c208095b9000718809c0800083a8e9608004080154900139880301aa108001805f238003c08003f500fdb0801a0801fb5010a5480520801e4d04c21880200a9e5e90000088040084cb7f0002b8802a95955c00d205b2c0001e0804897009b64802c08026830e143c80221050a800840b63a00030,
  0xf9a20003c248e08000608031d5000714800c03c99c0014190a3c005a080aea70002f8808408d83d100002080428445bc0022041ef8000808003051d6ca8803a087ce67000084805653ce4800280800f4d001d2880da26062c01c804960400346860dc04d06f38d4000608000a7146380807e1137f40042081dc4b001400807c046188004208127850003848084511d4c0024d3ca7c006608001af00bb0880480df8a800385426380060030e78009c01f8b00046080b9b700021c80b6080035903ac18800a0a1fca900000c8006040ab8008c08026650083c0812c080038b0222f880400800355030258802a037434004e080099b1a2b788012093666700003c8020083907700028c802e080014b1c5e28802c4875e000ac0801f1b000af880c238bab406ae13bdd8004008020ef007bd88014080048b0963808052b4b0c40006,
  0x11e0bc003c0239f4000608085eb002268801202537400663e6478002cce41a0007008019a9009600800c08014d5032fb8801228a0dc004e456198005608014990198bc801008001cf009d448008080013908002c500e4dd0082080028d0238f880360aab14032c02293c01961dc92800800f351800040800df300d530807a022bbc001e03b3600024080047f0841e8803c08003d108003fd00992100ae080788b00236c819604120800bc0822c850003e08010080002508003cb0b0dc100540373f8001e08002f90800751007d1d0002057f0800a804cbb800420803bff03bc0c803c0801727014a44804e0937d00006080b8f70087748016080ab7100070881020d736400060800119033828806c0800955005a308008080004f1b4f40806c0ad5f4d00000880e803d428004e080229f017964813803ae6c03380c2e64010206d41800ee08016f904941c808404ffbc014a,
  0x8004fd0032108002080112706ec9c804208002b30c5a0880521c7cc4001a1c4930004222bf1c00280801d3500237c803807e25c007c080010f5e08b480da0802ce303fc80806c3ce128011806ae7800da15d724034808000c502887c818a47dae0002008005776ddf20802e101cc40012080068355a16080146d23c800dc080026b05e68080742a9308004c160800003c01f5180066092afe500000c8026080022d01d6f0803408003b3044f88800c0800fd15d0e7080384eea8000460800e5700d674800e0b1122700000880c4080032908007cd005eb100260824f55000d7c80340804a5d02097c8020b11aa4002a08061e1001aa8804208693eb000104818412a02c01e20d365801c2037154013e0819c450007b8804008000df049ab880b6083523d0006ec8190080a3d5007bcc80bc080244d00367c804202e1b000040ba5e800241275600050068e40000a,
  0x80015d02a954805008005770be38480160800d3f03517880a220dc2400120266a0000619d9ac00180810e1d000aa480240800f4318db54803e08002090167608078656710005a9aa524006608010c102b450809c0e0f480028bf1e8800e6080326300bb34820208002f50165188092080855100172c8010080004305d92480b408011d74110fc8026211fa0008a080b24900265c80820800b2908cc58805008000e51a7a488022080109100243c809c086c5cb00003c83c02a7bb4001420830c00120944571000020809cc767d8003601ec7c004008730ed000024802608005030a3ed0801803bf80001e0801aff003c4c80ae0805413000c28800a03ddf40302080c64f003790809a03354c00140bd26cd000004804206515000700800cc7020c10805002e4f00052602e8c00660800047035d00800e6a42540048ad221c00460840f63000438801e1867bc00de,
  0x8002f50057f0817c086f2410000b8811408001f30f8f50800408006d3058968801a04d39c001c13902c00620374d801ea0800a93039864814c08000a308000b317579d001e080051b5d76d080100307b000360808b5700045c83860823b49000068806a01aacc009e0800f533fe9f8806608001cd2187ac8070323d0c003c8cde04008c04963c00160ed6000042457374008a08210a1001038803608004d505f73c8120080132d0f3f84800e06baa0000a4dfebc008a0800c251ff5a88008080f35f0001b8806608006d307896480340800dcd0072fc8018080ddab005f4c802c01a23c02c40800ed112549480660600f8001c080013d5245e080260809f7d000a0c857c01a584008229d648000608001cd017604803608001d306fd2080200800175011aa080040800377029b3880240d1e50006806aa00005408000b3157f78814208005d1013be4802408002771284b480124654f8002a,
  0x800b030148b88034080098f0dd4008012087a74900015c802408003370348548044a91e8400129dd618007c0800b8d001b9080ce080051b00bdec812008049b5006b8c82a0080251900206c833c15db440070080b639003e948044077fd400f6081cb0d0009c88076080008bc8fdb480060e2410000e1da46c0016c811c8005a080535d02d36c80c608006fb15fd988012598ddc007208205750010808006080020b017994807208025cd000ed0804a51ced400cc08029bf01a08c802a04591000880800071ce9a008012aa190c00020911293000028803a3bb85400600800e4b535d4c801204a580000c0800ed10140e8803c38d4b000b4080595d00571880d20843ef50002ac80da080dc6f00313081540801a51037bd881289671d8015a080015d014f4c80ae0804df9006dc8802408002596314a08012c7673400200e0404006c02e1cc008208e4d0d00006080c008000e5080011b0ad0a10108,
  0x7ca7dc003c0805aa1008f9c808808000970d2b4c80420800445768b588036053ea40032081c7b700038881000800fbb001158806c15e22000024dbc3c003a61da4800323221a400720aab600016b86374012c081d27900008484ac080030107996480cc01edb4010c0800b1b03132c809c1b43a4002c08013d51599948060085cacd0001648070ca308c00020f77e0001c080059f046de880aa4db3cc00ac0800bdd994a7c809cb364fc002c08007eb09e654801c0800059084c9c803e591538002a8509fc00221e55e0001a0458ec001c0800061080056504092d00800800cfb022f9c812a08000c1cc85e081fa05449c011208058bd000b8882281adee8012e0803c4f000764803008002b301f07c805a11b9580040026f2800240f8ac0002008052ff000880800a080a3e10009fc8084162924004208004811fd6a080aa0872faf0000648012,
  0x801b651d8b04808eca78f8001407742003ca080019101755c82060800095054bc0818a0804511000abc801427652c001e0800751012aa8813207f49c0106080153d0333d8805c06f8200066080102500a024800a1a3040001e4a3a3c001208006d967bde080200248e00018081d1c100079080360801d9500244c8034080397d03147c800e39a78000420806e93006dfc804602bcb0001201e7ec003e08077b9000a90805a02a014009a0807079012468802a0801e1302277c80f20927d29000010809408001a50367688606080018d0456848002080076101fd78803608002810112cc800c070f1c008e6e36e8000c0801c990042c0811410966800440800cb30ab9b0800601d6fc001c0801ba7004e248026b86280005208029d7002a0c801409f7ac001008060bb0183fc802a35e440005a0803f0d00198c80263d87c0007e0941d400101adc540008,
  0x171f10007c3663d801620817bc013a02296001c88d87d0000a0800c070020c480363c2790000c1476a8000608001b102d7bc802a0779280050081d4790001888102080884300067c83d8649f3400cc0b9a325000004802208090370037f88024081b5c3000120800c080047f007c38800c0802fcf044fd080660801bd70b7d74801a080131935c7d080520800083080015103576d00d4080276d04f0fc803c3ab6c4008a0806845002b28808a554074008208001fd0d0980805429497800080840c75000268803a109a640096080035f00c738827e03ec6c00220bb9f800020800bdd07b964802ea6eca800c60a151401f808283a300015c81d4080094d2d4524800c0b4894004e0476d0000e080cd930008ec80060823f350003e88082084a1470001a48002032480001299005c005e081673900132080aa1893dc00284c5ce4000e0d9160001e,
  0x82801500039c8006a1a5700020072dd0009a1b28d400f601b990000c25f81800420800fb3006e7c80146e4374004c0801f0100095480080802363000d248006080acab0087e880e808001850178688054080006708000a30e39a1008a46c1f400020b49db3000008819e0d04d4002e08013490ca47081dc0837fc90000c880467b413400720846d71000048804408000c108001d3018a41004603365401f408033b90354ec802426ab2c00221adfc00060080bbc90001808054576bb8005c080051b08bfa0816c09a37bb00001880a4080079f08a400807608009891b5cc482c69ac5b8000408002d7026880801a083e597000064805206e7180050a840e8008a0804417035a3481fe0878455000028806c01d2a0004c4b6228001408000fb54e4e0800408243f70011b880420810e770000e4803c8080d400120803b5900b0e8807a08098b900254c8076522528004208373990002648002,
  0xc7a4c002c08000f10be414809c080006126050c8052080177700db788012080101f0139d4804409e41400720896233000068803c17578000580b9cd00260082922b000c70803c099608002e09209401bc08001610164dc839e08000c11e20688090022a48002e05897400600800449005424800c08018ad04ddfc80080800fd30015a480040d451400ba06a7e8000855f7d800ba080928d009d4c80a6080220f0172c8800208c438500007c800a080018522914080d408003b91d7098800606ccdc0022080179f001638801a080da510001f480ae08011d70028b880cc0fbda00054082bb9100059880100801247006b2882660426140070080011902c79c8050031954015005783c058e08335e7000070803a080029363d56c802a08001f3309d9880020803daf0006bc801812bdf4000a08000e5013d40802a2076b400c80800fa10319848046080013d00f2d0800c135648001e,
  0x103d0003b208005d1168e4c804e536d00000201fff4050262df78002a01e2640054204bac008401f0a4000808016eb003c5c8078087187b000044800608005110935c880060208b4000c0811c9b00442480064bbfd8004601ed8c003c36ceac0048080152501b6fc8098080023917110480ba0801bd9006c8080040800419003948804e080008b080058f0209050020082c13d00046c802808010a300246c805008043b5000c2c81000803347050544830c64b894028e080bb5b000be882ee080031302928c807a03d6480006803eb4000a09f94800080800c91009758802a1b720400300807597005abc805208000e90800175068e2100020871dc00160863f85000090800608004d536171c8020066c14006602121800b2b3cc7c003273a510001e8ce49c000608018d100125880227fe4d400020849b0700008080a0080157f009cc0801a08d16c0028,
  0x68050002e0800b99006d7480720b29b0003287be1c00d801a0cc00fa2d7e18019e0801a3f06db9c8026080a3550033a0800c080ffef0001a8802408004c1be03c08046080003b08000fb05ad5d008c09f5709000014801c080ca010024e485a61c54680024103830005cd09108002408c2f0003c080147100977880063782bc002e08001cf10e870800c0a29a80078082e64f0007c88038050fd800060a9a6c0060350b4c003c0805cd10007e480220802ccf0055b08008080999b0032e080d8080413b0030b0800611fb9c001e111d7800240802ce105dca0800cb94008003c08006d370db10802437871800780808641000f68805281216c003608000c518f88880965b4454001408455e3000044803a0800fb502f700802608017270026d480580802fab006bac8032030e60003c15e128002a5290f4000c0800425004d54802a080043f00b7f880b4,
  0x800f4f00233c81c608a46801bc0801ec10c3db082540800cbb02a118819608012730125ac800e08088f300b6e0804c0800493017ef88050022178003c080158321c5f080360800d8700a90c8046080112d00310880300852f810000d880b63271c4000a0800fb30a063880180804b1f005da8802a080003d1a8704806e080601101bf58801206e1d40048080e035001bbc803408071330009e4802008006ad059adc800a0801edd0014b8804e15549c0026078be004240803f3d03d6f882f60804963000e0c81420800abd31af8880307d2e48000e08099c70101548070219bf4003c08003f522e33c801a05c4e000220bdce400d21490b8004e0801159414ce480b00213c4002e0800eed01ab208008ae26b00094073fc80002561cdc00420e0e6000e208005cf002c7c805608000712f84b080120800709006904801604452000b40829dcd0000788018080c8270043c8803c0803bd7001ad08050,
  0xe9c70000e079fac006428688400665e1fa001c408010af310f58815a02a09c00180805975000b948012a8d59000660802047002fac806c08001370d9ecc80720800c0b001e4881e8082d9850000588106035d0c00140248b400b20801ead072ae080f808058270010908064080195b01e16880020800a810d03ac800608003a90098d8801608091bb0053ac80660806b3900066080480806209021e70804a0b9c57d00000480a0067f14000273b748008e08001bb080037701e5c500961226d0020008010c9004a30812689b0cc0252080335b06868081e66719140006080130d008038808808055d900034880ae09f066f00000c807ec35dc0002a0812db70043d48008081b16300008c801e080229107256080340813a030001988006036f540002b38fa8001c0801517001530806003045000b4886d580012080036d080041b00980500b00800cc700f82c800c080009701e104807c0803f790009cc80b0,
  0xd562cc002801cf5c0044036b440100080c4d30006e4828830e1cc0618080016f3172748006080023908f0d0801a0801ddb003a4c8006033950002a0c983c000609f4f8100001080160b106c001208009a360b880800608a36390000248038bac8a40072728aa00018080021d0d675081aa3f2ffc0018080230301f4bc80341254e4000e0800b4702ada8801e080510d000f3480047486740096a34fb8002a08002590ca1ac808a080010f080048b0164d1013a080064900925c8186080dd0002a0518d404fe080004f08001256cc9410030086ab770000a0800408000ad0427f8801e06393c000608002230381308012080107b001a94800e9b7a700028080094901cb00801e08002390076748012080137b013ce080080949e010000108064080125304a868800603162c008a21fdc80008080d5ef00020882c408055790011b080521c8a2c002603bfe000841393b80004,
  0x14fb8000120800511021b1c80421428d8002c035080003a112b3c008413d8d400321de5a0005ab97e84006c0800a7bb7dc0c80123b56900036080ca5500064c80dc0804c7f00078c80c608000e508002650128410002080993d0004e480600199f40036086d1ab000070802e1dfea40048aa6b4400260803533000da880520811f7d0049d4828e08059f501a028834e0863a4900012c83d4327db400580423fc003630feb8006e32c17c000c08ac4f500001c803008004c7012614800a08012c11e747080ba08001a301e0cc800627a710003201ab0c00360801d4b00f800800c080094f014398805408036af0022c0801e02fda4001008533cb00021c80260aa8d8001008001cd013fc880ae109d940020080076d04694c801c57be74003e0f3ea800280800dab0053e8800c0aa1c00026041c6c004818529c000c08000952373f4809c,
  0x8010bb0232d0812c080202d06b96882b22c4fac002a1c3280005805c0d00066cb9afc002a01a7f00018080075705fe80800601b78c005414e7c4003c080017503f3b4801a086c6b90001608078035e70001011b6b0003e15d69403340840d95000054801402327c00160800cfb0939d880c208003131ea9b481540807eeb00a23c802a0800e751047a880480beba800500803ed7029468801e347dc402b00800a8b00bd2480360ea120001208011ab383bec802a9aa9b8003008001df3021d8800808210970004d8808a1cf754005a08020c50046d0802e7846ec000e0800083046dc8803c0be4800036080184d005f2c80b2080004969a9b0821209567670000148430045744002a080010708007eb00fd690008080376100164880300800d0f00273880300800649002758801e0803659001174800408086630005ac8042080064119bfc080060808003010df4801808001b7016b3c8042,
  0x2bcc80020d759180028080041b236718829c08003ad0664408118080004308001c104623103600800815135c3080180801c27002460800c081b6550001688032047b6c003032e86400ae08773470000588010490038000e08137e70000d4807808d9c4002408c585b00001c80c00800f5b0ce66c800a02e860005a080142102439c800e8f7cb0007c0331c8002c080191b003f40801008005ad025920801e080804b002c34801a100031d012ad08090653770001605da5c00320803b59000500805e08ee240146080266507f9b880ee0835e7900008480a21f8498024c10bc0000060800059043dac800808003730b0474802a080010f1214508018d0e86000184cd17000b41fc838002a086b2e100012480280a3e2400440806d5d0041bc80283c039c00fc0815aed000d2c8134080f99d0021c4800c0ad71c0018393ea4000a0801bbf007d7080d401bb98012c,
  0x9b26fc02ca02282003d80854b0b0000b0807c08d72c700004880440813f070002308022087fc8b000114809608015430c4bc0803cae772800060800977001eb4800e0800bf55204208004080a76500ce88805407d25000500a255000bed50e4c002004d5640064735954012608016690f2b8080b608455ff0001cc803a0806dc30002a0803c028ab80032085c80d0000bc803c4ef7c40070080012500e1b4803c08019ed0033cc801408000e92512b4800c7d339c005a1d3e0000a2210a9400220801d71138588823408000e50127b080f202a44c0030080259f000e84817e08005db0207f0815e080e84f001cf480ae03b6f8014a8ada740024255cf401aa0800125080035f018539000a081363f002e2c800208001750292908034970998004408000c7044c80801008000fb2ba6a0801e0804f3f0084b4800c08005bf008b7480480809d550008648122593998002802c8c80030,
  0x8f791500002480145142a4004e0800f4700ab08801ea48a9c004c05745c00ec23563c02ca080041900d058814e06185400121880580012080004f08003fd043e250014212d2c0010c2094c00140800a31005b9c803c081485500032c8036088e513000110802838aba0004a2dd7d400100818a8700108c800c08005db01d394802628f17800e808046d3003408813a080048101ada4802e080299b001d8881345734c0007e0800089080009740619d001e08082c70005a880b804ab98002c0804291019fc080a008002090800293013981001e02a63c02be233bf801e809214f50000388012037e4c00460252d80014509f60005a08008a502240c806608002832d272080280803001047af0805634a7f400160800373027fd880a8081ef3d000498801e0806809011d548050088842900004480b4113be400467c6ba8001808023dd000c48803008060df0064c88066649c740044,
  0x29b60004c042768001e0801079016b24803208001c1012d488024080063d08dfe0800c08008ad00740880f035e2e8000a080227f0215f4800c17ccf40014088d87b0000bc800a08005294b054080180800f430492308072080004721948c80c6c4752001580ba29002e20807ce5001484803408056e700141c804a3995b0001615005400620e8dc000281f73100006084bc40194080120d08dfc48042193f28002e4e816c007a08083a70008088052024cb40006afec18000224b6a40010092ae8900000c802a080121f39c9c0808cb75cc801c00203e803540801cb5001680801e0d32fc001204b66000141cb568000a09da04001a3938b0000a08005270b8c748068080074b009be48048080045d04234c803a08016ed00f5588038080026b04df38804665049c03fc0800e7500207c800e0893ebf000038800a173634009c,
  0x7da58010208095350072c4807c4daad4003c080071f0026dc806e08003df0ef07880b224e46c01e80802d1f0005b48040080eb09000dec800e0803d7b002d9880220833911000234801a0800e090023908402080159100e5cc81a8081dbfd000e048072804168000c080003b0800115178ec100080809f910006d080a008004cd005bb080020815355000484804c0ea98400c2081f18d0000b080120802beb001cc480a0080047f8dbebc80120861e07000168806c08004430039f0802a261c54007a01e358001e080546100058480166b0ac0003608033a300126c804819eb6400d40802383089884801e52726000480a3f9d5000010800608018130146cc8084080715d001a9c802e08003df016f2081380804b3b000e1081ac080045d05639884309bb8d801027e5c0400540e8f1400e6080019901dd4080163160740032083a987000670801e083423500013480121ea8d0006c080011b010bf8802a04288c0042,
  0xa0a48003a4da0e400200803d9701d23c80782db69c004e02906800be08001671e3e1c80f22e3f1800600c0e48001e083e05900050c805a08019310019d88022080374505268c808a080007f630d8080440c59a8001698259c010e133710007233cf3c015e57c2300258080374f06bf60804c5e13e8012203820c0012080100f0026e080400c38a000242841d80024080035b00507080da080f01f00130c8028082a199000684805a29e2480014065ad000a8080008b08000ad0e9f21408207e9b401c408045ad02c51c803405c34c0036080586f0014408024023358000e01db84001e080055700586085202967600086143e3400b208009230392d0803e20be5c001c08008e10156cc800608001b7026010800c05a8e801223c8f0c000c0800b5707e904804608016f7001bf0801a415bc400a2080014b4ec6688048,
  0x25073c006a080159b33619880cc08001eb10722080ce080016702abfc80d60823a8300055882a8438bf800040800025065880801a0a2c2c004e0220d0001c965028006208044c9004ec4805a080040f01d9008028025a70004a50b78c001c08019151625c48008080139d00366481ea080296f00f600830e080341300a3348012080006108554080040d828800620800d6903172c8118080045d09126c800242304000882021d0002a03f5340002081823900063880160982def00000c80b008002a53e533c8016080235907c3208002067384005e08015c50327608090080c63500084080747485e8027a03ed84011a0801b4701bbd08014aed70800300800ce30014f88042c3368c003408001f708007c900b0f5006c080570b00068480381648fc001e03f6c8001008002a1025e188036875cf4018008001c1009f8484200249fc0008080015b00bbc480287041540032,
  0x2b9800008a9503f4001e09600e1000030804a08016d9002aa480700800287076554805a5cd5b8002608d3ee500002c808a039d28023803a8d8041a080229d01161c8032080d91b0043a0802a0372940072347698002e08514f900012c8078082e56700021c802a082aaa900091880320800cf702feac805a080078d00ee90803010000e301ef50800a080010108004a9016a95000208024d9001268800a49de4400121fe78000365e8ec4003608010a502a8e8800c08001670103b0800e058fc400820ae270007e080174104815c803c08b61af0000b4802c080c371000224813e082728d000148810c9c85b000b408000c5014a788050083cbad0002f880120829ac100034c802a080009d187450800c4ac70800300808e91001838802808008210126d8805010907800900220b8004008099c70007c8809c08001a5080050301b511015c08003c752ee8880c86c0c58006cb590f0000c0809ce300f7e88246,
  0x800bfb001c6c8196028ce003380800883073010811a08055a900bbac82d0698d1c005a34832800cc080042d0168d0800c080d5b9002a58801c080183b050f408066080166d000a8c80441211440006085764f000160802e080c56b001be4800208aab33000080803a080438d00102c8036080febd000120801e080b9cb0002048024073a640080663b24005e17ffa0002408001f3007ed8804808000d30136c880300b6fe8002408029470074a080124dd2ac00082c9da40282080059300b008865a1995bc00f01d7094005a01d120000c0804ccd000d48801608009491b879c80de08005a70f4aa0801ab49844003a08019990057d8800c080013931ae20801e084ab4f00003c800c1dcc9400020b8408002426e300003a08001f700c9b4801e082819b000e708042083ed2900018c804208000b3cd95d8806c08044a50108908036080d631001fd4806c442bcc004e0835fe70000908048,
  0x800071080009d37a9a100840804c93000798804203816c002a08001cf0b42408006080ac1b000fcc801a0830a2b000400806c080377f001a0880a0080031d0082f880120386940012080b49d0012608006080385300a7c4803c1c74e400087a37f400520801e4d01e1f88018745638005611912c003c0800a5701c36c801c08000ef080035506a7dd002a1cf9380050080071342953880420801e01006cac800403a4340026331370007e085176300005c81c20810cff001c108700081b9790000f0805a15b72400180c4efc009208005f3007468801c080015d08001cd0545d1001a10a474009a08065110003788042161bd400120824e110000c0804e0355d4000c170e5c003c08001b1080024b018ffd007a08023f300602080220775a4001a052dd800060b83e40036080044902cd7080100800eed010b30809008016cf01797080140804bb3012fb8802808614800260807057003d648012089073900011880de,
  0x2dc1c8015601b18c0126080011b08002330234f1000e08002f90ebf1c8024abd1fc0016080a72d00d20080360800aed765f9c8078080325902f58c804a080434f000e308070085af010000f0812e68b0f4006008071c30151c480420825f3d0007108064080f977000c788080d58168010c152d90044619a87c001264790000a008003b30105c08002640cc4004c08001cd77cbbc800e32aea8004c0800a5700c5d08044ba4dd8002809c759300001880901b3588002408043af0007b082540815e450012388028080534702bff88072080da9f0006b480b0080085f00a1bc805a26bb40001e29509c00067b054800401b3f180024030cf00014040ee80004080ef4d0009008074381e6800280800d1f004e4880e0082c5a3000bc88054c39220006a08e464004a4fb74800041f2d50002a0806a910069fc80ce0804c33000a0083de0808f5900035c8412,
  0x80037705a0d880ba58203c005a0384f000cc080138700925880061e9aec005001d434000aa567980002080014b0304f48006080007f08001f7081159003c0800061026f30806a12023400b008023a71137bc802a0aae1d9000008800c0807663002b9080d208227d500023c81a80800ed120337c8146042e30033cb050d800240800805012e50804c08054130071588024080016f0413708084089f76100001880262eb97c009a08003011fd3888090080cce50076f8800608085ff001314801e0379e0007e08001192482a48014083816b0000dc80d04950e4000e08000a39d880080300800ddb2490a0802266738c01160800a9774ba90822e080258d0a8a0c814230d9b000080812b8700424080341c3cc800c808f9c800a80803acd01ae7881cc08016330050a0808608921c002ea13178000e0802a8901b7e4800a020b68003c8b0e30008008000bf080017f118f1100340800dab5650988030,
  0x5f5380026bbff2400de08000c508001eb180d010042179ddc001c0803eef038514802a080036d01d010802a0803571019a1c8008080061100445c80f442be8c00ce4cf1a8001c08072c70189f0834a11c36c02d4a254b40054080045d004bcc802a0802ea505656880540810817003330803c29f17800ae081880b00107480ae081a9450000c080b0080b821000ce0807808026ad009b90802248e04c00020809f530004a8800602867c0022080007108001af029f890012c1f62c0048080006d0800277091945004a0d2950004208020b9005a5c807e2712d0000c08204bf0001888048048cc800129495d4002e08006a1057ee8800e0bea84d000004803a080831b0062e8801285bd5c007408197cf00020c809a0805125000978803256b9b4007e08001850124e8850a1465b4023e035208010a8c3efc003a0800101c75a2080303f0840002a08002d70150b48006425ca00024,
  0x14105400184ae74c00120801d390079f88030080173303a9f88030066348000e060c64001006f774000c21e6ac005006d8440016080010f0959888078036d68001aa72f540282081c6db0009b0803a080146f009ef482360808ca700035080400860c3d000030810a086534b00013c80be5e8a2000b00800c95064a008034ce2128003225157c000a08013ff006660805a0df0a400306c5bec0014080867d001b448052086f40008c067b0800247b236000480816183000910804603159c010888f254004a08011810674e0805208b67c700003c801e08002f900ec4080445acf6801b403ad1001b8080564d002ea080e40801da7002fc8829408007090c84708058080d28900294081ac60d82800d88e0c280010080008302e158802a0801ff302c34c802a08010b102ce5080180900c0002004c4000022080259f02a1bc805a,
  0x80d6e1000424800c0c7406d000004804e085f5fd0000a0801608003b300423c801e08d8b800627b9f1c000c08352df000184802815ed9c00320815f230001d8803008135af000758807802717800300802dd3000da880480445480054080163d08db0080544c6f48000409a410006211e05400120bf76800040aede0001208001cd08532c803c5760fc00181f9be4013e097ffd50000188074080038f0202f0809602c96c01fe08008150077488016080856d000294810493425c00ea0de4000058080029304d61080087f544000226e772c0008028a54007807eebc0426055b100024312a180022bde9340006862c98005408003135398b0806c0802f5702fe98802408010f305fe50800c08006230fe71880a208023bf0013d4805c256774022e40e5e000c60d39b4009a08001a301a6a0806008077050005a0805a,
  0x900b9d00001c801c0801b3107ed74800c1c433400b005c45c03ea0800a9304ab78800c157cd0004c08007c34d1e88802c0810dd1000f4080760e5d1c002a080045d18e400802408061cd000558800c751f200126080013703ce648044080033bab5834800c080020b08004070146b5002208000c5080014b026971000c396318008a0800427020acc809c08004630b7d5c80380999c7f000014830c080215b00c8b480dc08002a138a48c80200800de70a645480120c3d48000a08006ad16a79c80122f9af0002408014330071b88062080e8370002fc805a02069000a608039250171b4801a0640d0003a21c2c400200540dc002e0800611004920803e0345d400d208005570b174080a608079d500c1448114082029300132c80cc08044530011dc80cc08739a90000e4831e033360008075286000b408021a10a4c788232080285b0084e480365bb8b8001a01cda400586a992c009208001df0331a08006,
  0x802ba5000720803008000a304434080080410b0001e080c9bf0093c480100773dc001208182c90025b0800c37357800240806265008bb0801e0801163003cb480ea0309c001fa05e20402ee08052810063b08046080e2c10023dc80365542f8006008001b1080035502c269013e0804357005a2480e008e74b1000034800c080398b06bdac805e080210d14dd0881640800c5b09ade0801e080052f02d0ac801c08002ab2b4e5c8014080ac09001d54803c45ae940070080085d095f3481020844da30001c8800c080006b20ceb080900801c4f001710801a08050fb00b86c807c03acbc004a21037000c4035028012e083afb5000244810e09b87001f6025b6c003815e98400220805dc1005970808c0808a4f0092f8807008377e700004880c80b4b0d3000008814a2a983c006c040784002e020a0000aa08098830018dc805202857800a4080003b04dfc0814e0f7d04002008005cf21320c800c,
  0x24b99c002e081842b0013688032ba4714002408008ad0080d481b0080355100893c80c0082464d000cc48010727a7c009002165400420493680026574714005e0801ebb0af9e0804e189a5c001807212c008036aa54013808709d500005c8306081309f00078881aa281f5c002e080286709e0e880988d2be80066aca8ac01f80804945012fec801008001b704920c8006080019102b6b0800c01aa480048092e3800ae08156470000cc801e080063d00987080140a40ac100000880160800e2f056acc800c0de99c007808001152c8284803e4b275801c8241b980082080548f0116ac837414b4fc018008025bd00106480342d2f1c004a080009d01c300800408000fb03436880483d0d880072057aec002609755800a608e764005c08027b300503c805205a8100014019d080042080d60f0026ec80180801433002464800a,
  0x2523e40002080024b0066b8801e255ac4002a08000b50196a8805a1a1eec009a082aa150001b0805c083fa6d000118800c08047c30063408058297cf0004a080387d00565c804007548c007a08008db0947788004094f8001680813f00164518858002a0429bc050a0801b91001d80806005e3c0003c080219500b5d88066080016108001b70746e5000a0801ab909ed18804416aba000460800bb70022448014080538100e14c80460828600072034254001a0800bf5001e588022095acc002a10f23000ce2327740004080c8dd000204805432e3ec001815528c00020384d00046080011508001af01f5b500060806929000bb8826c0800305080036d012201030a61284c0060a3656c0018083f49d00006c80a20803f7d033f1880b4237990000e08007090de9d480420802a8301301081020801999003224805a0801a03003c3880b80373f8000c0801a6b09f690800e,
  0x84177900008c803a08007bb02ac90824e335654001008021e905e05c804a080f3d7000200801043d5e000b001a6800036080e6cb0003ec80d808084a900c1ac80b208b50000780800b230042f0807e0800ffb00771c8042080008b01e4b080140811f630002088108080025f00db6880b8185e38004a03f01401180300b4003c080024100abe482f408116170045b48006080792b0004c8800e0918ffd000034802e08001c90087c0802603badc007e2a1238007e18cca4002802accc006e35dbb0002807b780000e081188d0012f480400b3e4400020767200012585e3c004601dc10011408017f3048768802408002830270c0801a6b20c4001e084c19f0002308004080006b15f3a8803808002650800347006c9904d2051834024c77160c0138d856f4003252683800180800a390120f88022080b8f9003a8c80260803c89003f9880a20f75ec001c,
  0x22a0400385078b4002204672800685aa7480024027950004c08015f710a47881380e0e08003c2324d0001408033350109d880640803215003600803e080677901ffac802e0800f17005898802c450530007c100001146003881fa1dc344005e4b1368034214fa9c004e376f68005408172000c8082c64d000b50807614fafc0056080fe950001a880703299e80014025b70000a0808acb001be4802c15f07400420801d3f05ec40803c1448f80004080080f3765c08146080047f1d7e148120080d26100013c80ca08000890d65608018098c7000440738c80120080002b79623880be04806c000881871c00821a6cb80104080275301d7b082b6080508302c79c804e0aa6b80020096788008e16593c0018029a2400b0080156b001624805a080285100bfa8802808014cb1f4ad8807e0800047685704808c,
  0x3e9d80024080175d001b70807e98a9f4000c56c2f40048100006d220544800602ad0000466dc3ec001e0800097017fe8802c0800fa30ed9a0800a16776c017008281f50001c4810e028cf001b61ad7cc03d67501c801ac02d8200034084c57d0000d8800208eb2a7000044800608015bb24fba8801c080042d0a58d0800624236400629735e0001608c4def00006c8030080127300105c804e0859e97000168802c0800443036fa08028533070007808445cd0000608006080d21700012c80080cd28c00b453d91c002a01d7b8000c08017c900c9b08052080d2e9000204816e080003b0ad7f082606eb2b0001808006476790c0810c08007e138ea28820608209290000748018080472f004a0c80dc080788b001134802a2230e0004e0cc0e401e8080b215001dec802808009492075c4800208d1ba90000208048080661d0093b080cc09f57800d80805afd0084288046,
  0xbe61c00120db4480004052860006e23f83c00c6080544101e568812c022be004841f2df8026c080637101e400808808000b5106410800608066f50015cc803617d768008c034be0006008031ff018ce0800a1fd2a4004a08004bd01685880641f2bd0000e0784dc00360aeb67300000880160800c413bfdb48042080023b07b228813a04be8c001e0365f80088080139f0018d8801e080038f0df9bc8012080ab9d0002b8804aa9e1ac001208677470000a0801808049030415d080280815c1f00012080180802c93018090802c071438001e1ffa5c008e042fc005f40808fb70003a88048b236f80126b58ce4019e080003d2aec408036adc31c004430e74c001808031270009a4801c08012cd0668ac8020184b8c002e0e9958000c317430001408039e5001168805a080011b12516480c6080275f026f98802a109ae4007e,
  0x80501d01d950802ea7964c004a08000df047c0080100c0ba00074080022d015c5880460fb0dc005a0973c800740800a13002e9084f80812b810000e08192831764011208ced4100004881640208d000120800a1f002894800a080075726029880c69b89bc00020529e8001c9acef000180811135004aa0801e086129500006c800e43a488014e085abd50000cc80240ce124000208001eb1590a0800a043b84002c0b22ac000608191150004d880228b2b6400504f9acc00220516c000a238735400fc08102170032c48396080001d330f1882ee64332c015c08009f700258c800c3a3e3c000808028c10014ec8072080394d010e88802e07035c0006080011b08001910203110036800c0400ba716f70001a30bdbc000c081f5fd000134801e0477f8005266981c002c0801fbb0d162c804225a9480030081d6470005f8801e,
  0x8409c80006bd7d24001608000a305d12080440930bc1000028800c080074b13dd80802e080033508005a700dfa5005a347bb0000609a992d00000c808014bebc00a208005270144e0806a09ff24003c08013af02457c832408040b104bdec81500802c35044a84820659fda0016c080005905a918814c09622f3000010803021323000160801471014a84804a5b2a3000602a6970001c080b31100073880060800f9514bd0480366397e0008a1b8b2c005008006f715412c809a1ae098002c08192d30000e0804207f66402100f776c01ae08000a7080016701fda100260a147d100001480408caaa4002408015050550148048080a12f0002dc808a2122080102d46f4c032c08010790061948004080215f0009fc800e080064795d4e8804008002c5006b8880440312e0003a080254b0142ec8048080085d1c17cc801808084cd00168c80080bc675d0000048084081802b000404800a08069710117008008,
  0x82c843000180803c0a6c3800660b1aa40018080266f046d4c803816499c00120800aab0ce7b8808208082f9003384804806cef400740b253400580801a21000b34808608113e30002c0802a2649ec01ae2a4d7001a008022a300677082f8081037f000d2080141ca81800164c91dc011a0b1888001a1391ec0012080004733088080060805855020d7c807eadb358006408000a308000d30bc9d1003e08025cd0012bc80a217bdb0005a27300400a6080006102607080c2081da19000a9c803a0800a8500c7c8807e0aecb4001a01d8b800600801795000b6880160805fbd0055d48006080161513437080661a976c004e049a28003244e2bc0042023a8000302a632000523aec0c051810874c01c6087233d0000c0807808003e50800679006391005002a43000120805e1b001a2c80840517f400480943ee700001c80b40804ecd0003a4805a,
  0x800029080003d16f1c5005a080aa470018c0801208002e776e42c8002034628002a0f5764001e049678000a31b2ac00781f7d6c00260807ba1000818800c092f5e900002080760801c810031d48024427dc4001e08000c106771080020808d230011bc83a0080161902b9a480542c8b3c004e0c7f3800f20801e7105d704808e08009434426f880540800059080006b3fc1810054158748005c08133730000e0819808098b900251080108b9b300006080dd350003b4806208000b31d0f00803c02c48800fa087386d00009c8008082b7dd00015480288a267c002a080035903a62081100f46c000c40801c8d0613c8804e080e0f300020480960801ad5001b90802a5efbb40002290308004608008bd23cc7c80b6080172300b260815c08004eb00360880e208002d70ee0ec801e0802f7d02fd4881dc17cbf002520a699c015a0800043073728801a378ebc001801e274001008007f707c4ac802a,
  0x8021dd0101e8807e0800067575034804ab7cd88004c0860e89000030802c05e958003008003d12a1318801e0800df3157cdc80180801a6b0534ac80c408028db05b0a4824ec35b18007608008cb1e4dc4802a08036cd00151880320798ec006c083a2170000c4802a08008ad0b006880d00944b8d00001880c8612e680052080086900819c802c288bd400400814d3100333c802caab60c00820800a49037950802a74a3cc03480800e1d005f34809608008e1002340809e24b944002414afa400160800449060090804835f580001408286c100006880ba0810d53002104802808002dd00c5dc801aacf8e0001c034428009e0800e87032834806c08008711102cc800408001751706dc804429ed8401060803eef053f28802608010f11d5f4c8388080008351bb8c802c08003fd3e1154807e0e7db800e4080142f0f1d008238080010708001750db6f1012208007791707648072080457f00078880280805f7b0008288012,
  0x64ed8003039fb88009841c648002a082392d0008a4808e12a4b803e408003fb4428c0803e08018d7001dcc8016074a78000e0808333000434802a0ba658001e0801a4d09e8548004027e1c00380803ad50021d48016083dc0900004880380860a80046080327703e844801a0f767800585ea868007a0a115c003c08056330303ac80540800dab00667481860800a850039b8805404aae0025607b26400b61229180208201d980012084e7a900003c80320800b5702251080180a864001c0080011502f34080a20802a40180b3b5e40020288a0c000a0803b3905da98819217d0fc003ca009440008033cd40018085214700032c80060d214000660800e2724394480060800e9b001448803408000adc9b580802c9d7fc8003608008f50ef44c80a6080149f01a91080740800ffb1e52588022080011501113c806e2cd7180328,
  0xd92cfc02d208001a5080026500b6a90084080aa35000680806008005d5006340809a080332f01c2cc8276080f94100192082722b9c0400427b0e980018b2af680036080f1ed0004cc8034147f0c002660099800168ef11c001e5e008000900801da50941a0802a082f8bd00012c8072ba9a080038080064700683880700801337000d08808008048590012988030038eb80028080138719786880380bcc9800c616208c00e80801e3d0066b482c6082ce450003b0816cae18d800aa08164ad00022c81f80800ffd00122c803a08052e501be4080200840bf700010080061516f4008e0801a69007b48805c08027a70127608042039934002e0801b6b003cc080060801f99008034809001ed14002608144ad000ad88010080f2a7000888807a0806607006914802208003fd00d4108018958d40001429acb8000a0828cf70000fc807252caa00048080790006c08001f70ea5288558,
  0x82b06d0004e08110080271706f140802408003d700b2e8800a08028d5061ddc804e0629280018080d6e10001988008080db1d0007a88012aaf55402fa5aae1000dc6cacc801400800fad12d56882aa24111c009808003fd43e52480360801aad1cc55880100849d8003206ae94002e3230e800862bc954000a0850b490001f880900805a67015ac8805a080329f014d24805a080004fda34c0803c627eb800060801229001e6c804a9d4d68000a083589d0003e483ce1cded8001208080410001f4806408020b104455c802002ee44008a24b69800540803e0f0638f080181245a0003c032c380226732f54013a04fac80058080004308002a106c7c9002c036520009c15a5b8003a0801981009f0c80180803ba502afb4804e1a69b8000e2c0864009a080079d09a90880065a5a54000e08033c10013f0801008260090000908050080026904fdf08022,
  0x8d2e3b000030807e30a584009008020c50015e483022bbd70018a0833229000504801e08000ad0800577033d2100240800481ce04d8806008003ad011148801215218400020803bd703403080400800871036990804a08015290035e4801008049df00126c803808058f90200e4801ebd2590004008023270035d080aa08055b700041c807e080387100d340804e08000a708002dd0fb20501a810983c0026157778000410000c55efe00801e69066c007e51d5d8003c2e167000441d8318001649d34c008008001f30eb574805407652c05b60804a1d000678800609d13400b408020c3014ba4801411e16c00540633ac00048f26d4006808007e1008a048058080051b6eba7c800208002f5005f18804e080025103dd9c80300c6464000a01c96800540801b470a6b00800c11ff28001e08015651c9b6c8036080258d0009c08084063c18003e79006400ac8a29940102,
  0x26e304002e080c8d500906080800895b93000020808808000610567f0801a02119c000a08007ed004998800c08000350913b080260816493001acc80580800833064e3c81100802e85016ae483721bcd90001c06cf48006611c61c003e0800e1d148f1080940201d8000c080a3db000330803808078e50002808048568fd000ba0800a1f8aa5dc826879ab14004437fda401cc0801a1106d0a48030090b3e900003c803e02c770003a7e10bc0012240828002a09e64c00320800a6f00262081a208cb7402e8021a8c001a08474bb000088804608011a101832480200808cc500094c805e080006d0fddd0802c0ab324900000880480801a87166d1881260ad224008a05f8b8012a080058f09bc9480a4077d5c006408013570199d4804a061ed0005489946800f60857a5700002c808e080013d4e98a0802a0800fd1000f6c807e08007cf0067b08002080059501cc64805e,
  0x80109300b868806e031924007e05e3d002e80811fc90010a0805acdb9940024080026900931c8012080011903f7c080dc080ff2f0001f88018bc63b8002a0c8afc00140800b23002f8c80580801e4f00252c80c009cb19300000c803608034e1000540804a024bd4001e080033b02aef0808208005b302738480740800e7501c83480de0802cad08a548807682419c0084080065b003bc4806608001df00910881500800115076938813a080df69002e1c801608001fd026058811409eca000da0804031001574808e081d4010000f0806c08002953af8488140083fd99000038803408006a1003570802c094dc80012080c3d1000c4c8082063b7001160802bf901eab4807c030e040038080323500600480de0800a850032c080de7f32f4008a83d95000460800acf018ec4806208a4d290000a080a80801faf0029b0809a0801aab01a3dc80d808001fd0a9f1480380809dc3000b8c825625cb9000c60805213015d7480a4,
  0x61dac80058068dd800960490bc000c08008a5b7c4ec800e0802ba9002db880a808002e30800301006bd904b04d37b80012036844048c08001cd03fadc802e0801ff3000a50801801fec000120800c5f2ad19480de0829acd0004208044093f380034539bb0001203f654001e615a50001a088394000c0433b4001c080017f020a0c806e0802159000e50802808003010094e0802a0fb25c00b6028ea0004602c8d40012080240b019d7080360c1e0c002401dc04000c082471500027c803e9a3718007e82e84401d8080037306dbe480d80801ee300d01481f83f0b94001408083d500088c8028077e14008a0800043070cb082e844b980001a03c884003a01df58000e08005cf1d7614805208047510127f8827c0800e570abea080200803ec3008060800607c01c000c080c97d003dcc80180801541000aac80769fb8e0000c,
  0x4b29dc02e8024c2400d20800b8d0088f88056098c6c00420487d8000a08003ad767c1c804408002f508005170084a5026e0804111004740805a08f4bd900003c808004a554000c669cd4001c0801543001434801e0800191027000806008002dd008640801e08002514755e4801422438400300800329015f5c800c080032b11ac1480066ad4e80018020768006ca51c90002a02cb54012a2e7718009831527800ae080305900dc24832a0b39680312855364004003cc3c0060080011908001a50571bd005a0b889000240802a5500f8e8800e081002b0001c4809c0804dfb0019b480040634440050080010129b7b4800a080018504a148807e08033f1005c94804e08000f101d640805c086f2ab00002880640800047d320c0803c080307d038568805c0b32d0001008001512650508006084ed3d00015c801a0802a65000550806c0807c1b009d4880041322d0001401e5a80030,
  0x499a0000c248e1800180a497c300000880068b7854002219ddd8000c0800c25012ed080980800d3f0042808028174690003e5d66ec0028713d540032080033b191f00804c080108715e028804e06a254003c090d5b100005480660800dc91468388036080113902580c80380804d590037b48162049f28046e080039700425c829a0815e21001a08802e15221400140800d3d0c529c80640804021031164801e22a1f0000c02aac8004e0832fa700012c805a080006508004ff0353b90020080795d0006e880105fd558000c08001fd009ab0801e988e2400260308c80034080458f034f80802c09efd21000008801c02cc70001e0806f1f000e1c8038080099b00f394804208000e904a2c0801c0800aa9002b3880300cc6780096204a2c001e080050b00834080180b5ad0006c0709c800bc0803fdd002e40800408089ff00c0d8801a1af84c0022080170f0ee74082b2,
  0x80161b2e824c809e0dd518001803a918001008000e5021d68800206dbd4007009095400500800dd5027f2c80a608012d1014d4880fc080009d196200835cbbf29800601431b800040820b4f000180803245bd7c004808031090033bc8042080010d08d0b8828e080ed55005a1c81bc0803275006cbc8004081cf5b0011dc802a080089f343608801808022390068b880500806b2d0005488064026b800002022b64002808003fd1e16bc8014090164001c10218c003608043e1011520803e77c044001801fc64000a6e21a0003235a98c004008005ab00348c81ce41022000681672f00708080023b007f40801e04d024000c0832ac003008016d3000c8c80700ba05400182347440042084dab9000168800c080023325d3a0801a081a2db000094804c0396cc0018199c44006608006cd00aed8801e08000ef02f814803c01d5ec0002,
  0x80006b0290e880540801a2d21de60801eb8847400440800773064dd48054080bfb9004d8c804208003fd099bb0807607afdc000e9c6428001c08030fb00177080c0049ad0001e02b20c001e0805eaf010e188012093d40100003c8120ab84b402c6080033d074828829a06b23401780824ddf0000b4800808025930013ac803402bc14005054838c0004080049d00fbdc80360854a2d0000d88060027198021808016190228088018080013901ad9880120801d23016bdc80288bbb6400320eb4e000120802429007684808e0631e0003206677c004c0458f4000e3fb648019608031f70074ac8018080006b16c08c81ce080008908001d3073bf102720924889000014809a0913495000048800608000c501424481e03ee644017a08001cd12364880140d4c5000040800191102d38805c01ecb00030080e1350002b0807e0803c0d00e8fc802402074400e40800259009b6c8028,
  0xc6e6ac001866344400ba0803055000d98800c0800511200dc0800c46c84800aa08017bf009194816e083f9af0000c8803c4364800052020154000c080022d02747480120800137be8ae080300e3940001e080001708000350f28150012080478901bae0807807bb70000c080040f9bc6e8801e08002930133bc8002080269f05fa98803a080033b08004090122dd004e080009708002cf022789000e288a24005808024cb001f2c8048085436d00009c80120804339025c38800c057c300032080139104ae7c824a080019101f93880384d9828000a0814e87000714809609d059d0000188054132960001e70ef84001e0800e750017b880540800313011e80811001eb60003c391b6804b0088140f0000e8801c080011b188730800808004251facc080ca61e5ac0152c7f26800660802a6d0041e4808e0805fc50015608008b81ef0002a080307d05968480100901bf300003c802a0800971024318804e080e4eb0005648012,
  0x30c60008a08000a708004cd059b1500020a0798002e0800dd3507234801e080493d02f610806e5e47f4006a046a4000140800943008e48804e0835d37000394804e0802b69017a20803a026c34000e07ab90002442d438002e080220301634480140802afb006d94800440fcec001402215c006608085090003e880764081ec001a0800617005e4881ea080eb5b000ccc86f0028e240044d43c2c0034080036d0085d4801284c4e0002c070d680052028be4005608bf63b000028801c08055b1004bc081108d6620003629d67c00120826cef0000b0800aa3788c001a0800c410a38e8800408003fd005340803016cce000200801aa71562e08102081dcd50006f48036080083f00af90804208002810d9c248264087911b0000748390083d71d0000d481da0d4b300046b01984000e0801a2101874880104d1708003c083728b0003908024051df80006,
  0x80135d00efdc801a08051a3004ff0802806546000507328c0011e0800e8f0023f482068751f8021c080009d0ce14081c83278b002521ae394000a082fc6b000198806e15ced4001044897400180805a4d0005ac809c08003479cdcec80480800fd32600ac80620800a6709d840801810f910002e0801ea100162c801808015c501c4f4802a01c7d0001404c2c8000a06e8ec006c03bab400300805d310005dc80208c176c000c03716c003608015bb1aabc880340805683000e10800c0b73480048323028003274b004004e080052f05450880b20800167289d9480480875109000114805c08b51c300005c8054082341d0003ec804c0e396400e409d194002a080058f01b9608648090f3000020d1bac000a080f0e3004ff8803c08001f7646140806e7f7b6c000a10fa10004a1d9aec008419111c000c2c559400be,
  0x1da6800b4232700001002ffa0005c50570800b4087f5fb000140801e7dfdd400120c376000c06ff0e00058080080f01dfd080200243b0005808216f50009c0805039e06000460803199006954802c5214c4002408000a309e044802a080230900442080220800bb900a0d4807408005cf1432dc805408075b9008c2c8040080d74d00024c8006080069d01314080b0080025f0452e0805808ce50002a0d4814000c2045c4002a081034f0038108012080149f0305c48042a876f800181159f80044071c5000ee085e3c005024839c02c82750c40104053bc400f40681540114028e9c018805336c0028280df4003e18cd900010b09370001201d25c007a02ba98002208003a107464c800808277cd0002a4801208004fd814ca080ca0800061043dac80383d51f400162fa0300066,
  0x7e69c0264593afc000808060f5001c3c803c080052937fa6c80a8080310301007c80048e7cc400f008005ad002a3c8030080470f0166ec82b408016ed00112480780802a2f0035a4803608005d501e69880fc0800067a32aa08016080081500ef9480b00ba0440016627618006e08014d50060f4803a097c08008c0804ccd00fb808066083ce7700017c805a08006ad11da0080280803c5b02f2b0801208011a50044f48048080b6330017ac801408005d101b6d4807008023dd00084c800208009d9016ab0805e08001b100d194819a080006d09140084fc548178006c08002570135f0802008ea889000010809c08002ef081268801e382bc4001808c6d400244b49fc00220804c2d002dc080386b61b00012080103d0011fc80700812cf1000b04805a080023b05f11880440997ec9000010804008000bf0226b08030080055730e490804e0801f9700aa0480f62c5fc80150080033d0084a881880801a17023af880ac0805b870064e0829c,
  0x80558500092480080800e4b2aa70c80180809299000644800660b58801500d5a1800d235afec00060800293005ca8801e080123100d084808a10e0b80040080002f8f3c28800608004d50f1b54800c83610c00f80cd7d4001e080c17b0069388006031d9c000a01d568033008004cf0e8b4880260800b93005aec80de51176000c04d2a20010008000ad0860a081b202a4b4000c0807fcf0005bc80060825c7b000898807c083976900006080600800cc701b120804445ae880070080025f1e5988803608024d9044b4480084b61f4009c2f29c40124080011902f904815c080027700dbfc80565cbce8001c036c60007858a790003e081551500013c8178052ecc01bc08002b31559048030080c197006b34805608078ad002ec08028cb3bb00038068f0000060800fb502173c803c0814f5d00143c801c0801af30073d4808c468e84001e037ed000d6,
  0x275dc00cc5ef1ac000608273d3000228800e096ebc004c0226bc00a203ba6000320807db7000a3c804e0579a000ac08005f304567880300800b2d0042a8801a0870a0b0000c480a80800e5900450480281be04c026c08034570033d481ec08fa52f0000348006080742d000488801668c604004e0800dd5003930801e0801549089ea4806e0800a9f007e6881d4080ee1900083081da14d48400a2171148000a080b7130017dc804a02d8f00046080017fb1d824811c0802a65005a7480840313fc004c0806f2f01ad24802a080230b017ec8803e168dc400285a108c003209e0a63000008802e080004326bd94803c08065f300792c802a060c6000420800137080033d01bb4d004204453801145988f0002a08024af03dbb484f2356238001408006d302f1508084c86c48001c1975b0002a0258b4003e05f48000dc0804e0b01363880080859c9b000028800a,
  0x22fc780084025f0000040802b27015fd8800c2b03e0000e0805f6300147480540830a0d000524800a0a83a801040800c3100200080160801c19123a2c804a088868b000040815c080849100669883580804193001cc88018a79ef80062080493d0003ac800c0bd04400a2026dc801d4ce98a0007e2cea14002208000e337ad608012083bac7000294805a08007370146b881020829ec100006c80d208002e7bbde20800e0881a6300002c802a1245700046082ffd1000234801e14d1c80008081adf5000658801c9cd5600090459180008a9f201c00960800a21004d408002080dcc70005cc80f091160c03dc08472a300036c80067d7e58002a080685d00047480020802417005e40804e028b04008e080549d028908810a0800c9d499084805ab1c1c001508baaa000d2af852c011e08002770b5a408078080116f004a1080120760ec004808019c70019148030,
  0x693e8000a0ab8c400140824b6f000bcc80300813a3f0003dc80064e77b000060339dc001e080b2b7000d48801c080079d079a10800e0677fc0010081603d00207c80680800313029d8c80c024fdfc0274081dc3500039c80300bcebc00540805f270046a480ba4f1a00002608174fb00011c801608000b587bfb88030023b3800e608111d30000ec80e20bb51800ce0813ecb000c44822608061001a632481400de04b128001e14d254001e09e00d900001080300800101012f50801e071f6c003c029c3c001c08374b7000294801803a16400d808028bd085494811a0812ce50003308074080074f002f1880060800a93001d14807c186b1c015008007734b2d8481b808069b300031c8058438e6401280800133080d1c80fa01a8e002ca080048b037fd4804e195690000e0803c85000f1c801e085093f000058801c0d54e000080864a330002308084,
  0xd9dd80030080160f0c6598850e0800989006bdc804a08055ed00042880428b5e2c00420801639001e50800c59f428000a05276400d20802a9704d9a0801e1dd41400120801f51003840803e089482b00002c801c6135b40008033fc40016080009d0847b0804a0800a670039ec801c080004908a1bc807e01c2a80048080128f0134e8810203303c050008000953573ec8070d0ef6c006805e9b400300800d01028124801003941400ae081e44b001488802008000ef080032901edb900d8080cd5b0002088004d324500038081fa39000500801869de1000d60379a40180bf652c000c0846481000054803c085dc1100009c80263db188000640bcec00242e4bfc0030044af40016080015160e4488006ad415c00200809a1b0001c481a48498cc02fa08026ad0009e0800a081437d0000e48006021fc000b608003730097ac81f608023090014e88128,
  0x3b45c00161cec48006208003d12210b4804e080082700c518808208005030189b482fc082c011000124805201fbd800140800a490b774080f002d760007608018710043748096083b4df0002e880500441f8007023443800ec05645000b4d52258002801bbe80048a48ae80008080069d007198807036d1b8006008015671f7328803608824d100009c80120ee278004408a95eb000020807008188b90007808224917f7800d80509080058080141b0454f881fa080e4f500043c8070021ffc00180881c4001e1ad9d80054080103d11c2b080f207077400162079600014080035504f898800a080bbb1001f44802408007c9726e64802c0bb4b9f0000048120081e0cb0001cc80820800ed10210c081ce62c3c4002a080337900117080147b345800040800f294a2e60808608013af260cd4802a08003a9253c40801e08004cd02a124802e8464f80110,
  0x2d5900001008009859379e08006080af8b0003b480380800c6100f2bc8034080016f0800259019dc5002001f4ec001e72b9800022083a24f0005ac80560aafb000189ef7e0001e08480c700020c80fc080a223002f6c802208085a30039d880ea0800e6b00d4f4801a08358eb00026080cc21762800540800aab00ab2080a89e33b000340fe83800120839bef00021c8012037c2000723f873c002408057ef000c0c801808178cd0004bc80080816dc004e405698000a080e1bf00342c8066627e88001e08017ff1848cc824808254e900073c80c4055f14002608095ad0001e88250a8d608003604758c0026080993100a6c08096a2e0e4006ac91ec0001e19d5a4001e0800cc753e188800e08001a3031a8c807e039370004656202c039853aacc00ba08002e3006800800a0801ecb0239f4805a13e498001807cbd800548756a00026,
  0x895e5d000090810a021074010803e8ac01a20892380014080119b303f408028080002f080045d12f391005043c5b0007c1621f8005608049d30009ec80160800049037380803808005db08a730802a1b380c004e08000e905702082fa07781c02c808003ad04f014806e092f605000040800c771308004c08003fd113cd0804e1ba164001808005bf1d669480300cd794000c080007f461a248042080022d00b598810a0adec4010e081c853000b988126098a6a900001c8088092949700000c80180800a310599c4806e080043f022c708016365b8c01e80237ec004608000c7053178804873192800120835ea900014480360807ca3006468801a0c2d571000004804602d2e8000208111bf00215c806603b198000c25d860001201f654001c080035505ab048036d7f9e80018080167503b05880180807efb00283880480801d63153a98803c081c83700021082f4038ec803a4,
  0x4ccc740006080035f036678801408063b30116c0801e0901a5900001483a07b97bc016208032b3000900800c082a281000198802608a4b8b0000c48042080427d026d588004680fd000742246c800720805491003fbc8012526a200076080033d6ba27c801a1b4300002ecf7d94001808011832f670c8012349d70007801a3a001380851967000330836c1d8698004e08004b1043074800208023d500bf188036322ccc0010081885f00012c823a080253d0499088012139c2c00140824d2b0000f48024032bdc0022080a6bb000360805c08085d5005fc880405884f800e606457400180ef6e4003608002ab03e20080e2403f74010a4268f80060d0d33800d2086c1d500008c826408032f90014ec809401eb04001808000832ce1f480540800fe90154ec8054091fec0020be5b9c00ea79bdc0008208752e3000024801e0811abf0003008018,
  0x5fac0002a188a6c003c1d75f400fe02d068014a03895c00100800241d41a5c802a0808c9f008e50803c080052901f5d880080b0888001e08007cd022bdc800c08046e500c20c804208001a53a17508016a60464005a08006850397b08350080048b013e10809603169400e8080043f0302dc80a43a3754000a0800c830521b8803c4d0c40001ea050240056080033bd9cee8801611b1f400604536cc00ce0800b9b01cc30801c08006f10031f881d65f3504026444692400041c5b1c008c0800cb900daa480224d6940004e080006d0260ac802c021c7c002e08088910004b08012080063d03bdfc80245e3b54001a416590002a080023b310cdc81a415a7a4022e0683f8005408000b54476b0800a08053f5003f24801e2833200030080134f0996008008080051b9b663081660a62e1d00000c80542080d40012087adc10000788072,
  0x80041b6c8150801e2a88f40232081edf90001b0800801ba00029209315c003208003e50e15c880547f703000128d349400120812faf001fb8801c08071c30023708018a214a0003e080031d080080f0076c5001e0c4bc801140800043080006d08714140180800b0359fed080120800e7d0401d48046080004908004fd05c0a10050080103d1874c0805808003594c9f50801205efd4001431848400cc08273470000ac8034080076d1112f48012108ea0006c0516a8000211a0d4000c0800577005d14800a448ff8004a09a6e4000a0b271000320800e870147a48046080e7530033008014080175d0150888054878e700012080020901165c80b417d02c004e08000c1015ed8803c08b0300054385b6800c63a8af400f00441ec000c23240c01cc0801fe1000b6482ae0804723009e308078102880000a080004904d2bc807e0801bd9003090801408002a109e6788004,
  0x55e05402400800b1b00ea6c80080800e710013e48034b2d67c00f6080e84b000168806c080146b002640803e080017f01219c80de068558001e0802077004b4c801c0851c400a20861513000090807a081676300022c812008004b10ea71c821a080015b032d48801205886c001a08012cd0012108088c33c00001402b1d80036d90784001e08027190071908058751380001408a302b000058803a1b8d840360020a0c02d6aeb2f8003c825f00003208009a33fbfec80780805fbd001f7c8052080824300694880080657e80058911ef80036063744000208010fd1273788072080181d07273c800a08017231cb660800608004e1a5e18480800808e2500019c806c08df43b00001480701779cc018c07a52c001a57af100036087002500005c80240646dc006c08018df040ba48082080011b080037301fec10062080005306e62c803c9a8cc40012080e3770001a08018,
  0x3d949c006c469a8c002808002e791a4fc802a08003fb00e538801420f35000540803ae1002f6880303466a8004e0818427000154802808034190007bc80020809527011338800c038200002808006b900a950810e08b9e55000024807801974c0030080215b048624806c0819903000b7c809e08a058f0000d080e28018dc001a080a1530002f8806c9f24e0007c027f480402536544016849995c001ac72b60000661ba34000cc791d4004870fab4003a0b5668008a02637c00360800acf00c4388030196098005c080064770a020803008012af00ecc080580c369000201904900006022c840084036c0402280bcf44016e13a9f0000c08044230003e8807c081006f00030080600c9cc0003632a0fc00060800c6d064668806c2e5a5000149b9c080040081e87d0005e88056ceb8d40190,
  0x8012470137e0802808003cb022dd080200f19700042099ee8d00001c80d60802bf9000ba085462c0724005608043e700324880061077ec0006083de85000050801e08156fb00053c803a494e20001405d8d800060807a650007248010085997d0001a4802c03280400426ea9b000403b5e30004a0807d5300415c8048080bbed00193c80480802011003fc480340372b40096080b23f000eb88024080021d288de0802c08aec850000688012cd333c0024080016f03b624803605e370003008000b508000df0b0f91000c060238000c08007b52918208046d27efc002c029474003601a390000a040a340038085942b00007c805a7a2dd8002a28c18400040800bfb08ca0c80cc080041b02fb8c801e03808802ea02eb64054640e058003a721f440074c68fe40022193c680032ba1e14000a080531d001650803c212aa80062,
  0x80049d01d6b08040080033515efd0811a0dd8740002080008b027868803a0800c9100558c802a0800053076ad080122d51cc0026083d471000080800408004e1012c18803c30300000380800287074c5080ac3800003782558c01201e8640156080045515f1f880da0801f0f00799c80a20804b49004790809a8b83fc018e0803c4f000520823a0275e400102b0ecc002008001b70e3a948028083bbfd00056480a8350d9c00b60800265a26ac081d401ce88010e155aac000a02dd6800a202f88c0050080a6df001cfc801c0802e57004884800c02b764003c023c1c000c08001750302c48014080094d0c5adc800665839000100805cc300b670807e0800293038b44807a08006fb003da0803c0ae548003a080df4b00533480e40800e57177354803c08013f928a8bc80240801aad02d78c801801db7400aa0807fed000d28806408000bf46416082942ed3e8011408098dd00bd908038,
  0x81e26500008c8012080067f16d2b8815051d40803b40811e1b000cb08034475a580014080b37d0081e0805808000e5053a3080260b327c00340802f7d0005c48170d55c14010e4800002bfc3c2c24cb655c8003c080134f004f90809c0800f670980d8802208029ab03d9ec80420b295000305bffb000126414b4007204ca280012065afc002a1173f00008080eb5b0001008012080160700238c8004024c240014080ebdf00115c804c0800f0d0034bc806c0807d5900057c800608021e900ec10801ea0a6c400240803bb900d3a4801e08016d9000a50801e08036e3005dfc80620812f010006708070080013903ae3081440418380230200f1800308553e8053a05d41c012c087a6400460ab2700138356b80001203b04c0020169ccc001008003e523e14c8006261ff0000e08038c50025fc8046080619101627880e02730c8000c,
  0x26b0a802e00801ebb02c17880120ccbc400a208389810000f080020800eb7015fdc80c4080011508002a1027b95004802e374006608046b100055880420801e6d16d0c4800c08000f12a9c84800c08000fb06f9cc803c42b58c008c0801e8f004e2c800c08000710c36ec804208019fd007a0880780801f97004858801e0804b65001f54805a080368009a080de41000e0480082a1f9400bac8dc10009a08000c708001d30f398500a20818c6b0011e88038076228014e107e2c02d80804a23003824802e04a82000680f09d00100d4bfb0000c08004ff1408988068080006d08000e90556e90036aed1b4000c0545ec0016082c99900058880080e3698009685c3ac00ee080ba410002a083668cb224003c3ea72c001808009f519e564806c080222b00fb7c802a5736c00008086290005408025970014f880360805bf10019c4801608006d90026708048080d4a500222080140800281026a38804e,
  0x80017f65796c806e653060020803b010007acbc69c00282a56dc002408030d70780248014081449500010c8006ae0cb0006c08009850ec8b8802a0800e7d01eca480c62af1b800c408001b1015150803e0e423c012a080402500084082f020daa0002a07b154004e0800059080025102cfb1000a080009d05867480a21f26780048080377500676880420800101016314806cd74714000262c668003c08ffbad000050813008070c70009308038080013903e12080fa08007ed00bacc803608000ef0282008008060fb0007808128d7000100803a30f4bc000e540070004c03cac8005a03438c0036094507f000018803808016450041c88174a6076000069ecad4000408008ad03d17c803e01e970002807758000185ec2f0000606e16c0078080002bb867ac80140816e710010ac8006080044907a62080c6038ad403060854d80048,
  0x8018d1002e5880ac08040eb042f00810208024190c8acc80300338c400020800683034e58805241e8cc006e08022e101928882a66ac0dc03460800d030189c0801408001d3100f18800a08089cf00288c80a808018a70747b4805c75fa1c01420800107042eb88020085cda9000038803c0281c000b40d4408006c08118b5000580802a1f9534002e0478b0000209f214003408017ff0012b4800e08006413bc2b8803408043a9000960802608046f90010b48084b66a5c008e0803ea105e410803808003590881008006978b840028080f0350002dc8018080a1750014ac801e4372f8005608042f100d934804c04de2c001e0acd2800302d5fe8001e0801ab908b404801807df4c00f237896804a2080007f0239c4802a0207f000380800c895f0e00800c0800623b34b3880340df3800024084f78002a41670c00021a7c200058080006508000b302b2f1005a,
  0x817b7f000988800a65b31400300d72a40060030a8c00d802b0d401f20800029058740817408000c108000e90481990072524a9c00140817e1500025480460831ddb000240800814683000280804717001f208024208ba800502868f8002a64d174001e0a3228003a06185400900829b0f00050482f405ee24029a10e648001a08042dd000c1c803c08108d9002d1480120800b238ea52880040857b6f0002a08092082bebf0001e4804208011a72fd4b880c62aa4fc00060fd8200042085cd1d000044803c08004e10254ec802408ede6b00001480720804645018a2880ea05e094000cbf110c001c080288103cf848036080368b0013f880b408005770f6600805c0f6da8004008093b5000b58802cb9ad100066138e3c005e20e45800600a1da8003c1c6230006e081c2c700013480720801fb5000ad0802808e920003608012fd00360c806e,
  0x8042890502bc82be2d3540007a08009ef004ce480040804e05003d14800c07c25400c804fa9c0036080161300c1108028081a0cb000420801e0553a400260801091015b98802e080089f007464803e0803925001b808018080560f00061080300e1a30000c0810b5f004b688006080045d005384803a1c04e8001e0800269022374801401d2fc0072b39870002a5a955c017804167c03b60800a1f0303e0835a0d91a4001e081443b003550801002d7b0007802226000060808a850103ec803005c7b40024034a04001e0800107080013d058351005a0fb8d4001e0813633000a808072080009d080038b021ef5001a02fcf80006090f23d0000148028080015b023d0c802608000590800115049641001eac8464002a055910002a080751f003bbc80828e7fe8000c0800fe902b8c0804e02343c009c18b5440014ae808400160800277005f2880840801a17001a708044,
  0x523998002c08006b900f350804201f2a400283b31b400480800c3100747c804a022898002408000bf080013d1e9f1100283a7460007a031904002e080a26b0025b0802a1d649c0008080170910450c800a082b1930000a88068049d48004284c16c00046a43c400de080187f1efa8081bc0807e730001f8828458000028d7f6ac1fc0806601000f78808408009895f430080560803b71001ffc80160800191080028d0205f901da0803bd7018ec48042080127126bbf081700274d0005a088fe40018167864000a09fb7ff00001880389bf72800640a45e0001a14b90c0072081f3810000e8802a0448f4005208070c300fb70800808010730053c08016073224006e080c81100128880160802acd002d2480da01c538008a080b0b1001ff480721679e000300801ce1018c80803008039230006e0805e0800ffd005d24800e08012cd00c2988078081efe500051881781998d802d6,
  0x1bbf4005a089c2030000488050084481b0002c8832808004eb7a16d8805459b4a0008602d46c000c78ca6c0028020db4008a047bc8005a0801acf02e7c48164b175140222026d6800400800251006a3880120800337107e5c801ebc15e80006082c287000114803e041a500034080229103c7c8800c0802665000f9080c60824daf0003248020085f4110000ac801013086c00c27aa700001c196f9800065cfb7400322dbc780066775b8c00660677c000c008001f7074b40810008001a31101c0827008010f100462080140512d8006c2075e0005802ba70002a0800d79004f2c80ce0800da308be408022080087101bfcc80380805053036d7c800408449f90001148222080019108004e1021541018221f71c0030be0d3c008e080b28100024080680f4bb00016080432700065480b60c2ae800be021ce4021e080003b058960816c,
  0x4bd14003008000f102108480360d0b18001a080033d0907cc8004080632f000c3c803803811c000c149adc009408003f5005eec805408f8bc001e080205f00c97880c60800d13014bec8044be1f5400b4af7e04014e41c9a0003c524f8800606e755800fe02e034000612872000540a4c38000a089151d00006c802c1d698c002a0804c6102ae6884a408035bf003b30807e04ce34005e0801147405e2880ae0adbd4005c3a54b40004080404500084c80360801df9017df0800c0800aa9be357880863b6fbc0270080181d027dc48058080b5ab000b048018080029306eed480729ce658000c0800eb14d2290800c0801ec5030df8803208803570000a480d223f470000c080163d000b78800a080010d09dd94805408210b3000ccc80060807c310006f08050ad30300078063640000a1038cc0012d0903800a20803cf1000414806c,
  0x800d1f01b804804208004192d9ba0801e07478400140800199080022d00b39d001c08085a5001f1480680809b2f00a31c802e070ab8004a080ea710001c480760801faf0852788014d2f5f000d601976400120802cef0314a080140347a800880801021000df8811a08091130001a482340ea1740578b0f594000604e610002208072550003b4804a0fd468002e4603bc000e08000650e668080a008001eb08003a900da41004808005990181508014025b980030080179b031a6880160800a3d0596dc801266acc80038080094f407728809c3fc41000162c1c5400260b50b80018111e18008808046f9000708801e03cce4003e1c3c4001ce0800cc702a14c80e4092c2db00002c8276094072300001083a28a863c006a086362b0000d880020802cb3002134803a0805ffb0002a080ae0d752c00060282480006080253100755480180800e1d71508c804a3f66e8000a,
  0x80a7b900b0c480240800a633f258c801208030010005e88038080c34f0006c8804208004cf01facc809a0f5a9000120802c9f0bff94801203a278003e081c61300011c83e408002f909c5e481fe13890800468270c4002c0513640034080010d10e24c8012080096b1a980880a208005c900e9f480c808364e50000748022100006d42e6a080ba080019102750481bc08042e302d87c8048047ff4002006437c007008001150a104c80380826f53000064800ad32fc0004808001cf02d5d0801a4c028c000601ff100022080302300072c806814eedc001e206260004c0b7ee8003c08007db742410805608141ad00245c80780803bb9001cf48366644db8037e34c42c0010080157f0312fc8038100007f21ef4480fc5e32f4003abf8470001e080101f017a84804e01ab98003c0800c9503b8e08006080094d01a55c8008084d98f0002148042019ac000180803e2f04e7108016,
  0x2dce70003608000df099bf4802a03def0006c0811bc7002358807a0ace7c003c0803a0306c3a48084080010101ef2c800a080f4df001bf0800834292000180800283017050801024ba300068a1fb00000a0809a57004a948038092abb300001480781578a400820800d810062e880140800c310012208046077e5c00801c34740004080b8eb0044dc80da284c6800723203ec02f8080236b000b94803c080348b05a8c4801403d35400040806caf00096c80360801e4f13db50817c333d2802c401dfb0002a0802905000bd480e208004ff2b1238800608017f302c8a4800e080017f08001a50964d10072080033504517c8046080033b19e300800c16e9a8000608182c500030c803c08001990236048012080009503c54080508267e000d6b71a34002a07e4e0015c081ee570008b88296035b3c002408048190427ac804605c7d80002080417b00313c806a021ab00006,
  0x216984021e0804d3300c55080c408474fb0001f880f00305880192080017bb2b5c480440642dc005a0d5f08000a03bea4017c08ae2c002808012b90028d4800c2eac34002007c7d4000a021600000825391000461a16840014080621700085c803c08005d100bb94802803a1c4001e059358003e080385300287c80420800139080036d0182990168020a38042608245dd0001f4805a0882b17000028809a080dbad00336c8036032e68007408caabf00002081da08003972110b4806a0800d2d0021d880120800a7b4e28bc80300800ddb003d2c8036080045d0a2438802404b960000208021fb000efc800c445e8c00040810d2d000144804804c284007a080010d016688803a1f6c740036022938001a0802a890457548076080057701e91880683d3198002a080011500ce2480940804b430006b480e6bd8e60010c0805f27000438854803abb80034,
  0x1cac9003480801391023c20824c09a2e802c408007b501720080a239d3cc0028080025f080050900be5d0014080016108003d100acdd00060885dd5000088800439fdb0005008f35cb000010803a6a665c001e080610f005be0800c03067800780820ed30000d8804e9abce40048a46b1400245b8804002a080226300915080180a182000382297f0007608008338f6514807208004490103e0803c06efb80024042d200098080059f19c2b0800a2b1574002a735138000c68f37000180800593163b0080d40804e79001748805208000670a19f48002081627d002b10804e26309c00163d7118000e1f31fc003414f33400502129ec000a080015b013a10805a087501f00003c802a08021590844988006081864300158480a40458740082081808b000210801a06731c00160d6fb000480804339002e20810408017f30073a8815a5f90dc01ec,
  0x81360700033080fc080085d0a6428801202d5940108d858440246080358f0007c8801408007bb005ad0801808006a3301ac0802a08291650002bc80360800757007780802401b0f8000408010bb00cff0802633f3bc001612d188001a870d84001c03b6c400381be804009001ea4c0078092c9d100003485160641e0000408003558b0a58801402c890002275228c004870533c001809df140024d66794000208033a302b82081009927600032082924f000d6c800a030708004a082467700011c82761141b800600acb5fd00000880286bbc38000c0802359000f00802c0800053042f38802821ece8003808008f5001c48803a0803c1f004884801e08090730013c8800c0800035b06b20800e5ae6bc011e0bf478001208004250083ac808408548ed0000b48012080001d08000530e2cf9002423ca90003c1f5eb8005a8d2b8c00aa,
  0xb7108001408115cf001e70804e0800f310b6cec80e80806ef3005dcc800c03cf2401d6183b800018081e29f000a10807005f910002a08006cd01c1348014088cdd10000348052080295d000ed0806c0800ae7033258810e08027b904ca94816e0c07800174261498031a1b4a24000408014992b601480540800de500621c80020802501003310801823c680001e08007610ed13c80283bc13c00f6478e78006c0800359085bf080260800d550b8394803c288a8400c6083a279000220800623d84400a011ba640176084d9cf00033880a6931704000601a6d0006caee6e8002008019cf000ed8802a080083f1a43dc81f2080149f03c500826e084a0d1000114804408041650003d4806609c4429000010800604219c00be02d1f8005a0800d810314c4805c0806cc700841c8030024fec0142080006d03e058803c08001151f6080815208030b9004a14801e3656600028,
  0x80bb4b00265c8190080ac4500a3d480a20800647531bb8816401cf000004084ea7b0001f88092176ce400160800fb500fca8800e080058104c3348028082b0e1000c0c80aa13839800a88c765800a6124e24001e0800e5700c0f0824019a97000320827cf7000ac48006080006d026a2080280814ca700069080bc02b718000a758d240042035dc0004a4c79ec008e0802353000e10808c0801d71003cc88084081d79100167080340850597000048804e08a447300005480ec0358c40234267bec00e40800ef904252c835a080138b009350802e08001a51902b48012080035b0332d08014080211311480880481588d800d007363800b625af74006408015c105a77480120aef0000120585fc00861d681000280800167142c808014080020904d548806a08013ff0070bc802c02a1dc004608005d102fbe08018081656b00021080021e995c00220947edd00001880a8,
  0x80da05007fa4827c080f0d9000234805004c6340036080118d0b02d0800a5ce79400b0080026b007f2480182ee394003a0c8a78008c07c2e000540a03d8005808cf6a3000018800808004bd69b6a8803c62b4c00030351fe000960855fe500010c800608297bf0003f8803679342c00063f4e100094080280300efe88002039aac002208021dd067ec080680877bdb0000b0801c6fbe6800c6058d64003804fb7400a6080413b0004b08026081f03900037c805ad9ac9002520264ac002a08007b500384880180800d1f1c15a8800c0d97b0001c021948003608311f30007d480420809257000a988042c79884008a080091d0018f080440802b99001bf880a24b11fc0222063f20027a0813c3900315c80200800c95004a4480820b29c8005408000ef03bd00802c153848001608000c1031dac8014043dd4000a27d2c0010a,
  0xff9a800963a550401227644c8016e794f14007608508010000c080240800dd30825d88080863ee800340801c73069d50801208011a501f1048006087c171000060800208011450355ac80de08030010030e0800c2182d8005408a37ed000020800a1dcf94000c080132704d4548050080f3d700166c80580bfa9c00d8082dac900057c83745fd53c0004035634000c08033a3000ad480721f30080114080099b0074a084680801979030990802608001df00b5f4800c0804cf1018dcc80127dccd80034080025700d4a080200800125080031304d7a1001e132d54007e2b4c38001c08005ab03141080546e5a5800140800d85050de0806049d260000608024fb06976480360eb32800180de6f8004c08000430800295057ae140d40800a39cf6e08800c0804c9901d360800a08001b102124c803c080014b08a9b48032080015d0d3cf0819008013bb05547080480804283017d00805a0881f6b0000cc833c,
  0x800377190500804409c90ed000008855c080008b08001d308a0c101ac0805639000bd8802e01a94c00420800bf50235c8808c02bed000b2026394000e082326d0002f0801002ec50002408a23fb000018804408000e50800295064c01004e080001d08001c147e835002a08207f50008b0808a55a6cc001c080a4590007ec800208005d1058840800a08008ef12e634800c08003d18f0c348006080096b00ce28803808029a109257880d8345b9800220cfa8c024e0800b1b02e208813008003970bbcf882e807b4680396080010f01e8ac8002af24e8001662766c004e08000d30800337029821006214e72c002803c4ec0008080146f001564800408015f7004794805c08013ff00945480300c45e01000004806c080089b6b99b48004191484006208285e5000db88006080071301384c80240859d550000348006080016f0395f88004080a759004950804a1ab8d400540cce33700000481d20837f070003f082cc0807fb50154a8805408006d9da3ff0813c,
  0x3e25f401c862f41402c201d3880218100002f94e3c8808410dcf000be080c4370001748012719a300012b2f47c002cb334340010047c040098080002b05367480e826580c0038c9a0dc00180e72a400282df26400382dcf040022089bc6b000030806208044ad03bccc80120800ac1013eb8800a03c96c009cccb16c00920807f61006838800c02302000ac080001f0b35f8806206c7cc054c082fb1f00004c81560801051365d808012081d1e300151c80420aa2c050000088082d1339400900a4ab4005608033fd0148a8805882b1380030b1631800180806a75002ef8808608038d500046c8016026f700020929450000a23907c000c7b7a7c003808019791c1b64800c080088302ea9c804209f633d000008800a08007f705595c8072056b200050045c800012080729b0018c4809a080582b026cb88114,
  0xd2b160007e4ac034022a0da950001236e5340022080085304447880cc08a5dc300003080f603d92c01d479a1b4000608005ad0140d080320c399e70000048004020c04005610535800520800c7700e7548068d00484000a0801069123990803808001c1145be0800c044518002a0819a0b00182c8072080028101417080640801e07058068801891f2480170080977f0060b880f40802a0100fbd083320800049080007146117d0208080363102f85c800808006df07cf4c801e0b1df00198080073705782080e208001250223d48018080316100063c803608055670009c0808408004a3bf7918805008000ef08f21880300800e1d075068804c08008cb0499208014b86a18001003b86800140865d0002808002e7013f20802c0806719007868802813e108000208046450067ac801c0802f0901056c810a058f8800040802821003ba0800c0a0fc800e4072f00002a0e31840098,
  0xc35cd40006081413d000308804e081a2eb00012480120808927001dd88012066dc4000a04e9c000d4080037702da78804825350800820824e09000144804807754400244a004c001e27489001d608003d70046dc82ee08003df004df88084080808d00202082c408000710800167199539002203e1cc000e0803c1703d868805a080c73100724480282eccd400660800fd100214880725d978c0006080083f02d8e880081a30980016080e5a3003ffc803e0800517051700800a0892b7500006c8038022594001694575000a21c5a44001e024cf000300bc250001e0800db7002904801e53e5a8000c1127a000600801bd90025208066080e0170047f4803c01b06c000c08002a119b30c80380ec58400160471a8002cc7fbd0000a1610c4005a080fff1000318803c081067300027080cc0801f970007388194cf9290008401d0f80094,
  0x384f000020801c2b003e3c806608ad21300002080221ca10c001e08007d36746a0808423908800140642d0003001d2100088080009d4b894080ec08001eb0800727009cb9003a01b144000c080005903125480260802b69000fb0803c04a488005492369000940800239128ce8806e080028d02aea481b60801ba701060080fa0800565061f5c821e0800071080057705087100dc08018770040388020090bb5d0000388012084d22d000244805e01f8a800065cac24007a03389800a2c4a6fc004247239000220800f2900714c80e007ab4c00400800089080008b246355022208030e506d188803c2b0f50003e0ff67c0090024cdc0030082adf1000c04802812d14c0056031a1800100816e170005e88320d94678020e0ea90c00c801a374007063516c001e914cd0004208006bb008094800608030d1031bc080da0800665010834801e7aa3700006,
  0x800a6321f53880f60809715002a44801608008592fd7b0808c0800419481fd882b0312d38024c081b9fd000c608192b779ec001e08000c1052f80800e0834c3100007c814a0913f00090083b5370002f0801e3ccc34006a0ecee0009c0800265053e0880c60a44c3700000c80381d3804000a01abc8008c07dec00012082f6d700005c806415168c0002462b9000228e7bec000c3e540400125e44f000060809ef50004d48050023b3400240c7c54001847535400d608070ff00120080c808000ef02d250811acab7dc015c23656401960845b8048e22c4b40034124a0400060801dd70a6398804208006f712e93480120802ea3021720801a0800c0b00178c80780803a6702bec4800606b9b0004008006b91bad108078c45480005c08017b3006a1880c0030518004c9a1310005413d778003c08060f5008e508030,
  0x80001718ad8081a20806f9d0002ac80f208912eb00002882620800fa72d6aa480ae080028300658880a8080cb53000be881c8080108702101880ae0800eb7325a048032082bcc100006880122e0784000c0803637029e7c805a53efe8003a616df4000808156c70028cc80060862e8002408014bd04fb50801e08faa150000148012081510f0001f080ba0801d7d00425c806401c044000e0804b13002ac8800c2f8a00000a08000e9080033501b9cd000808000599d87fc804c1defa4004adc0fd000240807c49001a3880220ed8f4011402a27c036e0378a0049208006f701c934808e08001012acea08014080392f00b218801808018b303ce1880460803745001ddc8054080289f03927c801a23c92000061488c4004c046f8c00300f94ec002a08010b108f8688044082e60f0001c08010080135d0019208032054eb4001e0dce8000066ee72c000a156120000c080059f017a788020,
  0x8002e787528081400800d6919460080f09259a000540800139080020b02105900104e07c8000c25a7c0002608005ab02eff4802a01c7e00070080006b0449408006080743f017bec80080847b070001dc807c07b0540012080011b0147a8804a0801c4f0016248022080661d000630801e022b8400180550d4004203e340006601ab4400f00e54ac00a2080285d0036f083c20e339c02ac0671b400069f0cf8000a63d8fc004e47e3f80006096521700000c800c080041bd7f0dc80549e08d400b4080067917e62c8038060fa4000c02d5bc00100812ab700035481b00803ee10399548002330fe8003009c838005493efb00024040b28000c328b7000240801e3d001f88800c24f3b000166146f4002403165c006e08060cd0045a0803408019490008e88002087e5690000c4809c02772400ba04e0b80024,
  0x783310004808003290ac5408010360060000c7285c800500800a3900486880120450740036080e48f000bc8800a01cd1c0056080076101bd2880186fd1a800cc6b7370042abb0e6c03b60362f000880803b2103138080180801cb700189080300802287011d3080080803d1f02026080be08221d10000b48104034fe40004399fe400080823cd7000ebc801e08001b70265a880460834e4d0002c4803808045d90003ec80160800c6d0b676080860855a2f000134804c08333df00030c801209ae985000018808c0800251008600818c7bc8c8004c043710003e08001a3a8025480288c3fdc00b008254c04380801b3b00089c809a08012fd002280801421837800100dafb8000608030290017c4802408006df085d048048c1934400020807ba1000710804602990400560df408014a0800fb31fa2ac803a08000b508003f506b911001e1e147c00240800125019d948006,
  0x80681101b81880e4082533900007080480810d93004d2082100801dd7000e80801c58a0e805fc0f565000460808f1d00036c800c080b839000cfc80423e4f18002a080290303423c801a080021d3cb3e0804608206710000848018082dd9100006c80120800a61ac7c40802c08028f703c748800602033c005208017b90034388078080009703fc188048a11fd8000808022730073d8803c081eb51000110802408023d5000da8800a0806139026c7c805a08002412b4e20c02a084d14003002cb2c000e45839000a0080ece90001b0802a0883cbf0000cc8006080d9f7004290800e0696c4004c058944009e8471c0001804d1d000161c3bb400560c4838001e26661400d0080177708568c803203057800d208051110020248520045b64037a084068d0000a0817a08164710000a48004080003b15c48c801e393a3800600809b170001f8800608004a90655bc80060802fdb0852f08020,
  0x558e1c000e7496d800402b1c880036173dfc001a03f358000a0802e7f00180c801a0803db50045d0807e0c9694002a14a1c000060801093005a34802a080035f16a260800a0848b710000b480088becac00160800709005550809608028ed00bbbc80a20801615002be0807e08001af0278ac82360b270800760800ae5421164801e08003a100a53080260826407000fdc803c0800dcd05c0e4803010d5fc00160864c0007a14033c0042080489b00054881e00800823002338804c02b5f0006e080153d02f68c8406089d62d000018802c0804cf3001ab080220a0a7c0024100005337dc04800c0826fd50005dc804a083d1a7000098802408714af000050801c080afcf0067f880ae1d759400603e5c44002a0802443001068800208095390003f48034080017f50469c80920800fbb580d6880166d06440080129314005e021990003808010f10f3f20801603d044003e,
  0x94da8100001c8370043aac009c94b024026a1000025090000c01e15ffb4006e08000a708003e501ca19005e567d4400380803833001334804c08054b300885c800666a5a8004e08003fb4c64dc809215ed28004e357ee4006a08007f751be38802a,
]

theorem S0 : RSFrame.seg 52065200000000 52065200998010 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100141144010415154011400011410100051441501441154410415054011504511410414445455501445010455414050051401415100510504055455454110451001450054401515511451010551145050454450051514514415441411041110454155551450455451500551454455410115451551555451455455155514455555551110511451555415555555551155451555541555555515555555555515451455551555455555555551555555455555555455455555455555555551551555551555555555555555555555555555555455555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555455555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065199991808 0x0 D0 7610 = true := by decide +kernel

theorem F : RSFrame.finOK 52065200000000 52065201000000 52065200998010 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100141144010415154011400011410100051441501441154410415054011504511410414445455501445010455414050051401415100510504055455454110451001450054401515511451010551145050454450051514514415441411041110454155551450455451500551454455410115451551555451455455155514455555551110511451555415555555551155451555541555555515555555555515451455551555455555555551555555455555555455455555455555555551551555551555555555555555555555555555555455555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555455555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065200 * 1000000 ≤ n → n < 52065201 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065200000000 52065199991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065200 <= b) (hhi : b < 52065201) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065200 52065201 RSData.cov b hb hlo hhi
