-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065286
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:49:32.151002+00:00
-- url     : https://prove2.me/submissions/e2e948e0-df6f-4fd5-9442-65dd4f853351

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065286. Every even n in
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
  0x9e3b5401a4080019900cfdc821c4130bc00600802fb300091c803403e544008638ccc00058037ef000c608052bb006324802a2d2790003c02ede8002a080103f01056c8018080642100267c80185374a4000c06939c008a08026dd031b18805602c00c003c0800e8f02eb3480105ae94c000605ee48008a082bbaf00006c827808033a300076c801208003e514d0e080462c8b6c0002080010125c150800c0a78405000008801601b9b4001295533801fe0840f450003b482fa080ab730068b8804a498d64016c0801c55033b4c813e08008830031b080900808fab0019b08008080b1e50001a0800608003f503ba5c8010080146b000aec803005bd640002034eb000040800989043758800e11165c000c181c240030080098507684c80d8213d3c001626e0f8001408325630000508036413b540024242fd400a008132f100288c9622,
  0x1b3230007c08003c7158fb8805001ae88001008011d71470a880c22977e40358021624030008032f3008ba48014080175d000f1c802408029e900c77c800a0800d4f15c60080500bdfe000040800cb94687388176081c14d000d1c801e0820cbd00013080066dd02c00b808017f51bccfc80480250ec0038104e4c008e096209b00001881dc08110930001608040080009502f5e0803c034f380002082b31900005c804208000e903b420800c50d398001689013c0014069fd4000608011050024b8802a4398dc01a21581f0035c6ad1280016080096b06a2b481320800551030d38800c080006d03543080a20800c9101b3cc801408022bd07f29480480800e750226248082063b70002c02fc78008408001510fb1d080d6238e8400140b449400820801db318fd38807408000710800293151031020808014590b694080480541b0001e080065b5767ec8014021a94012c,
  0x8010a300e3e4805e094ba8007808105190017888050080009d08002d7026439001c08037f304af7080380e3ea0003408dbc9d0000788032097e603000014800c11872400a80800c7700f5b485b620ac000014379d180066c0742c0004081aec1000abc8042080bd1d0001808044080650b000d1882801deb1800aa0801b2f00621480b20800095044340801e08035bd052f448026196528000610d5cc002ea91af0003605f54400061dca1800865db83c001089fa6c0032080051b005668818408001f32c55c082fa03159c007a01c0580064068eb000bc0800443034198807608296a7000c0c80320801f6700abc880780801f5116c88880220c63e400380801a4d176fe4807e08447f100024880b408061e100cec08042043d8c00dc08010c13d5d74818808018c7001514801008292b50005048006082179f0011e880180801da70015a8802c0800761008140806608378a90005448042,
  0x801ca5014e8080180f1f50001a394aec00160685b000140803e57000a78803c3ba2900072081a73b000a7c801201b6b800700d7ec800bc03a0f000be4fb9cc008408000e508002ef017a9d00140804eaf0003f48432045d60038a08004093c3b6c80f4191a0c0090910b8400260807703007af88018627b4800040800115080082301344100240801c8b01e6d88018306528002a020724000808020ab01c63c802e137e08001808000d30140e8804a08220e500133c804605182800082211680030579058005408003b3099fe0811808003f5078990804e080049d0161348014084c74000a218478001807420803d81c6d28016e0845df70003248108080501d00f864828a080040714268880060809bb700540480ba96b518000c3e66e0001e1aedbc002e178d28003e08c47400161463a0001202718c0014,
  0x280000563f36cc012355500005402935802d2019f2403b20808641005eb080e008005f323b0d0821008011d7005630803a09352c300003c804487a0fc0018aab01c00060807e43000d28804808043bd0003e8801618a05c003e0800053080020903dd01000a0854c490002f48042080060706e11880321203040028080005307ce0cc01804ab74007208002ef02c760801e227a0c000208000df080058f0281e1004681f5c40018080002b0bf124801a080ac45001090803a0800cc74cf83c801838934c003008005091fe3fc80080809c35000d54800404ce24003c083507100006c8060080042d0120cc80de0801949000d2084580802ab902bb7083640219a8013e080162503f90c803c424fec007408ffca900005c8024043ae4001608001af095868801a080109330a3c480480223e4001e0812d2d0039f8803a0220bc001858f0bc003808099e50012bc801eac5fc8002e083e76b0000cc8036,
  0x263680034137d900002080227501c81480300803bad0070f4808a0d6e980106080425b0003b4843a0adc0800f608063f50018ec805409fa7c00a8080030102341c801629daf80080025138013c100015b027750803e06755c00d208015c10932b0802a0815aed00230c801608026cb0dac70803608004fd04311c8032084f2cb00004080227bc0e400060802ddf00369080b401d4d8000c03345000540803b45008928801208080770009e4807a0fa630003a0800f670361bc800808001c1d7a24484e00ba3a401ba56f4780242a74134001e25cd7800240e3770000a08009f5001dac80181969a4003e28e830004008002e30082b08008394ca0001c08096c10008e880900952663000018805a1a874c002408039830003fc801e17ceb0004810000114aef8080507a8360002a01d4c40090080089f0038fc80280800241051bac80fc,
  0x1b59f0000c08005db1c8ec8816c1495200014080034700d748802e03456c006c92e8e4005008001b1012f04853e804828004a08071db00334c801c0dfadc00a808000a308002770aa1cd003e08397b70003d0802e08023530164c480680825d1100038c831c0809bcb00a854805006e7c4002a08808a300002880721c7774006a08006531836c08030080015d0254a080740ae04db0000088012080251900092c8012080ed1f003430803a0805cbd00051c801e967c8000060800b5115f2c4803c056dfc0050073e2c002806d3a400363340200024080076d1403b88008089348003408009eb083be0801a0800f5b01cc3c804803f40c0010a0773c01f4080b50d003f2c8118c0594c00060800f4f0fb71880540800083095a308006080018d00a37480260814a1d0002788024246730004c0801bd1079f9880123130d400380805ed9000d1c801068da14003c08033830011ac801a,
  0x7bf74005e0851b2d000048806e0800e5d016dfc817e1f2c0002ac08008ef018d3880b00886a9d0000288028080037308005ab007699002c08039a100722080124645cc002a95bc7800060802ba500611c802a3bb62800fc2b5710005e94cc14005a0269a000420b41ec006208798d1000038819c080158f1b7aa080144486780046080a93700018c8014080485b000724818a0800347229d1080ae08015c100eff480388c809c002e082035d00013880180800665094248801a25b79400060800d69192878801802bfa8009c08054f7000af080480b8c60006468d2e800b008096d3008078819e43c12c000a3ed1c8000202f3fc006408023ad011acc8074bbc0c4003c12fafc007008007eb0bdec480b4080222b0e832c810408220610000a480d0080014b014f64820608001af00a6c080060a6e7400100800b1b02c2a48012082d187000090804832ffa00008,
  0x802011019f6080484b50f000520801da706dbe48024080fb2f0032f481f41e94f4016e08024c5085f6080584fbbd0021e0800ac10b340480100336e4001416c1b400120875dab0000388022041e2c0042080e753000e40800e19e09400940871a4004808006bb006384801405fb4c007608001b101015880086b3158000c428330009404261800d80804a5700e56881e60800ad9024edc814013b79403726bde480042060a340024082538d000214808208039e50229c880f0087f18001804b798000e6123ec0046025aa00044080032b007b988018080092f0e42f88024a8bce0000ab3973c005a0441d8005a0865eab00021c808c1364ec014e086bf51000030800ea67f2c000608001b10aac3880180800463009458800408066cd00063081f2147abc019204c218003c08000b5056010802008021b3000770801e,
  0x80013901a70080020801d710028c4801e025dc000e40800d03074738802e08043bd001a9480360800061027c308030080634f00f690805cae8bb800c608012cd004e34808208002410236b883a208013190cf864800208000e308005db01364100aca2d03800440801a17069b6080840803983000bd88006080015b02fe04804008016f7000d8c804a0f2368004208018b90062cc8204091d5c021a023568005c0800d0f65edc08016a46c4c004407ef7c00580800f1701bf3c801808f604000208000d32231f8801068dbe80050021bd800485a25b8010c0747c0029c084c8250000f8800a08013d904a9c480360801e2f01bb8880240800d3d0df2c0804a38bda400ac08008a500879c81582846740060080bbf7000344801eb3b35803fa080010d01d76c807a2ad340000a0805c2f00048c801e080079d002310800801f820002413dfd8002e19f83c0006083ce170004b08008,
  0x80364d011eb48006045518007208001e7080065b009af50024026f24005e0800025080004f2e64a1001a093644b00001c801e0809f37000e90800c080006d14d868801e1879dc001e08000ad0800313017a21000a080079d1aadec8068041f9c002e08002392419e0803c0800d8b002418806215dfac001e6480f800040d5ba0003c089a2fd0000d880080800e21005d98804008000a318dbd880540929d002d208004271e436c81c00800dd500c36c800e0231d0002401cf88004c0800eb1544ef0800808168fd0001c0800c02ad88005a8b779400fa1aa0000038030a70001608000c108003fb013b250008080214113612c800a053ac00030083c3b300006080e008005f302a1a0802408c88802fa0824cd7000d0c82380800a7514f7cc80e6081316f0001a88024080003bce72e080460800053080033702ebcd003c152d84008c080028d0860b4800a08009fd2ad890806c080009d08001e7018889007a0fc53c002808045410025a4808a,
  0x80103f0084c0800c067ed8008608008e900c82c80cc0b6024000c08052c901cc9c805aa99bf8001c080043f31d28080e47b43c80002080011b080020b07c605018608000e308001f308a749005a54ccec0058080016f06f234805a21363000180807e7d000660801e28abbc00540818587000e1c8096402870002a08000ef9cce948096080156b165210826ccf5648009401e150015e080025f080026902ee9501cc0eb95c001a1eb458003c0adff0001e0e86e4004614eff8000e0872a6d00002c806a30e898010a0809da500652c803c4773a400520801e4f167b388080080e1bb005168801601a904003e1132c000b29a740c000c08046010061d4809e08006bb029bb8803a2c2fa4019808009891190c4800e3ec5b802f86dbee801200832b7f00016884e6c21864001e21087000740327f8000a04608c0014093f9a5000014800c,
  0x82ecc90002ac80c00c2c94000842e084003a08014cb003cf080fe0801db30249ec80183d996c0040080006b08a9b480140803ba705ca2c80060804f630006d080cc51b8a800100f0978000208017a500f9ec80120800e9b0010d0804608006a100dca4800205db600018080038b0fb830804e080378d001dbc8024080e131000484801e53d190005405aea8005a49da64000c083ed7f00004c80040810321002e44801e05a0a802b204f494002472ec04004a9e39d8000a06e79c001a087bd0f0000b08004080495500f408800e0801567002dbc803408007450079ec805408031b10090e4800e080085165cd8080780eeeb0002408000c508002ab016f49000c656e90002a080243d00287c80060ee510000c0805a11016058803c080312d0643c08016080005934b57c800c192b1c000e0800c6d0018e080720253c400e40801a3503bca482c4c917cc01aa0800d4f6a3598810c,
  0x9666c0054019fd4000c080ce990001a4804804140c009c3d3044000c080006502ecd480200814a2b00302c804c0800493c8b134806e080349101c1e08078a796f0000608693830000bc80401326cc000608002a500b9e880180800e2f0ffd68805c080151700299084080801091007360803015478000288987d0000c366a680024080259f00ee50806615147c000e0803e09000f5883a2080044309eddc81b406354c001408000d308000e90284ed00220801741009030801aa255940058080107304c1f480500801f0d00502c800408021c7011304803802152c001608091f100043880140800139023780800a08097d9004d1c80440803cf7002944800c09f1640022080669b004c38800808025f7000ae8803c26720000645f3bc80042080082100330c81264c9ba801e047dd68002a15d4c400c208007c3264f7080421b06ec004c0801c2d01118480d208001af01725083ae,
  0x6d37cc0016081553f0005a0806c0800125080038f00ee3900e608f72c008208709c90000d881742ed790007a0a66f4015c080a3e100170c802208001bb0195608096080008908003b902aa2d00a465baec0234238e4c01d205e3200024080065b00f3a88044080158f001d9080060802c09003184802e08001f305a3a8805a0804cf100138c80c27b425000660801cc9000c94800a0843b3d0002d0802a01ae5c00201958e4000a06af980024a024e0006c03a5d80042080085900419480503c4d74006028f3fc00300812c9500384480460f4de800540802285000b70807e0805f27005db480540301a4002408008710169d4800c08136e5002cc4804e080031d0088b080cc099dd8300001880b00b13d35000008820e19461c0036080006d0bd7b0801a521c2400280801697005b8c801a080251302a00881a4067930039a0be5cc003211a668001e0801fa503353c8034,
  0x8f7d7c00100242f40078188c3400242bf7dc005c08016d9001384804c59bf2c004208003d10214e0806008198fd0005a0802003b4a0002a08028bb0050cc801e08526850000b080760333cc008c0de13c002e08012230e86508006029904024c08030a3006ffc825a0ad6bff00000880900820f93000778804c08010030094e08036080098f7a958c8002080c2cf00055080d201a2ac01860422c001a2153714006008124070034ec8032b071b8001020e608006c3c74a0000c0800ec30223f8800e93ffd40028080a4ad000aa4800e08020b90070408004c6e628007a0810d81004e44801e0815ad90002688028080005308a288820415531001620803a3102d81c83c8c09efc001e35d3a000062574bc000408063ef0019ec801a08004a901fa488024100000d928d90800a080902500093c803608039ef001e3080f220c09c0022091f38000e,
  0xc6c85801fe057dd402d00804e53008844811455a8d4002a0803991017c10805a08000a7060c54802014789c00780808b1300352c8012080107b035398803c080118d00a8d080480800bc30f7ea0810e080032b02456c801208277250000e0803a0802149016bfc8048b7b4b4009608000bf1b357082940800a1f1568e88024080f911005700805c088975f0000c8802aa71884006a047ee00002026cb400a841ae8c000608000a35579c08040080154115c2408002c03f8c00160800cb5001ad080020bda8ed00000480947d1a1400380aa854000c08009ef0a231480cc01975400302a602c0166080018d08001c900a93901401d22e8004843af980076114a2c00301fb264020c265dbc002a045c5002acb74e08011e0eecec0024040e8400680800a81012e2c804c0801369096f3c802c0803457005374801c0800b3f0186cc800c04e6e4002c,
  0x83422300015480be0802593000f00802a0800c9d7da00c801493ceec007608b2d51000078800c915180004408b132f000028800c4e5360001603410400500800133064d2c80120849bb90002908034080a03f003918806e02465c009c08001a508002f902f8b5000a8b09200014080b7130037788184086609b0001b0824602790c010e088490500007882be08d44af00008480de080be9f0095d081200893fa100003080560b6f740004080035f2c7c6c802057fefc001e10000b550b2e080460d3b84003c080017f48b06480740800ad90350d48012080050300df90800c1dcba800300801327004ec8806003e6a8001208029f300065c801608009f511f65881160800bdd422ac4800c326a740004080015b07067480d40394f40108080004703a93c807e080ee6700011880b40830c070000a080221e057c000808002ef2c6d2c802e22e5d000561b38e40030088fe8b00002c804c08005110039cc8042,
  0x800b293ba72c807a0801a870166d0801c0825e53000528806202608c00b40802b9704563480420804453009cf88024081c58b0004608030bd0c80000c01b2d80040080285b015948836c080102b1d30d08396080e34d0006e4802a080011908003a903def1008009d1300028080018d1d8d40800e08ca76900001c80e2082075900036080024c124c00ae080179f001700803c0804291003ec8809606356c0072080538f00f038802201d9f40014081123f00063480060806ddb00f800800c08003a1006e7880460db204006803d0fc0012129ae8001c080d4e30002d080260800b15006d34800c080ca070008d48084082a3070000a4803001bf9400520800577015fc0801e0393e400560780980078288208000c05465000be0800287005f64801408de4e10000648378080021d00b92483700831b40252243888001a06b45c00108f5e54005008250f7000ac4801ea2bac80006,
  0xdad5404c4085ff95000104802208000c708001b70692b9002c1421b0002e09a53c0026080017b0139d8807808016cf07f92880343407d0018e083bb7b00004480f00853d5f00019480e808017e1002154802402dec4002608003cb03181080400801bd10de33080fc0892f7d000018803808002cf068c18805e80306400085799ec001099fd14003201c478001801f028000a080103d02edac801a08000f10284e0801e179cb4007e0b4ef8004602c76c003c080571f029cc48012432c0000ba049cec0042080431f0409688026d09964019067344c05344a241c009c60813c002c0800373006314806a080249b034170802c08005f32880588096080370104418c8024080247900c47c8022b1f5400062082187d0004548046080398300399080243e2878005c08000a7048df08052134574004e08030e50011d0803209f95c0028080b2a90014dc803c,
  0x80bee5000f588022080011b0800445015fb5002408018d90352ec802013a72c0018085e9c9000124803c080e003001304804e2c92b80058080406d0079688018126a98062a0baf2400120800dd50012c0803e6ffb3c00a80801d3f0031248046080118101bfa8804a02c654000608001e70232588054640160001e0806d730051ec803a0800d033b3070800808007c344fa208076080e7dd00144c806e2fd87800643024f000980801d63119ea080ea0805fa101cc4c80d6080002f6da520c06e23c434007c084b7f90002dc80926ccc2800fc0c8230002803f2a000180308d0027c0800d872d75a881a625ac44001617bd40003002a5a0007814e8f0001a02a2440048081e3550002448028080026506b9f4801213d9580042097546900000c804208002233b9bb08008180000708000b550bc6100600802ee703076080060c79ac000a080236b004ec0802612a8640070,
  0xb761bc002a08018df249348804eb9a77400560475c000720800e7500369480220800c250bfe688020020f1800220802d4d0103a4802a030840004e08001bb05d90c805007db9400360c2c08031e08010fd0019dc83705e1f64000201f82800060f1c64005e1fc7100042311d9c002a08004d519048880482164c8000c08006d973dcd0802c052a6800280812f010000d8804a080d14100057480a00203ac004e08021c70080e8800e0802cb302d4f4800a08eb35b000018809e080486d03163480120800cb3029a68804808001f311fd08805208016e50297e480149359ec005e08013eb14c19081320859f570000cc80c608077c500060085340819dab000b2880f0082c24b0001c880804ed3480096a7b85c0010081266700018c804abf2eb80042080047f00662c802403043c0012081e30d00050880060b3714002a2990c8000a080023b2c30948026,
  0x1dc0d4005a03e41000220802905004aac827877125c004e2ac2000120080258d0008c080d20802419000fdc806402583c00d2080102504c590803c080005908000fb0721c900360805afb00a6bc8038081d55d0018c483f01a428c00cc01aabc001e0802527021358802e0d3c74003608012fd0011a08012080b48b00b70c808a08000b308001cd1023d9002a2b82ac001801fc44003034d814001204d76000d4080538700f7e8802e082f6db00008480505dce6c00ac4b71ac0020196a0c017208001c950e080834a78a7d4004239f5f8001808003b9325c28800408b20f1000090802001b350003c0880137000028800c080848b00b420800a0460bc00060800c9101ca408072025f140060177da4004208053150005e880127ea6ec0056022918005a4f53ac023e08086b7000eb8824e025d2c0006c2b79000040801ff30008b88006,
  0x8169e70003b48002080095500686880a6080103f143214801208008a5007c9880840803c4f0077108188080bafd008da0804c08b9f03000018801a8aa204013c08011ef03ad0480481a09ac016a0800fad007228801088e168000c08016ed00c60080120801843050e7480440800d01002f8480f408019fd030e34801e1523d00020080a63d0013d080460a13ac006ca1004c001a08000c50254c8802a08005fb1a449c80726dbb600024227518003a045d8c02a008007551fb68481b64ed9f801260807d1d00258c81880a6fc400060801541225a108070094898d0000308080080014b03a1b080fc0801639001378801c0a26c0009e091772d000034809c08003371dcd2c806a080067901dbc88030785598008686395c00521e0498003201a5c40042081dc210005008028080003d08caf0802613adf400340802e3700128480084de01c006008458a7000344804c0752c40008,
  0x8498b50000b8804808d0d7b0000588010080a82b0003488030080137b001278806e12c5fc002a91aac800169a314c00020804fa902e408800a0801181042a44807e08000a7080031d01e6190066080465d00270c80140843edd0000f48012022a60001e080c6cd000154804808059e9000284805a08002818a6520804e4dbf84000a08002b3172b90804808002e30208e081b8080008303bed080e208015b50b2ddc805cc2a59c000408000f1080014b14991d001e6afa7003a80800425058f2082d008007db6ed48080140819bdd0000c8800408757000121d5014007a21b668005a080511700089c80d82df53c00960803a2706c598801e0808621004a248036114800009a3faaf4007408021d700178c809a0a419000320816ebf00013c800415d464008a080002f0582f0804a067bd4001001fd4c00620801bd7016ac8804c08012bf2753a080300803085044f408032080ca5b0006c4818671dcd00172,
  0x8000ef011330802e0800617021f8480c0131c04003e0800b2d11ce78802e086dc0d00003c803208ab94300002880286747d80002958204009c09448400529036480276080122b001464800e083792d000100801e08002dd6db4ac825208046090003a0818001ed6002a60803cb500346c805a08018670105e080480824ac1000fb080060499b40016080448f0136c8800c021b4000125f47a400120577f80024080012504b150804e0f0d44009230a67000b490e21800de4961b400340801369001764801208000171ea8c0801e08cc1c001ed3e168004e08004bd0036fc8060336b1c01260800755065fa08042080d979003e7c8006080090707a49080480809ab7001500800c080792b0010c880120811f750006b480b6080900d006e1880107fa3280674080392502ab308006150304003c080e3c50065d480b808046c9001ecc801e08007b509b3a08002080049dd908948012,
  0xa7cbe00062031f3c00240bed059000004822008507b900009c824208116a5004330817208029ed059a9c81a6151420013e081552900080c801c08016bd01a9f480540416dc005029fddc0012080317300104080b21927a4015808032c903323c80340802e390a78bc802408007cd00335480680807aa1005ee48018080548f01a9fc80340800713003a5c800c081012700492c8062088d9a10001188012080069d028bbc803408000e3080041b01e745002a05f868002025c618013c506d600266050be402441e6024027602c820001a76136c00341b6774007808023bf02a99c804e080490d0007f880020801c990d9054801e04e8a800949f0e70005a080047f01cee48096052e900020022250001e0800b4707c85c803a08000bf01e0008020349e40001c08010bb1009c8800e0d43ec001c02742c002608003f12cb5c880540801a05000bc0804208111b30001048036,
  0x7844e0037201b29c000a450588000c080150b0019b0801a05770c001e087036f0000208064080037365c5c8802a02081400d20800b2d271e6080200809e3b0002e0800a4c1b1400060800047080051704a40100b40ddd18002c08d1f4d000040801207f594005a082e4330000c880d6019df40012082880d0001388032080fda900066480060804ffd0203088010080173318aa28804e08009d909483c8074080795700131c800a08008f90097b0886608019cf00613c801e08034f1017678800408003b301b36080060800269009a5c802a03fc00000e0818f9b000bfc80c6080189d000ab880100a8ac80002235eec00480b1784004c0471b4009c080513503840c801a02102000040801613003fd8805408006ad002d308002080d4dd00139c805e5dd6b0001e01e51c004e96ae48002408001190147f08048080010f0a1b80800c08031db00e688801408a6ae30000408016054ffc005a,
  0x295bb801ec040f4001f80948b85000010806a32558400741f29440028080031d0203dc808439eb2c00c003912c003c0807c070007a4800608008590125e8801238d60c003608001fd53eab880140800647035780808a080011500cddc801607a7c000a8508e3000180818bdd0000c08012080004f08b92c800608017b9000990802451df9800383bf3f80004a13a30002c083cb03000098800c08000bf08009770159a1001208003fd087af4807008000c512f624801878ff5400443438a40082080905300b760800c080e8af000498805a17f9f4009008003a90358ec801e417b28001e0804d0f0006e4805a08002590572b8803c080312d07641080b6019ec400160818e800563ba20c002a08001df193958805e0800595026d6c8036080da15000bd0809c080098503b4d880601e6a6800261f4efc00341e5fdc019a0800097080069d02107102da0a1bbc018e,
  0x80028d00855080ea0800a9305586c8036080005908000c103dfb100380803509000860801008126d7001d40807408008bf01e848800a08011a5006fcc8014134624003602d650000409930bd000018800e095572900002c8024080628301229c800c0f355c0016129d8000240800907046ff8808c70906001240801b2505fe3880480801db30011b885b2080079d00459c82b2081b2db00078080da0b4844000a0801b7f001f38800e460d8c005a173fa8002827f7980060648288001e026934003c20cbd400181845b4003e083b5c100017880060800abd182f54801e0801e250b1df080126ab3bc002870ad84001a12b828004211d5b40034087e5e9000114801a01a9f8000a0837c9d0000548098080165500a94c805a086e11700005080302dfa900202080443f04e294802608001c101c0c0801e0801c8d01304c810202708001aa0804159002e9c8024080029318c2848066,
  0x42928001808214800420837f9300006480127d272000dc024918007e68b3ec00080804bd902c53c801283a388003a0800047878ba480240800b5787ea6c83ec080860f0016f483f69a278800e203f834005408141f50034d480848bdd0c0006080009d0e8788804e0852cc0014aa33bc0006080019908002d70564690010080007103ee68804a0d3724003a081d6f9001440801208002e7124314800e08028df00ec008004d8d2a8001408025b1024dd08060080016701c3708058080cff70002a0802a0816a9f00098480060800445049200808602921c00122c4b30000c38f9d801501983b8001e08170ab00105480402b923c0036080026900987080140817143000a58801008001150afc3882d8081081100077884a40801ce1027dd081ec0e6a3800340802875000930800ec5d944002208004c1008a308030080b07b0002d0802c080121f0ca778805e2200a40006,
  0x8016eb009f1c801008043f1004e6c803c080353b00e51480cc0800ce3003c84801e08002590442b0805008032150006d083c6d2b474002e08004a9036ac8801808022251259288068080010d0105e88082080014b0384fc804408002e301cc64802208113bd0002b8804a0800061080009d052dbd0088cfccfc0038080a29b00305c812a07d4300036080202d008d0c8014080015d07c03c8060084d8990000f4802e0451e00074080045500d3b8800a732abc003008005fb0045b480d20830c85000060807e080abc5002ab4800606538800080862a0d000058801e0dd6fc002e0802fed000c9080c248b83c054a01c4e8003008013eb3a6e48802a08002091eb274802a0860bed000030803008001c908002e700d4710008080474b032e6080480918565000010804c0c45d8004a080073700947c80d00ce9dc013401a294008e591000003240a02400040bf7b4001a3e62a00030095f00000a100b24007a,
  0x2687fc001879ecc401ae073ff802a609a3f5700000c80aa212e48005a04367c002e9839e8008c0b6840011e297b3400540f03b400c00810b8300012c8020043c54001008016132067848050305f8c001e08001a50a71a0813808006f1066cb080120800aa9095b0c8016080005308001eb053521000c08020ab0097f880268fc0b400120800c83233ac880240d24f0001e09e86c003608250db000098806608089cf00b1bc803a04177801c402242000d0061500005c080044f003868819e080d84d001d84809a080038f1e82f880ec01f60001bc02a118002208634030000cc802a23cc7000540809fe50002e880909b68f8003282a38c006c080534b0048bc811ac0ef3800fc1a92c0003a0803c1700072c802608001b1015e00800402dc480024131eb0001eb2661400180a8fe400300803e7700041481f4,
  0x9892f0004211fb54002418b7f4009604cd08002407d5f000120845c230000ec80105f4c24002452416c00542a1014009c08010b100828c802008006a354a8148028690c9c001e08052450058f88062081895500058c80b205103000600800119734f70800e1f8d3c0022d76cd0005a080337900adc4801e08012b907452080500ebfc0000a0a9381300000c805c08000df08000e50322b501d4081e0e900088c80e8080076d002afc823a143d7802c00814aad00042880c40801237001f80801a11c18c009a08722c30000d880123fe1b40026080072707b368808e08030cb0380c4800c08003f5004ddc806e0b3758000646927c00541d0594007c081d2cf00024c80b60802e2d00c08080340800e1d006ac8802405e7d00006052b6c00b00e85940034080092b0040a4808a080024b08002590146b90008b4add8000408084f7000510803e24bd740060,
  0x80084139d6d4803e0815bef000ed88048080115f03d208806c0800b99776e1080040800133080018501534900420617c400480836dc004408090c100d1ec80643d7bec006208009c7001a608064081bb8002a0800bfb188d3c801208044c90034e08032080013308001b716a0ed001e080f599000380807e080be09000fa48088080037730b484800e0801ac9000868846e26bb94020ac7bde8011a081fe530004e4803408012cd001044803c080017b164f94800e2c54d8002e16e63c001471dac4007c0804d95005fc4801808007b5ba1dc4800c0690e40006b598480066080029308f2a480c62681d0007208005cf04bd4480b0080121f00105480367bad60004008019811f21e0800c082d56b0000788036098d84003807cdbc00ee01a010001808006850039608092080037715dba48046704070001a01bcd4002e9e5b60006c080254b0c7368801a02635c0178086f04100003c870a,
  0xb6de58007208023510017f4802a08001df069690800e4f1f0c000a12ca800056206e94005a0832b1b0000a0808e99135c000c034974001a080040901c408807002b5d8006ebde5cc011408007130f8b54867606ebc8000208620c006408007570f5c4c802c084666900013c801e0800a6303479880ac01eff0000e039584005a087fce10000208028220ef0003c2a11e80056080022d06cb74801c21d08c002a0800d215b4820800e086fb5100007480220800335032d00802a0a92cc004e0801c73001710821e0af29400fc3c3064000c0800355043c3c800a351bd00006080015d012354802a080206500e2b0801216713c000c080fe090000e4803018d6d400781006bc007a082ca730003108198154be0020a080004f0e3c2c829e08002690120f080a8080009dc29700805c44c7e800100a1508001a8ba7740040,
  0x8002930fb16880040802f27036c30803c08028df01117880ba0803b9f0580a480147f6ed402f4a110640204090be330000148016654240001e0801b6b02a1a480c6d417c8008a319a1c001e080325d0041888200080059322b2f880581c9b1800660800e35034b0c803008011e743ba2c80141f31740034080280703de3c802c0801ab900171480120802d89000ac081cc1d39280012838e0c002a4e70b0000808002a50245e0802a187c64004208007cf0050a8801023299801c8080009d024f1880bc080008b0800251087ee1001008000c165a300808021fe00008208007e1048a5c807e080024b2ad80081b20266a4030a08007cd845d78802010ac680016080aceb005a9c801e080085f019c20800e0800cf1367b2c80d208003df00f5e0802a08023590024a4805408025cf019b948144b8d524002808cb44000e0802b4b008d50805a0480ac004e0800e1700f0a0804608000fb0249b48036,
  0x80510700040c804208008590028d080120806ac9006b14802a0aaa38000a08022e500117c80cc08002090542c4800e024010006c046e3800ae02bd7401200734d4044a08cfd33000028801c085eb7f00009080840836833000258801e083a5310004ec802a4e75d8004808b758004e080c5db0008648006080003b080035b10c1a1001808010b1021ab0801a0800ae703c304819c080008308486480aa1931b0004e08005112cd394802809df18b00000c80ba0ca890002c87f268001e03018400180cdf940052304278004e08002f505004c8078800cac00201f585c0178080082992949c831a0fb25800cc08034450171a0813298fe4c00420ab838006c0870925000020803c080215b0163e88052080abfd000474803008308110000cc805a0901b0f000030809c3e20f800aa07190c00a60802add0c75d8804e0801475000c3c8024080300d02c5bc809e1134c80060,
  0x80927d001fcc808a0800527026ec080280802a13039e70802408000b308000ef015d0900180815e8000c2527e000080807861011e108064080006b93e118800e04376c00760800dcd001e00800c5b0e48001a0810ff70020d4801608003f10038b880120801ab10199d4800e08064c700447880960800af15a3a64807e5f9f200100081500d0007e081140800565139638811a4732d4018608031ed000918829a879d8c0282080a44d0007808020075d4000120807e730062848012792b680054027d70001e056f8c001c08001e7d288a480182197bc001208032cb000a3880201338e800300805b4b00cc08807808001c99a1108806608a16c003c0802cff019504801c0800d3d5c460c80440800241080058f008ee500540802149050b1c803077f6ec00460800f95331ce08038a522900018080756b001dc0806c08009353b13988096080704f0010548250080011942662480300800ed500452480180801c8b00e0ac802c,
  0x6c1780066080085d14241480f4ac70dc001a0b1ca0002208336d300042c80320800425207298806608000c18a5f0c801808006850e8f9c80e40837def0000f482da1b5ac0000c05cf88001808002592f2cf8800e085834002e0db7800006080dc4900018c800e0b45d80016080013331aa9c802608000c10fd5e0803c0800409008e4882d40800dc910044080921d137c001803472c00940801145128bbc815608045ad000d68800816884800340800ceb018a2080de0863cd300006c8176092476900003880040800d5500129080600804e350006f0805608017b31f718c80c408061c70006548054084ffc00a8080071f0082a481a608005ad0235a880300746c8000677f4c40052d6cf68000806e5b800060803af30016cc808802ef2c001408014b71b029c801625d50800200a518800f60a562c0270185764013e0802d1d07fea0811a0800649065d8c818c,
  0x800161276d98801408d74410000508078cddc00011206842400620ea4180190521e98008a080118d24ac5c8008080e2790002ec801e0b8dd80024080014b0431308030d92c70002a168df4011405107c00b40800de5250184801c0801a2316790481e20805a0d0282d08108080018d038600809a08a5da500008480ce0800f6b00395080100802441085c50802608c81c00ae02d5f800160800f5900273c8008081154f0002b4802e08062dd00855080480864c0006226016400de08001bb100f408016080148d018d8c809825c784008808016ed006324803e131e48000a08011a10e87f48062080595700460081ae53fdcc00840800779121fd4817408008ef027534800e2fbaf80048080a6c900273881cc0c7a1000840810d3f0000d8824e4a4a940010266acc006e039070000a080121f002d9c805008290c002203acf800a80582780020,
  0x8013452f2e1080842084d801bc08099cd00097081da08027ef00254c800608006412c49b0802208026270008f4806008056b1000e9480423e7d08002a02d6fc00660804bdf005238805a081bbef001bcc8078275e74007e508bd800320803ba70020e481c0080183b1d6b44800c0803335026afc800e0800ec30012b0808804ac40002a080169f05504480300801e3d0017ac806e080c827000d708046080015b06d704800c0800e71051f848038089a5a700001c80840971fcd0000148022043c50001e54492c001ab60c60000c0800191010bc880120802ce9038a2c80a02db87401740800a6100771c8014052cf4025008147790001448234080feb300357c80904a940c01220800223006cb880580800ce3048738804e080055701161c8006080b7c1000630800854d6000006082ff7d000194805a0802737001fc080a21e62d400be080035f1ba080800e0800f2903ca54802e02a918000e4dbd74006a,
  0x2d9d800de080066529b1f480ba30e4a802be0802fed057b34816a0802c81005c18808a134df40084739f3c00d2080e8ed000ef880462044a4002a062dd800240800f31041af0800e47364400040800ae5111a44800c080ad050001a48036069d3800a8083017f0002b88098080d5b5004238801e0e68c4007c0870b790001bc813a080048b31b7008066393c64018408016750040bc801e080017b08005170215d1007e2c4fcc000208000df104e1080400800059080015b05511100140282c8003c082241d00079084ba0800335032b14805408e79bf000024802c03d78c00a2080118d0f94b88022080048b056de4801808002e312d3d4808c0801cb7005df4813808004bd005204804ed8b180001c080122308d2e880d208009ad0e2d4c803009a6a40042080028d722ac0801e082e2d30000cc80b0022aec004e080610f0045b8807c08008330094b0802a3eeb24006212dfe801ae081b8650003cc8056,
  0x870b550000b8801e02156c000a084805f00028880325142d40064080e2870002dc8090080001f1929b48006082d65f0000c080ea080038b008bd4807e0800f0d02c85080320800fd1004bc48082377ef8004e081e76900057c800c036c9c0062080052700331080ee1f827c0396080fd0f000cd8801471c9e0001808142c90031f080061bc1940046b69e38003e09fe7c70000148022080005305a918802c1a5300000c32d548002a0c008c042608038cf01cf18800a039174004ad5e660001008000bf07488080240805d790115f8801e080038f432984802a080244d0296b8801a08084af00c4ac8016081023700016880682b72d8011e0800265080035b0248c5003208f048001225d11c001805db4400e46d6fdc008a08011810f04e8803c08007370a99108034100006d4ece8880023c7394008a0800f95034030809408002cf062d4881800491e800980805917005ee88010,
  0xf2d10003a081dc51000174800808007bb00d28c805a080023905ab18800c080037706afc0801c14629800bc0803871003b5080040800241174ca8809c019ef00020080187f12ff7082201f51b0002c6a115801240467d0011a081b973000084800601d130057ea52b6c000608058b502a7d8800a06f66c0008080101f001244802208000f1014e8080d81b6f9000240c1d28001a0803ebd00312480360802a8b0ba218802e0803d0300acbc803208029d502d0c8800a3d1f1c006810a60c00125d35200078080048100df90802a080044300755c800a0828e2f000b8880720899dc00840e004c00020807bfd01430880ac0b0280001494ac68004208008712beb8480de01ab780012026b9c005a080022302abc082d0080098f60c8e081c247ac34005821119400ec08233d5000a24802808006070076748030092fc400320800115017680800c,
  0x80045d003a84802a080944b006580803408012af006648804208000f108003b303b485003608029a7063af880a8b8339800308f2578007809ec2800a40800b9904d8c080120807c37002bb4802a08010f1000f98800a0868d9700005481023777300624163bd80038080179b00a9d8819e39e2b4001c13a01c00065dcaf8003c081db3d0015008056080b9d100059c802802e88400180b079c004808093430007bc80540814f150003e4801a080018508005c901dc19003c08006cd08d3b0803003f9b0003c0810d9300012880fc08002d70dfca0806c0800329034b38807008029e906ec58802a09ea6c001408aa1c0076080146f01e0008078284010005c34a768032a0800277037c54822e0492c801a80801a7b0024d8800e0808d37001dbc80ac08ea7f100003c80480814731002d84803c08015f707113c809c9b0f4c000c048774000e3e6b70009a0f49ec0024508cbc0032,
  0x400ce0031e0801319000cb4804a0800bb901bf5080060801693010ab4800a187710005608005fb0044cc801e3530980010808ab80018725958008001b2f8000c0d78600018080064716393080040809085000b28801e02fdfc002a08c1a0f00001880440800cfb0093708048080881f00034080601e7d00000c82bc68001e0803341000d3c801c08019330056f48002061790000a2e4934001a08005db005a68801e5c4944001608006852bb24080320802ce30b0f2c81ea2e4f28013408031ed0570208042d014ec042c05046401aa121f3001e00c4750004c0800dc900a5a8801a08001b11efd8480180804b8502e9cc8010080092b006c8480480c23040002080348b008380801c0800b930caed88026080031d7e0acc802208003fb0da0b8808a0804031039114804208000df264660805a15e5d400c05319fc000c081862900258c80320814c2d001a30804e,
  0x8002bd08618480260d2b50004801bac0005e6eaaec001808044650010ec825a08021f500106081268fed2c01bc0819c370007b480160800d010031508030080230b0efbb0802682f7bc001c0804b3b000a5c800c0800175011904801e7d07a8000e1e9d54007607f6b000421bce040084084e3dd00012c80320800ceb818a8080c6080238301f574801e021cb80010082d9eb000a3880360a4342100000c80de01fd10021203d5a403f0788384004c08073bd00237c8024080009d0738fc80141b290c00d0071f4c005c29ec1c00ca10000498b4358801a0800f471229e480240b6aa4002202f44800420266dc0078da57f4013208004499b8f208032080015d00b554802a1c037800587d7cd800020805435000f4c808a0800dfd008660800c4d225800060801c8b0559cc80407bbf7c002a08000e96fb028826a080008b024834835a,
  0x800e270238ec805a0803481019890805646f7e401a23b130006a808004b1163470803008001a510f9508014085d259000028800c0808759006cb0806c0816505002eb8800a8d94ec00120809e33000600803808341000ba0800745004eac807208304ff00009880460801bd700122480087b280400280800c95133e9c8026100002b08000b31a8601005a03190c00165a68a0008c0801607003b4880602500b80016080003d105d74803cb6a06c007a08011fb000dd0806a08002410ea23481be71ba20001e098844d00001c804c08008210eb104803e080035f00fc5081c00800f531d21d081200805cc9000270829008054df0006b080dc27037800560b2afc003a08001070ba7c88014080057702435080d6080020b0100ec800c08008050976ec802c0801459044a748010080022d04eb94812090768c0062187810025003e1900074080032b023e48804c0816c630015f0801808006f11ce420803208018d70a69248010,
  0x80077300336c80d2020e8001ac0809b6f0001788256083dea700021c81ce080003d5cbc20804e08000fb308e8c801808006fb00e154801a080127903976080b4080026500d0488120151bb8013c045cc001686a179000443a1ca800281da37800028269c40010080402b00155480140800cc75a2bfc80180c00bb30000048028061a340006080f5cf0029408030921d200056085aad9000214804208dac6b00005080480804e1d0005e0805a080048100fca4800a080564d0005e8824e82cfc4048090d65401f80803d3f01b0f480ba08016d30e03d8802208099ad00018c801a080152b017920802817193000362bdc64003e080b663005578800c0ec9b0002a080080f004b9480220395b80018080425500628880240800017193380809c0892dc7000048801a031d6c000498b5cc000e081518d0005b08004087079900019880140802da9054d4080660819b970000c4800a6c0360001e,
  0x80f7a50002c0805e080026500ef7c801e6960480050085cfcf000038801e0802027019ed48126080060d485aa0802e0800313069c54810a1ae030006c169768023a0802f4b00091c804608173ed0000d8802a08008a5003f3c827e080e6530001e881660800d01002f9480122b5be8001a080089f5d4aec803608043e70006c8800402b710009657cd8c000608001390c562880ce53632c001008001a52108048050741274003027a144001608000d308002b301f951004a08003010c5104802208002c5030618809c446ac003b043b3a0011206f864001408024cb005954801008001610800599021ef50218080276b000d1c80ba0809497000230813e0a957c000a08003a92724c0805a04ded400480c876c00020808d29001aa8801c080243d0021c0807a10a0d400060800e2700254080340802be7085818808c01e140003a0474540038085d86b00010c808206bf88000618153c0054,
  0x1cbd4001808065fb014b24800c6b4194005a24c098006c777920002a06f7fc003a080281b004a2880186f06480030080312d004c68800c08001a5012c90806098abd0002a3e3514003608023bf023790804208008513615b480260800d3d06a060801008015c503fe40808a26d0e4001a3edef8001039130800422eb24c00f2080146f115db0816e080073747171c805208166bd0000f080c60800295080075500780d01da08014752fd51084860885b4f00003c801e08000df08001fd021d6900360aeedc001a080055d061a08802208320e700050480b408001071e62dc8038061954003c2cd0bc000c080a4d100135480120c1778001802727800280e7b2800420862b8500003c805408029e30006fc801e08020c30030f080c8080346900ca0080360b11cc002e0804a5d00a69880083016a8006605e5040004061b9c000602f8680014ced26000f0,
  0x16c47000080801807197a4080280706b0005a096a440006080cbd50016b0803201befc001008013df267b048050080782b00026c825c42c8dc01220800b2d10021080220800dab08dfe4802001f70c00d608000a71094a08044080013308d178830a080017f04860c80a208004c1d03200809c0802eb709bbf88018084891f00031880300823cfb00007880023dce2c004608a389d00001880060806bdb014d24801e080026b15b52080180749d00026080654b008df48030083a0df0003748006085298001808cd4350000388084177640013801ccd002684a8e0000500810ec50001a08040080029500d9e0807408003f5005468802808305ef0000d8806ea50164000a0b59f800183f3a3800a208286430000fc80c214f5400402169fc4003a080366d0064f8805a14ad44001e0e0058007416a450001e15afe4004208029e900ca9080180e13800006,
  0x78cbc402c408001255b8d4480140a1b50300001480300816121000614800a0ad0b8000204ae0c005408016eb05166480400801e6d01065c81e00808c1700039c809628c3e00006731ab4004a517100010e0806c8f007264801608000670de37880a478ba50004c0800295008778800e08003df04985c8018084974d000274809a08083b1000a08807e09a0f5700000c80a20800e356d22e8802603373c0018cf850c001e0694a000420804a870020ec809008009770034dc80e808085d300818484460803571006820803c0c045800468cff7c003805f04400100803a6d000a8c807808039cd00641480480800f1700432c8044152584001208013af002ea0801e08006b900334480186fd6ac006c3a2514000c3e893c01d4080011b4a9bc4801c2b8bdc001a0800053080009730e47100100801bbf037b9080900800ffb00201080a45b3fb80004080043f00c360800c08005a7003768809c,
  0x8005170d81c8802a08003fd0388a4801e080b14d0040c88072080c047000fe4800601fed8000607713c0018166914001e08007db422dc08038080088324c07080280800293121b00804e09b9f4100000c8066080071f0352c8803c4a7ea000bc059818007c032b5000da0b7a84037e84f400001201bf740076080bc410040b080080949600048080087100271080400802a2f04d970804e01ba740024080023b006a14800208000ef159028802a0f2c3c000a234a8000200800557005240802e0807211002634803208015b502a580803a0399b4002a0c6b88002c021d6000460800be187ad7c82ba021be00066563644003a986ee0003c08041cb0006d880380d18b80084085f491000050801c08016bd00334880180800d3d001de8807808000b50364f880085bbe18000a324f9c00120800a7f867c30800e080096b12973c800a07a82001c2,
  0x6fef98009a080008307b99c800c48525c001a0811a910000c880300800e87004bf880103a87c800440800b89004cc0826a080033502298482e22d5a9800840800469006fe0812a193c44000608004490060c08012053dfc000c03218400180d13dc007e080008901a358800e0802ae3007fdc803c08145070037cc80aebd9a1800340828ed100018080ae08d37a5000084802c080686300cb54801008fae400600c9dbc003c02d504005a080457f00b4c0808608007b57824dc80461d8908001a02035c00d208001eb061db086de0800d1f002a34801c08003a10e121c80180804faf0365f480260802fdb052e20800a038ed40092043e980084cec2a0003c0807603004fd8805e070d3400781a00dc003803cdac002801e30c004402c58400880a9eddd00000c802408134810017ac80265290f0007c30a9c800840814c9b000d50806c,
  0xda91802e00800a39851e0880303df12801505c6268000208181ab0029a48022079500008a0f2bbc002037e9f4001866b594002a0f4178000c08000c504ec70807608003fb19b5f4800e0800e4b00428880240801223003d40807208048f70057a48072080862100c3f880c0024928017208030cb007a1c806e02d7a801f602517c005c08092e7005ddc80d6023b98002c41b970007008000ad033f30808008000c12db11080b40802f11098e7880a20c91e0900000482862f0e68004a0bab1400dc080042703a17c804e080152b16005080841a89c8009208000df11461c807008053870033fc80380802275033a24805a4fdce000420818d150012bc81ea080068300e98880bc08008a501fc308142080b79100531c80908150ac006608006bb074220800c081d4f10002e8808a5634fc000e5d89a800cc3a61c000180802875002f9080060a2ba4001e,
  0x856f93000068820239a37400de0806b390002e88008202c880418059cb8000e0241f4007e098a8000fc021b180016081ce0100195c8080080058101619c80ac0ec2740008080c293007964800c02671c001018987c00080b7c343000004800408008150046d480020800b03603be0801e3f24a4009015973c002a2b421000366a04540018081f0b500097c802a09dd000082080094303000c8048080267b03201c801a08ea3f50000688078081ab09000098818a0800cf7006ccc824608076df00ed18801a08000e90c362c804803c124001208001910f974080306208a000100800dbd04a640804e3a21bc00140da68400642a012c0138031734012021f294012008047390030fc803208001a308001bb116f210030080283f000800806008008211ac7408030080092f00e020807e08ceaf1000034804809d51c001c08031c301a0948228080042d02781c8062,
  0x59a48003808000fb02a32880ac0801a3f04b6f0802610866400125e738000f40ff408004e3d548c00f20ffa58036c08004c10100c08214940ea800080810f3f00023880de0695140018437b34009a065d1800180800175080029507cae9009e080096b3b4d5481f2b2b59800d8200218002251144c001a08136270004f0801c08005cb011718800640449c00180801d1b00725480120802821083388806c08048e500ea00800c0780780030ba1ba8009c0800fe900693080ce076174009a07c08000180812d9100045080f06d7d9000c22fad6c0210080240b00330482500804e3500f4a4802a080136900538880862016040006033940003a08002570d7b14801a149a98001608010031852a480986ac81400a6177f3001564b43440026111f580036020114002e0800f4f0064b0804808005cf00e6a08044,
  0x3c2dc02040800cb903f1ec82be0888e3d000060802a080016f00cce480260914000028c8d270000c801fa800120806209001c8c80202c01ac000608005fb002fa8803c31475000643414a800020833161000194804849238c0024723b0c00300800d5501199c800601a1200012080e1c1000a848012d38e48002208004a90b2404801a081a66b0000a0801e8dbe54001208004d501cb80802408044d700f6c8847208000e3a6e42c801a0800b6f38d6208004080279b065958804e08004cd03c92481f40805aa1021dcc80d6080033d007f68808c0ee3300010083d9b50000f0804e6d7bd400b07152f4005e3cbc58002a04284c00805404f400280c6b04002003091c002a08008050f5fc080c614f474003608031db001d18800628819c00360800a49003b5080ea08000672b31ec8070080d5b90001a4800c08362110008048006d974d80060,
  0x8011ab00c62480a40802d3b0085dc853a59614002020810d21000b64800608018070112b08026082ad33000af4806a081276d00027080241d8b480002089999700005c803a30dd1000a408006a30eeb2880360800b7ba3e05c802808006a100de0c80060800137157ec0803cda4528003602b224000c08000954c60bc802a262a7000080801087028d2080720800a67006fec8036138eb0019c036b28002c0801421008a8081b4055578003608002ef080052f005cf502a206de68011408000e5014ec0829a08b73eb000014802a322ad80082967c2c000c08095cf00447c80060806b2d000ff08050253690000a0cd3d4004a12a9480004080033b015e40800208005ab04e46c800408ff04001220c6d000260802485044d2c80040803d1f0317c4800e048ca0009a082268100039c8002080261500e8788064080076d00a1a08026c361f4007608035dd01dcb881ce83469c0354,
  0x2e70580002113a9400ee083409d000048803c080047f0083d0804e08002399fd56c801e080298307a3288008038dc8007c0812d73001470800608010a30014f480866be118002a080dc0d001aec804e56e9a8002e0a1974900000c8038080263b000a6c801202dad800580801025009b2880de080a6e700222c805c08289cd0000ec8006080629b004cb8804003550801640800355029cc0855e08043cf04dedc803608335350000f8803c0c33a0003c8f2b880034080191b00ce4080363d230c00420fa9b0003c08001c101a658802a08000fb4d4f24807e08d08f100004880020802d1f002134805208028db0146a0807e095947b00000c80060800a2100e4188030089cfd7000018806e0800fb3016394802808014e7000e34801e0a8bd0002a4864d40042080018d136668802004dd58000c08001b1080024b02872100363fac2401c89fd1e4001c087cde1000024809c254214002a03b6a00012,
  0x5d6e4000440803f3b001ce880040809463006510800e02ddcc00063183b800060800c770020bc8028a8933c002008006b900b264800601c5a000180242f000e4034418001208007cda888948034080595d0006cc80660c97b0002408000e908007bb010ed90018080004708a198803801c348011881586802dc031740069c0800a6f7748e880b40ad6a0003e08009fd572a14800a0800199009210801808013c3005d608006d7ada400140842cc003c0801931002ac4800a168060001e0607a4002c139294003c064bec005a090c6630000208018080035b012a30800c03a2680028080112d4d98688008083daa7000218802e080079d15897c80428f197800540de1b0004808001514c0fe0809e1274840036085b7e9000188802a89f19400120800623009b8080160763bc00a81c8abc02240a8214021608001bb00b8708454,
  0x9268d4012e080043f08006fb007161000a08086d7002664801808116510001ec80021649c8005a081b42b00017c802a0a51adf00001083be0592a400120800047433ad0803e080f6dd001f7c80340800eb70066fc805008260530000ec813c0848b7d00048c824808094c300aff4802e0804e95003f18808c081500b000e9080780844f3b0001c0809603058c00180c908c002a08053e90008908004082188007a0801bc50f7f1c8028b67c54001e080019105e6c88018081f9e50000d8805001ea48001c180000b247e008012080128f010d4c80661ebeb0002008099310010f0805a0806155002b7c805e080181d0094e080380358d0007616743c000c01d424004e02ab100024077e0802580807b0100196882f008c3b9300002880f00814a3500057882d408b8e3b0000908012077c94003e08232690000d0800416c5a80018080c4b7004338808c08006c5003d0080160801f75005f7c800e080a463000188807c,
  0x62620021008077b900034082c209485b500002480360800061080009d393b710020393d90003a0eaa440006066810005c8f51380130096fd801160238dc009c0803f0d00b65c80663b79c80022bc1a1400e0023204001ea5c158008e08023f900864c800c33dcec000608003b3b432e88024080b2f9001f8080120919bc00241e588c0014a1e4bc007e0801591000e508036080c02f00025c8052100001f40f56080120803f590098f4801808100b70000fc803012708c00840813115002cdc805c0845f0500004c8166074a60041608006df00c5d4813008231b500006c809e0820fb10008988030d27618001808005ab055048812a042a2c017a08008db002100809c0803109020fe8802408008cb0ead8080081c5dd0003409d2d800980875bc3000188800c0803d3f00cd40808a6ea574002e08000e50d87b080380800061080016704d2a100601113e00052,
  0x258bc008208010a301cd58802c70f610001e028124001eb15668002ad44c3400ea08001a50725f0804e63fe4400c40a662b100000c80b065c62c010c080064da8b43c80087e223c001208009430ee780804805b0900034d041d80038448a480034080159b037f5080da11ac64000a062058007408002b301af008040036780000208230f900035c800c0803661001f9c805a02137000e40803a2b000cf8816608001b118a6ec8002080010700ee488016080006708003a1106465004439277c002a082f627000170801c080059901786880e017fee8016e08019b100e86c800a080069d0096788012080130d1005e48002080061f11210080820800af302664c8176b51bf000108d56d0005a035bec0002080018d0255c880247715900004080119b000cd8802408005ab005520800608016f72562fc80300407dc001208007cf0022b080a20757d400b6,
  0x800905004cec802008052bb014dac821a29929802760800af105baac8086080080f0256d0805808000c101b120803c095cb8002a080123100243c80500301e400100800a7f04a274802c086a3eb00002c804cbaa794004a0801aad047570800c080131901c168801c03e28000321847fc00061cc9f000480615800066207124005a08025b1008300803054dc6000640809b3500124881f80800d1f16c608837a08007c95488cc80ae08000df080013706ed89019c08000670800125035ca100842b942800480800e272119f8802635abcc001e08000e90babc08052088ee4001808018710012248038080aea700034c806a08019a3135d0880ae086bd710000cc802408023b10302dc802c019f6c0024089573500008c810e5a5e88004e0806b87005bb4800401bd2c0186a3af88002adbb0f4047a061710003c080166d000ac88002037cc40006081bf8006608096c100a03c8018,
  0x80afbb002a78800e080018d0299bc802e0800be91e91e0801a085685700008c80280800f17003354805a12a0980014890bc00022084db3f000264800e4aefa0000c08004250318f8801208005db1b695c800a3d7a30000c08044c90461b88090a60d58003c0802303000c60805a0802a0102418c806e08e57ff000010805a0807b190042ec80ba0855615000208815c0776b002fa080a6cf000a3c82341b40b4024c08e46c004861d77c0046085977f000120804a0fd94c00220800e3507b198800c080570b0125d08042b8707c002a080151f1e4de8800c08001c1015c008042080220f02187c8018080023b00d92c8030080036d0081cc800c0801d69000f6c801808004a3004d7c802a08035bd043cb0802603091400400800bcb15acec801e08265fd0002b880480d4c58001408018fd09ae50803008147bf0000b0804603d1ac007808082df001614839e20fe78002abcce9c00226af3e00072,
  0xfd398002aa836e40068080ab7300c23c801210c49000160a0254001a08cd193000050801208001fd765f94807e080327b0008f0803a05d75c002608000e30601d0802202918400306860ac00020800301005518804608040f700453c802c04252400eab52cd001ba01f56c01c8080164f001f2c84b8285d1c0060087d41d000034803a082f38003824d7980028080017508007e100ad5900561a4cdc002408031b10008d4805208075f5000510806608021730027b48026080086900371880301f5d88005e080fda9000114804e08000650800119084f61004208007eb00206480a403cc8c002402621c000608005fb0b54c08064080160901828880065ea0c4002a0800a75003dc88042081b09d0002ac807208000a308000d36ab1b102720870440072172fd8001204dd8c000408016070023f480740800337006cd4806c02b8bc06d024ba9c009608021590e5710800c,
  0x84116b000384813a913e3800188e44f80048080084119b5188028080614b019ed8800222f3dc0048080298f0513f48042050d20000431c45800540800a6766dad080323202f40010080016100abe4800e0809d2d000e50813808001190127a0813e0800d03016fdc828c0851a9700003c80a202f4a80030080001f072b2880680800aed0ddd5880100804459000348805a080122b000c6c8012080017b016f20801408090c1003b1880180245f8004808008532a7b9880122b3f24006009844c000a2a2040002c0807ea70073b8804208010e70cc0dc800a0800985001e9080240821691000738800608ac30d0000b4805c0252040060335b4c0258081916b000be4806a0b0d0001a00802345027ec083e8080042734f350800e08015050027bc80882fdb7c000c07269c026c080475d02de5c8030148a840048d5f514002e080872b00a99880200800089041bb880280c76c80030,
  0x23efa800184fb3c800a2080622100058c80348c7d5c04f408009710466f4805e8cad380026080493d02dae48010080abaf0011dc803e0800d7901112080040804ee9001848800e08000950346948118080062303e91c806e1ba4b0002e08020ef01236c8060037adc000e692b18001208021e501256c80164d81e8000808006830022b88006080083f004c94802a03086800900803941013f788004080cff1001350806008074b7007290806e038a1400b40abb2c001c044c3400209c6c940030bde314003425c17c01b8080a3e7000b24802e15e6400078080058100b4f0815608021b300bde4831e840648006601e774009805ff2c00060339a00034037ab800620a6e8c00160752e8002a08005090645848062199090002a0801d630876d4809626fc9003163555b4000e02a4a8000c080096b0a4330800a,
  0x802027003f9c80140800c0b01370c800a944cd0005a02eadc003c048984001e082589500094880507a6518001008006470077b88002251b240040080215b011bec8056081afe30007a8805408181f90005b080469af89c003c08003730049bc810240e918007a674c8c006a08065c5001a4081020801ecb01542c825e074e8001b608013f922c9a480209a8c7c00360802065001b8880b402d80000600802bbd00124080c408032c9005028800208098c30007c480105f604c00fc2ca6b402c67d07d00072088855b00001c80223d4718005cda9ad00028080026b00816080127ba56c001806ea6c001468084c007e0800fef000dd88052024b1c00b408000a304bfb48048d658dc001a0803079000b9880ba078b14000a08020c5008c70807208044bd01de2c802c02654c00fa080057715e160803c08003c702a9a882dc08049d3003f908014,
  0x6f7de0002a0822865000cdc8082426588000c0d70d0001a0d3e64002a0a995800820801145000ccc80b49f6aec02e4080034708003c7008ac500f63302c8009c089dd000220800e6b0053dc801e03b4f0004a0800137080079f00fa6d00c6080006194bd30801808059750008008004038148005a080128f01500c803208006d32e8b20801639d6a400020244d00010080201d013e90801a08001a308001e70097950004021c54002002a7240022c74370000850e5400094080524300160880b60812b1100029c8354ac75e4024008133e7000334801c268d1c00481cf6ec000c18b3640048cbd7a400385f7ea40016080003505b9688048036e88001808eaa2d0000488006080364d00678c807e08002e3021750801e08016af086b14814c25fdfc00a8175da4002812977400a808012df001fd48036080044904aa00801e08003e508fc7c803c,
  0x1de5400521cf488006008002ef1b9f18803c08ccd0003003f8d000020805d6700508c80301adb7400880873c190000fc800e0813f6d0000e080ae080041900378481fe0bfd08008a08001190308cc80222a1cb005ea327994010608016070013b080480801b551e8d0080127e0f540050080010f080015d01b65d004608004cf0199b0805416c848003608027170016a480020803e09014bb8801254ab4400220800359019b30802a087ab6700015c8030084820f000144800602469000fc080121d03c25880660801d9f00bc04807a39ee88004e6840a400160801bd1001470802c080007f080008301dd8900360801a690015dc81cc080317f004e2480561dd818059808003fd0305e880721f5c6c00f8092eafb00001c80b208003e5033180805c0800d0300f1a880760503ac00b64ad190000608061e101088c8018080024b013f84801208007eb0068b080280800035a878c0804408732a9000098800c,
  0x833497000168806208268d30002548034031efc001808002690ca9ec8008080b9dd00165481065679f0000e097eafb00001c804c0807eb9002f04801a080094d1b7bc8804626c8d4001408001a308005b300c83d008486dd0c006008004250fd47481aa0803acd003178800608106c9000b2c801206d2e80034520f8002d808033c1001c108010c417300072a380b400380451c40072080394d01598880600804f6703281880c408003df02d2d0802a614d3c001208651b300007880180802e97004b48805608010f1011f6c82560800097080031d07881102585b098000480805b0101275080a80804fd9013860801808011c3132a50805065a7f0002e0802c5701b984800e080a793000878802a039bb40088080026b00803480c80800de500b194809a08000b3015d5081f408030e5012d5880d00800821782f2880144533800058031a10001e080a247003354801e0800ad900caf8800808034e102cbb88072080a175000364803c,
  0x801fb500dc2080560e700400461338780068043bf800b808000e304fdb880de044bec00720a46e8007e029bbc01ec429e04002608691b1000028800430e0a0002601ba3c00ac044cac00b481fad400560df86800a214767c002e08001b107321880140800e7d0fe4e080340802dd3000d98820603ebc400420804f750067a8810043fd2800d408000a309cc408028030c3000b0828ad00010080021d006d508014080228504383880060805ced000f6480041de0ec007e0800053080006b11fb9900de08004a9bfa96c81460800599024e9080c008001a502279080f46624a800c608008e900311483ea080918500925880060800b6f600fcc80080801f910016dc80662399c0001e0811b630018ec806c0809031006b74802a043e68001e0807aed0003ac8022080e2cd003ca880b0036e98000a0800db7005d84804808010e702e0bc80a20387f00024,
  0x830d190003b48056080780700d660805808007b540c5f0800c08005110046c8802008035d50091d88094080001f206d9080724569cc007e080ac5b002fd0824e21a084004e0486f800040355b0007a5baf1400120b195cd00000880280814ecf002028810e08015bb24fbac80b608044bd013c60808a2c45ec0198080080500e20481b008001af01c204819208000df8102c8801c08001b107c0e0800c566868005aadf7e400600805c770191f4800e080015d00db68803a427cec002605aed8007c08013f917fdc080420801ba7001af482602c675c00f0172aa4000a0800ffb0030a8802004e688000a080009732490c801e0800d8b743ad8811a08004a302486480bc08000c1080024b04287500300801feb02dcdc8016bf4b40005a08097250068c480364fa2200146080027712a26480ca08f880000c08016bd01a8f88014080f9a3000340800a072e9400089b815400a608004b13eee3080d8,
  0x800c775ff5a0805e0800f5b00d28480bcb531ec044808232c00060802923001c508062086d97300007c801008000b508000c73c2e75001808003fb0049bc80f6cfc0f0000e084fc7500003480340561cc0116080038b0369a0808a2bd1940184061c8c003c151fec00545e15bc00260a287800b20801a691a9cac801a3251c0003c04ac98003a721344001a0800de54580e080420800f29001864801e080026b00d4e0801c0894ec7000018801205850c00120802fed0182a0800e06524c0082080002f0b76c0827608000970800115400f5d0030081981f00012c8066080016f050358800804b758005208233b30002ac805c1eb65c001e0816b9b000800801c04861800063eddec008ccf2d2c005408003350d7c5c80280686f400428cb008002a0801ebb06354c842c540e6401c2024fd8005008005fb5177d880543932b000061b5f5c004c,
  0x804a8f00c58080342489b801160800511086a4c814a080502900066881f6180594001208000ad1803a8805a061cec0002112810003009ba500082177b7c007a08001df022438800c0800c911b8860806a08166c10006cc80662c4d800186080146b042e04817c080800b00059c802a129da8003c08e393900001080a61ce8640008082aa270000ec8010080125304373480f06241a4001a080152500b36080c07ecce0022c0803f6700172883620815f9b00257c806a0804de100393080120809f8f00027c800241a1b8002808001c1080035901a1a9001e08327dd00012c800c0262ec00320b5a800006082694d000994800c0434cc0028b0034c00d40800cf706470c807e080161b1fd668802a080a2af003ee4802a0813b2f001340800a22ea2c021e08000bf8412b0802808009890073208044082ceab0000588060080389900225880520802fcf013164800c087051300002480080800071026f0c8096,
  0x20c7c000c08058b50008348030080049300872480780800ab551678c801447520400045200ec00200805afd028f7c801e080013375ecb0802e03807c011608003770544a8802a0800f1706465481de0800287052db8820c409f600076080263f00ecf483660800d3d0045d8800e08085f900bb54804c08000d3760674801e5d8dd80090760d2800081219a8002408092d5000440802815a7d0000e2bb62c000a047dc00138101130006832d28000ac080015d5b8768800e080079d00866c80060801c4f04240080b203f4d4012e019dc000404af640031a096b99d00001c80420800cb905a818800408000a7080020b1e4501000e0800bb70d87cc803008001f303faac80160841a130000a88056082b49500077c80040801c8b12312c801a254c50021c050cd8007e080120d08604480d60a5450000c08007371c0ea880f80803605003c68804008001bb008988804208008f536d5848002,
  0x26040005c0800139092b58800408380210006008008080099b13a2308034080007f05aaf8803c0904d5f000030800e0248a4008e0b4f78019e4dc10c0090a4a87c00320edab801560800dc705574481080248e401c806ac0c01ea250a580066080030100b4cc800c0801f390007a4801a08004fd2df820802208042f1001bcc804e08000f101830080320800f2506698c819097c404001408127d300019c8046024288004808bce870000488062080a715001ad48052081059d0001b08050080e6ef002ed080f408307d50000d880680fd7080198080077901aba881a8b0023800600800355014898803c080474d0003c0804a0f101c002404e0d4000a0800071075b7080c012a290000808000e9240040800c081d3870016e8838e0800329080042700ed5500f2080058171a4b8807e0800b5d0037dc8054081183d00043c805819a97c001208044a5006f90800e1ad04400101ae62c00a8,
  0x8004551a89e0806c08001b10d2ac88036309a5c0024081824d0007bc800e0521d8007cbdcd80001a2e8274008808000e307b084801802ab9400d208006a3035f8880680c8158002e118b24004a0809fc7008858814e080440b00179484700c794f700000480180f994c000c5566dc001e181e98009c08000717db310804e180000dae24a4802e08007eb0059b880a40802e33004c108082080c8e3000d8c80480805d1900a884804e080fc6d000300803c8aac38002a0801b2300ddf48066081cded00148881e20827ae1000094804e0819d29000148801c0800397011fd0801801f260001a0800acf876694814e0800161a1c73080060802f4b0044ac800802f99c00280dbe4c010a0bb5b0004c10d08803720801aff1bbae4812e0801c45000bd88144163df0004808002b308004cf007ee100284d0c10003e0801279001eac8010a5c2ac002408000471d604c8014080713300ff1c8022,
  0x8cf78005408000d315053080b2243c6c001418ab4402c4080092501f694803c08000a316358c802808005ab029694803c019b54006289e50801ae5d6b9400d43123740124080d2f1001d948032a3db8800a21000aed00358c801008085ff0007bc80180808c9f002ab48060158a24002a080ab73006e40800c080023906118880aa0801cb50007c4809a080aa570002a08042080606b000e9480120800b578febd88050080279500fc888006080036d106174802e080210d0010b0804e0800a7b03ae0c80145dce840300a4fb6402ca0b7f3800880bf56800200d1488000608003b969fc74810001ce54000e080864d00b8a080d808035e70004f0802e080035960dca4801e080015b08003e50173b90062b9bf9400040805315001bfc8066080422f000840805402284800920280fc002276aa9000184b240000020848ce3000034805e08094450033c0807e215f1c0012,
  0x8cde000240804c5700245880480800c2f00c3c88064080f7630030c0834808001995127f081680f186000fc03f43800aa08fa14000a08004eb018780803202edd400060804645022cd0808e080031301ba448014080052f08005770075bd00180651c400120802f51005b48800637db64002e081c9c700015080300803d3f03eaf0803808068c501ec408040080285d0525c0801a080050302b1cc810e127930006419774803800800313080041b00cbf90028080d0bd0012a884f40364f0001c083054b0000788018041c28002408001a352bfc080141d409800a8086181f000278802e05f87400060806209027f60803ca5c37800308ebdc80002080015d04e944809a2800003872510c0440430b800ac0a443000380807295009880801c01c5180020d6a858000a080421f00099c800e07ad68000a46c554008c080457f000c2c807e274cf001240800281008cb88008,
  0x800fe9009324801a08007cf03af108028080026b06954080a4023d28005a080716300040483c6b9d308010c0800fa11b23a08014080c9e30054b880e40800097080050305b311000c1d4878015408007611cdfd0804408006f7005cf8801e08017e1001c34800a080138b002058801408058a901ddd0801e08020e313c4b480280806fd700021c8030080444501d0ac80500832e31000344805e0b2e18021008022670ff34881da0890eef0000248072080a279007dd080920800b3f0029848010063984004a08029d50009c8815408067850018f081da3052bc005a080ad45005fb88048080c30700142880ea0aad25f00000c8056087d8090000c880181c6708009008837e50000b8803408001070747c080b6122abc002a0800c6d68158080120806faf01593480280825ae3000a5c8026080da050035c080b40800f250f50c8801c081001500036080204d666003fa0698f4003c0cbfdc00064eb6b8000616623c001e0875a00020,
  0x2925c0062080b9b7001a4880480762c80046036f9c001408001c10da1ec801e08ed073000028809408010790d94d080d21e0264006808aafe7000034803c431dac002408043e101f00c802a0272680028027678000e29560c00249e85a400a2074570007e08005d10ca084801808030e500659c801c0b21c4008a080195b012fa8806077a978007202c1e400600800a93005f4c8018080089b0242f4800e7d42a8022c0cf9300128081d4ad000ca0803a08076f100aa3480060806d61001b6080d408055d900eb2880b2080330700cb04832601b808005404f8a0000c061648000c03a0d000580800025154500802a0800f5b003d14809c08034d3001a4c80060803a31069318804e0804bdd001a348012080008b08000ad1d5a890020080025717e868803050b56800ac080243d0256b0803c09f198001e11283c004408025270dc03c80340947ac0024,
  0x8002f9121ca4800208023270012288006106b8c002a0803e7700156880701439e8001208085fd0003fc8018081cc9d00153c8008081af6900016c80640df0ec00da8ff31800160800cbb005ebc800208009490346d8800408006cd00a92080320264ac00f0135d7c0024096565b00001c801e0800641278f6880b40e165001000800bdd07ef9080de6adb5c00b6125f380120c04b8800160800ffd1fd3dc80420804483001d888050070288003c0800043080026924a40101360c6c3c009e08533330001d8814a021844032a1b01900084171f880034080050b384600800201979c00400311f400540840d8d00048c800608000a3072d68806630d554003003a6440006080011900c93080140800aa9483ef8801c08099ad000810802608011a534033c8034081480f000c0c81b60800b29003ed082fc50afe8001c5de5200044080018d025d788030080063d009328826e,
  0x82619b00007c85e0080048b0dc7f481980288fc004a5fd7d800cc0999ac500002080e8082467f0004b080fc08007730971b8801e080005314f5d48012080025103d158800e08001155da57c801c0800b9309ff54802a128850001401d0780040161fb800140800ed1009f80800a08018d7009bac803228000074a08188046381474003e080121d0fc80080ae0f0854005408496810001648144258304004c3cb48402fc08003f5a15a7481aa093308b00001080c008294590007308034080085d014e9880060802e010ab78c801a4f8928003c08246550000b0801c0800f6b004848806e081889500176c81c8080074f002d34801002e29c00600854f9500003c800c08029ed076e9c807808004250197ac80b626af2800222e3b6c00d20c9cf00084080011b0150188020080d9eb000178800c0807705005510808a1dc15c002a080260f0750e880a6080092f00290483720831ec70000a88222080009504281c800c,
  0x2ecc8000c9391800030040b60001e080602f01f8e4800c080002f5e31ac804402790400160800259246fa8823006506800e8054e28013208001f301cf14800258d68002b001b06002700800043080038b03c0c1005008006470139a0801008002a5080049d00b58100ae0801bd701b0b48038080a3e5001574800c08014b706e7bc803a08002a1a29c18800208270a70008fc800a080a31f001b3080360808ca700e6ac809cca920c000801b6f400180802cef0920148042b77658001882d78803dc6d77c0026608a35ef00003482b85e6c6c00d2080051b063ce08030080004f080015117ac8100040800f590040c880063ffaa4002c31f5ac013636cc18001402498000101334a0008408cf4a50000788012c8423400061d0388001e080994100867c80067ecde0002021f6e0001e24cddc002408343a900005c80888fe0a400300802ea30088ec8038,
  0x8001156fda34806e0223f000b4795488038a19e54400ac080021d00989480260803e1d0183b080108e14f0004e08012230031d480fc05ac0c001812360c001a0803775012398807e081d4910003d480460b26b0000208019b1003f2c801e0a04be3000010802808205c30001208042380664000608008517f2990800e08004bd2621fc8040080707500048c800801abe4000a283c50003c08008690048a8803e08001fd592174c46c08004690085bc80241f3b3c0044021c74006a082bd0f00006080961465440308b4d1ec0102080019900f22080d203d3b40010206eec0024080020b11f9f4800e0e09d800760217bc00205fd95c00100dd16c0020080118105d47c8010670914001845240c00505537e400640802beb001adc801e7e0498001e0840a2700009c8044b4dafc00b8080045d08005510033fd001a16a710001c,
  0x80002908000e907bc29000c041e40001008000891bbee080660827c8300029480142bbac4000a2c9688004e0805a0d00027c8014082f54f00012480a208004bd1b6a7080280802a8903b4c0802a08070c3014544802608022e5050aa08012091b64000c52b994000408045e303ce648096052e3000a4080615b003e6881f0084227d00031881dc208730001e9521bc008408012d102677c80a808002b301381c8372080c99d000808803c080a001006920803c084e155000098802e082737300096c8024020994004ec9688800080407180082c1a5d400180971ac000804250c004cc66b4c00689c93f40064040014007e15f618007a08091ed000f8c8054320a04000a0567a800300800dff01bd388002080060d03aeec80045b67f400140801ef7002e9c80460836299000108817408000e906f45081340800bc34d57688124574a400116080067f4cebfc8004,
  0x2b7e4003408000e38d98f480060800d791bbd9080300349b000548e88580012091884000e06dfe800902733f8000a080a6c000e080f2a7001f2884ae08000472fa24c84320859b610001c880180af0f8001e08000d30800119108835005a56e818000622452c001e080259d005e50806c085bad70000a88048080008303a128801a66218c0012763c9000100bffd0007404814800043e40600018080016f012870800e6f0f1400ba0801a7b0025a08054080c613000ab8802a08009ad09ce0c802205c9a0004a0800841283b44802a04b5680004080531d000930807a0803661001f0480221b853800183f7008009207ea24006a08009d90ace90808a066b4c00320f2c780018090316b00003880b2080159b18b85c80a408345c012ac3130803c208cb28d00005c80580800e9b05bd94834e09824d9000018801a08ede5300001c8006,
  0x80b8bd008c5480283a6c74008a08001af053c5880082297c800720800059030be480880833125000654814c080d081002f0c82e608093b5006a2080680b31d000220801f0d0c6504802418b16c000e080037300cbd8800608044ad007654802e72ae00012c47c1a8033802165800a20804807033acc800c080503f00902c8010080876b00060c800e0adc60001c08002e3031f3880620800c2f00e2948040080110500800480260804d51000d48801c08000d31f61a0803634c4940080080163916aa1c80347e67140056080023b0891a0801008067bd0003008042089318500003c80300203f4000208042dd03da68802a080015b08003df03049d001c02754c03aa01bc0801da08275c5000b5c83c01cae9c013810dc140028080069d017a54806808001f3012af480229db450001a05c75c004005682c001a589f88002808002830e902880380804561009db88004085080000e,
  0x812d610006ac8090494614001c08af84001e085ae800840810dcb001d70806608003e5019efc80360ca2a8011a080c7730062ac80f802009c02160fbd9800fa0800a8b43b8ac802408007cd00350480740800e870036d481003c254400f808860c007e036d48015a08249d300030c803e770a580124081b133000de08008082b1cf0003d0806a786ce4000203eaf8005e0b388c001e6ecc40003808000e5080017507a211001e08013690134fc8004080139100a7f480b00801f7b04072c8028023d84018025604400562ceed00262138d14024c082c9db0000cc8140080871700fa9c80c00e0d44002a095c8000127a56ac001c0800139018d748020d154d4008a0fe570002813158000145692e800a20800e350049fc803a080014b209be081380b7b10006630c84c002403894c002c075bcc000c,
  0x1a178003208063ef00025c80580802abb00e31c800c0800a81035814800c170e5c00aa0807f8d008ab080463055ec001208001df50f580807a0800f25077ec4824a08001a301aa1880e60802ff90252ec803a8353c8006808034af0029a883e4081e0530009a0807242fa8401f20800eef5fd4a880540806253003b50801c0813fb7000408801e08032a700192c800c4d2e6c000e05e4c80040080363701ddd88006080ffa70003e4800208000ef0290188108026258003a0812a01000174802a1c3da00008074f50000a294eac000c044454001212f240004855941000242828280068209c0802585b0da8000681572c0004080277f00285c801e049e78000e0800aab00288480040425ac002a0262e0004208002ab0a54ec800c242964012c1f46c4000c0812f01000c0c802408007bb388d94802a043ba80020046d780036,
  0x80008b080037101efb100820800097025344801e080011b08001c90f2611001808002dd03ada0800c54d3f800265c931400060800481458db08004027bb80014230d40011e0800a611b0c54802a0514500266aecd1c033a0f78f000c23eb15c0010080f9a30016bc804eb8c830002017d4f0005a01a7ac014a0800679042ec8803408001a30a83c0802a01f0440012080009d080017b2865d900060e91fc002a080991700025880c0080022d059a7880b406af800080080062b00898080340801f0100085880060867fb70001bc803201caa8000c07f7b0004e8c680c0072080e6e3006df0802408000e3013eb8810e080015d1de65485d60802359004d0080d808144e9000130804608007570150b481460802bfd001ac8807208010fd0040cc804c021234002408011d1004e848002080150b000d90803008005b30072108058c5f820005a08006492d906c80483b964c001e0802419001860800c,
  0x21df8000e081473100059c802401b3bc004c0554c400e028f66c027053ff4401b40805fa1012dd4802c080550d001c1c801008a51f1000084801a082b1e300011880643d7e80000e10f73c01da0800d1300a4f0834808009f702de20802a0806a8d00724c800a01c728001e080317f029f7c8020080232f0450bc801008001af127cec8098080368f068074801e0802947003c50801e080680900a2bc8028080e507000f3c80360803581019518804265e35c0012af7610003c2bcbd80054080477d019cb080bc08013ed00c9b8803a0c6a8c00b66f83f8001808008db001958809c01bfd000640423d803608ea988023a0800301018d2c800e08000ef080037702bf19000c0b090000343ed40800500800257064628804608044a5003c54802409303c00020805ae5000aa080181a43b0004e08ec1c013e0da40801bc05372000b4b040e80054,
  0x3bd570003008002cf00e010800e091553100002c81f80802a1d01ab7c807808260f50000ac800a08001fd0b00a080900801541008a0080e60a4b4c043821775c0196319518000c71b380007a0800be106824c800a08028970acea88074763b1000360803c8500074c8034080006535f5148014082206700007c808a47a28000060de86c0006080071f0968188072080023333552480280ccaa400360801b3b008a78800c08004eb010350801e06d29c007403794c00a00800107111084883c0802c5900abc480220b6eb00026771e740004066a74005408075e50013d4800e0804b4300302880420801e8f005a5c807c596d3c005a08e452d0000188002c0226c000408056170114b4809c0c6f3c001e0870d8003608837b900014480021b8398003406a6b0002645ec8c00400ead8c000808000fb08bc64807091344c00143a487c000a,
  0x8004a3d5bad88036080ac270050c48006080514901cd40801e080b989000b0480320271a0003a080022d0d305c80180d718400de4f98c00042081135100021c80e409a83c00b00f5374006c08035bf0005cc8184080042502414482b208018fd1ddd5081440800409398bc881a40800347946200804a1d5f0c016c08a2c40024d9fd340068082209f00129480120800df30087c8801601bf0c0026080005308002e70ef421002a204cdc005a080091d259688801c080005902a8a0800804b1d00036063dcc00160801aa70011e8804a9b308c003c0800c771426e4819c08024d903bb8c8270080058f0e5df483120800773030ed08044080022d496208802a0801ab1002b34801808024af00c334804c08055e7006b94800c08051a1000e1c805a080008b2c79c0803c080179b00aea8802608001c100f44c80a834abc40024764cbc001008003139a1514806e080023300b018800c08008270df4508082080061100348c801e,
  0x805beb01390c80340804025023a9c800c0800fef002bec805a1240c80006080020901ec6c80868df380009408109330015d8812808026ad000d58825243d9d4003c065e940046182a60014c080027727a25881c60801a1100ac5c80480800e6b3711e4803c08001336a557c80440800b1100a3cc81b4d83b3401260805f57004a58801a08021c700322c800a2ab190001207e0840024bed5bc00ea025110003823350000040834f9f0001988024040e90005c3b4458003a0803215089ff4811c17a17c001e021df001aa150cf401ec081074026a0fea500048230780006c08083d70002d880220a9a1c007a01bc70019808005170065c0801c136c08001eacb00c0008080021d00c1b4800608002330461b0804c0a3ae8000802e808003c0802581015470800408057a9000738803c080010100e250801e07efb4004e,
  0x3c81d4004e2158a8002e4f1c34041a080134315dfc88168132cd80074080065b4372d08010bd597000080802fdd081160804808002950185b0802a679024002402d25c004202ccf0002808185e90002a08026362a8c000a04ed80000c080024100d218801e793b9c001a080480100e3a8800c08001df08001f301a921010edbe294002a03d5d0003c08005d13136a880120797ec0028080c15b0003e480ba0813d2f00105081323436d4038a080c0470057a881ec08002e704d640803e0800de501d21c80dc0832b1b000054800e777af0002a080003b49744c8072080031d409538809c080311900370080300679a00072083dec10000bc80aca81e24003204d600001208079cd013924801e275960004808f0df90000108060082abe900055080ee0800dff0079ec801a08120170001c0801008000250943e0801e08004bd03143480502a461c002a03f3100012,
  0x800ad92a2c64800e080164f020ce08114025358014a080a0b5000efc818620450801b0a37938006c0abe60008408000c103a6d8801c70a46000a20883cbd00003c803010000492bfbb4803e080016f0161c080280a1130004808000c52dd62080300800059080024102c88100681bfb90008804ea2000661053b4004e12bbc800ae080a603000174817c0802263089fcc801e0800259029e8880223a242c007208000973bc280802a93b22c01da0800647002f88802ca371a00178025410023007bc7000280801675005880800e0802089013964802a08006411098d0806a080015114c97c804e080037100b2e08128073250002e082bf4b0000b4800808001eb041a0480660800fe9034a08801e08008ef1648c480ca0bacd8002a0801127000eac80a49ae4640052739a8800de0248f402b8080028d00b2748014040874004008003590084b480060807295001b48801a,
  0x1a8714012a080010d26fe808062b81434000a039078001a11dfa40046080024b10ea6880181159080084050eb0003e08004fd16502c800c080bed9000f1c804e08ba8000702b54e0001e1647e400447d9d7c000608084910011b080241f39a800900802a550151188022ad5974000603df38003c0656a0008615916c00460801c1903ee98805c055a900436080016f03ca748534080025102f19c8044080062f00493c804c08006df8432648006119070000803a9c0004808003b9423e30802208637cf00015c802c058894004e0800b11004fd8803c0d8e0000340800977001c38803008016932413c8805c0d7080002808002a1039510802008082810127108046080150516f94480080802dc500196c80580800c0b6ce3dc80261161e802a417529000188c35e0002c08009d9778708801244609c006c1d92e40028,
  0x8002517ae4a0805008219a1000140810252e224001608004072519d080266a1ac400422368c0005e080017f03765c80020809343007a80801e9525a4000c0801b4f00254c805a08010b1451a9880125b6364003c7881c4017a0802c1700a3d8800408006fd6e11e0800608005d10ac20c80148db50c003c0801d35037c848042101ab0002e0199ec008401fadc00560800fa702a9a0801808003c70f539086002bb530028c03f5e8001e0612240002056e88000a01a6f4001e080429103e988804e080b26900191480180a91ac0006080055702eef0800e080d36900011c818608b019b00005880040821233000540810872f4b0001a080037323fecc80180803a4b00d27480060800277008b40802a080d099008bc4801e08000bf1e5c30801808b5109000080801e13813c0022080003599450080de083e6e100003c82120828ca900046082160804d8d0007ac815008337ff00017c80c0,
  0x82d8450000e4800c1871dc00147a0d2c001c397b2400b40821eb90000fc80060817a8f000b7080780804d510046e0805a42c3fc003c6edaa400560260a80022080062b1dee8480485f6f7c003008016c30837cc8060b889fc00240806cc70003848030085e0c0014080d3fd007e7480240805a67000824804215c09800121000089205934800a2fc940000e080bfb90010348052040e0000300419a0002408195df001e1880240800833008790805a082473d0004a4803006d6bc004e08001f7368ee08026080079d2fa7cc8022080009515ba908030080015b00c99080029c40f4007050a15c001e08bba7500003081260804eaf00089481da0800dd326f310807a080f8dd002dec833408028f700213c8036080daf500013880201021d8000a0804555009024804e0801763004cf8808619f754004608146cf00030080de49341c00a802130c000845a5ec0082,
  0xef538003c02c100000c0a62a8009e081918900170c809408304790000fc802a08004bd0568b0803603b8d400080801ce10619dc8052494af0001807cda000c201e2ec001c3fd6bc003008001d304c884c024bf6d54000604cd10002a08d7141000084803208003970ebcb8816008028ed000b28800e08058a9003464802e08007610031808180080006b2614808084080010f022d58800e087554700003481ccc0bfc401223c83800210193d60015a0714fc001842ba240120085dea10000b4800c080109d00ecdc8008080014b080018501c69d004008006790751bc80140800269029c748072028c18004808004275b06a8800a082283b00030c802008008cb08310480480348bc001008000c1072f9c8012add690002404741800aa2a16b4016809610c051003578c0228c80abc00166f5e38002c080072701b9508010081c9ab001b90808a,
  0x9c51c00560801999004240800c077078006a90f324000634534800621bb81c000a080258d0124b08050a5d730001c0a89a800021dd44c005a0813915002ce0806408007f7001bd88008080041b7606d8803c083d5df000050801c191f880140080092b0023988004040d10001a0808e7f001564819c0808d9b00db24815e082452f0000c880040800071060a20800e0800e175be7fc82a008002691d45d48210218b8400043fb61c000608015111704f0801a0822591000b3c800a3943f8005008011e703500881f208052bb0015bc808821e73c00060ca038000e080ecf50010dc8022060078003e230c7400a6080004f08000970564010020374e4000340809c9d00058880120801b731ab4948078080172302d18c812c0803f37001134803808023dd0006ec80c00316dc00580847c650000cc80420c4d2802c005b438007806f008006021b1e80010,
  0x80116f097f84803c502ad4001e05306000403c91e0004808001cd01e0f0800297c09c00340800287006d44801402e30400360801087001e1080ae9e557400dc080037300d3ec836c08008690217d480560800f590034188060078848003416fb90005040741001e6082d7bb0004f480dc6c747c01040d7594002a23a7d000a20806d3f00112c80120800c77002b48803004286800660f5a6400180297440076d7b9e0003c08000c501e048803c0280b000300800577003390804a0806b0f0013ac804c080009d080018d03ff0d001208000e32112c0801e0805f7b00162c81500803fbf004e3c84381eb724043208000a70e63d0801a5cdebc001013db5c002c080f859000374801e0332680042080c8cf000cbc80340800af300e12480141641c401561514f80024080244d00fbe0803014d7400040080067901f740800208006df0397ac8028,
  0x180fd80248083648b00009880b40800fe902e910808208000250800053298ddd000602c6a0000ea0df2c01b608166bd000a488028a07538000c08069490010b080260716fc00162650f8004a08013eb0089a480160804dfb030c788462680cdc002608001c1097928803a08004e1063c0c800e0801d7507ffe8803c0800cfb008da0800a08009eb2cf424808408006ad0cb85c823a15111001aa237d14001808018b3060da48038080e33900058c800c23bce4004208006fd08ee808006940dec001004ad6c00080801e2500a0948138080614b0044fc803408009fd002d84804401cfac000a080150b2dbc70800e3ded3c001c080202d0043d48050dacdf4007811c44c00e407001c01c23a57a001980903ae10000108018080161314f74081a2081ac29000fb4821c0800b8d00bf7c800c5aa734001e049a10003836bb000022196e0c00846b23140050,
  0x800a8103d47c802a080025711b2f0803686c7e4005a0b78d000300c1ef00020080033501177080180801a17019760806a080052f1bef4c8042080001f080002f640579003e0800d8705eaa48016be2ea00014058aa8001c2f82c0002a0803059001c4480ba07f3c800de0800e8f00a50c80ba02d4c8008608043370185148132080ab730015e883b2042fb4006808092ab000ca4802202bfe00066078f5400080983bbf00001c803a0807e2f00cd50804e08013f90683c4800606832800c8080138b004ca8801c085b3a5000060801a081152d000724800a0652f8000292156c00347c817400382a500c00e270bfd8013208010a30050dc80120804b6d000510800283aeb4024637132000108df48000200800d1303fac08076080097768f8d4802a508200008408008f93012d880480807c310002e8800606e49c008408000658559b481340811de50002448082,
  0x4e14b800260800649041594802e08001df08005cb01809105ca2c1a1400122df5880024081773b001830800801dbc00042084b5a10001348010083596f00006c801e0801e2f0a4160804208000c108003a9072f25002602eaf000240891080064765600001a0ff8d4000cb2bddc0010030984000e0801cf90e8858808a080099b00251c800a0801b3b0159f080720ee71c015c04d49c01c401ff3400640800acf0041c48006089238002c0800b512218008006080594d00058c801c0814cd100192c804808007c300551480080b402c0018084f7e7000094803a048288001e0528b40050080bfe1003d7c804ed8370001da1203ac025e10000492cae9080ba66e4440144080005302ba44821603d438001c08000f19c58b0800c6a97e800a20809e47006f0c80120808e6900c930802a08080db00c6b480a8080123100ae5480f2080010d01c6588006028a8c001c,
  0x3df8c005c0805fa1003674806407ab5c012e0800a390052e8842a07c08c00c83dc0e4005208000df0b8a10803008a5aa300009080740714c8022c08009070692d0805008001a32381b0802808080a5000b40802a083d92100009c80302d972c005418fda4000e080dea7001d98805e130e9c006008036cd00543c80146d6cb4000a080014b3c0510807a024cac00520800bb701294880200802b5500195880940801fe1009cf080080800251025a808040080002f0800107ad010100564a6924008a0ee54004aa0800abd11ca1481f2080071f0082788144080078d131980801c0c385800140806c2901dda0806c023bb800347b5e20001e63b28c003e0800e2775eca8801208004550032fc803401a2a4001a052648005e058fbc004208008e9042798801408009f5001900800a0a2fe4001201abc800782e4388002a08003b9006b94830289cd800004,
  0x80227f000f4080c00800fd913d3c08196a0ad0c00e62b2a78001e0810d9b0002bc808a52a4080010080029501699882420979fc0006085312b000058815008276f7000418804605220c001e020ca00032080089f02912c8018080b377001934800aa7e728001e080008b4b4dac801804134c00500387f4001c08007bb00459c8018053d8400244821b4004e0801591018ea0827808002e70244f083c00515900022085e36d000264804e08001c100a6b080301aa9f0003c19615800bc0801e1300b6c0801608032ad035ebc801408002a1009a4c807c839e2c000608001cd080067f00ddb9004485546000060204bc006408001bb087144803c081123900066c8012082a7ff00057080f6080006b05e50c802c26d8bc0016039900003016d7600002358e5c0018080014b9871c48004080024101be3480060804e3d009408806608001b10284c4802c0452740040,
  0x80314500719c80280800f5905aaec80060802ff90010e080724b4a1c00149ed10c002e080042500bb0881220800aed085b4c802a08016090a9720801208019cf1e8bc48028080059f00fa1480d40b72ec003008004450db934809a6f61500006c32b5c000e3bb4080010080174121ed78801208000fb01431c801408136e5000224808445950c00048fe43400080822a8900028480a8085cb0f00008c80368c6f80006402e398012808059ed013678804808011830239f88048080017f0169e88718185f88009808002930451588006473134000408048a100180c80080197bc001620e6c8000608c251b00002480020801a05026c78803c5ffff0000a1ae2e40054044ff4003610fd5800420567b4001ad1b690003c080c6a1001478801808185f9000778802808cae0d000018807801c0c800140800d875513e080580235b001d40803bf5003b8881c4,
  0x2f520001e08001df01518c801a25be900040080246b003510803c080521f0006788044080001d0bbfd0813e0803d97001214801e08015370cbd98807c08099f100a6808014722368001c4ae020028e661f74017002e56403d0c1e534001e3a32d8002a12870c000e085dcc100003880220801ec50015e4803208063050184f08052080252700e9ac802a08299cf0000d880140826cbd0002908214080728f0002b88032081d081000464807c0fecc400320ee20800100296e80030080003b06c588805c77dbf00004080d159005ec8801868b60800b608182510007f4805a08b9b8004e1d6dc4001608044d700a17080fe04085c003c083c121000044814a01f13800223e87040006167fb8007808060ad028e1880b0945f8801c00800d030142388594080000d08000a723e381000c01d5c800482ca34800440359b0001e0f7d9c000c,
  0x80006b080010d0800690078084949f0000e8807808022ed000cc880420802531005374801e192a48011408029a10c8500801c09b01fd000018806808009f50045e8803a08014a100c7ec855a8ab470018055dc3000060800955afff3c80281a868c000e080013d00ba28800a080a8a90004bc80180897e3500002480389d7ce4004c08005ad007d648008080052906e58480780803e230032a480ae6bd130012a49a3f4004e08007eb10f8c0801808000710e6c108038080003b0549a08018080132d030410800a2165ac004244f02801a0057388007c0800047203e20839e88f474027a08002dd0078308038080150b036f80801c08001a304399880380800b5d1cba58803c081a25d00016080160800d3f4d9d9c803616171800120800557003edc800c088e3330000548090093ac2d00000c801e12da70004a084395700004480060a4ba23000010803c5a74f8002a0822b890000dc803001a3bc000408056ff00a644801e,
  0x80042515950080c6573c5c00160800067080006b03dba90014080004f06ffe080280a52d000bc0576b80072082365700009480d20807f430001f0817408007bbb6991886f015af180048080058100405880340dc4d00018080a09d008fa0800201d4ac00660804be3023db0802808111290051c0801230f9e4000c0800ceb04bf54802408026ef0098348024686d24003604c398002402fdc0000e043e1400400802bbd01959c8014155c74008e080565d0031e0802603bcd4008277b5900030079ef00018576a800062080f4a300077c80240801bc508f504802201cd70042c0f0ca8000806a768006001b6380010080bc83003e58806c0921f7500003081a40a3de802f42246a00012080023b110484801489e804006c08005d10060a4800c02618c00120800301011080800a0808b0d000ec4805a16fa580018080a6ff000df880e0,
  0x2d5ac0002080055d0f2b588046b8e98400740812fb300024480460801807026688803e4fc1a405340cfdf401f203c6b000e21e03b4005a0800089036d98801a08021491344f48018040da4000c02cdbc0046845490002a0a0ee8f00000c80060801a4d0286b0800c920568001e08073c01100803e0900bf9c804c0803ba7006a14801a08008db022270802e0aa9c4002a6b6460005677083c00160800c9d0778f8802608173ff0005d4801e08343bd000100807c08412a90001c8803c4fad9000660802f29002214875608003970c54d8808a08102bf0041dc803208006fb8382e080280800209046b90800e0800ddb00be1c8022082c6dd000630800208002870165bc8064995cdc0062033da0002e04292400320800aab00c9a08036080d34b002084800408002ab75c8dc80080ac06c003a4aae280050239938003c5dd4b0000a020334003e,
  0x800469154bfc800876b13c001e5beb680084083ba7f0002c0803a082a28100083480200809a910001948046080002b080015d0750010024080188f04a7a88282080316d00056480801cec1c004001deec004e080017f061698800c0265800014032018000606b014007e14ced000180802135021e2080040806d31000cd8803e0800551014c5c80420d2b6800fa0808423010fa4829c2f54fc0088080015b083244808a7e61c8002a08017a502283c800e088f52d000038805a831e8c005a0803b2d0030b080540d28d801021087f40106042fa8010a236d7c01680805d67000854800408000d3080038b046c5d00960816aff0016e0800808ad27500005080180818d090000e0803a587fc400480806dcf0068f480b457e4e400fe3f4978008e209e14004a0804d2f000568801e080314b010724803608004490145608024dbb108001c0805701000a20804408af4b7000028808e,
  0x80064905974480ae0800cc706a678801c084c60002008faa0000c08938c9000058804c0392100008a74160002a0e4fac004e1ea5d0012c08098e300ef7881ce8b197400522011f8007a3beef400181d5bd400600d34e4001e1ea7780010080004904f038803008028db001a88801e21cbc400920a62fb5000008814a73ba1c029abf79d0005808009d900d320802436f828001808000f108000fb4bb269002a16f31400200ee75c0034781cec00d8080139d250f44805c7342dc003051906400dc08055d900065482e2643008003c0930ef500003080388ee380000a4017fc008a086765500022880b048d0a8000c09fce0004808041bd03d7b08006080806500b94480040805363001ddc802006ab2c004203707801de0802737038ba48356abb1d00088081473d0003008032080d6430044a48004,
  0x80015d05531080e2080011b28490482d0080390100126c82400800c410093cc800808075b90021c480120aff78003a1bcad40002080009d0800259067e81009008008f5005ce08040151c2002040801433002dd881200861db700004881280800dfd078448806008021b500a46880220231b4002c08035e700737c803c082693900007c8028081b9e300024c800208002e3769ca08018086770002a0800581003afc800c06fd840064043df4005a02df4800606a8be800a4081101d002000804608003c7d3c554801a08060bb0203c0802a080031d0066bc805a08112a5000de880041d70f0018208042830026d48084201284025605c8c8001e59f4fc004e0800419416760800e0801b9d003acc806a043b3001c808003cb2309a08306080127d13e39c801e0800cbb0ac578805c50ae6000120802c090015dc801e08035dd0007408040080015100ad4080309dcce00102085412b00006c8002080438d000c088012,
  0x80115f0240f481fe080c5000d608017090227dc81b8080c3830002a480dc080009d066ec4800e0806647000d0080160806f5301d574802a5ae280001a2e968400060800209176fc080109f61e00012043e8400c219f3a8004c0800a3100d56080140f2e58002e3f4674000e0801337035bc0809a42fd4400420849817000048810a6b94ac041476e7f40028b843ac004202fb3800060601bc000852c474000c0801d99002fe484800803daf00296c807037958400180803001002fc480060c26580006112d94004854ab5400060812d9d001c80800c08020690bc4a8803209d1c47000014801205462000220803d73000804802012eb1c002e100000b0800047b202010018092202f000030800e080df4b00564480c40803079006a44802626122000ac12d9f8000e01acbc0034bca264000e0800b23004ec8804c080ba07001b308020,
  0x240880010080001f080004f0b7f4900020801127001604803c0c5794000a7b9c48000c08000e902c370801e101a0c006e13b038015a08070910006cc803045c24c00c00803dbb00c15c81b2032200040c39c3a8006e080336b000adc804608001d3019c80800809ff2c1000010801e1d3bdc00fc1cfa84001633aa10002a080a351007c5c800e0801e17002ae08010080004f08000c106cd8101529d5a3c006a0805dc701acb880480800059080013765f65900f008057c500043880e0083aa0b0003c880589345780024080018d01b66080180802a6507815080bc047ba8013e08000ad08002cf01d44d02261aa990030e33db640034082266d00081c80120806d250003488026080637700201480240934dc007808086cf00088c80100428c400d408016930358648060080065300ed04802e04ed20000803b7b00064080004982de3880c608051e30007bc804808002a5702edc831208129fb000108812e,
  0x80d343002ce8801808000a3131fb8808c08006bb04ad208016080040700498c801205955000420855f45000084808603fbc0024a080215f006bac801a1c0dc800180305c803d8081e18500042880480421b800100414d800c0080220f008e68808408000b302c3a080c208008db01f3cc8144080628300065c80a008001f740b54c80780806ae100216c8032080016f55cc4080660800d4f272e3480a60800095039be8809e0800f2500208c802a080582d000de8802208006c528644c801e395658001808016a90112c8801e053634003e080009d02d7d0806408000ad02a378804a19f39c001e08008830a265881120801c45000d4482c004b2ec04b60801145001238807e08461c50002a48004081716100177c80180800bcb1028dc809c08058df021c6c80140802b9706f41c80881d6ea4013e0802359001788803c08008db0021f080203571d000240581d8000c86d55000580c53a0008c0888aa50000c88018,
  0x8019b510984881ec08019ed0c039080d208026f50019bc805608057890023e081780a365003843e6bf800e001f55800700e2608000c021b70001a08154d50000d4802a383df800840804561010120802a06797c0042082fe3f000578800a1bee8c003e1719680024118b10001608036530506f4805001f8c400ac0e571c0044876acc003608001a3044198804c080f8f90003c080ea0476ac00fe0801f0d02ab50800623b0e400104354a402305fe0240136080015d46a2f880620800371b7149c800608013450014188004080035f08003e5016b61007208007135021c4809215ecd803cc08fc00003417260800240805b1f002610805408002bd00781880384c71980054ca579002280802c35000bc0804c080be7f000618803602e95c0032079988004c0810dc50003c0801227d08c001a080e8eb000148801c0980700024,
  0x190ea4004202c3a8003468697000120800cfb1f96a48026044000001602e554004407e8cc0054080224b008bf4806a07a5b0002a0412bc005404b75c001e0800a85002a48801e86eeb400800a935400de08000d3af1260802208023030086ac80320804e2b000a48800405ccd00060bc48d000240811b370020b88054032f40005408401c5000048803003d608000802b9b8000a0359c400600978e070000248030080d82f004c8c801412121c00c608017d5001540873002a8a0003c11785800200abf825000008804c1047f0000222f93400700800a1f00591c800ccbd924004e05b4b8001408016d3001070806405ca18000802a7d8009a080c24d0018fc80080805b2b009124804608000c7013ba880661b93e4006e03f58000600802e330008c08034115d5800381071f80070,
  0xf608401ec02ca9c0126505dd0003c859848003267abf4001801c394000a041c10000c0c0dc8005425a1f000440801df5000b78803c0800f0b036950800c0800cfb005c4880b245ea3c001401bd2400062216200022d9c73400322242b8001c0801ad50111c0803c02b908012e0823f77000d1c80f60800ddb01370081920390bc02341279fc01da13fac001bc08015b5008668801c01a130000808009ebafd60080a008003c702b8c080060801cf9149dcc80f6080f859000d98805422d9a0001a080015b0be384802208011a501c69880180897a80036080013d080023b0bf9c500200805cdd00269c80040801af30093cc8042080930100054081d4080483d0032b88012080042d00f30c80140815443001004804e080b25b0062308078063bc000100281a00008059c50008e081a869000f9c806008026810edfe4819a0f66800612,
  0x7ddd38003cd150e000060b7ad4005a07c9200162ac3fec06e45d978c003e24b198008208006bb01d9ac802608035d500eca8802205fae40026091898001e080305b001d74800c03db8c00420fcca0002e082f0ff0000548060cf3d5c003059682c001a080c4c900805080420318bc0090080402102bc0c803608081af0035608006080042500554c80580800bcf003a2c800201d62000b408026d50127488012bff9cc0012080529303269080520541bc015c0808cab001554800208002dd0d7cf080160824de10009fc80380801e7100fdfc8012755ab0005a03914c007e080050b0075e0803c080017f1b990880420800757235b2c808261aee0001e1cfc14002a080004f315690803e08022e101b944804e08032f3012cf8803c67fe40002a08008594abbbc83461238a001340801979077d58811a05207c00e40805a7700076c8094,
  0x1bd3c004808a6d400f609d125f000008817e080030101e474801801b54c003cbe5714000e4a0f98003608000a308000c102872d00584fcf2c000e21fd6000067dba2c001607bd08003e08021b30054a4808805ee8401100801163000d4c812405fb8c00e60800b992e94a8801e02a06400220800b1500baa88006147414001201e5e80030080f409000e88801e08067510084e4806808366f700004c844a082a845000418801e080082112b14482260802cdb000510804809d6e0001a08a001b000064803a0802c0f00265880180802351006228804417c1400076086e83f00009c8038080074501063480e41c06f40006dbd3d000100d68900042080207710f02c80300806ff7008904800e0808cad000bb081182e7c4000b0510ce0002a085774b0002bc800a02de88001e08011ab1fed5c800c08001075839ec800809bdac005a01c5200004,
  0x84746802ac0800af1302480801c100009702d9d88066b35cd4000c08008dd130bcc805608020ed014938800a08909400300819e770010ec801a062a100004082112d000678803603d44c009e0802911095560800a0800e59236d2480780800065045eac803c081a64d000b7c803008049e50124a480c008004fd07fc74802c08183a1000764804603afe0001a080b9b70029548016080244d0cdd408006080038f1168d4801a0800e71251780804c0805f63000d9880d2082145100012c815803736c034e1da3f80030080076d07b3588162cb263c009408161f90015cc805a081443b002e68800806eae80022080013d035f64807a0262d000040800f0b011d48801e080a56d00960c800e0802ec10119f080100f76b0002008b477300005080be08029ab011724808001d47c002801dd8400140804603004f3c80ca0807beb000e8880480800c6d01750880f0b0761802902deed8009a1d2b0c01e8,
  0xd3e458003a080017f1f1364801e236748000e083c175000044800411652c004ac20c00002e0800517156d44800c0802a8300639c80b601a8a0004c08005f31234f8805032c42800464db92c00c208002b300ca788066080fd99001c3c81c053e44c040e26e170000c08305800980921c80006c90cac007613923001aa147c84007894638c006e080258d048d70804014b6b0000208000a70172b4801c0801d6300ae6c802006d36c001808014cb19901c80b2082149f0010808050080320901fa20801e0747a4002a5863f000a00808215001cb080620b7fa83000004804277c488001603bde4002608057a10028d0800a103fd4010e2d0360004a080120d145f04800a08180d700064880060800a63001ecc802c01d1d4000609ca1190000088024cfab40006c08001af0fc3f880f6080096b0022f480d20ea90803c0,
  0x8005b300d968801a0802c0f091ba4800a080215f0178e080b650b21c0028102144001408000df018634800c080064731889c80e40b78e4004623625000380800b510ef0e0802208018b303d74c803e0edfa004f05c1b40007808000671631d080020800abd1ba8148012080088300402880340800281080044f007bc100020801a05004bbc803a25fe18002a08008690026c480120816d710000f0803c2d2e6800180805c1d01daa8803c0763500006913c8c000c27de9c0014080587b00c6a48010038b5c00141d62ac0016080010109867080980800137026740803a5add04001403b614012c0800a810025948004161fc400180802359002e8c805c0808c8101313c860c103184017e0c15480020080ecd7000d88805208005cf1e05c48006097158001208006d91d6b74800c53fbec008a329418005a08002650e3f4c8098728f4400480d27340096,
  0x801ebb00803880160831fbd0007bc800802020c002a0800043080033707a009003607c1cc00643a25f400140801b05125654803a01ea680002056d2c009a0800347a07a90805a0f9144001a0be018004602eefc00380801ea10044fc80b8080a00d0002ac81aa080006b080009d0a8049018e080037108529484e4082a76d00012c803023b2cc001a080003d08000a72db331000609a9340028080f0bb0038f4800e1a4278001c080010103c1208098bfc9b00004080008b080010d1d4949002a01b3b4003e02bdd8005a036a3400780800b3f001a44803a0800397a4ad80804843839000086b4c200094080020b031878805a0800b239e769c808c0800a571286b480be22ff5000d406fdd8016827fa88004e080238300126480400941a1500000c8042039f48018860434803522941a4009686e188000c63c960004e080d2e300846c800c0800b6501932c80a2,
  0x60110003a0f245400a804d694007e0816c490007b0801a0800e7d006b6c80127296280042141fec000a0800d8b00c3c08024080095500a758800208cb25100002c801c080281301011c80902388b4021207143800e2059394005a080002f08001af04fb01009008018d900102081ee0828a1100010c8046080045d0108a8803e080019918ba64802a5bc98800ac080015108001610137710072080dfc700086480140239cc001801bbe4004c23d5dc002016b994004e0ce620007219858c002e0800ae50026a080aa137a8c009608000e543bbe081241ce288000c080121d1660808002082ffab00031c802286b218009610c97400f211663801ba58a9f400d404ffcc001e08149b1001990809c0738e8001c0823a2f00012080680293f0004612c24c00660816f0f0000a8836208024af0058ac819005922c000e01e8380018,
  0x811557003608805e08008bf020c648008092a121000014801e02a350001650a4a400429bc280001892943000080801733133e40801c08008f90094f88074080020b0584e0803a0c027c002a01ada800240800035080003da03e3100480dab80000201c724000a14a228005a02a99c001a08000292a0080803a20bb3c002408012df019b2480300809f2f0049ec802a08007d301cd70804a749ecc000404e90c007e0803841045c48806e080127d003b5c80ac08020470010a4804e152928001e08014752763248084377d3c00aa08002f57c0b50800c03f6b80016a0a88c00541d8ca4001407c3fc0060201fdc010e08008210111a0812c034178027408016d900642082f008001f3239800800621ad2c00ca0bf820000c01fa880042c2838c003c080024b0076d480c608002f93a1f40802ca827e8003408002dd1d2b008008,
  0x8030d704e1e080064f75bc00180800d2b00149480383fb17c0084131dac001608036e9003e40803208037a300337480780801e9500163480c60801eef004e20803c0815b69000398804e080524b004ea48004a5cf5400420800be99546c08018080199300f8d0801208000c108001cd01c32d002a080028d058b7880600800c9552dd78800208016550b68dc80c0080fa3f0013fc812c0805437000d6485aa0838c770002e880ba080018d02d23480721ddcf000ba1ee8ec00208cd584000408095390015fc80420800c6d3507f0800e088c24007817687c003a080a5a7000390803001c2f0004a0a3b7c001094569c0026506390001e10261400420800295047f3080be04b00c005401bad4000c3e3fdc000e40d4f800060808ef700a76c80485f921c003a080001f0d306880f203039400240643f40070080028d03366c818808081310018ac80de043ff0057c,
  0x814ee50017c4803e59265800280807a0f001428801408498430003708048508120000a083387500005480260803445000a00806c031e68012c080230b13a7d0840c3f86e8008c08005e7009f2080a6d303740020080490d03d72c8010bff76c003808003df2034348286b11638008a080004f32e31480a20800013216ba0812032b320001a08e6ddd00002c8042080035917dab880280801511001c98802a0260dc00060800107039d08802a443c34002057d7140006c106a8003cb23ee000180809041001990801e080f60b002f24800a080059f01d3a080500800a7b002b40810e617e1c002e1aa31801760801867000b8c8322042bb80026080044f25be2c80102d0fcc006e0804283007610804801c0c00072080038f00605c824a0804e7902ff58820c080183b00c61080180802a65011f00806604a77c0028080032b00ecf4800c1af4240048370434004e,
  0x800bf57636f8824e1d70a400162c0ca00080bed2a000042766d8004a080694f00a78c80420801849047480813e084bbdd0000a484ae086064d0000788012700554005027542c0004080065b3aa67c80566cbe10002e083de7f000084800e081494b000a18800a080027702d2f480fe087d9ef000038802e2eac640002084c8fd0000c88022030cfc004a2550b0003c08003df1c3c7880063014ec00641724f400300a5179d00000c8006081381100148881260801bd907c4f4809cd1a12c006663e598007a87a0c4001c080029300c9cc809e0800a7f06ee00827c5a1ad806e8080673f005358800208075bb000ff4800403f99c0006080b213009120804e044d6c003208001f70c0aa0801e08058d3000ee4801e084ba75000098800c5836f0000a022aac007e080011b08c280801e08811c00120fd920000603a73400060803d19047a188012,
  0x4c2b8001809f40fb000008801c10ea50003c0a76e800020804f0700c5248084174fac02e008078bf00074481160803d79000880801e1c1f5c000c08004a927f1b4802a080c811001a38805208027c5005f7c8006080074f00499880080842a07000038807e4f0424000a1f807800560414ec00ee02e080016a08002f903cd0c8138081b4a50000c4808882f14c000604aee000960692dc003c0c8dcc000e4305a0006408646690001088258080150b00fd68814c225d30018a2097e4002608008a504f7308034080079f07a6b8802617920c006c080003d048e2c80760800b8d5603e8805005be3800180a734f3000008801c7e0450003c08000b310fba8805a158f4c005c0678440076023be000e0080074b211c6080060a2c74002a019d80001208011ef0f6194802a31ca48002a13ef040078053d8c002e,
  0x39cf0006e08699e50000ac807201f610000c080358d04508880c61e19fc00280801183000fe480020831d77000208803a08028510016748014080094f0019cc802a080631d0029688012083349700031c80180802f51003a2480100800649057cb480203f97c4007604c4b8002a0800f530013ec80909833dc004492f0d401020800c9500da488070cf15a803e408036d1007c80803244f53c0084cddc8c00ca080013301788080a808007cf01707080c608043e100d59c8218080254f00250480300800b5d0035cc8030080018d041f8c8048088f07d00007480300800aa9119d7480120800b110699a08034080041b0145c880140800f31007d5080460867b7100003c81389aa604000c0800d3d005ebc80aab577f80096106fb40024080e75500134c818449743c02720800ae726499880120800d69001f4c80820422a000080dca50007c0812509003438800e0803623009a6c80b809ec65300000c801a,
  0x805ad30002f482160800139080017510c80101be351b6c01da08022db01655080100664b000c80800f5302cc6080c60800ce50073ac801201ad1000820801df9100dc480180815d37000324801855f38c003c080044f154eb48018080429d011bbc807808002a5038a9c80740598340016080109d10a5e0805c2252a80094080002f08002b317fe81002c0801aa7004568815c0802f050088f08204992c68000c080037724a09080b24d6d3c002a09d5a802b408116e7001010835e06fbdc000e0abdd7700000880220801a23000bdc80120a70d0000c080127102c6b8806e08001af01317480480805d170008a4800409bb0e700000c8024031a7c001401e494000a080006508001f317e6e10080080a0b50002608058100d10000c0801229001278807a407434014e08019cf006df880200805c0b0058e88064080062f02d78080440802225033ed88066080e5670003348190040e84032a0801b4100afc8827e02ba7400a6,
  0x8626d700003880220806965000da4800816c7540036081c8a7000298808246029c001e0937b5b00001880540800c83002880800c76f098006e02ab0c00040801625093474801a082b9cf00041080640800a6f91d6888084082c13b000180811a742b840006080002905e74080500802159016b20801208016d3027f64807e08000c108003fd018f81404208002e35121c4801e081bb59000140802a0800e573803cc80120efa8800340800b99001b60800808006838f9cb0813ecaf664000c080bff3007f1c802a398878001c08011c300c2108032075a94002a0e56a803a808282e500009880d62800003d6727c80de0802ea5029640800e18cd04019e02d928003008075d10002f8801668a53400062bdd90002c080518f0006c8803a08000173b10b4c00ebfcc180072197fec001608005d100ab18801e080006b07f0bc80c20828f810005d8801c055f20000c08019510232c881040a0840000a,
  0x805411001258802e06a19400120caab800060818f2500138c804a051058003415da100032080018d43ef7c8066080008b0674008066284ce40064037314004e0804165000bd0808c0800737301c48815605d5cc0154080010d01305c80302656d4005609e598700000880d201a69c03240800e21004f1c802e080024104f7d082a20381ac003421f774001e081d5810001f880f009796b70000188024225600001e02ad8c004a08005ab003830807208032090007ac8028080882100066c807208002810d1298805c08004d5023ba0803608003b300757c80403ecff400b4314f0400600b433c0036080016700bbe0801208000b334560c8012081db250000d8808c0802a5f07ad8080040c8e68000808b80c300002880648c40600018039e10003c07b70800ec0801c990b5360800a08001c922c4648110446fe4004e58e8f000d062be9004c4,
  0x80669b000c58804e0803821001f24800c03cc440030a21d9c0048080026502545480640bc8a4000cc02dcc00240800c890020c480cc0278c403bc1a90fc013608001bb0513008146771f9400880800cf700ae9c8014a99cdc009a28d2f8001a080358f002f4480520800455005a9080560802d070011cc800408019b52407bc80500807aa10025dc803439909c008a0800823198720803892a41000dc043cf8001a2421d40060033d2400c0cfd9fc003c08550150000a4801c081fcd30003fc8018080004f0d4cac8036080049d058308802c08012fd03d0608024081abff0000b880700800aa9018fd8806ca7ade0004803615001f808000ef08001fd01f3e102a6082887d0000cc80c84a794400520804ce700156080300390c001a0080065b002680811808015cd051c908110124df00054052da8005808000c1044538809e08038dd02489c8048028db4002a,
  0x80295d0165d8803e08001af019d0c801e08080f500e6f0804e0815ccd002894805e024cd8000826bb2800d21d54fc025208026690acb80850460ed8800a208003770048bc8048080262700299c80280bb17c0038080335b031604802808041b700156c801a0c352000240800427033428800a25e1bc000c0b38d4008a1000061077088802a085a99b00014480120789600002085bcab00002c805208001cd0690a880d2080800300024c8080080014b0e7cdc8012465cd00022080016705e6a480240800269043ddc800c080022d1ab1f4804e0d575000cc080dbad00040882c4080048100b910828a080aa3b001a8c82f80853777000234800604938000240800265640128809e3c2f8c003a701a48015801bc58002e0806421000834802010005a700d364803003c6a4001e2b0a200030080289f00cc4080420805aa300679480100801f1b00198c80662e24b000260a0a4f7000014801e,
  0x74f3001c66b52cc00ae08814f10000d880300807ba100b0b880540800551009960802c08ac580202020214009e0817e370002a880180e223800280800989017568801a0801b0503799c80640813e31000b7c80901a8fd4005008003df080040f00798500180802e7f005e1c8004080470f03f1a4802a348a80000e080338305e23480ca8e3d7000084fe440002ebbd7fc001a0801a2d011710801e080539500044c809a0417c00042080a0df00120c8012080061112c678802a08021e500111c81e86451c4058208001670f7cd080fa1987d40042080015d0344e8802417679000020bb0ef90000048028533ebc002608000fb05069080b206422400360800529009fc080b4085b780042080cb0300015c802c5693a400120810b610003e880b20a377c00360801c1305d7688030080027708002bd0281b90002069904001c71acb4009e08046130024d080100803db501c2908054,
  0x8001150800133047fc10016948da400242d7134000e08021c10ea13080d008c1e29000030890c080955700aea8804209fad40006080428302c35880800800b03924958806655319c001608000d308001192f9971000c024d980024080fc37000a5080682a1b40001e0808d85000844803c2a23d4002408009f50e3044801e0801c4f00a5c880160800bf5103e3c80141c115c00580800443299424801e0a1fb80026080004f0eb7a480060f3950003059a1300012080033b0184fc801c080312100885c80d408132ad0000dc80401b7644004408037f100065c803c2b769c0048447b14006a25fc3800080b201250000088040076d8800a808025f7047658800e0425fc001046c56c000e251630005e080008358d7b4803c6e9a3c0014080392300b5fc8006080999100bc68801e0803bd700163480900800b8906635c8072080018d00e6a880241000011119c0080ac043a5803ec,
  0x150a7000f6b79ae400ca3f1350006608191b9000a44802c08020890067b48010080217313dd54801208021dd0924188014033c800048080017b64b67080cc0801105003fc8801e08212f900013480acc505440086080970f00ebb881d4b74d30000695cd94000408001cd00bc04803e423b80000a0222e400e408412e10001148038bb1c54003408277d900030c803208f8e8d000028803a080026b07fe6c8006557e08023607bbec02aa0800977011208810208eb7e700003c801e2bbee80140336d280090031a1802740a2ea000200803d1b00aee08036081ac0b0001ac805e03bbf8006e08a49dd00002c801c0800b519afa4c80020495a0002405ae6800280803c43005da8800e0e28bc006a024918003c080033d008820806008001bb008b208092080023b4f47dc805a2b0048003a0804ed702ec74801e0465a800020802513010acc802a,
  0x39d634002ea03de8001e08001b1080032905514d001472dccc006a08000df080041b013ce1003e080025702d494804c08001c9016434803208052810003c880ccc31550003408020c503ddb8808001c5c8014208003df003dbc80c60801e01027138802a13691401080800f7f00bb2c800208600a100005080160800373004c7481b0576a8c004e08a4d07000018804e080179b0735b4843a019c280006080328d002cfc805ac74cd8001608027d10389dc80542ec7ac005608017f5082618805a0a1f2c005208ea2f30000608038081b0050001d0802808001a300f4208018080044504d9d080020f1c4c00600790cc006c0809d97000c7c818c8d53e4002241ca7800f276df2c01680853aa90000648058080260500d8b480320818bd5002450805e728b44003c0801813001014805608356c30002f080700801517003ed0806e080002b0f6f2c80521292d0002408089450016c882280769f80284,
  0x8015431c3d7480a802dafc0144029c2c0102024e0000fc057b3801f00800139019f38800e080224f07944480100361ec006608001af020b20806c048b8800060828fc70000cc804a0802fcf0009f8808e082b0bd00047480980800da3003b148012bb6b88005e080568d000c3c804e0801c4b004e608006711e1c007e0335e80050117a2800d06e8998030008006170e5c68803208daf400120802593051ad0802e0804d83007794804e106ab80020029f78000abc38440030080481901a4e48050979abc007608000670800805022b7900120800c5f12a6148002080015d0a3bb08048082d56b0009a0806606d4e4024a08001e7bb0bc081d00809401003a60811208008210275f4819abd0238008809ecf11000018816e180002b28b39c800e08000651b05c0800a1aa33c00080803bc3000cdc803a034788003608179fb0001448038d39d84005e0750f0000e,
  0x800115069f1880840816a1b0000f080140eea9800de0cb85af000004809c01a2f4002e4d45280038080771b009628801c08024df020c70800c0809f7d00c1988062081c0e10015c480220801df500b19080c00301500044080121f000d58801c08064c70020d0802c702e3800580984780066080017b1673ac8096043bf0006ed83fdc0180197df4001605d048005a3147b4003c0e52cc002c0508b40018082190b0001c480480d99f4019c0a4882d00000c803808024af00c5ec80527de3f801d61a74e4043c028b6c002c0c96a11000004802e1abf2000540805827006828803e08003fd15854c801c0802345008db48002090b0000162703fc008a6bd3c0003016ed2000740994e800220800511080076d003b1d006617e3c801d00800ce5049978801808000b5999f88801e97f8d4003401be0400540820485000aec8038,
  0x8313c3000064805a0801b2f0241d0800c0801307007fb8802a14f1940012080582b002a40801c2ea29800080800355007658805a06dbd4000a08018a70061b0805451ca38013829563802b8080085f0c0378808608005cb309d4c804002ca840032080184d001988803c03d9c000180807f3d0008f0802a73270c0060077c2c010201a0f80222c4294c02c4080082909779c8030080429d00718480160806a2b0061e08030080003b0a17c0800208054e9003d3c801e08079af001280804c0803ee7001cc8801e19ee4c00380314b40010080011b08008bf011a6d0012068e6800429479f40036bfd28800200802d4300110880520842dd90001748008081003300035c8078dbd3dc003a467430001a089cbb100002c80c4080023302dbf48018718314009c05ee0c0120b29434005c0802531002fbc819c05709c036e080080f6213808028080644f017bb0806c,
  0xe764c00701bcbc40054022c5c00860801b9d0287f0815a08059d1008cf48092080293f00579881660802441001d9480380807af9000854806a08007c3003f788086041024005a08002f52e96a881fe71122400d20800823024758816208016d30009f480e40805f570009c4806431e69c002653dd580004080004f0800083061861003e080275500a5ac8064086c95f0000fc8012084575d0000d880081e22880078080ec0b000d488094030510001e0810d9300018c80241e8ff4003293102800100801f0f0804a8800e0842cc10004cc804628f920003008014e3291b40803e89e624004608094450014b8806001975801ce0858213000084865a2fc898000231624400122efa8000162e1454001e077628004408060230015d08016080179f00738c8014080027708008330080fd007806d9ac007670c6e0009208004a900b0fc801e0c3400000408488150000d8807a,
  0x17dba8001c11f040007a0800d010046dc80a20ae73fb000008828c08000534a2e9083ec080019900dd78802e080050900c48c80420801ac91ceeb8805008016330257388004478f500068080d3690002c0802e0808c8100041480120801e250072c08128080276b020db080b8780d80006e2e7894012a0801c8b0287d0800808001a31a9fc0801608000f108001192ea52d008008044fb00214480420992d43000010803a080017b160cd4801405660c002a0f5120001c4088580066180000d7850c4c0c8080089f01d0cc813c03bd6c060608006550734b8800203dbd40024894e8c00400801ab10954e4802c080027706c76c8054081141f002324800c2034f40010047ff4002a08005991411b08050046790008826508000ae189aec017a0800b1b11fdf08032362c84000408159c1000aa480321e986000129da4dc00d287c17800301f22c800180203380012,
  0x800427042e1c803c08ee2430000548042080441700f000802c082a2b100006880040800053060d20805c819a480018253a68008a044e4c0150080d3c900120481ba6aca70000853b280002ac2900c003c19ce040018729ed400060202d8003a59f03400960852d6b000378800e08003a9690ecc8006080028d00fe5081c2088e9a300004c82140802dc703260480029e27000088080055d009090801e5652240006084708f000048803c080356f0608d0801a05bedc002808050b70007bc801e530f70004a03a48400d235f0780010b2d65800500397d800340805abb01b330823008022a3016f7081fe08010691a7644804214f99000100800cc7003db080362013b4009205db8000a608000df06507c80201615dc000a080dde70013e0800808003c700bbd0800a0aadfc00084da34c00ca064cf8003008000970228788020,
  0x80e2c9001bb8809046df68007c0804219002520809808020c3029990804e337a140048080078b0804f480900e0fe401c80801e8f0034c4810ed5c718002819186800c608da5c001208000df013308800c08009f50b6be0800804dad0000451b0b80036080037703fd8c80d8080016f00b4e485be055c50000808104290043a0801c026868000c08005cb21c5108014080096b00378880100323880006,
]

theorem S0 : RSFrame.seg 52065286000000 52065286997600 0x410400000110500114000114100000414410414410104114500114110114110004555450514415154115510011510404051555105551514414510504515410515504514514454514414514555514554550515515104514514515555554514554505514514515515515555414550555514554514555510510514554514415504554554555514515414514555514514414414515555515514454415555114515554554514515555514515504414415550515514504514514515555555515415554555514555554515555555515555514554505555555555555555555555555555515555555555555555555555515555555555555555551554555555555555555555555554551555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555554555555555555555555555555555555555555555555555555555551555555555555555555555555555555515555555555555554555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065285991808 0x0 D0 7619 = true := by decide +kernel

theorem F : RSFrame.finOK 52065286000000 52065287000000 52065286997600 0x410400000110500114000114100000414410414410104114500114110114110004555450514415154115510011510404051555105551514414510504515410515504514514454514414514555514554550515515104514514515555554514554505514514515515515555414550555514554514555510510514554514415504554554555514515414514555514514414414515555515514454415555114515554554514515555514515504414415550515514504514514515555555515415554555514555554515555555515555514554505555555555555555555555555555515555555555555555555555515555555555555555551554555555555555555555555554551555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555554555555555555555555555555555555555555555555555555555551555555555555555555555555555555515555555555555554555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065286 * 1000000 ≤ n → n < 52065287 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065286000000 52065285991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065286 <= b) (hhi : b < 52065287) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065286 52065287 RSData.cov b hb hlo hhi
