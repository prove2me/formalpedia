-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999762
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:51:02.558819+00:00
-- url     : https://prove2.me/submissions/60491e97-c6ba-4758-9f96-251241b0fb03

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999762. Every even n in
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
  0xd36200276080100f023634811027d18c007c10b9b4002a0c64f80066217c8c001a02f2b8002808000bf016458808c0800359cd91208042269e1c00420813ceb000488804e0805d4100e444801e8da1c000ba2d05ec003c0800d8700263c80100807d77001a7c806e0807de9016d78801208009ad0025f48010080028d05c0ac801a080609d0015e0803405722801c2043d7c02ba200000568c90081d42e1248039a08003a94da774801e080022d08003710097690048081744f001c08802614259400220350b800060b76240020080bbed002fd480160802303033ff0800eb5126400a210000350800059057351002a080468b001934801e0e1ee00016080003d05f6c4801a02da000070081212500066080388405b0007c02dc48001408187570018d0803a0281f4000e0800e87177100803a090fde1000024803006023400140924d110000148052080082711dc609634,
  0x8001b7017da88032611b7c005a082658500026080240721d8001c392760003e06283c009a08017b905679080ae08025f90021e481aa0868afd0000c0802c3256e8035a036efc006c080045d01d77480040800425005634805c0893383000074805406dc84002e0807bc7001ae8803c08008e10035a0804408001cd08004090226a900fa08002ab03f054802a08010b1003db0805608000b312279480523b8e0001a00807cf7009940808e21da04002a0837ee50005d080240496f8001a083b40100007c80be031a580206080153700d9f483720af918005a0801d8700ac0480d8080015d71ab9c801e080e34d00048880220c804c00560801fbb001838801808015f724edf8804076a5c8005621b08400ae0d56a0003408007130116e880140800b57793330800402b5d80018081307f0030d880200878980022080c7d5006ef480120f17d000d210dafc00063849000450,
  0x80106907ad3c80e6085d869000050858608029f300501c804208083e90010e08032605284001c02684400608888ac0008077b840276080009d08000df0c2ab9400608129b50001b48042040e6800760800bb900294c802416bbf4001a081a1a90017f08028080289702f100805a7396d4000e080486b009c10800a029f9400601e200400249983c40026081e71b00176880520802ccb0a6b6c803c03fc3c00d208256c7000258800204e5a4000a036b70000c08021a100fd68808c08080cb00034080ee1bec64016a1eba50015403bec800a40282e00040080215f0498608048080038b8f3910800e08b7bd10000448096080037710302880102744e8007e0968ac002a080022d040bd8803e06ec5c002e0800025080002949368101705a2960015a03a38c0006080055703c1e080121ea704012e080321700226080300801d21012100805e117e1c0006,
  0x63ccc000202b5b80016081097500546c800e2797d0002e088a7d9000114800808000a308001cd076a25003423b1f4000e3d7720002808615e300009080780804bdd001da081e2078b54014a4d5058000a08459400320803491009470803408013910747d88032069f3400101da42c00385f91f400880801c090022ec801eab7548026a080042d01c3ec838a0867d11000180800e081c43300010c803c080100f03950c8090080953500023c802a120e1800302208b8001008010a5002fe8805617209c000a078888000e08358eb00005c809c080007104fba480b221f7800032260f44001008000c53e571c80320802e190034b8807c080005303a62080d209b876b00000c80480807fcf012504802c08314a500052c803c08006cd0e8d748024084bbc00901582dc00340801a4d00362480e003630400060800035228800800408000170cf678803c08000b508002c5059e810042,
  0x63c5c006c0800d8d073bf48084080132700126480280814a35000144802aa87f80002c0800f59001af8801602619c0032080293f0012e880300801b73006c0880100800e4b005b38801242d7dc008a080116f03a020808a0757d4002a46de08000cd12da000060801ecb11247c8042080011506d2f08006708bf40086080ce7d000d58800a0806fb501407c80620802e1f0ae62081f0032100004808002770a9470800247686c001c0800233b477c48252024c90019e019fec000c080032b17befc800e0807b7700022081840800359078228810e0800b030049ec82600800097080009d20f9a500122db13800060b9aec00060334000078da8bd0000a36978c001205fc28006609b424001444b394000407581c006e0801727003b00804e08d2bcb00005c800608032cb0044d8805208019a900a01480de0e5f98003e2e957405be01be0001d2,
  0x16a02c01b408008335f5b0c8032081b5c30002c080109586200032080006d3a6d6c80187617c4004608000b3d2720080181154100020a77970001609f64a700000c8014125c5c000c080504500cfec80ba08008c34666308034080064942ac6880c6089793100003c809e037a80010003798003803aef8000180ffd10002e080127d01647c8048080010108001cf03c87d001e080060700b8688080080022319a1b882e60806d73020c6480ec45dc3c000c8f52dc002827054c00120843c8b0001f8802a080018517802c801208550f70001808060080c115009cc0800808010f3002110804e3a23ac004803a4d4001c03456c000e0800a670c9a108024080024b0154288082a59dbc003209f3800004c19a280096aa45dc007e08054490004b082f6080009d667da484d4080739f002eac8010043314006c080340f0036fc803c026fdc00840800d870066e48020,
  0xc9976c001c08046e50134dc805608002690136b8809c080b7d30006e08052a094dc00240263c4004a0913a11000020801e1550b4000c0815ae1000304804e02d5b00058080f7f1004ec0800e080019901f7e48028080022d027234807e080008b08000b304b25900b6132074031e08000710800713027fb103d80800565080094f002f010100037500002076a140004e1246ac000a039d5000200a1eb2d000010804808014b702fec080120c19cc0030098a3270000148036086e7c5000070805e08017b300513c802a0800065146f4080ae0b0e44002406398400720801223005a4880d8324768001804ac5800300801609002688801a08149cf000b3c805e0800c9d014a18804205010c02ca080ecc3000f3082ae11d47c000a08003c70a4a00800c081f5e9000528801e080013d8e88ac802a04d44800080840e8f0005788022080729b0003548024161dcc003e08000a3060bc080be05c24401dc,
  0x8061ff020788800c08b6905000020801ea3298c009c0bd4359000004800a0802077007248802a0800ef934065c80084d48cc000a0801723000f6080488720d00008089983300010080464d3e8c013a08007370626008184080033bb39c2880800800e350d5ab883ee6d763401e605d570000801db400028080a1c5001fb080201b413000a004eb1000aa0801345002e7c80300800ec3015cf4802208006ad03c1f880020800be1004ab4803001ceec0012082880d0001908018080068347f0c0801c0cdf6800661d3c040042837048005c18d780004826b45000120808dd900287c80120998180054083caa300020080222283e4000eb6a7a000240800a9f007c588034080046954a290883c080019139b1c881c608054eb0027cc80244451640014080015d080059900ef1500040803e1d001c2c80140803f0b0073f480520800e751fd89880180800dfd001728802c127ca00012,
  0x80102521cc3880d01af5680002080068301d9b4801e7e3ef8001008074fb008c8880960849997000054803c0803599001d64805008005fb003c7c81aa08339cb0000b080ea4576ac00a2080004906bbe8839c080064704ada080f04c97c0002e08021f501b3b480361d45b8003c080b7ef00018080ec080abdd0004d8803c2d3bb000280800443080085f00366100481e61500060080157f014e50801e7a9fac0042080007f08002ab0aa311006208001f308006a100dcf50028169fbc0006080092b00507080960807e550037a480020801fa50f7a80805e07a73c00185105340024b11c2c006808048cd0099f4800a08000ad080021d01bd09001808074150039d88024080074f05dc908086027d840048a7254400c493a044010410a39c0324080013903252481d20800241084a088008020818001008018eb002088803c080097701a5b0810e8ca2dc006e08007db093bd880d65be9fc0150462da4001a,
  0x807edf00b9e48072a231a8002809a729300001880e008fdc8027408005930168f0809808001250b2880808e080d1710010bc80060804a87016ff8808a08082fd000d14805409c2dc003043f8b40048c00c3c000c0801a03090f0c800e25e0e800840800fd30311f0801e0801f7503256480480d21b4004c06603c00780efdfc0032081c1450001888046067bfc002c0801727039604800a524dc000a80800089080025f128a91000c0cc40800a80801c1300b748802015b3980052080183b01b6548060080017f747e9480e6080150501803880523cecc4008c080017b067c34800c0805fb300a4e4805a091ffb100001081143ecf3803de9ebeac014402e51c0166080112d003c48809e080004306b86480220d9cf800800814053003c88803a0ed24c00660803ec900d8d880420808a2300501c800658f518002408000491296c0800c637fc8003204d8cc001e,
  0xb31a0005a08005ad00ce54803c0804f7500d4e480307ba2ac001e123218001608031db0021fc80302e37940038d9577c001e311120002405f168000a051c0c0104032c440144080161b003094800608014a1001888805808230b1000588809c080023b01fc808026044a7400ba032cc0014a184a6c04e407e1bc006c02784c007e080023917be3080300802383008670802a037c7400321bdb08004c055aa0000c0558d8001e0801271301c8c806c1401cc0096080015d0b0658801273070400901accf40008c2700400120800823341fb080a00800cbb048690805a080668b000f84800e08001a3093200801608003a1426dd480260802519001e38803c01a0500088080052f009c008054080026500c5b8802006cf8800040801c091c21b0800e080064722569480600803b2d02e0fc800c4b517c007808017b320984c8450,
  0x64a1a4005a08000970800251160059001c0805c47000270800c0c9c48000840e89800c40802eb1005e2080da031bf4001c08000ad0923c480a45cc98c00a608000492f6ca0800c08009a9003588808a08002930138e480263e2568002408001c9209c60803a184ddc0002043ee8009402874000b415247800d459ad70045684ee1c001008022f705eb3c8032080188f003e8080283c4dd0005a7f14e400a20800a1f0164e880e62622a40060dd97040064090b04005437455c00320d3e3800301c20c8003408008c3001fb0801e5174ac002003926c000a0801b23046380805a080263b001c74806001fc5c0032ad969800d6363b1c00c6670a100174088422f00013883e408000613609c080661b4a340080099ebc0054080c0bb00073c80763950a000122e5cfc004a6525580024,
  0x1cb6bc000404db44000c73e1a4005a0c5268007e080101f28530c80c00404040132080011b05416880ae4d2fa400b60803a79000940805e0a791c01ec082465f00030c80088cbe44001e0804903011c208024141b780058329298000608001f301338c800e271040001c5c2a88008611f0240310080834d0037bc821ecc20e00112080d6ed00024c8074568024001c0825769000084801a2497e800900800eb9014788805e08061cd00183c806e0fcf5000600804e05000530811204baec013e080023300d110802c080268f00bae880960ede240004080046301ce9c8060055d7c0026024578004e02f314000c02389c008801c47c00c801feec00162e44d8005c1ab34000780ac9f001e0cb597000285414400042080663b0028bc80aa06b7280208116028030e,
  0x6bf6c005808006df01682480740800b3f17fdbc800a0800133080025f04a2510032080035b080045d00697d006a08011a10030488158036b980042080058136a11480de263cd8000c0800a490fa85080540800ce50012588154083e12900048080860803217000ecc813808011f5013064813e057bf801140827c4900016080be0800c7300564c8018959514004e0ab4c8002a3cea6c00240800bb90047c48078082ffe300006c800e0a1807d0000108082080d6bd00026480020810ec10000f880a60802e0705fe74801295a73800c8c84028000c082308f00019082dc080f2ff000b4880b208010b10058d4846a0800e0900776080125c6e04008e0800a85051720801426fb88001608005ab164b5c8006a5a5c0009008003c70379e080060800d1f0013a480320836a9f000070800c08003ad0beb6880a80632d8005a2e18ac00340800a490fc8dc8080083e36f0005a480108a8a9c000e08000c7016bb080100801b371ae770804a,
  0x36b6980016034d4c00620e34c8000c080009508001a301af51004e0801ee3001154801005bd04001e0816b7d0000d880740204d000880378c000022979640016080419300417080e0081635b001850807c0bd61800f807d258003c0800b890334f0802203d16400f008001df02681480240808bd9006b948002053900007023142000920804121005474809abc03280018080a0b500a6988074080076d9d2eb081bc05ad58018a0833bb10001bc82c6080035f181c7880ac080adcb002c408036080082900ae0c804208013c3001170806e084fef100004c80180803437000874803402b23c001208006a1005568801408024dd120ef0801e01b44c002a080083301ea0080580801a230050d08038080036d004120804e1bc5e400b402e77400e81732ec000608008ad00e1008020080142f00524080122a720400280800199231234809001c65c00060800083080009d702f610032,
  0x49920017408016d9000f7880ccbc0820001202a3840134a268a40004080030505b2548008080195b05987c805a0800e9b0313e8804c080003d08325080380800ae5205c40807814dd10003608131cb0001ac809a08002650840f080aa8a4b1c01ea092c880150080e61d00028881403677d800600800ad90021c8801216a98c02fe01bac8000e59005c001c0800d8d00281480180801a4d04aa6c801e5c89f80038080298702bf4880f4080021d080046300d71100240800115383ad88054232680001401b33800062347cc0004752b2c008c65012c00040801f0d03111c805c01cf340030257624000c080484700033480be081dd8b000168815e08013ff290a2c80ae0801fff003ee0825c081ff2b000228800608019cf02bd4c801a08f968900002880160801d7d0125dc806e2223e0002e0802285005f04859c059374008208f5f800060804625000fb48002,
  0x80215903a8e480c2020f200016470f04000201ff10000c0800409233018802408017b9003070801e080032b22522c8250084f72d00015c807a031e4000060810d2d00413c807808001af00c88c80220803c5b0033008006aee19c003e0c7958003ab736e400120454e0001a081db070001dc801c08024fb003eac8030080011501b77480c001ac9400320b101000580800949016f80801e0801337023334821e0808b130095a882041d5c00001607793401760b8108010808008057591d880040802029003bd080080bf2c0000a09e214002a0800425009558808a0801369005f6480500801bd90026d4800408008cb0207cc8008080122310946c802e080062f2180d080b4080f0e3000888839808027b30011988022d2f00c000c08006490265448080077fd4000a2ef938003c082c48b00051080022605940028ae00fc002430c7bc0078080016709cd748102,
  0x800527010804810808033b9005864804c2b761c001408399dd00005c80640fd25400080df63400060801e0703b63880180805029038ea880c0079378004206c46c005a3ffa70003c0800a5700f93880160a200c005608006fd018340800c05ec18003a03f66c017c08018710b639c81b09a6384035a08021410021588036080553d000efc80d08da3ec004408019c70cc2d4805e0e64480030609708003008f6b800540810edd004170802608001cd080028100d5d5006408003e504d88c80780800fef01ece48066080008b0a242080a808161270013b0802a047c1c009c0d1ff4000e1f3b98004801af7800100802a01009b28800808a5847000038802a187bbc000a7c0380000e086771b00019c803c5100140006080455502eea0805e08006d300294c8086344df80042080828100bc5484ec63f0440118080c307001c2c803208a0b910000388082,
  0x1b36700028100b6000a848003000a257f80400920284f8004c08010bb0327f0836615dcbc0152357f20000a08306850000e48002089e5f100008880100f322800a20869eb700005480f208011a700100080a001a64000f80809f37006bf080d0080baaf00195080480802ab9035820806e0dbd7c004620a318000826ea080058080280d01eb2880ec08051b9018aa0804c0800175080059f01b0a90026080163901805c8004080b0e9004674807ed4e728000eac5ca4004cd87e24001a08007bb006610800609f3bc00160801ae304c188807e081306900096c805008040a3002e948040080009708001cf1a1505006e09282cd0000208012039e54001c0279b4018608008ad02bd8883a258d18400fc0801997004e0c80f25d9ce8010008011ab0190f88066069bf4006e028c30004612cdd400360840a270000a8803c0921000044604eb80066,
  0x80022d07158481f205b2a0037c0800c410145c880480806e9f00193880200800223450a2880400fc4c800020801115009bb4803c08458e100026c80400800773046a34800e0800083080010f03c081008879e8d0000e59915c000c09329c006cb8d50c0004088ed65000024804e13e0c0002008dc8000120e205400360801e4f035cb0809a044ba400181d850c00140ee07c002e0800a39001698801408006a10663e08024020578005e68303400f60833bdd00015082cc07140800e40801f510b6d1083de0c1604004655e228000e080006d1acdc480340896f7900009c8024425b44003e4800002872b3cc01caafe3800800824cd7000ce8801e297f1c002e1e35d00024080031d006c488030080019900e59880060805d0501c0bc800808056b1000a94802e08003fb009090801837f620000802c290000c01a998013c1ff7400068,
  0x20ca800460801fe100108c824608000a314f19080e007ef50005a081492700065c80180800e1d0019c4802810c43400360800cb90050d0803e080438d038e84801c0800e5716de2c8050080149f086554800608043ed013850800a083c39b0001d4801a0213c80036080d943005c9c801e08006471475c0801e19959400180551b40028080075700bcf4806608453d10001f8800e0800329120d6c804236cf2800221d562c002c68872c00840844f090002fc810e080024b037e08826a1a86940160095ba55000024801408063f50082848090080068504740480700a42a4006e05ec40022608012471ba92c8002b3783000420802e9703f40c802e080010d080032b076fb1001a0662240048202994003a08006ad011238808c08150c10017c0800c08005510052d880a20806da5009734801008004fd7f004481020805413000cc080060801d4b00114c80240800107194c7c80300a7d4a700000c80b4021c8402f0,
  0x17b6b4000a54cdb0006808010910c14e0801c04d178001a087c1350000bc80dc08001eb033f8481581000043d4122480760800061290d60c20014da6005b208001f303b68c80360800151080017500f491001c0ba408001e0802e3f00129c805008072c70003a480280805beb0175ec802a189d98000608016b500533480180f384c003608012bf003690800213a18c003a05f7180036080276d01349480144baaec0084082808d0006dc8126083667700013081142226b8002e08065e3017dcc806c27bafc003e035d6800cc0942e000186b81f000be4118f400780807cdb00036c801a113ab00004059598001a08039910010dc804e080010f01de28801c143e80003c080016101abf8802a13427400980815d37000b44800a02dab000e408000950800283023b99035408000e908002390dd10102a2080598900c8ec802e0801cb700d6e08008080157d1246f080061cbe9c001e,
  0x2aa8000200806e8901b5c080420fc71c00060801ec7018ef080221352c4002a080035f125ef880020aa8940052083232700009081040800925015db8813c080c1490062708482080abf1000d24800a0800175034b1880360819f21000f6c800210cf480052a31cdc00a808000b34c971c8036080016f043ea8801408000830629208006108f74002214d5100044081c80b000188804c034230007a0ff9740082080010f080021d0ed91900140800eef036650800c0805a2f002d38804e0811d35003b24801cc12324005a080aa3b0021f080d2080010d05be9c807a04940800300809cd70001d880fa081230b0000e4814a26ac90008608001d308002cf025fc5008e4b70c803922829ac035e08092f3000438802c37ae30001c2e8108001434ebf0002808009e30049e0806008057d1012ba080361fb18c00126f2250006e1fa504002a080d5910002e0802e08002ef0079d48020,
  0x8001f700a08080360a15f9900000c80b42acfb4001a1e99c8003c0802a01000b0080540800c9506ccb881e0603c2801560800827132b9c801008008414834ec800c0800dcd00e004808c08027550018a48024080dfb700064480f60801639063458817808154b5000258800208003c7080040f0093c5003a19f500005408004fd0800649005629000e080d217000124802e0803e77000420827c186d9800620809e1700089c80220803bb700162080080e939000160800065026a9c8062a652200076161784012c01ca1c01b80a56d404300880fc900003c806e08014b1000cd080662f6b64003c0d83f40048d621b4002e0abcc00020b10880002e333bc400241cc0a4005a080795d00361881460800d5500238c8106122a9000380800d872386a0800a20dbc4000e0a4896f000010806608016c31a8774803a0810e8b0007b0811037dff000360801d390183ac80340927fc001e,
  0x51547000ae0800841018b0c801009558c00263ba57800c0080364f007478804c26acf0000e0802b9703899c805e27d5780036080160703237c834e0800b1b055c508002104dac0054667d5400a626c208005085527802be0c8cb4034608003710055508002080160f02c8dc802a0804045000da8804e088564004208018fd031e5880240800755014b308042080e84b000c448022109ff80024b76600008c8384980004a552e00030087169900018080ba0566040074081ccd50001dc812608009eb0cfda880282e2be800d426aca002d40800e6b0063788096080804100339c800e080c365000a90803406b058003c080065300a050812008078ad0003f083240800511208f98809223d6a4003c3f56e400242f7e44001e0801b55008c68803c02345000240800e1d155f1880160d75d4000c0800be900d9d4804a0577d00028,
  0xa8ebe4002a080013d00b810800408034a5000768804a01c7e400220800a9902301080480af0e000120809e2d002334806213f768000c2160a000160803a5b02a5f4801817e95c02c608029f3008c48802a08072fd008df48048080a2bb00bd5c801e0823f0b00017880342a1f5000da0333ac021028a47401cc08186d100164480c00827a5500044480f208007518f0ae080240801093001dd8807c032a600008264a90001001aaf0001a08002dd05606c8006d2ded000b808002770072c0801a086bba90000dc800464c2e4005608010514a823880e8bcf7a80048214ed800623acebc00162b3818009008019b503ded881b20803bcb01a4d480d8c3baac031001e684021c080fc370027548006b3bad000900800287053370805061d6b00010652830001addf08c0040066e1c0014080079d002dc4802e0800139018cd88014,
  0x79f3cc006c0800de700146c80a80b91f4006603806001e008006791d3ba0805808002f90a23f080960802ce1001c5c81b208004cf0b39e084a205bdc400020380f800a20875be900007c80100800061a1e08c800c0805cdd001ecc80660800305021210800e080235308910480040438cc001208001c904a538808c69875000040800067069888801208025930006b4806c08508e50001a480120800a679601388018080011b04d658803024f5b80020101818001c08006fd002d008018200bb0006c08014e300a6f880446838f001260801ebb0031fc8064179acc00180804d81006d5c803621f9c000260800d2d0107d4810e0800943003d1880940801b730058b080320821d910001c4803603c6200058080146b375870808408002a50298f8808a08018c10e400c81f208086b3004f50821608021950195e480b408023b10007d48012c055f8001208068e1001d9480e60a721800a6373524002c,
  0x802ae3001fec80861e56c00046361b3c01aa08006d908a060805405f2c800745c0c300126361d5400822025000026080010f08003b300e2f5004802516c006c0800fd100788c80480800167080030102ca8d0046080008911f5b08026033b4400a80855a450001b4801608011630027d8808a087788d0000248036080009d024ca8807e1332fc00ba1b7968003604b00c007a5b173800660f0df40066be388000d20e15ec0036168c70003408000efb7fe5880544f0c2002ae08276c02c804221c018e0807ea7000668818a0804e8b0022d480900800d3d01c55480180802d7106e70c8020081836d00088c800408005510047348036080903b000e40800c083354100046880120802a010dda0c801adc48900070080003b080078d06c1b1005a195384003e0c89c0008e01c3bc0012080214905fb80802008aac4d0000408058080041b2792108020080724300a250801e,
  0xbf728009c08036e3001a908040080462700dcb0801208092cb003eac8098178e5c0076d95ed0005c080491f001828802208152ef00015c800657cf78001e0811e9900032480f607aee0008405fe6802060801069009e5c80d60aab20012008057af0124e080023b233400100800c070025bc80142121a400d008084e3000774800e0809f89000bf8806406b5b0014c0fc2c800100801b4f0353b880f80357f80168080074b055c788004080319f00bbb080303862b0006e2d57bc03880800bcb24d19480f008019a901cdac80a4080427300043c8006082ae53000590801023721000d408016c3017c48800a0804b49002214803c080101f4d77ec802a0800cbb0090a8800e0803f0d0003f48042087e529000058806a0f06540032080635f009d30801e0802fb3002a44806c08060370006348078b8e1b4005e0853ddd00009083da54ff040010080a6b500c534800654a0b00012,
  0x270c4001808032b701af4480220800425483ea080a4021f38001257029c00220801bd100327080120800d69003954802603548000540802c77002548801e080941300055c803008027d1004c4c800c08000c1080015b31977500d2080008b17d080801005bc2000da0366bc000c0800cfb150464809a20262005b40800aa900d418807208004931ffb2c80060803661010948803a3bcb14001e080052770d778802608001370a8afc8064089589f00003c80a20859c210003008030081dcad0001e0815e3d1ef400122446c000040800871004ba88014323b9000de04619c002e161c280012080026900d35c800c62ba4c00320864fd50000288004080019104c5f0802c080082308f0f880c4080024b02bb30808c080004f22f208809c07a62003400800853005ca0806c08014b70018d8826c087550009a266dcc000e108f20000408013870082988098026d38008a0800eb100359c8066,
  0x8281990002808036080277303df8480240800a8b0051a480a808732590000f480c0533edc005e089040001e08032ed0004a4806c082ef550002f4806e0815e59000970802e18a08c00567967680018080df01000268804826900800b8080dc39005418804e8bb2640044dcd50c00b802877c01d6080090500ef98845a0886c5d00005481dc072974001205ef78000c083a7fb000130801209a03c000a0801639001f38806008012790a41a8807e3e141400180414cc00020815bb90023788012080290500f12480420800e1d0c0c20801c0cab18006208016bd0139fc80220802209003ea0801e09595170000248012214d40001e083c93700048c8038074a5c004808069c00c008007cd00398c83ca0870f8700015080c0080134f00597083c6085273900003c80960800df3105a68801208003df018f8480fcd243bc000e02db0000b8080f5c9000750802c0f92480012,
  0x15269c002a08004cd6606f8802a08001cf0b162c801208000bf02c270802816c200001202c5ec004e0800043080028708cc41005455c6c8000c2d198000140cc368009c0817cdb0000a0807c0e26c800f00801073150af88018038028000208045e3010c34807c0255fc00360800851022890817c090d180190034b7801dc5565a0025e080032b00f014813e0800c77008258803c08000171b80b08006043b8c007c0800c2506fccc8006080023b211320801808005f301e33080240800083021978804412472000100800617084900806008001af0084c08014080073700803880b825a5c8001808092a10011e8807a0800833018eec80b805d7ec0006080a0f30004c880380801a51065338800a08006532c040c80720815fa70001208158080c3a7003fb080cc08073f3016da88262175194001208f61004580805435001c4080a0022980000c1e8748000608000b5080023b040d1d006e,
  0x8058f90240e88088c3a45800063d407c004a0800425d35868801605a924014a080614b001e78804e080049305e914800608000c108001d301dd010080aa680000ca080db31007c1484a60800bcb0720a080400571e0006809dfb1b00001080d808000bf08002b3021ee100a20530840142095fe5700001880141b9d3000160806971004c14806808002c504e88c8024508c1c000408132b500033c806808075b90055548094b8941c0050020d14001c08897bb00006c805c0895f0300008c803a2d19f8000c0801039003b10801e08003130553d4800e08000b308001c901ceb9001007ec4800080839185000518804c038fd000320800c9500138480103b7aa4000c08039790004bc802a0633c0027e94da7402800851d450001ec84340802f290639ec81360802beb0a64d080420804d8d001674805608000c1076ac080120803d19000cd480160e2770003c092478000c0805f630002a0802a080ba7f007c5c8038,
  0x87a2db000128805e08003010099e4813823303400620642980174080110b02fe90864803ce800010080017b0698a0803208131a10000bc803c81f98c000a0857efb0002708030166ef0001e080138b00266480202c55a400360803631018c888046083e78f00009c808c0800095020b64800a080035f0080d0800208053ef0002bc8018080024b032054801023ed1c006e0806ef900064081180818d5b0002d0802a08000e3080021d01251d40120286680002080026b0097fc802a01cf400010026160000c080bb690003d880240320400072418b6c0078039cb4004e08002b338e230809008002f502ac308180080546d007d70845208060cd001564810c080013d080044f03326501dc027764000421e6f4002029812c001803c254004608019cf1028e8800208d3b31000014800c0810d0f0017b480b214e5d8000c5d3ba0003203a03c004808004fd0bf6a48018081e425000bbc8072,
  0x80b6630031f8839620432400c85b0d9c029e080005903ec10801801c1400090080067921f36080aa0800bcf21dea4800a08026290007688032426e6c00840b836c0016080e5a30004e0802a080076d0024b4801208017770209288024080061100cde0807822c530001408129c70001a881240801c8d1d4480806c080276b014ef8802c08060e9000cb080120801a2d0017fc80160a1100000250171c0018080374501bc148066422c0000a808c294b0000708204365af8013225fbd4013608010a5049908803e0dfeec00482ce5c4018c89a7240030080b1b900226c805e0803841000648813408069830067708064080007f080011904f5d900360802cb7001d1c801208018df03cd68800c100440001a0802d610723bc80460800b93016800803c3f01380048020628007a082abdb000524804c08001eb080040f01a0050012080033ddd88d8803c0225f000200801933004d30801e0308cc0036,
  0x8364fd00004c801c06b6ac0030080c7070002ac80661af7c0000c08006550ec598800808002230094488124080a829007b30804e08000f11966bc802a022da0001e0800059080011b5198c500122634000072055734000607fcb000d208005810518c4805a2e9fc8004408024410008b08028080059901bba08002a106bc0028359f1c000c080022d00c3fc801e08b56730000a8803862d0080028080013d01a1788020080032b171268801206fcc40022080023900b97080029b10740018be11f40046402b70005a746e14002a0e8d28004e080067f2a3bc4801809ff6c0024080210d00a50c80020801bf7018b508028080037719afa080622cbda400220803b8900091880bc08565d30000a0801c0802593007518802c076510002e3c44dc004208002930072308006648e94002a0802acd024a5080384b6be0003401a838003608006070499a48012,
  0x802cff0019988030080041b00f0488024082a121000150803608007c95f0a6c805608000b3026f3880040800bcb0d9590802a08047b10016ec80140ad5e40054084696700034c80160800c0b2b2780802a080fc970001ec8032034d480006080052f04144480880764f40036080002b08003292c52c10072831f84002a0808927007ab8801808015d701a5988048080d279001248814446914000920800a7b0049fc81180800fd931ba8c841a0800d4f00c64880ea0800a7f0056c480c6081bf29000288803e03250400580804159014b14800c07c1c4003208001a5150bb080220800409004cd4804a778c5800dc08022f702f0a080080801ecb032690803626135c0018082687f00067480520800f590101d0800204dec40048080037100e9a4801208c4a0500008880160800713002d9c800e0cd1b00046080326b011d2480a408001f304887480ba0800ad9795db881e60803cbf0290bc801808004d500abbc81740b89ac0216b242b8026a,
  0x8005d5190940800c0800b111b82a8805a025544002a3311e000520809faf00753c804e08060f5011a6080323fab7c000c049ae40072080004f0cc40081f6080080f2db0f480a80801549003edc808c345524002803279c002009400c005408008e919d98c82920800617042e7081b6080031d0800829005e750002080003d09ee6081240870a8004e51f5ac000c08199ff002574806e22bc68001001b19800020815d9d00077c80482677340028080089b07557c80242630f4000208004a30559288042080a22300023c805407782400060752800010992160000e6415ac00060f2fc8004e08011c538491c804e08016db09c400801c080136d00cb5880b63806bc010801ee14003c2d53440852080009511a2f0802808000ad08000c71d6b2100420803259000c6c80208665fc00a808008c30e53e480463503400012082894b0008f4803e026a200004,
  0x7704f00018080096b0215a08068080015d7df5d0802463af180066086405b0001048018925174006007402c0022179da8006c080056500a650810220c40c00cc0803b11003e4c84e60800fbb0055f8816e08000fb8f50ec80620a2a18004208254f3000074805411d344000c080058f00e884801c0808491004aac80809edf7c000c080041b03ab5c801205c8f000a808007c3006f20805a08410ab00004c800408005bf00341480140839e2100028c800c08065ff0007c48058080018500caec804e080033b936a988068085f5b5000068801089f058014a08105e30001a48090047304016808036ad01b0cc81762192680018b6312801c00806f0d0084a880961bb82c004a2f0f680036103f84000c0818bd50000dc8066ce22b8003c0800233080040f00b80100be03954c00060801c330620b8812c01cc2001948f70e800640812f350014d0800204438c0036,
  0xaf82640096025bc000020c6cf1f00000480c60255d001480805071000ae081c41494980138be154802a623f44c00120803067001a78805208000b5015e64802002870c00280800c0b0701dc801e080080f00d608801202be6c007a080db11000c70802e0808e79008d848138558d2c000808036370007348010080d577007a7c806c08019b10b4804801a08000fb37b48880180801c4f0495b8809c087670b000040812408008e1595c6880120806265001ddc802a0800301009d8080020808207002174804808082b10008b48064080ace100054c811c07d7d401120ffb8800c00e46a8004233e6f401c49137cc00a6069630002c02ace800dc08048010015608170080078d00460081440805abb0014a88042082e7c300062c808208056e70017708036080042d007284804a08253570002f0800c08000531b41f88016023d6c0020080343700f784815408005a700860480185df9cc0042,
  0x80e0030050a88060bebf580082022fa4001a08003b325aad0803a0801b05005e5c8174081e71b00012c80e6080dde90030e8813008002f50069a881b202474c025c27e76c002408029a1098d9c802a08001f704d0d080300833f8900009080022c1eec000c0858fe1000094801e875cc8003408017270028b0804278047400bc1dfc74000a0831d4500012080aa0801669016acc808403280c017401f03c035412df840004b5322400180801343002604804e080094d078d208036080283f00066c82360870c8023e01b0fc001208125030005e88020dd11b80010100001714011880360296ac0024080fb4d000294804406094c003c080074f005bc4800a6177c0003e0692440028263d9c001e0fff78005c094900013c02e818001a08003f57e4f0480cc086107300007c8022296ec8006c080006508001bb21d0e1003c2451a8001e,
  0x80da0b000470809a0a73ac007808005fb09c7ec8014086735d0000ac808808003371e087c801e0802ec3032c8880540807115001c50802408c1a63000018800e08003fd1b04e480240cbb23f0000048082950400003c811188002c0829f570001f083040833557000078800c0670b000500805227004db0800608002a100737c80460805bd50026588098212848005e0492cc018208811df000028800c0a51f00078080085929bd6080a0080018d08005770125a1000c055c9800a4055940019c080201100e178805a0800dc902b23c80262362d8005a080af8b0007ac806a0800dbd0a3c8080b42cb4b800ae02640c010e0700e0037e08017b907d37c801e356b980014080067f7157c08042159374009c148574005a060170009c01e75800be08032ad0044ac8032853ec80034080013716e15080021657ac0060064d840004020964002c23152400d2,
  0x8000f1103f8080c8080103900e4b0802e080011b06009c803c08009233863ac81dc08083ed00a6c480180841adf000284803401f284002c080413305363c80d00800649007cbc800808047fb00e3bc80722d5ba0015c08000a708002810ecc79003408003f10e94c081da080b8c10003b4800644af00004e2f60c400320800a997b680082920804ea100e4fc806e01d600000a080587b013fec806605b02000ce497e94004205cb00005e0800935001f14823c0801727129e54801e08355f300037080120fdb1c004203fdd800e40800f7f01a92081560813dbf003a7c800a0808465000ba080c6080267b00b574801208000294bef1080f00b4ff0003e0800e7500d84c802e2c25d8000c0320a0005a0803be101fb6c804e133b3000364f9374007e023178003e080028302b214803a01ee58010a0795ec014a08001c10561b0807e08006070085fc81080808699004d2480940808a4f00050480b6,
  0x6dfe240386086a98d0001288010032d4800542115c0003c02638800561846c4003c0c7d6c00480801931007a14800c19cc84003a48700800080d5688003a0800b110034d480aa335b90006a080008b08001f70e730d02f608001c990d19082a408004c1046c38800208007370270ec8018080004f0475c4801208010b100f47080a035e950032c083331700005880067d96b40058080a987002034806e08038410013a0801618027c002c0800a3d001e4c800413eb3400242644ec001e08023c5075390804208007ed174d14806608000d393b7c0806e9aaf3c005a0474d00010080021d0362d080c80800685b60f0080546a47980066089901700001c804c100374008c080083300646480300812a370000ec8048082b7ab00008c80521e59e80062285f8c001208010211109608232084fee900003c82240800dff018e54802a01fae000040783d8006c,
  0x1c590003608002a102f3ac80480801583154fec80360645d8002a2d300c0012080351d001fb08096553ca4000c1b5db400c60801d9f1c1b2081fa0e5f3c001808014a1236b648040080260b03879c806e0fd46000300800aa903a480801608003df00867c8044097f54000a080097100205880204c6598009c0e744000228be2ac0032084f8910001e8803a080095f0185c4802608012310014d88034cb8d1000320806dcf0008d480be51a590000c23275800bc055f00041222e83403b4080131904a40c80320808b930043d0805a0844ab90001cc8058080015b1d2f8c8006105d20004218cb1c0080091e32100001c80ae0815fd7001240800c0801997008e1880282042280062080023b007f24803c0e1a9c007e036fe000520d44cc004e095ee000481518f000804601b0003602a2bc000c056614001c,
  0x203f800421ff5c4000a08001af080079d00b5b1000c08001df080049d00fca900124b7b3c00b6ada5980346080243d00195c83260810fd90003d0803aca0e0c00380229f40028080ce4d000354802c08005ad884ccc804c5cf13c00d4081387f000f14802a08007eb0091708082080014b048b4c8078363a740006d8387000560fe9a4004c4a60dc001408003d101084c803c0916f4004808329090000f480b2164658003e02c6740030080022d04130c805e93798000e00804be50034c08034b95ed801347ff310020a1212a400be1f04a0005a03a494000c0862f4b00006c8044080122b01e67c8094c8955c002c080011b00e50c807e081390d0001f082e80254c0005264a9dc003c0803a5103c0cc80ce0800a63025378804008010870097c880380802a4f05d36880c008031210021588028080299b010728801a080204700091c800606c578007c,
  0x1ca748001405b480000a0574140054963edc00023df7c000960840abd00026c807003ceac0012080040995bb9080181dd720004a1213c4002a08001f31466a8803a04ff4400500802467000724806009e59c00b208018d7001740814c082a281000098806a0806aa30026ac801e080050b00b658801401a77000942f87b8002c5ccf5005bc13fd580008573cb8008408ec60006608001cd2a45d4801601a2f8004203c384004a115c300022081190b0003e4800c080014baa841c80021b1e5000580801e490c864080088c1f10005aa115b400e822b0b400180802add017b5c80180800eb70089f4800e080315d003370802408003b3008d8880ba0eb09c0024374a4c00040800161080037702052d00b445327c00a402100400720960d39000010803a0884640014080443b0052e4805a0800035071d40800c,
  0x800175186210807808044fb0009c0801e080059305e44c80b008000bf08001330203ed01ea0801d21000e70804a1d23540276080e9690013f081180803ec500132080061e9f0c0002019eb0009009a4b0002e38e53c000c799f44002a1cabc8008a2eeb1c0020d793d40022080036d004ef08038080004f08000b303d461000472c1c800d40802ce90058708130029eb001760724f4001e0801bc5043f488016033b9400a27e5898007a08107510001b4817a1e661001fc08000df080064902a739000c080101f136b0080ec04680800041b19e0007a0800e1d040bec80e20597180008b5d9c800180802f05028cd880700800f0d004518804208001330c993c806824772c01084590940100088c8450000e48062086c20001608013070f4644806008102710008ac827809a139700001c804608004c7985848824045ca38018808131dd0000c8803a905ba40006,
  0x8029d50214208012080551b00092480360800e954ad1b080da08087470002fc80660b93f00078081a96b0001a0840c258e8800f0080025f00ab18820c0800abd197dd08018080082300206080180925d00076089df4f00003c81520801051013820801608004b1022a4c80120ba8d0001e081692d00093c80cc080ca090002dc80066a1a90000e0800805102424800a080134f1c284080b4026bc800b6080025101d14c806424bfac001e07bb58008604eadc00881a3ae400080c811400120800af10093588028080031d09de188020083285b0003288084080509300250081320801421032bf481380800cfb036f7c82aa080574d000b58817c0a07e0003602198c005e07e4380006080720701b00c802abd69d800200800151080035b0100a9000c080006b052400805a20543c0028085634b000114804e08002a11631a0803068e2000044146738011a0800e5900ab7c805e08000a308000ad9372d9406c,
  0x2ae130000258f95400240801f99001e7c807008073610088a480e608649800f050cdc8023e064c7401080825bdf00006c8248080658f013064805a080396b003c6880d824eeb8002e01c53c000e16ad80001808003777c309080be0800fbb0893ac803c080007f080060d021a2d00120800bb9074478804a08032d10030f4807e0ab8d800ca1e2cdc007a08090af0070a0800a21969c0024080b69b0097a4802a0800a8122daf0805a22c5fc00440800527007d3c802801c14c013abaf2f00312081e4f900080c831e08002c500b8f0804008113db0003f080380800cf7014f20807c0854c3d000048809c0801c4514d4b0801808e2c0001245ecdc001e08220250001e0807808031b108bfb080200f347000480800b47196820803a2919840030022ac40012080015b080028108aac9001e04a88c00a20800d3d1e7968805408000a7080013709078100080805b010109308016372f540012,
  0x4fd0401c808011d104ece4816e080004325800082be08001d3969084840808af46300002480d80815eb7000384800e58b5a8001208081bb00052c8066080de3b0008688006098b227000014801c0806d7b0081fc800c574e3c0026037bd00022294d74001a726f380006080a673000c4c8006080021d42928080040802dc5001728802608985f700004c805a1e6908000a0b9bd400027bc7a0001205db0c007608007eb71aed08068afa380004e08150b90036dc8006607cb800e8af93f8004e0801f910007a4822a08017b9002338808a08005d1004d4483d6085a6550000a88168205e48007808002ef03d3988062bc357c003408000d307c4c480120801241001338806c080013d080016723715100680742a00058080035548a7108008080121d0c5e6080060801d21002bb4804208033ad00b950801c080028700b5f8800e26d1fc008408000df080016f02cffd002e32a8e8010436155000a0,
  0xb287840064080016f009bdc80a4136084000a75ac9800127234d4002a091fe00008080e61d0039b0801c0e39b80134148010007c26b8d800ec08129dd0000e0800664a084002208166bd00051080863cebfc002e0256c8000621b3dc001e0800335089be0800845e2300070b3055000620803ca70538c480100778a4000c0801ea105a5dc805c14e76c021a0800dd503211881040800101080010f01108100dc0f4308005008e4bcf000028841408003cb031900801c2168b8009e0800b2d0019dc803c08042dd0010f480120807163001af0800c05d8180052080041b25bef4802ac5d42000061e78b400303852b4006608000e507c6c880260bba517000004803c08003fd080049300c6ed00ac0800c89001af48044080f37700016480b4031d54001e047b60005a0905b400220801525045cd8801a25a524002e08002cf0154088036,
  0x8015c10189e8801206b7f4001801a86c00600805a1700506c805e08000110eb248804408000fb8bae70801e02db2c007208032f9021650807e6d59ac003c0804c0f02a92c8004080501b0047ac80080a1d2c001c08010b1004a4c8036080097758a94080120802527002244807e039f60004a0800151010f0c80c605e880003608002a50d204c805e080089f00bbc880b60353a4000a0803f7d00b0b8802a09b9ac02cca8967c019608000e3016ec080600800557004b00800c08047c3030d98801a0805c0f00362c800c78f794001602817000500f81700028080006104458080d23bc21400e40802b9700198c804e8b2cd800680583a8001206b92c007c7112c4006c02a2f4001a080025197048080d208034c9002084806405b9bc00e0080188517845480c008c8a5b000074809a08003a10060608200027920008e08032630151ec83bc0800b5721ce548048,
  0x6d2d680086966a0c00285d7a34002a080098f06ae78803c08000a791e600800e0800fd9046124803629889800ca0804c7f0025448054080048100a1348006080060d002fd0802a080067f002e74800851e99c0184080183509a3a4805047816c002e08016bd056b988008080c109008a0880100282d8004208005810032ac801406218c033c08093dd0101a4840608009558f0b688066047a9c006008001d394659c80981122ec000a0687480012080002f08000f1066a4500263f50a8003c08000651f6d30803408008710047b88134080067f0178a08006080edf700227c803a029e200198080108505bb3080268e7e94000a041010007e08022910eef2c803805cc74002a84335000d00800a391e7710800e07d2cc003c2c98ac00460803e8702d090818602fa240120c5b7ac029a25e4b0015008001b11f2ff080ce08005d51c3f7c8078926b84001e,
  0x95a2dc00060802513000618806647de0402120b03080184080fe4b0003c080320848140070add03c004210b228002c4cdc600012d35784001808017b300280c808a023c7800640e7c9000621749f4000c0801d4102b324800ad32780012201b16400e4a1b9f40306080012508002b301836900120801085001204802803d6ec001e0800685130ab880300800b5d6c9dc8801236192c005a080022d01f380802a080020b01d2a4810e081b09d000ff0815208007f705de1481da0804bf1024ad8834ea18a140024170cd4003c36b32c0028b4b22c008a11c0e800665d4f2c006008004690f01a4804808d2583000054803e08007cf0536e08046bdb5d400b00801afb00977c81840835e870000848050080298300131c8046059f40000c080039700877880aa17a6ec00161e0fd8009205c05400240800151080063d01150d000a,
  0x510928003a706fa4004a2dea80006a0802665002ba483c606dc2002a6058bfc01c8264b64000c08062d50006cc8044080032b0516a4800a0800a6f0abcf08060080110b0120308104080ba55003d28802205124c000214c08000280800061082410802c0801c3312a8f880065403bc0058500634000cb9b7ac000c080642b01ade4808c9050a40012080568f000b90801808000e508001b1040e8100f00800b290079a0801ec1221400580800053080010d1e66550008a59c7c0018080049302596c80422e6a30015408000a7080010104d5f9028a0943837000014825c0e69dc02ae08004c7212d2080300817eff0013c080040800e09028f98807e080008908002770e2f5d0018080e417000204803809349c0018082058b00095c800abf707800325f0d04001e1235980012035764006c0535cc004645df50001a080512500880c80120800503124048807e3346dc004c,
  0x4096c004208002b301d5d886660bd4c40016080006d080014b290401001201ccec001e080044f0b16608050081d08f0001008040080010f00d380802a1012a4000873d8fc00d208023c900437880f607992400a20800337582a288004080089f9af8c0809c080015b08002a1025b4900140244a0000a0804553000834802a08010b1285df8802a0803d03007c5c80740800185d16f3c8096080223906e0f080ca08015c50933248060084a1bf0002dc80560e28500040080189b0091b0803e0995b87000014800a080096b07350081864e3e64054e08017cb000968802808004b1018d3880020441ec00460818d1f00034880c60802abb00105c800e08019970233b08012080107b005a64809608000c515c98080780806bff011210810cbea62800060800bcb09453c800801c06c001ece3e60000c9b0888000602231c00700800713023b8c80500800af1005d4c80ca0800f170080b8800e1afd0400401b8fac0062,
  0x8600550001d8801c193740002a08026590260f480320925eaf00003880a608898c001e258780006608148f30016748084081a75b0003cc800e0800d851347b08004074c580044080004703b600804e82a444007c01de8c00de080813b000210801e08021950b81f4805017cb6c023a080014b03f1a082c40800b9b00d2f8837208006536d198c804e080e7910013a8803a080026b549d2c802a0816da1000150803808027770110208034082ddd500007880260809f6d000f5c802278e148000c08025010006308018032a600042589434001e0843fcf000060804e02b374002a43cc50002c080008b075ba8804604dbec000e0bd8500082cef094000809293c00040800c2f00156c802462a5ac00a4080edf500031c80043d245c000e08006fd01e6a0802e021e64002008010f300574480160c7a280084ad59b000b4020c2800c605727c0110,
  0x8017e9004248807e0800b570043448012080064d006eb8801a9bb4240046a35888003c36ec1000b008000bf046af08048ba4ba0009c08043c7009c9880de120d5400d208004ff1b104880040801ea104b600800609d404006208005cba099f080ac0801da5001608801e08013d90034bc805a05fe3800f20814aad0000c4862e080001f080008b0d07b90026088648b00007480340809f610002dc8012109ef0004204f9140006bbc14000681932d000160800b9b002bd4801e08002ef00f618801e0816a0b001dc4809092f214005408007cf00939c801a276890001e085ab4003602bbb800644d71e0013a08b847b00003480e408001f7080051b009de50052080013d07ab808002042a34005e156b4000840803bff000ac8801e1dd77400a2080017509a2d881c408083410029b081da080388f005c7481f61000059c24930803e086e64007608d38050000788098a0481800c0,
  0x40c0f4016208152d7001678801c03180000e623373400240262cc0022120cd8001208001250602ac8084096a81b00002480149f3c7c009c081daa300031c829a0803f41000d5880100f0ca8004e082e5790004a480060dede0001208002cf00759c80064a3cd00006081aa8f001bfc8024083b1e30000b4804e0801f3902dc00800e0800e710017a4804c17f334016408665d1000034806a0800097023550804edcae2c00e008007ed008fec803c20f7a4015408033a30302c482060800c95010e28800a08006ad0aa94c805c13675c004c08009891dc8bc800608034370031c8806e080025100820c82447b63cc019a0800287030c20801076d400002a08b7c40038057e9c005209c5b800548c3730002c437bb8000c0801105001b8080ee08016bd06288c80e008003ad61c444806c08006bb006a048036337d20009408007c3049f68803008000e90248888018,
  0x80664700fab4800a073e60000208122f900086c800a04ab68005008439850000b88084051b6000a012f1e00150080399b021fc0805008032ad095920816208000e5026aa4832801f26c027c08007510f357c80060804cf10012a880440eed00001619cfa400fe3e79f8000408018b903ce7080302ded3000182250c0004e055cec001402d40c00660a58679000010805408035710030688018132028012c0800293022b8081500c386000466444b4003601f3c8000810ba58003c0ed9e0015c100003b0e6f1881ec080001f0a1bd0831e09959c000a08015830247808042086536b000024806c080049d626f94801e081374d003d38806c080543b00a410802a080002f393a748012080181315fa68800c100002b924180804e0800c5b168924803c01c674000c9f36e4000208007518cd97080280d320000140591880088031d5800e6,
  0x80d085002b448002cba230000607268c00760239e8005608001b7255154805a061688007c080006d09c6c08006c2d804001208009770045f0801a0800dd30010ac808e0803aa9003840800e0803cd1001a84802215a620002c080136d03945880127842a4001e080279b00642880be039bac003e080c12b0001d085b0066a50001a032e34001e0f92200036086659f000074801608004eb00f8e880a20afa1c001208016932ccd6080d40802a89008dc8803c08d74000160ca17c0026232df8002408000a3016c00809a08034010008dc80660810999004200801a1bbee4003a080019101f03880361d799c006c08008210022ec804e0cde18005c05fb40001c08024cd000b288018080055d0fed7880380c1258004608002c5080033d006385000e0804043000ac0800a08007cd002034808c080566b0030f480a20295f00028080468b00a68080e008024f50203c08066,
  0x800713550cd4806808006c5052f34801c2aa74c00a41c0b8c016608302030009f0802008044db013eb08064065088001205a15c00420801549003ae08006080149f0a74b480a408046e5010204800c8ef594004008002f908004c1004f2d00244a3b5c003608002ef00c3c0801458ac48001008198af002328807a0869bdd00005c8060201cf4039a27f330018ed54eec022c01aed4001804e42c002008002930145648018177a9c006a08053e90180d88134090040007808002ab02b0f08028148f8000060b3c3400260801ac913b958802408537bf00026081380d1290001e0802ab900193c803c863c24004e08006fb002720800a2a822c0060080011514423480302d1e6c0006080057700f7208018080bfe3003d508078081e40011608dcddb00001485400802fdd00065c80420800c070da110809a100006d023de4801808011f50056ac805c080109d004d6c8070,
  0x80181319abf0809a080019900dfbc80963b22f0009cb66568000e08057a90283dc802a08675590000e8801c081331f000210823c08003b9c72d78824a0800665537fb48360028f740014b2eb9c001208002ab009cc88078080133700e0a8805202de1c000e08020c300c83880540800e2f284780803c30f788002e0ad67c0032086ae8000a07ff140002704d10007008026d5003bd08060080035b0043508020298970003008187210000b080180800b6500b24080100e7de000960800a674457f4801e044c5800de092f040192087e01f000048801408006a1095e108060080169f01037080ac08000d30112388080303f28000a0ab3c6d00000c803c267864004a080112d000da88012a7d884001e0530980048083f0805560a74d3900000c800e08008dd002ec0800624fc2c0070028bcc00260800049080007f086459002e026e140056080017b023500812a,
  0x808c7b00102c805405b4c4006005724c002a08cb9cf00003080c6080002f0a0e9c801e0800577215688803c3efa30000e080009d08000e31114ad000a08001f71e37e0801a0805c7d00053c8064080c9e300819c802601d8d801f86683d80114081103b00010082b608122e70021cc80140800f1700398c80160801c5500ccc08006157494002a0a542000207f9c60000408009f5058248800256c32c00580825d810000cc801a080443f05317080760a85dc001e0801ad5000cd88066a03eb40036a818f0007441c278001e08035dd00a24c805e526050001e0801ec1007d4c800208002f9056b30803406c438001e4e7a7c0060081012d000534826608016ed00770084a4080001f08005e70e526900e40801a11001b50800c080033d08004cd00cc8900180825c7b0004e88040080326307d9e88006080366d000714801e0efca000a80800da30453f080120802ccf02a1d4801e080011508002ab034cb10008080030113a2608078,
  0x691d88003e0ac4b4000a08b2277000018801208018490013ec800c080be79006744804e7fbde000440671080010080015b01ca888006086f3eb00003c80364b93000042534c9c007213ced800d20898bc01caca49e0045c041d880090522b08000a09da04003813474c005208037f30005a08084080374500bf58801201e0b400e42f3d540024bf376c000ea65fc8002208007733741fc800c0861a410000848062074dc800160801835001bfc80304c5534001e04a820002602308c0004080232900159c808042ca04006008008e10ca73c80160acda000441a5be8002a51528401d408045e3004ad481620800d2b005a38823a08018eb00589481ea0817add000510801e08000c702becc81040c0124004e08005093b2130806c0ff238008208005511c8fb4803e080e8e50031d880280807381000258801e,
  0x802881002cd08072051fb40030095b14002a08fbf80044023050008a862d540130080035501233c803e0803c6b04616080180800061080006b052cd100b80800c5f001f8080660802e0d0005ac810208016330350d0800618ede4007e0806e4500097880b4080006b08784080c80de7300042080025f016ef481cc080051b058ee4803c08002930061bc800c0800167080022d0b3ff500020812e6900020080280802abb011f70807e410ab4002c080c90500124c81cc080613902577c80262f75f800103a61580024080063d00c4508018027ea0003219127c00481e20440244030f0c0002213da000880801933001710807e0803b45000b64800e0801bd70029f8801077d8e8001808069e3020da8801839bc58005610ef94007208000c508000d307241902c808000e90ad328813440d5100198050f0001e00800b7b03a0c080300806ffd0005e0809608017f304ceac80047506b40012,
  0x6d3e0009c08eae8016808005e7499308806c0806c550006c08056080060d07e77c802a080016103cdc0801e0801f9700c8b480220800e711f77c08006081f2dd0015cc80680804e0500046c80540535c4005a080b3f9001bb8800a080061704c704801402ba14007208000a301b7788082081a737001ee480500800e9b002f24811401e0c4015a08014e701af5880ea08000293b6cc4819a1079e000660802653003d04808408023a701568c82260803a5b048b40812231c4d400ee034da0000e080027701139c8024080017f010bbc80340800cc703f9fc808a080b1410003c0803e094e531000034802a04be30003c08008dd019fd8801c08006d3a7b140800c449ce8003c05e59000ba0801aab0035ac80cc13e234001e080004908000c1057769002c0807e01001d908024080033d17fa08801210e874003c08031730024c4804e080035920c510835409f870100000881b0c1c058011408009ad09ef20800a1d6b2c004e,
  0x4bf83000046315d8009608005037343f480a808000df01988480e40800e4b076ca481e6c02a7803d208013571c5c5480b4072e1c0032081dee5000998803a0800281006fcc80080808a8500055c800c0801cf9002bfc803c0801ac9003a34807043ad84006e080042500daf88070080e3630001f880420d893c001e08001bb2d70f8819808000890248b8802c080487903083080420457dc001608001f700a5008068080663b00c7d080240a8e08000c0810673004270801eacee2c002a0446c0001816285002b830d66000220d4ff4001aafdd38007e08001b796eac4802a169cb800520800af10ca59c807e080015d02e24880b608003fb0ee984808810ebdc00380801feb00196c8010080366b00099c800808072a30012748028080122b00b48480840e838c0050a08a0c000c0801fff0008b48198067a8403b83be80c003008011d100594c800c01d72401aa,
  0x82bac90003488050caf0a8001208ab6b900001c822c7021d402360800de761760080be080305500056480803367dc002acbb5b000cc08045bb00b6d8802208002ab03e9dc805c0376f4003c08d2c2f000064801208000ad08001193170010060021ec00006080040f00498480cc0f60ec00101131cc002a080020b1cbd38803c081aaad00021080560ef38400346cd284006608003290545d080300805b25002670800208bf8bd00001c801c082d8330004ec80b404c824013abf1e7802161952840474041d140036080089b003478803c048e6000103fd440002a0804c07000384800c07fbe4006c0800cb5017214805a0803c0100d818801e08024fb000c6c802a05c2c801d608257630002ec8006076a00000a080009708001d307a49d000e0805707000310801c0f7f080036080045d007d94803c52656c00501048b400127014b0002a0800edb13ec5c8036,
  0x80f3fb0003848032082cd910000c88028023c58005c02bba001180800bb74b55b0808c0800b57b60488800a080041b03d5b4806e034ee8001025a3e80024032340002c080c301002ca8800c080127318fa10800a08010f300425480026932a8003008002690c7588814a1660fc00ac1cf3d4002a4f98a8000808002f517cc7880240a9ac000244d1178004c2db220015e080060702281c80be087984900007880bc08010fd005cf08160080413b02b890824c080490303e118803cbf15a0017408000c5104c5880080800665032c48804c080189d000f90800808003590a15c0804e2e237c005a0804453001db0801c0800ab50237488020043af8003a0801597000c3c80141349d4002a0801b6500098880124a2774008208469070004e08110080009d08000b34ca2c100d60589d40090654f6c000e04e0f800840859bf30001d081de0a7375500000c808c08019db02dddc803a,
  0x272940014080118103dad4800c0800d130466c4801e08008a50325108058b3a5a00020cc94a00564098e48047428fd5000120800071080008b01fd3d001c6f49ec001e2511d800300800373080055d005089001808000c1080046302086900385f3f680022080136900480c8014a875ec001c081b2a5000294801e04936800a40e05d00040052110000c3928f8000c0803ab7000fc0800678284400180808b1300432c802608001a30199d88046217cbc002c080150b01a1ec8006080254b001978802808001f3008fe880b408006650825f080326356140004128afc007208000ef08001610992410018d237b0000c08175eb001638803c08000470a21808018078630003c1627f800180800107123618803c08000a307d6d0818e08009851c0c3c80e808002e711d9cc805008155930004848286b7631803660800611344934803e0d9a30004601dde400200836f550003a4801c,
  0x13062c008c09803c0012080080f08397880360800185080049d02d89d001e8eb6500030028c700006121a84002a088efcd000050800c041d580058080102b011d7880aa4b132400280800067080010d03fe1d4002027160006aa770b4001403cf7c001808179fb0010e48178080a37b00069c803c080684b001944802a0d29d800541b9690008c080b5d5000ea8816c60c42003560802813072a54800601d4b8005a080045567ee248022084386b000090804408064c900d8b881600804efb021dc881e808003370169b8801608004a309a7ac80243f2634002a080011b129f30806e0805d17000794800c03acf400060800239008090801808006df4a13a080580658b000141165480058038868000e06ffdc003c628aec00340848eb900017480240c83ac00d40800853004544805808070f90017348048080d033000774807e0800139223fb080320327ac0040,
  0x3ab6c000202fad0003608004b10058b483e826f93400600800a9901ce6c801e8b44a8003013ab98000608002a10611c480187ec144005408007c900a8548006080240b000cd8805003b5a80048224278000c1a22e0001cdc318800622ee454001608003d727f588800e472d140030080238f06f1fc80c40800653059ebc83440803ec900110c802e58e3f00098042e20027c09299800de0803d2d002a4480f0080163d00850c8012080cb59000148802e1436dc002c080283d003ddc80de080159b03a2c8800a092b44002049da7400ac0815a550028bc80144fde0c005e03ef28000c08047a5002850802a74777400960803341024d50824008fba2f000030800e27dbdc000a088773300006080140b14d80084080269b0074f085623b63dc00120801105052ff8803c0803fcd00087080203aa770012a01acac0084,
  0x80033d015b6080181c0330000608007cd016384801c082aac00d2080065bad19a880e43cf000007808002654a8530804808004e15a4c8080ce11edcc006a404df0010a10b134002a08004cf0762988024086a25f0000e080d808080c9002410821a20bbe4000808023c50403e480280a09ec006e080092f06ff40805208067e500194481be056a200340162f60002601e23c0022080059f051e70804e020ea400e079dcb40030081160300412c80880a0cb5b00000c801a08030290211d0801e080c595006f8c808802169c004405971c002208016690280f880c8dab108000a0804c57000864801e846df80038080018d00cfb8800c1d8990004608005dba4cf04821e080030102ceb880d8080496d00c928815a20d24c001274c1c0001408408b3000088802e08000670725f480026a85d800160842d7b00027c804805262c006e08002b31bb62080d6,
  0x8419e300008c802826be84000208005a700669880580808159001428808a544524001a08004453d1360817a080059901b48480ca1000c8015808001bb0102c8801e08013670519748054034424002a08002f900ead0806a08000e5054894802028f84c00460809829009990802008029e900869080182567200070080007f096f008332321bb401ce0810e7700050080520c7df4001e70fb600060080142100522080240807ced0023b8801a043ae400300adcbc00c408005150c5e74819a08007f733bf788006503534002208043f90213d880f88d44680060080283f05fa5880a00800ef907c4b880ded4f6ac007a080058139d23880700802351000cd8800e08016db0696d4809a080008b0da508801e0863d19000054835c0a4bfc026e08c30cb000018801408030df000c708018b84f800004080c8a100334880600808bdb008718805004cca800700800c5b7cef48801e0800dc72c4714800e,
  0xc650000040800565258d38801e08005ad00339c80da0804dcf001b08809a0831cc005408001b728a16c8036080134900cb40801e0804091001104801a0800e2f0085d081300800b2d128df08020080396b012cb080880800ac1d20d20802001ce2000303b420000a808f506300001080e21fe87c00ae864d5004261678bc000e01ffd800360808fc900406c800402eefc007e0804609012108805421de30001a58efac00520800eb1074b0880d4080625100a6d0800a0806c2900401480560806fbb0005b0800c080d9910003988078080038b023a2880540aeda0004201f43c006408091f9000dd481d408011ef00276c81380800359078474803eb2e4c002b20801e0b0029ec81480801f1b00e04c80de080124100849084864bc59400680218e4001e0808c7b0072b8806408156f100081080740b583800040800097080028d017f4100b40804c67001de88008a9a5a80006084cf2b0000d48048,
  0x800d130056cc8040080518f0067448018077244002a0800a1301383080080800b6f052fc08010073c20004a143fa4004008002e700717c8012105798002615a81400660801d8700299080341f618800421fd034005a0800269006f30801e088fc0b0000fc815e0801fb5018d7882a0081876100057880b8100d58022a0732f4033a0882b410000c08042ae89f4008c08012c1016774801c027a8c0006035ee00006080570502b584806c0a1a9c001a08011f51fc7d880100800a392d27d8802c080096b1d6a10801203358c0028080013d05747480140d439c000608003df00c9f8800a1410b40072080149f061890803ea0f09c00461ad3d80018a206a800a2080027700722482de7663e80060329fd8005408001eb54c470809608013270ec9d481000807ea700290480a4080952d0014ec8082080016103e62881a008009f500165880184ac8a80054,
  0x3ecfc006a78f2d0001e0a38cc001408013913c583480820802ab9003f48801808357970002b880ba04052400201bc15400820eb2c0007e080162502a3cc82d22dafa00004b467c800560802e85007b5c8036c28c00002408001b100efd8806615c95c01180802b3d03c5ac80a80816f9f002904801e0814dcb002490801e5b746c00267a8b28000c022d30008201db1403ec01b884003a08013070174c0803c0811f6f000558806c080457701c4d0800211bd8c0058080051b013e84800808cf74500001c800c89303c001608040bd001218801a08697f900004c807c24f864006c0b976c0068072d4c004e2a74c80016080acd900096c80c2039bd800f4080007f0232e0803e01dc4402a404afc4021e05e12003f03b060000180800649006f50803a08003f5ce42dc801e084043b00006080080800e9b01b8f0801e,
  0x80062312948c80b0080254b000e3c807c99fbdc033c08006c500a53c802a08fb98000808000c50dcf28800414f5b0001285c764001a083e839000148801e0802ba5044dbc804608046330042f08006021d5c001a0801c8d024a90803a1ad8c4003c08012b52c89ec807a1094b0006c0800fa1003b1880d6080082964f59c801a08129430017c8801ec954ec0082032f8800fe080036d060c4c807608003ad0197d080c601cf1400c20f07c000c40806871008f5880c00272b80044091b909000010804808003370645a081cc081dda1000528804a080c23f001b8c805808026530010ec803c080013300ffcc807a0525b8018c113b40004808061c70002908058080042d01e000804a3a67140180adb25c00060801bd7003b20806001aea002e8080b0bf0071f0805e11052c001e080657d006588807252edd4001e06a788002008014e304677880a00803b5301396880aa,
  0x80a4ad00049080241340d8002808040b7001818803808126890011f88028080015d02bf9880b4024810004a0ade2406d0129c6c006e5afce000180800287385150800ca01de800dc08017e12893208006080004f032fdc805a08029030122a0800c08016d9001c6880244b7b00003e8c3c8c003a1d541000029a388c00460dbd80006e0990d400220802287001da080aa0819ec0036a2f7a0001608007cf003da480203f743c000c080006d13bde4804c0806f79000384803608009ef0ca4588036080004f08000f18f42950356080263b07480080ee02ef2c0206084d5801c8cecc3801980812c250001d8801c080048b1eb220802c0804087001a78801e080a17d0004ac80b208002c504ccc880082f0c38001c03fea0000c080b827004e4880500453f80004080092f00ace0800e3051dc00ca082f0450000f08012086b4a70000548084080a2d700030c800c,
  0x2a7d4009c04961402a208178a3001580801606b9040068080513500676c802e0800b2d06d998800e08129fb0026cc811801b7a4044c70bd4c00a008002a508002dd006865004a051050004c031bd80012081b593001efc80f20800139165f50800401a6880014080124100f1a080060803bcb00043c8064081534900168c800611d3c0002a0812641002f648062080b6e30004d880120bcfe4001808027b307f604815449e9fc001e090c3000660802327012d5c80600258b4004402d994010e194b4001000821d4b0008408632b18b54001c2923d40002308c2000360800dd3051574801e2b9628010c0800c737c6b6080620dc30c00163078f0003864ee800028172e30000e01f5ac0034049284007e58e7b00026082ebb50000748072080188500d88080880804cf3000930806e0458d400520800a970ef3d08080,
  0x8044bd02277c80c609941ef000018800c080032b0736e0805008065ad003d40802a28948c001eb5a9b000700800397012870803808019ab005e608066186e540078080959b00297480340971dc00420800fb50903a8805c08000df08003a905b00100ee8b932c002a080d08100015080123e5a1c004e0c97b0007e080046300609c809c08099e50001a48030080b4f7000bdc8006043b90003008007c901ad90800608030bf009e04802407a57400240800e3501e21c803e08000ad080083f020ca900643c5f7001100a1b70040008000b501d9d0801e2629d4009003ecdc00660843a6b0004c8800e1e14d4005e080384b015b108006191d54002c080018d420b84807e01f3300022024b7c001a080dcdf0030f8800c0803b7b0006e080340801945001e488038026938009c02d6b0007e07f97c000453a8dc003801d11400b40802e5b001e8c801608015053337088006,
  0xfaa1400f408015bb084444802c080161b008374803608000e3183c4080a60801d8904b9fc802c0b149c001c08008f90434f4806814b3ac003a080064100e0a080140803c5301d00880161e41c4004408025ab00c58c80c01dfdec001c083168d00045c809212d3e801380832cc30003e880dc082136b0003c08068080026b09f490809408002b300f13880981f3d98003ca29520004c080062f1217b880a808000c704e078803c080327500d440800209c9c7b000014805202dd3800424be124003207c630016803086000883debd000ce080d0a30011e4853a08003b902b7c08010055f2000e6080095f14cd4480180830b170000c480340800107030da4802c35365c001208007ebcd2dc08010088259500012080060f1dac0006421e1800020800a750022dc803a0800e170d9170802a08019fd0066548024081605b002eec806058925400ba85fd40001813b5700006,
  0x75afa4002605cd8001f00800ce5014160801a0800aab0015dc807ebdb410003a0803e81004d04809006021c00563e6290001608016d30033cc8054080177700138c80b4080107b001dac8054422c94005c08000c108001151dddb503040446ac005a0801a8912ec288056080835700a4d4807008004a9014d0c81220801c190428d8855e333b840022027138002401bb400008b4317000705baeb00018080454901aa60800e080438d0007dc80160801069001878800e0802cdb00073c8022104ec8000c080074f00612080443bfbb8001656b0ec0032080001708003d12b2da9007c0800503d4b290801e0813ddb00063c800e0800751c17d8880ac08012b500efa0802c3817a8000a02f61c0048080052916ecfc811a0802f050006f0818208001df00e78c8070079194028802badc00d488f25c0046274db80306080f7a5004e5480f059d414001a081165f0010b8801e,
  0x31e7c007203cd4001140800dff08963883fc314920018c08bdbf9000028830004e068002a080028d05f1f4801c0801d5d012aec801e0ffe40004a0802ec100632c802e080003d05847080540806601000eb8801e0801613001fbc801e080004f08001eb049951003c08cc2800080800853005488804008346030003d880241946a0000c01e888003008003f1009fd8805a143afc001e080079d00ecb8800c0ac7a000140f6da800580808dd9001248802616f42400420866227000068809c0800a7500e3808004022f08001e0802e3904265480ba08003fd82e948804e08057b500498c80600601a4004a080009d17b01880784bcbc801967dabac024c32bf74025a08002653390b0805826b4400002080059500329c802e081f1ff00096080f8080046901dd1080e8080006d051360806c2b4fb8001409996ed000020802a2be6ac00046bd27c001a0800df30b6ad08022,
  0x8124910006908002168f04001e08019a300bc50809c08005bf520fb88046491a6c003c185d240018080ac37000354800c0832c3b00033c804406b4ec006008001eb0118fc808208024050021608014084f60d0000588006170684001006651c00267ac0c00034106ff8000201a63c0012080003b1111108018081d341001280804008000ad08002d708a30100848c3ef8001208f844000208002590576708052080095508627481200903b5b00003c856c0d7044009a348420000608006b900399c8014080138b01300c8136080bbc9000240803c04edc80056080d535002d04809c080d1d5000c1c801208151270011c08010299760007e03d5cc0002d8caa000520800c4100248480441a60cc002a2754e00042093a66b00001480040802e85000fcc803c0800c2f0019ec801207c69800060800923001b2480aa08061550114388006080fbb70046348054096c640060,
  0x2a8e10001c13ad4800b608067df0062d48112080075500cc7881040800c834affe081c226e67c029202605800c808007bb001e08812072edb8004608000350596dc80020ffad80058068ad800300a0638004206300c00140800b650f82e48064080076d08b3a4806208016af000a10805208002570582e4803808004630049ac803006736c0046081e671001350802408000a708004c7019609002408016330012c080a80c219000c81b442002ee08013c3000cec83240838ac002a08005ad02f7688058080747b0004988006178cbc000605052000300800de707eb40800c8626c8003c0807f3d0021308018029d000032d66c0c0004be32cc000202c4d000040800277080035b0093d9005a048f3c001e9e0148004a080768b0008148076080040f009c18803e08003a900c5ec8118080158f337a648026080074b0b842080162c528408220800dd3027c308060,
  0x803341011060807c080115f0cac98801a0800985a0959480580842940008080008b5a4ccc81d4088e6690000bc82aa100001739be088404197a70004c080058f006558801a08001332432a4801c0de69c00781ba794001802562c000c0a95cc00128be690004408022910ac9b8801e026df4008e08010e7308d3080080802ea30325a0801c0365b8003205e7fc002a080036d271e1080a0025ad00044a1c1680084082e20b0000a080a2080308504af6c80a208000f10a0828810c08000b510a280814c08005b34678a8812617ef7c03ba07d048000a08165290012b4802a08000c708001010270c1000608001cd264b34803c16119c003c2485ec000c0800c9500f954805a302928006e1fcf9400460293d0000233658c004ca67b74001e0801a87001518802a01d60400a80803a31001a7c812e08003010149488052080a2c50033e48086307778000c,
  0x72ad0001e033994000c080026b08148480665b06f000a208000ef0f173c801e7d65f000360802029064e7c80820f9c60002c08002d71b2098802e0801e6d027054802c081474100221c80460804ce700d7888102080028d01647c80360800d2d32d018801808007d3041bc88036083b740084057b1c0036086133f0000a880ea260ff400323ee1b007f803dbe0000601dbc400069cf3f8002433d4c000540dad380012080215b0ef2e480420e815000420800a6101fc1c8004080979300f1148006023bc8003c11a420001a0800d3f1c38c4801819723400760805e9f0244b080080800c95001400806c5646c8000a0807b71005a84801a37a7a0001e080b17300844c803c0322cc0022080538101ccf8801e0804df9000984803e08017d5010db0800a2098ec000e0815079000100801e2250bc004c0834a8d0003fc805004f6b40036,
  0x95a000036393b9400380800fa7065584804e448ad8001227e50c003ca83d24001801dfe400960396d0004208020470007948018082745d0008b4806408a3e4008a0800277006000806e0803637006b7480ac08000b50244748344219c7400721f5da000e408446770003c8801214c134002857f864004408078970004dc8018020d44010e080377500443080240816069000fb8800a0803a27016b9c80142485f40010d4f844000608003290140a0803008aac810000c080ae0800b23003024803032f24401760b17b33000008807608014a100bafc80b4453bc400480824b8700023485d208006b90370d080b870aa60002a080068300cabc801402254c000ca3255c0094a03aac002682c9a8003c08005ad2fca208016065e1400300cbe5c001a080be210039e08058080022308002b3049b31009827ab8000b20829e3f000c248056,
  0xa5fc20001006e700000e0b49d4003a08000bf08004cf03417100de0800b9329da1480802c3c24005208010af001ad08002080028110c89480224e3a08004a0800593b8828480103b6d6c002a46b5400086080010f080050300eecd00760801b7f00d33881100800595004438805eba2b2c00de0f24900054080007f8b63c884fe077a6c018c0801b9d008b44804a0d0420001203eb8400ca04c87800080805345010e28805408007bb007af0800a087ed99000114803808002390109dc804032df6c00060800fa364afa0807a0a0a0c002a080359b000a58804c0ba18000140d7a28004e48e95400720800fd100f308802e86e44c0042080612d000f18817c08063d9007600816c08002e3080037100a249007423e840038a08028d5001234817e538ad0015602f2bc001a217550000a05319c00b40800313996204804808004cd01d5d4804e042a680054,
  0xcaee60001c08009f500dea88078059268005c0800a9f22a6c080ca04245c00440800107080061700eb05000c0a08dc00c68c6f000010da7ba0008c0836479000058802a08001a30335cc803c0800265248efc801c04038c0020082daf900008c801e080078d09ad0880040812889002040803c06a5d80008085a7b50000588010080018502bab880060800ed5003a44804a01c8580060080122b1fcbe882100801a230527c8800a0cc99c002ab27f10001428efe8009c08001070617b08070192090001408010a5005a8880303ec99800220804111001974805a08002e70280b080d218b82c001426e49c00b2080062f1d3c408066080b91b000a5c80380969db300001480040801327002c34811c0c39627000004800a04d730002408005c900e658811c03da30027612ddfc0132112760004611e8b4008a01b3c0000c4a32c80012080029308003770059dd0032,
  0x8003a154e43480600984f6f00001c800a0fda100012080009d0250ec8012181fc8001e080037105832c80260805df10160c08004080004708005a7040e7900420805a01003c5480200801d71015d4c800486b0d4009e0b1fb0000c083eda3000278807e2b2c940148084252300008480780802e97000a5c807eb82d2002ac08002d711d79882a00800137051e288014080049d6ea6e081081d38d0000a080748d0002ac803c08015cd06e844803c08011c3001ee481446af0d400540803b5300b6dc8042dadaf8000e122b240078db1ebc0076080238f046aa08002020dd4003a0800977040e48800e080030101526c802408006df0792ac801808007615a371c800a0dd58000360336cc001a080016701016080ea080489b003c5c81c20800407696fc8848a080004708003ad058e6d004a1b0e2000220800a6f014d6c80200803c01000dac801e08008ef4485e080725a3814001008027a700585c8008080c95f0027448036,
  0x839a40042080107907ecd080600802bf9000670801c08004250607f8800c048f000026a420c4000c0cb2040096080c91f0001d0800a08000891a946c8026089630001e08071f5000e548048044c5c005e088379700004880920810d1100076480a80801e6d065d04818414e614022e081f99f000ab084ca13cb8c002408005993786ec80040716f4000601af40002c08055fd000e78805406ac40002ab26024003a07e348000c127aa0002c088bdd100003880223c63b4006e0800ce37d5bc8808e14f064002a035a7800120800ce500ffb480140802b3300157c805808000970bad148032080c88d00693880601026c800047fb990004a0803aa900619c802e08000bf01dd6084084a9610003008114c10002708002080276b007d3c802218f6a800320800b1b28de0c810206f8c000f6b662fc01c6081f0f3000f48807a11c1a401f8,
  0x80081503fe0c802e1459e000127f3df4003005ca6c00f807cf1c00b8080220f08f6f48044080074b01ea3c80c047dcac0048080038b03cb248306bd6a58045c082cfcf0000e0801008015650021c0802a58434c002404290c004808005930690b4802a4665c0008408c6e800240f807000360800871009bf4800e0805c29000908805a02086c01b4b6d57c0044080f63500013c806aa12590001e080011b08006df012c9d0020080038fa55384803c234d94002214c3b8007479441000a20801a89030f14806a022e180006a3d22c0006080351d0009608008a005b00016080224b01269c80300c12540020038fa4005a08015d70daa7081ea0f5064014a0a0938031a50884401de7a377800780800089059e3880c009148590000488042298e0c000206094000520811291000204801a0805245000398802a,
  0x8004a900303080448f6768004801f148001e264e74001c02f454008c4ba67c00040800ad90043748032036460002e0810b5f004ac480203abb440058080315d004a4c80e008047290004cc82620951253000030809c0802e6f00ccd8800808015370034b8804201a14c00c6080125f09360880580807af9016a58838c08054b3000cb080d20801db708c984803c08003b90db5cc800c080163300f794801e0800295dcb400801601b1ec000c0cf7bc001208002b30a63c880420804bf1000abc80020a5730001649a96400062b9938002a2af06c004808023950254dc80260800989057f0882e80843207000088812c0801a7b03c680801cc9649801280801b65005f688040080008339b8c8802a098ed4024008002e300c60c8002080e5070007a080840800209077a98802e337b24001408014212c7a5480fc4258fc004e080055d13c180805808006530065d0809c0800ffb00cc48800e,
  0x4bce1c00c81dc35401b4acff44003e0800773009898807e08002a110a774800408001bb08002570145d5005a0801d0901b5a080080994300082080007108002830218f5002c08012d1111404800a080219500fde080b00800e5d0028008046081e0b3000744803c080026b01b2c4801e084147f0003c0802c0801e0b000a58815a26f8a40002085b62d00013080240a325ef00000880727b4dec002e0586f8000c08001a5080040701905100b408024af004c6880b60a7e6c026a0800755013588803641d22404a4080337f0039f480461c6578008c2c1670003a19ba2c002a665ef8002a0c503400300816541001704805602fea800063e3f8400280818679000f84800608082d5001680802608128e100054480040800115030d5c80ce0e917000407c4970003c5031a800800b6fa800360800b6f00166480220fa33800020810e65000974805e08006df0029588096095f4f100000c80c6,
  0x747480018428148001a0800161093f948046a1c2c800200814f3b0025d8803c0800d69004c308070023790001a080199718403480b40800c3101ecbc813e0683d80154080296501f410802a39af44000e08017a500682080101d7cc0006c045bb8005601c754018408024dd00402c84762260e8001e085ecd900004c80d014d18c001a240c0800ac080013d04db20800c08036610028f8805a0801993005a0c803e10478800640806c65000b10800609f90c0026513058003608021350012c4804602eb000014039c680048080010f080013300e6a90030023518001c04c3b000a2080245f05304c8062208528009417658001b83bdd10005208000250800059101bd500300800b03298e3c807a08405a70002a8804e2334f4002e064620003208003d100536c802483a0f400543c0ca40054057ba400e201a160032a,
  0xc0e880012080092fbebb9480120850347000030803e080a757004c548054b28d54002408001f304f934802a4ba0100028080003b0df2c080081eded000400508b000320801c4f0065d480f0083592900007483b2068e980104682b8003720807dcb0004fc801608000c7107190807e0e8b84000808081af00252480220802a650202e080120f344400780800151011814805c05d164005a01ece0000a080007108000892eb45d000c080585b0206dc8042080006d080025f19d071000e080088385499c800412b7b4001e01be1000f209ff7400c001b0040088080142114bbb4802c030a4c0042080a3d5006740802e7588a4005408007b500eeec802a1b85c8002a12f8ac001a19ed6000102313c0015c162fa8024208013df078794828c4eb1e401fa85b5a8003408000970546f0800208c85a900001c801e08043cf0110b0801008013af020250800c,
  0x54dcf0019808034d30859c080640800b4702a6a8802a0805e1b00050480243ab2f4001e0475e0005427f4f800600800eb9010f6880840936c3300003080da15a25c01360804b59000690802a4c745402d801a14400a808018eb00d75c801e2df800004008004d52fef80805a1019dc007a080cd9f000db880120802f7d00103c801639a728004e080078d004ecc803080ed6400e42569a4000214ce4000e401ba28007c080108500c00080380800d010dd7b08022080044901c95c80840828fc10005ac801208005293be6208012083561b0003fc807203aba800080823f590007888268051bb805840af37000220819dff000b64803003b064000c081352b00270c806e0b9d28001e08000bf041584805a080061f0034888018081da6d0009c8800c0800151aaea60801eb9551400042b9794006c0e5a64000c082c6cf000054803c080f7ff002304804e,
  0x22e30001a0801951013d14806c165c2c001e01f8c8003c8f8750000a081fb0100009c801e07e7e000120e921400980524bc0046080786d001c808002053914004c080a939002454803c08003df080045500c9cd008c080078d0c50bc807068c154032c0253fc00120806e450005a884d808007c900283880080837fbd000758800c08031db0020e0800c0800b6505d898801c080352d075ff080740c156800360801e4900299c8016080d77b0001b0807408002571afc98803c60bd50003c080610f0002a88022080f5f900158480360c9eb8002a08006d3009bdc80300832db500069c800c819264005008003a9003dcc808222a448004816e9a8027e6c6ed400a0080e357000474802608091610004c0803c080f48b003298804007e0a8001a03dbd4000c0801c2b001aa4801e08000650f44c0801e08000b5065af4804602a73800849cd3b0011008003f505783080f0,
  0x67d08004e080098500f9f4800a081eb5d000648804e01c14c003c08023c500468c8014080121f0c09f483b846d7e402ba573fc800ccab9310002ec79a34000210e4f000340800989c8d9d8800608388fd0005dc805c0afc24000677d8680006472f040046080a6f10003608032082f513000124801c0800d3d00257480b00807991013b1c802218f720002a08005770a9a648044d40534002808009490033248074080b053003784800a08015050e695880ba0f0804000631ea98002a080abfd001764808407a4e4004e0803a1f024d808008080010706757080040863b8000e05fbac00ac080015d1c032c808c1ca50c005a296b48001608013df0672cc802a0795d8005614c9540112080124102e69881680801ce10024a8862631e0740028046e6c002a08010211e1c98804a05f734009008008050ce8dc8048080016f01dd4480b2,
  0x36335400240299dc00660800b2316bc488096080017f051a8c805a0814801001b4880022e2ca4001ccb5c440042080083f00424880681e00380076082b57d0005648072080013d0abe5881f4080149f0a77d081ea0800133014034804a38f22800340800a7f0c6a20807a2bcd2c018c080020b03610480349fc1bc00300801147002604802009d4cc002a02bc8800a60803ae50062c4808412b93400180806d0f00051c808a08031ed003720801e0803db503639c806e0801345000b9880c49bbc80021202584c008ebdccc000c208092f300b834816608008f900e9108092080fa9700010c80a202e838000a082309f0003fc802c8b1b0c005e08038c5013320802008000350800125266421002844c37000180810523000720802c03c638007c0805e4500315080440801de100458881424253dc00260ecb58001601bf3c0026051680001c13fd880128,
  0x588f3c0074080060700377c82260809bcb00751880682e3dc8038ab0f6d401da37fea0004c021b280036080030508bb84801e088a5c3000060802a855c840024095e5c008c08000439d8154803c0803199000a64801e040678003c220100000a0806ae1004d94801e08000e908004c102c3d100360cb694003c09321db00000c80380800b9b78a154800a0801349001158801e080097713af4c8026080188f214fc0807c08003df01525882d005a288009802c9080064092b5001340ab1bab00000880340800b8d026e208018080008b0345f0801e02b56c005a040d40007a0a1fa4003c08000b303d9b48184c2ee3c00b402f0dc003608064c900d6c88030034968006608029210c2c64800808005a7002b3480d208000a70718b880ae0568dc003c584a2c0006023bb800de033f5c0204085c6d700022481b08fd9dc001c08f595700002480d8,
  0x161ac0001e082ef07000474801208004cf08004eb00b82100240807a4b0044b880303a4748002a0800925006a5c803c21ea0c004208000b501a658c098080006707742880061cf4d400280801f1b01a94c80d20804045003af8809c964680004a42a82c00427d9338004e1e264400dc037404001e64e5b80110080321d000a88836408000c1080026903d831027c2bd7a80084081881b0002d080260802f4d0100e48006023bd8005a08113b7000fbc8018080062b00359c802e0800305006e5880320800647037c548022081d9b7000090800208284ad000154804020eb54000808005937ea0ac801c08a87c000e091416f000038801e0810c1f001e34807c2341bc015e0deba8019608028ed01b9fc815201e688001c0801979006bd0804e0807ced00519c80ba0800065259740801a08023b103256480724045b800820802dc500089480aa0684d0002e5850fc00020824a490001108082,
  0x837775000134803402c934000802a10400840800119018c048048080041900bef48094081f435000e4c813e08030d700702085d60800bcb008f1c801a645080001808105bb00493080120800e87736414802216ad4800420606e400da249e30000c080009d0be7a8808a059414007208000e90195e08024080025f27e51880b44cefb0008808000c5065760801208005294bdd94801208000e5798c18804a4e496c00b80802acd0008c4800e0c44f800fa0800053080006b3f423d00ce1148a800480809fe500f118801e02c86c00ca0800577006c1880bc0711b0000408ae8bf000048803c733cb0001808022030028e080505f7040002a02cf74003606c800037808007cf0079f0802808039250543c0806e080078b15a334805867f1c4001208001991e531080240823d830000d8805408005db3a0860813a20ffb4029a027f58000c0cb7a001680803bff0005508028,
  0x809f6d000cb480560800aab0770b0819c0804df90003a8831808001a5013fc88356086fb5700013c800c08708fb0001cc8022081513300012080081bf470000698b3c4001ec69ef800ae0800191042ebc804608000531c3320803c08007cd483b2880422977ec0006080dcb7002868800e08162d90015748004068acc00080800e1d098f4480480800265014bb4806a08006f75d33c080240db3d80062080065b003c74800a080035f007b60802a08016550f743480960896a000300570c0001a081047b0001dc80480803e7700256c807008017b30072cc80620805189004e98800407cb9000ba49c794002a083bd2f00004880e408000970800281164041014408007db0063a88572055f7c00180819c5b001f848030aaf974002a08000f101f73080be0829fab0004a48006080ab89001818801a08000590365548006064208001e05182400161d8a40001208001a3080049300e1b5001254403800147dc050001e,
  0x805123003fb4801201a0880146082ca9100014c800a0a5b88002a021444007a080085d040f3082c8080003d08000431366810054197a780014080033d24e4d080420a33ac000a290448006201bd9c002405203c0018595eec001c01bb34002cca954c003a08003b90363788024080da0500093080680812dc10014c0806001c300001008026c90514e0808c083186b0001588024305480006410f60800260800c2530a95480061778e000301016000094b7f8b8047c0912a002ac0807f5b00351881600800abd2d3c18803201db4c00760a4b38003e080335b00a36480180584a40004121b540030686f6400c00dcb3c008c080139f00424c8010136d640006030960001a087d0c00180802f0b05d434801c025ac4003e033088000660960401de08043e1040a40802a4345a40018,
  0x21064003a05f898001e3b50740030c3a11c012c0801c0900462c803208002b300a300801e3c3fdc00a608029a100097880420824433000474802ac6e5e0000c08798af000198808c8c97b000468880e4004e080150b0053b881100809e8f0001e88006080007105747c84aa0800925012088814407b9400010080cf7d000ea080309a9a40000604ad2400662995c8008c084a300058080a04f0024608066ad6664000c05b05c00064d151000e00801b65000a90803408026b300088880800800683012068801206c28c00a0080e25b001dc480120800757006a80807e0b5fd4001e080095f192c48805a36648c000e09f5f11000008801e87778c0004080427d01aea480440800059080036d02d49d001c080429700381c8054080184d000a2c801e0806caf000390805008626d7000170800c68fab8009a08099290048b48096080055108006d9003c4900f209ba573000014843c,
  0x37cac4001a080006b080026910ee61003403b98800c6080c91f0013ec800c02c904003001a3c4002a081518d00066080420a9d4c000cc512dc000e0800d2d0077a88004080010d072de08038082fd7f000590802257c93c003c12a34400d205cf100138080019901842085c6ad99d40022080022d2edfd080bc080143b0037288030080050904ea888004080863f001f50803e11944c0006080121d0d3748800a8816ac000e4b2f980076081cfbd001bb4803c0553bc0002080ae9b000170804c031c68005a46fcbc000e0ac7697000008812a06924c0020083f1910000d480400822a2f0000cc8020031d44008a080161b1c1f80807e0232f400180801273001dcc8022080123700aef0804219700400ae0808d9b00ced080260800095322b5c81c208008f50c12a0815c772d480162177854020e0aa2680098080079d00db38800a08013bb11de4c805c,
  0x1d094021801bafc009407c80c00260817279000668801208011630158a4802e080073700c8888024080531d0005a0804e0ad3e6900000c8060080025908003130079450114080003d2fe4648054080029548c9e4800e080366d02e5c88034387ed000262548ac00160800be900a0c880360b2b6c0012080018d016db8807a10654c013208086b300073080160801115266964805c081eef900188c80360800481031e4080340561a80044080025707a8908018082f7490000e080129beccc001c5b941c000c97163400c608007cd063360808c3ff7a801b0dc24b805dc0808f1d002030803a0676440032080019103bb488084080003b05b4f0801c08002ab00ae18804a08008a5005f5c80700801a050a7a8480321f4d8000400800bb9003000800c50e6c8004e080043f00383480180800c9d007524801e8c18a0000c0836679000738801402a5200006080010d0751fc80287172940018,
  0x80082710f084801604b918004a080c1e700032c8004080011505ae6480ce0800b1b04c2e0809a0215dc012222d908003401a1c0004204bb7c00361ea770003810efa0001e0429140034087bf850000848008096bee7000014800a4cfab80062b1c24400040800ad9019f2c80202f7bbc006a0800e8774b0f886ce453374001e081cb190002e0807605c274004408003e5005da4803c376934000c01a2840016080137b0037b0800808001f708004eb00a82100280806607022650800c2dd7e8004208bcafb000024802a16ab20006608006b91ffc2c802008069bb01940c8078096f1c00101d71bc008a080031dd6749080540290e80002082347f00016480b408000e5b72edc803002198c00d2193b68038a0802c93000fec80700f2a6c004e08f238004a0800115063a94800a0802627000f6080300800fef4f2180806e14549c010c,
  0x29008000a0806209002dfc803208ff985000040802408018d703306880120800e5700ac3c80180802c0f000c4c806a08016d901f9b080380801615006b608024077d5800b20800017080013d15780d004a062d2005200800f4f014e20805408000f1021d08800208005e7022ed480280800b510a385480320801b8300dc00801e080010f08001b701c5d5000a0e34900036061a3400921b1a20004e035d1c00c408011f527b4fc80360800823233010804808017b300690080020805b6701af5c80240815bb90004e48022088d4b5000030804808001cf4b07e08042080005902d384805408007bb007dac808008408d300037c803a08002a101fa40808c08000c5584a088018080f1d5000b98809603c2b400103cb61c003cc11e5c0008c352640088081b2c500093c80060e27e8029401cb6001ca2c736401ce080232900bf90805a0821553000244800c0821e2f0009bc801001c314007804311c00143dd05c0054,
  0x2b3f4c0022023010002c04c6e8001608001eb094d34801e2ea19000a408006df0026c8869c0c0fd000ee4012ec0072b21910001a0579640010083ee5b000084800e5074c000227dcff40006252db0002008001a30115d0802808012d100c120800cbdf828001e025a04004e0801933015090806e065a0400fc0280e4000c080a1e3005414802e5568d8011c04195000060861d2900026c807808014e300268480469823f80002adb154006601df6800a608000e503d02c8152760df805e6087e7670000fc80484d2fec000c9ab1bc001a0803a27007c0080540800a7b01f0a88030087b73f00002880e838c29800320801b0517a68c804e0d9b980004080436901dca0801e0801a2d05c2d48042080008908000c70956a10036080049300342c801a1d95c00072080018d65ed4480120801c2d001178807e5fd0440042,
  0x80abd700218080360800935001ebc8028140de4005c08015b50089e4801c080275308058c80d80800c2f20a96c800e0a2cf1b000008800c08ca655000050803c3343e8003608272e10000ec801e08141b900149080a001ce9000262644dc0016216228002c05c540003c0801223039808801e06307c004062a84c003e080bf8d00079082702460b000e20800ffb09291c81280c94dc02380801c27007584801e08040df0005108002080058f006874807c2f6d6c000e236dc8001e1d188c00423533080058080004908001b16236e90138080029335287880fe08026270058c4804c080018d98ed3480060800083080015b0252d9005cad54e000462f6d2400120780f000200800e8f00ef30805870d280005a080150b0ca13480b608003b30800503005421001e082ecbd00004c807809babc001e3e5ec801860511340066080043f0300a0801c01aa7800428f700c0038,
  0x5485440008080014b471dcc805a9fa4f8002e037fa4004a0800f070034488070080041922288882de03cc8c000a0806073001b78804a080089b01bc8c80040258e4001e0806e75009db080060801181019404803235f6c001ea08024dd004284815e6d7cf000cc2becb80016046524009008001cf08002330484ed0006271740001e02982c00b00959bad000014800a0960f0005401f72800b0081baaf000a2880b2080332b0009548074073304001e080010f22cd80804c0800557d0b678806e08011c300116c812a82fe18001408021e50042708070080157d052cb0801408090c50072888084080238f000680801e34981400a00807c1900045c820402c5d400de08000433672c080c604599c0066038748001407ae400012135b6c0054080b0ed00220c801e0801459005f3880244be1b00124081543f000258814408008590297608204080cc190036d8820c,
  0x80175d0132a480045c6d84024e0806a8d004298801e24ab740024080015d05305c801c9eb76400600805ed9026c94801e08018d718639080060800265010914804e0800af3036eb8800c29b71000a808020650173a0807208015f7018234816404721c030682a828026e080069d0059dc802401a0f4001408005b330e1ac8048059884001e0c15d0015c08023c505db388048080ac4500420880582131f800140a8e30008a080405d02145480902e5c7400760800061080017b02b2f1003c08006650b6508805052e7e800223f840c0018080d0bd0008c4801e9a91e800022056ac0034080247d0b34e480780800ddb07b774800c42cf9c03f605d3d802de2ee074017e08069e301089080262c3f240010a7487c000e080036d025388801c08002d77f413080a201c8e400801b88ac003a08f87d9000018802c08007e10d23a0802a09e95c0010,
  0x8490e700018c801a080b70500a1808022073e54000c7dae4c001477a59c00a808026ef000b14800493f44400068310d800204eac280016081019f0000fc8138a9c14c0054067cec002c0886b3f00013c80887d613c00360821229000fc0800c7206d8008a020b2c00aa082ebeb0005c0802a48854c02b20c7d68002808078e500328880060800137246c24802a3f0468000c08000e501bfc080782879700012080028703534c801a05daa8000a0806a69005814800608000e91f9c68803602fcdc006e01a0b000401000035c4b870807e02262c016401e1e400120800b1b3667b88034476ac001d408136f9001f0882d8407018000c0802507000a3080120801d7d005f8c801608000ad0800107070e01002a08001d3ae236480964cdb8000060d34dc009884ebfc007e07106800469d247400029378580096,
  0x80044f5eceb480080800fbb00195480660809ba10002088030a6a848006633811400a20800f31006938803001f748000a080058f003084804e080103d00508880200801a1700129880b4adf480010203577401ce08009891cbce0809408001fd0110e8803608008ef005394808008008150da96c8066080549100238080ac69a90800320800ddb001c1c8006054b78005802c2f8001e080112d0049bc8024279c240024d0fe6c003c080008307ce0c803e080138b002d8883824d9694001208055c901b7e0800e01eaac00340802c93015ef4801e216ae0018c0800709993a6880860802659004c6c82b2080138100cc688144080122b062870811e01b5c400cc08673850000e4800201da880052080177700134480066ccee800020807d39007bd48022306780001808007db003db0806e05ebf40366119c38009c01cf3000040803ff104fae8802a0800eb90169a48030,
  0x8006ad2830708034082102b0001f881be142a14007e08011a5002570835a0800c2500415c805216f8a800ae080a295000ef4800e080011b08002810ce74100280800955363390802608135cd00143c8046080008b0e995880148f1f1000468985b400305979840006080c5090006d8801a08032770006a4803a076650000c080914500421880c808033830069c880a0082969b00043880082edbd80024080023b588b508004081efc100022880ae0828c4300009c80483deef4000608004eb5d2af080782d7260002a0800a630041c4801e0815f0b000e70801408028130b3738808a2f88d40142028650029a8c9ebc00b0080088300d3b480189747f4000408029a1003924806c080119b02f904800e081cde9001790803c194c48007e0a1512f0000148034025d7c006e080008905609883f408061e10034b0801a0800ec3025bd4804608000431eb4f08050026cf0000428be5800360802cb70029ac800c,
  0x800355008e08800c129450001a3f962c001808217ed000a7c812c0800097080015d027f5d0198080b249008e1c808a0800ac1001670835408007c900d0e8805a0a29beb0000148022080240500621080b01d8670000a081f3a900021c802a08009250afbd881044000002b0be70c03a094c14000e0bf0f000223f9edc009803f8cc007c08001cd0386ac806e0803b1b00cb18803a2d132c00e40805d67006b94801e080035b01a1308018080031d018780800e08005cb0034dc807c080215f001ddc80d40a8e3c019802e3cc00a60801d5d007c68846403bf80000630573400280affd4000e01e868001608004a300e2ec80060801faf04ad30801408d47800043252600050082c6ed000800802e0805a1301118480140803091000cbc80640814ec70001a480a808003d10092ac8060081205f003fcc81d008027e302179c8144080089b00fe8c804827594400400d6fa4003c0800fd13e9f1c8002,
  0xa4c70c03a4452dac00060209200042091ce0900002c806a08000d30800199039919003008039e5010f38801e0805d310004bc801e0800d1f014d908038213500002e02574c000e080e46d000688804c080438d005910802a07d88c000808000bf1386d4801e08008dd001bd0803a080a0e5000d748090044b1400080802c2f00689c80300803f670003bc807c080146f00aac4802403693c00140ce7f40004ad1c0c0020080444b00202c80780800f175b330c8076519cc00008080010710ecd08046080006108000c719b5f5002a080062f00bcd080f00800335015510814a0ed4bc001a576238071e06ccb400122cd3a8000608002f5006444801e080092b034680801abce0e4004e4959b0001808002330b7f80803049f520002204b3cc002c084d7050000c480044c2114006204ffd8000c0822af300016080120efa4c002284a93800860ca2d350000048052,
  0x8014a101c1fc80b408338f30000bc806c080bb9d001fcc80282f360400080b4c2c000ad4b5a800060802d4d01506c8018cc16bc007817274c002a0800d55001c98805008056ff001d388054027f8000300804e0b0011e0803c1c4c7800600800b650013e880c00addb80064044ca0000e08000fb027644824a0800bc3001d10825228f89c00320820237001208804e8519bc006cac5a6c00360802635001958821c08041210003d082340803cb5023af880e2ae6864003804964c001201d2700028080062325b6c0801e12c89400181c1f940008085ea5f000154804008000294f1f7c802608017e1000a18801cb2df400002080164f0028fc8010053b14005a034b18006808114d300152880b40801231004570801c32ce68002a04d46c00300804903008a848108149c94005a115c800026082761d0004e4839098743c0010,
  0x7c993c000a42a8c00026080e39f000154805a08308ad000140800c0801f390962d8802a15b4ec0018084b7e700041c811e080299b000a6880da08123190007cc804c08118270000cc801e0802b4f011ca0803eb5372c00b80800a210015fc8038080862100166c824c080018d082edc800a065ef8001e0bd3b400200807925014b7c8064086334d00021c801e080023b02a55880c2080051700916c809a08002c501476080140808c1d002908819c08052db0021c0800209052b700004480280545640012082187d000ac8805c7c1750002e20346c00380a1f24000a08003290fedf0801808016b502c700803c027e880002581f74004819f574004e09fa8800be0805da90008ac82c408005f30169ec8068a488c405144a664c001408003fd023c3c803a08009ef007bc0804a08008a50180f48012b8b1580084080a1ad0029008006032f1400465d6768005c36b650005a,
  0xf325c00d02c89a4007208010930040f8805402a000003e08f458f000014804e0886a4100003880100825efb0004f8804408018ad033bc0801c0801d990016f880120838d490000cc80140801f99001dbc803c051c7400fa058fb002de6309dc01c0cd698c000ea68b1800240814d410007d0801e0800c9d00143c802202583000141f10180012080b25b000694808a3188f0022845418001ba721764001a01fb580054dcb530003c1d100800880803ebf0133f8800c080217300ae30803c080148d00391880a85b38a8001e0800061080007f0fe0c50066080ca5500084080240f4e78001a08000956e90bc803069c34c012002f29c003a040b90003808005c90032c0807616ead4022ed362d8005aa8ad7c001408009ad04fde480480809a25007504800c9d0444009c0800a7f03d0f48022416ef802b208003010a01ac8260,
  0x75ce4004a08008dd00bcc8801008001191613e8803608004bd00564c8062193ef8007c0800fb3006fc08224021f28020808397b10003a880e412e3a0000c0800e7d09d9c8800608027b300c8c4801e0806ceb002040800e08009890018a4801c0804e5f0003fc8020080e8190019fc800c080062300dd0c801c247974006030641400b6170cf000480803173005a20808e08100ab000144806c08016db0e2344830e08000bf0503b08078174ca0001e3476a400280800bc330a044800e40e3f8001804fbf800520ea71400366e3dd8005008b191f000058800aacbabc00380d6e04018a082069b00018080989dba7003e20805e450006b480860800ed11d73808004142428003814f7e800184d19b800300800853001ce88028080003d070ff8800287cdac00a24bd4e0001003f8400108087d58b000090801805838000925d62bc0198,
  0x800fd34a9d78802a32b8e4005a08363c50000908086032714004816fd8c0034080063d02a8ac801e0803ba50023708006841fec010e03a0380278284e48003c6984800064d42308007a4e73540058687fcc008a080009d080018d319e01000c0bc0e800d2080044909abb4800213fcc0000a080f293000dbc800608006bb01a3a08092079e940094ad1da40006932ce80158080834d000ad8803a080009d98f72480440800779006b2c8024080020b1367fc804c0a9efc002a0300d800060959b4700000c802c042cbc006008000fb011fd480e20802ea500c6008060885540003c080047f08005cf0037c9011c7fba300474083c8e90005a880a008a6d8f000018806c05b650001e090ff1b000054801408016970023a481020802ccb07edd8801608068ff0004a48044080463901d81c81f202c5f000a2abcaac0004027cb4004e080f0010018788006,
  0x1adf8004c13fe30002c01d4b8002a08030590272b480102054f400de080020b014b98803e080023b01297c804208003fb0318f880181197b800be080e7f1001974800e08005930692c08042080241902570c8018080368b05166480821eec5800180802e030036188014140ab0001208069df0007e48030041a4c00240802d7101e74c803608005cb26e178804808009a900719880e40803103000a6086000f6da000e4d718f80082080002b080004305afe500061ab0c80020080006d08005db0230c9001231285c00360d94a80010342618003608005a70a88c4803e06d7f0004617c25c005608028610186288004080019908001c900eeb1003c33f198003008008db8063e88042080033706d6a480c0081aef100030c805a0803e3300b220800c080dd150002b8806208164030001cc800a0801915074c7080aa080402b00143c8004080017f014d24807e0800277bc1a38801e0800f595a7ecc8032080006708002950bd0390070,
  0x6a07740052082961100007880c00b179800d4080109d12185080962a4a14004e037f180016080931100d1ac80180800a1f27e934803e0850111000190801e099e44003a082ad210000c0820cb613380102080678100880480345a0d14001215b4180018080189d01477880b408402290003008170080191b0167e0808839a11000b4080021d0987a88024050760009c080063d01993880200b90f8002408003378808a0805208007b51ccd3480de0804f3f0063c0829608098870033ec8010080280707ce84805c0aff340006104c90002e02f2a4000e080046303ec08802e080075701cb0c808c023c2400c4080bbb1004344814428f7c400080800df342f8e4800a058710005c1518b8006008047fb00269880220801c270060848042080032b086f10801408876fb00002880361b5b5401365fa39005fa0800161284a54804208261eb000618800c080fb2d0006c0808c,
  0x80062b099188803a081b40700009c84e608018c707a2f880bc9462400298082768300027080141a9f48001c0d83f0000803bba0001e9291a40036d5768800121f9dbc0024240f74003c08164ad000d3c802808001e7080055700c445008427c48c006217f6080036043a2c00340800eef006a148060138594025a3395b0017a08000a703bac480160800871068490808a0803bff00cf6c806c177e1c010a0a08489000010802e080061f044fac80d411cdf4019608044a50037e080ae137a3c00c0088069f00002480a810a454005c08053f50015c480180802813006c748034080277701557c803208017b90f3e80801e0802c69002d8c805e0806b2d000918800e0811239001e1c80a2680d58000c0287500460080327b002d90804408000675441388028080042d0358688018032628002c080b9d10017b080cc1532c8002a0802a1d000584804208001370246808012,
  0x810e170004d0802e256f5c003208069d300ec90802808103db0001e0800e084a3a100022c802208009c72c64008074715178009a531474007405671c00ae080073700506080700800335008ac081a608408fb00059c809c80eacc000a08140dd0014e880020fa0dc008412987400486783dc004617400000540826099000b5881b8080076d01463884f60800455003384801451637400048de48400020712b8001c080089f3a7250803008006a1007e90802a080032b61e9548060080116900a134805404ee34014a080035b0bc9a0802610bd3c00e8080073708031c800208008dd271ac0808a080ec1b000284808288f788000608029a704eb94802c083e71300007c803c4d719c009408001c9ceb1ac803c080298700954c802020912c000c69b61400240803b210235dc80121e82e800280800e750014888068089258004e0800449015f7c80281f4d0c0032,
  0x801a1100fb54802a1bc7a0001e0266bc002e9bf868006e3c59fc008e0818dc90000f0803c0800737002e68813e06ab2400fc080032b0f9024823a08008531178d0831e023f1c016208020b1001e90801a080006d09037cc03608004cf03b8f0800c5714680024485cb00046084516f00003c805006dc040034080009dbc10e480b608010e7099010806c14ae780066080567500c9448006082c807000140800c127688001e080082900be84801208000b308001bb038d390058080160902abb8802a1d856c005c4a483c00163401a00102a69d64024601c1d00036081ade3000e64804a08116ab003cd080346fb1a80014081089d00034080100bb9e000020802ed3002294802408004bd1116048036139ce800c60800581753e2480b40f6af4034008266a7000684823a0806803000a80803008002816086a0807a080543500f304802a310bb800900c98480024,
  0x8007090800727003eb10010b6bad0009608036bb06003c802415ca5c00320804bb50002f8807803e0a8001205e124049e08044510338d8801c08010934374f0805008006ad501dd080465c75ac0038080891b000c8c81f86e293c00100800b5d03759c801e08026dd0017b88024080366b01a7c080f80810d930016f0816808001b1009580806608003770e6e9c8004027ffc004208003e500c55880121801d40002080c99d006e008028081f35d000e108062a03de4000408034130567b4806608d4d9d000018802608003fd04051c80820801ddb006ac88050069a4800600801999035a68808e0e5614002a74a558001e08020fb08d3e4818cab6804037e080f9b9002c2880b60819421000824812c0800e350012bc81c030da940012d6d1c0006c08028db000858801408001190126408034081e07f000078809008001c14463b8804a092f0af000044802a073af0002a0782840096d4a1d0004e,
  0x266d00014080017b07c568806021dd08005e080e5250001ec801a0801087035a38804c0a5a20001201a79c000208004fd008f68801e08568930001c4800608018c7041d7080542cce48002208ac0c000208012bf08a20080dc08003df01795880440800c41575840801008002e700a56080900830f23000480802a08019ab0008ac803e0d0c90000655cb94002e1e6be8006e2669b40300080214f002adc8010afbabc00247692cc00321af020008a468e54014a260ab8006a08002c500dd3483dea1e6f8000e08009ef003c4c804208006a3098fc8802e69abe40036732c0000ae0800655344c4c80060c3a98004804e2280066080a7590003e4801e0800b2917c100804e5885f400660800cf705cc588006080913d0002c480140811ccf0005548042080294707e6a081020800d790a991c803a0810c3d000ca880140800bf513ccc0803008035e700b1208078,
  0x1e44e0004608016cf00438c80240800aa97f7c4c8006080026b1e0f0080320801bf7019424802a08002a5016df8800c0e5d50007611006400804b696401424ad840006e082060300029c86c40c85740012080074b00f8888006086894100006c80721ec1680024080006dcc00008006beb1140008049924000c044e0c00420803a13006a1880ac8ed43001100800a1f0c5c508012080a31f0015c48034202584000e08128390000e8801608076850060548002277528002eb6379c00140353740066083ff550001b880041319a0006807de300018080274d00a660801c080562f001e78804407aae000160800071075ef4804819266c004e3348480044432e00007896179000220808f8d00177c80c6080002f08000b50fb04102d8054d90047e0800a99064b3c804208138950001b080aa22e95c00220376080014080ad00040,
  0x800b1500573c82e4080a5fb00c1c48010080023382272c8044080771b00662c80242147b4009a0827cb5000120804478822800340801f67000db0809804f78000dc047688022204a57400b60807af90006c880484029e8003a08011c5458a2480500800e170560b4801e0801b23081aa88016041a24001e080006108bd10801a080230300772480760801bd100f15080483feb2001b00830503000240829a0816d710001d4803e08010392927f0802a0b2d6c002a080069d00dd7880420826ffb0001f480300800115080012502d1b5005a080ebd5003010802a4ec0140004080008b01c3d4807e080028d0e1ca880843109b003da0801bd900383c801e080038f0800443008181005408007e10027988030080f38f00066880189220d8002808006531959a8805a0810c87000324800608006d900697880129f7044004808041650015cc802c01eb240006080fb7d0033e0803c8023e80064080002508000e3399ae1001471dab8006c,
  0x81e1c005607e65800280d45f8001e0802f29020ea4805a08000495250a88014c0d91000401390b00018080016724fe408048378ed000184a7c00000608018e5001c5c806c0800c11001cbc8018080052f0067a4801a0ae3e80066080254f001cfc8004080045503cf0c807208337ff000300801a081d07b000f74837e19fcf0001e0800b6502264c800a0800065083e8080020803f59002134801c38eee4009001fc74000c08931c02ee0800ae59cdd7082d007c11000080810b7900248080640800d870015a8803e0fb7ec001c08026ad00e79c8096064608003c0806a4b0004e08020080ca4b000c208010093300006615ec7c005001cb5c006408045a300d794801e12b7300026104d5c002208004c1007200801a080018542db64800c20000073e296480820ddcd0003003d95000140800a310303b8808a50a70c00ba5b6e20018a,
  0x3c6238003a0d9fec005a08003470bd1b080060800ffb1d243480020800029075d00804e0a7564005e317c58004201d67c005c08001f7080041b01093d002a023818007008002830112f881940800617050d10831c08025e10088f8806c1803000006080098502756480020820f7500023080127fbf2c0054045974051c0321a40016059040000c3631f8001a134ad40058021bdc001a0803979000b308012080bbf90001e48006088cdb5000020802a080050318a7cc807008027730007ec80080818f490006f4805e0800c5f005b20801208a4de3000024800617637000722983a400aadbabe8048001db1800940802683006510804208005d51489d4802a080004f08000e91af65900c8180000bb0dbc8c05408004c7118fc080d808016e500271080220803d79000534802409720c000c0801ee3016bb480241abadc000208008bf0087a0805808119050018908032116be400c4,
  0x5fa038002a082f417000afc806409a11c006008006ad0115bc805c702ff400be0801a870047e8812023fa78002a0802231001c8c80440f9b140030202aa4000617e310003c08188290018b8801e0803be300046c80f6080181d0419b083180a7b0000c0080002b080004f073481001c080189b017aa8802a0800b3f503eec800e151bc80096c0f884001008088f30004a4807e021ed0006808210f1000a408028087789f0001b081049bc9a800ee080679101e72c80120814ab3002aa8801e6915cc011c094317d00002c801808043eb0108ac801e080cad90054c880420e6a340046784fc802902ee898000492ac300012080095f003cfc80ce082502d0001308078080025900a7608070080253d1002c0801208001bb01376480a4089c21d0000ac80d21a7d1002ec0800a85002328811c08014a10162e080047b8f5800544a3970000611bc5c002408009f5001d648032,
  0x20258004008011d10e9ad880240801b23002f70800602a86400143f8fa4001c065d3c004208045af00036080141a594800c484ec7000d250c6ac00181d53d40068024664006a1b38b801aa28f35c03e601a00800d6080036d01062c83c81cf6240118080ba07008214803c080010705337c8020021c2c00060800fa7081d888010050a4800080800bcb0050f8800c01b160000a0e73b40012063f7800660806f85005ae48036088918f00003080141fe0f80034188ee000622c6af4004809eb9c006c2246bc0036080075505dc588096032dc4001608000e508745081340805c890077a881d20f197403de0e2728003e080508300f7e48030c1cc84002a080008b08003e5028e39000c0260e0011a9ddcfc000408388cf0001bc80540809301001e0c80980348c4000a04c5a80008,
  0x48868000a0800c9d0043d4800608004bd0a5b588006031f14005a3cad580012080014b04c4f4800601bf480036b98fbc00420800a2131fc3880a464af80039020f3600046083bedf00018c8032043b50028e08033b9028f048036080008b24b54880760875d2500003c8012080cc4d0001988032080289700753480d2080856f00047080100800755b429108024059358005408013f917c4c0801208009a303201c806e0803e570497c08028080259f007a1080020817ab9000a1c80be0801f97006d508042083f71b0002948018080067f0155ac8044080265306d4cc8046021c18000c080032b00585080120c162c007801cb84003e42cb8000540800281008f08803408024d9101490800e14032c00a00800d3d015bf480300801b3b000da4802a0801c8b01bae080540800047035f2881dc7fde0002a660e9bc00f00812973000844806c080062f22d6fc803a080655f0038588020081f759000b688018,
  0xf1230006c080100f01312880620800df316f2348124081fea90017ac80302401a40056080665b001fa08058080245f00129080960a3e28f00000c800c080458f000c3c80560804a3900064080120837beb00019c80480a037bb00001480a013b29400480808215000714806c0800f533394ec801e252d08003208025b100b7d4804e03aee80066080151f0c452c80340800abd0b9874803ec35198001243a02400460644b804b2080280700104c837e0800095080009d04c119003c0802ba3004070802e080083f23b1048036080715101c398800e07571c00060800f310040008004c90138002a447774009c0800a7f00f6cc80080812faf001ab4806619b1d0006402320800180803607007158808a4521b4001419d84c002408001b7021be48016079e7800724fac3400120800427003d20802a08005290098f48006080153d0070808018d60350001209015c002436dbe4000e,
  0x460ac007e43d018001034d8c801a0057aa8014e080029305367c80306d02e400200bb65b1000004801e080166f031eb0803608040b10015348034161c640030085bfc1000264803875bc2c00c608df80000a08012b5000edc801408630f5000254804e0801f0f001ec8808e0800f5b00516c80627523f800ae08081c700331c824c023aac014a08000bf01c640804c098448046ab9ef0400220801d6301ee708006038a24000608001857e061880240a3110001e0802f45054ccc801201fa70000c08006d33b92c8804e08004930fc36c81c408d3f0700008c80280800e9b0010a4800208000490406c0803484c9a80042087c3ed00003c803216d2d0000c080069da484c8807620c9ac0014080230b01264c8082080183b0d05c0801840d6d00024080d0e700043880180800a990057488018070fc8005008016b5028ce8800a080629b00e4e4801e08131990004688054,
  0x800139019ac08018080599f009310807e88483c027608072b30024088022080215901185c804e0815fcb000168805c0802a0100ca9080e403bfd8034205965c022e080022d028a0880340800335043c8080240801c450144d88012080042507413cc05c1b36f400700800167080028300ecdd004801f0740042109578002a0a39a4001e081ac800121dd4a4002c171f1c0036080156535aef081501d13b001fc08032a7000fa880440b6350000a0800199013ca4806c080224f0052a480020800d79006c2080369b7ee4007e0804d81005b18808e080611b0006848030030ad4006e080ac5700686080dc5d91980546080cd63000294804402c40400400800883001a4c802a08070190097808006082258500111c807a080033d07018080061128f4001808003b9933c7c8010020cf400f2021ac0000408015c1000b5880ae0801139020c7c801a03c868001008008ef2ef5188002,
  0x80902300396080360802089026d6c804ad08fa0002a0801a111c3f1c8004080eb9d0018cc80500800cf1001b0481a839fe1c027e02ee28017a1a3834019e08005cb0095488094080004908004fd0aaa0100140802531000b18803c0800b2d0a636080040808dc50001f8808017ca68002808056d500b088802008015bb001208803607c3fc0040642f8400141348b401fc408ef40020183a040012a35098000a081411f003ad4801408003fd0156bc805208000299ea94880481130b8001221bcc400c00800ab5099e048240080004f044bec8584022e4c001e080008902bd80800c7a9fd800407709b8003210559c00700800871001fa4802608002590091e8800408004a309b0d0807808019cf043b6080140800d01001f7880e237275c005ad7d3c0000608010af1067348018084b0fb0000548038080309100a4d480040804681001f8c800c26b434006e0800a932a32f8806c,
  0x806b8700d2c8803c03d4500334086e9801e04639f800020801223002e94801e082eccd00014880063519940004080567501d97c800202771000122c8f04004c3b135400245043cc000e16d330002a08d7fc000c08022e5104af4804816489400222fcf70008c0800223082a3880060800b93025654803a0800761001ff8806208001b103b45c800c08038d7000a248024070b7401aa0800f4702e10080f008035ef035620821c5fee680054128840002e080a1a50040bc808a08006a30bf1f0809c048ca80006080026900950480e408004550e9d9c80020800bcb107740805808009f5043e3080e45bc548014c08049730003d0804e01c55c001e02bfe8003a43cb0c001e0800bdd7a10d8800e07b3bc001608041590037208038080001d0d70f08096080ca39001b9480f403789c00f00800d8b405fcc813e0800329023700809cd19cb80114,
  0x805abb007e1c803009ad9c001212f27801fe080007f061904813008016750be05c81ee0fe2d0001808069490004a080765f2224001808001eb068f04800608002ab00bec880122eccec00480805c4b000c6c800c01f6140138080e05300140481800826fb90001d4806e08006657836e0802409c45800040facb00018080094d0026a0804409605eb0000288102173b64020e080011b033588808610002cf005464801e08374f50001d08060115010003a0805213005cc48008100002f14ccec8036a11a000466081ae990008ac8062033bb0000c0800b9b001ec8805208003d1028a04805a0800623005700803e6697b400064cea780052080b1050006b4802a043380008c08008bd8a5398800a0802ecd00bf34804a0800dd50020c080f07eb020013c907a2800a80392b8000808042d300bab8808292c8a401b6080673701cd58800c1ebb800002038b0c008a,
  0x800779002fb88018030858001408220c30014b0804c08030910029e8800608022630091ec805a02446800080830f13000088804e7e9b54009a15bfb800680404a80064836460000c08358b1000078808402be000012080160913dc4c801e115260002608052bb001334802a1eeb000064b36e38001808006117c72088090023508000208008bf00b4dc818608015d702e6a8801c08169d30002a0802c04bf58002e0807381008bbc8006020e20000e08021fb005c24802808007096caf8c80cc0807f15017e1483200307e4007003dbb40006083c3f50002d080780800e8f003fc080ae08205c00c6080c51d0022c8822208029110c65f480e089dbb4001e09aa7800101700b8000e0b7694001c080020b30ecc4801408000bf047eb481440bbab830000048004225954000c52f5e400126c76b0003e08c4391000014821033704c0024,
  0x2c8d68003a6baa8c000c080eadf0012b4801e3cc9c0000e080141b005cd48010080586f002ab48006080013d0304f88026af214c005e0f015000600312300054080006510342880260803a4001c31f5e400020808131005c80804e08069b300056c809a04d7f000140700b800705ad06800b40800095063fc082100454e000320800119153f1c81b6374bf0023a0f7c4c004801a6d4002e0885f6f000030804213776c000e080050300a9d080240803ec903d558800a081ed970000cc80240800175d3c32c80b4080413b002b5c8134080090701ca14817e0934e0000c031818002a9377c400260849c8004c080029306b730801a020b24001008077c50021fc80500800a750079cc803a08055b10008888068080183501b72880780805e2d002f78808e68a9e400600800139088e3c803e08028f7004610860c10001eb00b6a8800c080026908a4a0804c,
  0x80467b003750802c080055d7fc11880900801b4f006a4880100819c3d0003a880260ff40400886ae0e40092086a02d000218803612b8c400180a9f0c001e3cd0000082080034719c7ac80420800c89016ed88114096b70016e080481302ced48002516af0002808010250a42208014082905d00030880600812d61001168815a0f66cc00ba9fc270006c0800de5185aa880cc7f37a003a80802afb010a1081a40800515011fe88032080d8ad0006dc803c0800d8b11073480540805dad01cc4c80ba3227f000184ade60001219f8ac001231a938000409acb0000c080444b00772880080801d3f004dc8806c08000b5080040901b671007c08001c1077b98801a0803d1f011f44804e03e8d800040832e31000240803e28f144006c42970c00a008976e500009c818803994c00640323dc0068080179b00784480ae01fc1804620800727d781548238cafe2400b6,
  0x807a1b0141a481980e213c009a4f60b0000c0800463006a38800e99a9fc000c343f3c00281000013080001f20c7cd00360b89680030448758008a33ee7400e008075a100272c81a42c782c00b201cb48006e080949f00057480160800bdd2b32608086d9b3bc005208030a9005eb0803c01c188007208000710703ec80e0069ff4014e08399cb0001f882e40273b0001c080147501fd8880020449cc006c7065ac00340800511008dfc8024080c54700059480c251dfb8005a080023b08002e302251d011e051918002a08000e54bbff480320800b3f1a824080400803d8500e340803c19fc9800c2a137ac01b408520f90001bc817a08002cf0ab1c88032092e04003008045f5015694801208003f50536008052080002fb9f76c8014181f3c034809b8fc01bad970d0002401c0c8002408009c736dc2080140877e8004e04ccdc0076,
  0xbecf8003c080132701d4c0805088ca20012a0805c7501b5dc8078080052f004b8480240803a8704776c803802ab84005a01fe5000280801163001860800c7dbf08000c0801db30116d080380800455072100800407d7d8000e54d114004284ac1800241d0510002a6d2ddc00240800c731079d4800c53488c0066081b383001d9080661b20a4000a0801c3d044af08054080f89f001878803c218eb00086081a6ef0006ac81e6081d6f9000d78800608c5851000034801023c09400369c1b6002940800f4d23e5a8848808007f73f38c8805410b1400018232270001e0800a7b01cb448010559044003c080094902eecc8024179b14001808024df003a2c805408006df6c2a5480261b37d00082d82a840008080580d00041c804608f5819000030800601bec40056bd17a800640805f9500f2d0802c0805c4d021d8882400231b800d2,
  0x8033b9003d00841807edb0020027be70006006c2b0012c06a238001008000ef0269e8803808025810382e8808e16185c0026080f17b0017c08016456e7c00a808002a5080080f006f5500120480600036080041916c2e4803008001f348d3d480304989e4000e0801b830070b880300800af10109788034080336b01c9b0807e02058c0002080066505b3108022384d440032080290301bcb88088080058f01d088810e0800257006aa480a42de30c017a20690001c809b02110000108028080078b0107a0805c364c28004e02c20c007c07fe0c00ba0883f8d000120800696b9c4005a080125f0af9e0801402c9f800040806857001110800282fb2c00c00c0ca40012c18ec8001801fa780072080017b4a6a2c801008003cb0c506480240801777174f6c803204c1a80078081429f0002088070080161503433887940800b570017b080120d1a74000a,
  0x800ad91451f4806e3bd2b000a0024db0000c05968800c6080a4c5009dbc806209e19800160800277007b0c805a080008b1a67d8800e08039ef00d6348060082a65b00044c80968ce7e000f00882e8b00014080520802881000a2c801a14f81800a2b14f5400ca0804b770049b082460810fd900035482840d9084006a26173801c208018b3001bb4800e0800557011588800402838000600be2c0005608858cd0000348058080014b0800409015e4d004e01dda8002ad44774007a1c3480011e0800fa1006c848050048724000a08000f1018e708080080082942a6108018c662200010080007f08002a1028bc1003e08001a512b6b4801e06731800a80f1328001602466c0020107d4400840baa3c001805712400ae01e358004e0348640018b745f4002e17e350005c08009f513db188048075bd800600801c2701eb188084,
  0x80010113aa5c825c080023908005a700b185001208005cf0048a8800c08004c10612c080c808018d9026fb08016a4958c006e56db18006a0800c95017a848026b61b7800540800f1724a760802808075e5000e708092056494004216d88800100800607b6965880eab922b400420c873000121797cc00420802f4d008f88808606a15402040800f5906510481e4242b8c003e195af0000459be780044031d60008a6356b40066c7208000fa0804d1b0005c4805c49711c0172c342f0005608004190450748066bc0af80076,
]

theorem S0 : RSFrame.seg 52999762000000 52999762997726 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004541451145551150451445455550450451451055451555551450410511014455451554554555551415514451411551451551415555554550515555155455555515555555555515555555455555555555555555551555555555555555415555555555555555555551555555555155554554555555555555554555555555555555555555555555555555455554555555555555555555555555555555455555555555555551555555555555555555555555555551555555555555555555555555555555555555555555551555555455555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999761991808 0x0 D0 7627 = true := by decide +kernel

theorem F : RSFrame.finOK 52999762000000 52999763000000 52999762997726 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004541451145551150451445455550450451451055451555551450410511014455451554554555551415514451411551451551415555554550515555155455555515555555555515555555455555555555555555551555555555555555415555555555555555555551555555555155554554555555555555554555555555555555555555555555555555455554555555555555555555555555555555455555555555555551555555555555555555555555555551555555555555555555555555555555555555555555551555555455555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999762 * 1000000 ≤ n → n < 52999763 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999762000000 52999761991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999762 <= b) (hhi : b < 52999763) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999762 52999763 RSData.cov b hb hlo hhi
