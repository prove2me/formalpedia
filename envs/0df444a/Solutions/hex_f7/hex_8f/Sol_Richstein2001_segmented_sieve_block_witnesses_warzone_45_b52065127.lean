-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065127
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:30:50.129897+00:00
-- url     : https://prove2.me/submissions/94be7a88-03b2-4414-99fb-74e797989d95

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065127. Every even n in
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
  0x80420500976c8048080136d007454803405fe2c001239d410005c5da118009608005a71e00ac8064081188d001b5480b008003a906615480c003acdc010e02aa5802dc35bed0002e080017b226c74808403e97c000c09cf72700000c80b408a38a10000cc8044080b73500094c80180c28f4002e0800a9303a728800caee76000380a1d375000010803c080651100044880ac080010108003d7053ca10036082038100036c800e0a1a4890000088040080271900b688801e08437db000054800c08263ff0000cc809c27f89400c808007e1abe2e4819008006ad06e24481b8d27c9c0022080e0f3000138802c02c9b0001e3a921c00220802531004710800c0801c27004c98800ed4c51c002213348800200808735004b0880220265a400380804a4100924480c4080033b00b43c802a08001151dd708801a2d91540018038ad400468e36c80012085a30b00003c802a0765601634,
  0x8030b900819c80840800841011f4c81f40841b2100013c802a3956b0010008002cf087ff08108022080003008efe0002408355a300013884740f0150007253ca0c001a0833abb0005d8802a08017a5000ab48048080107b01f3ac802aa3342000245b5bf8009008886a50000b88078577018001808009eb0049b880700800043080013d242869000208007eb01169c8010229ddc000608001af236598807263384c00860353f8015a080624b00239480a422c394003008024430963348034bb9df40084080955f00141c81b6022e6000560214f40028080035b01a94c8006080099bb2d7a880960220a4054c0800727144a74801e08042e301c9088020082c4350001e88046080114700395480085345e4004e1518e000280e0df0007a080605f018254800c086be150000a480120808095003020801e090844f000014802808000490f48e4802c019e94013608b220100003081b2,
  0x8070bb001fb080560381dc004608000677167d8808058fb6802a4080235100fb70806008055a90035108042080012504185c801e08026ef0e49308008477a60002a08024a10163b480120800ffd000ff880d208008830056bc801e032b78001008000ef30ebf8803808005cb5665a88064080420700267080440801dd7172f888136080006708001f7089695006008021c70ffe648032148c1800060800269080032901061d0052080963b004ff8801e0803b7101ce3c80080826173000154801c0808dd300876c8048068e5c000204675000c40800607006618868c0801105026990815c171f08001c08007c3895f8080180801655044130800e2fe984001608016f70024188066080025705991c802408005bf013194800e6f512800520803ff1000abc812c0800c2f9906e48024080163301fdc480bc43486c001e080074b009c20801632a83400080807967002d1c800c0631b4001601ae20005a0807e410003e4803201dc98003a,
  0x4753ec001e08000ad3a2d98804a74d6c400240805ea502399c808a22068800842f3c3000b80801a2d001c80819e09c11f100000c8126a16538005c199e40004239a6fc0048081f6b500034c80240bcaf930000048060080144d018224800403b1fc004808004430120fc80c808005931707148112080030501072880a403f3d00214080251300070880120ab18c0038080183b0d7b1c802203da1000180800c25003f60800202dbfc008a01d0a8015a0801d7d00615c8092080d7a1000fb08018035b40002a25d8fc00180800a630028c48094082ef3f00011480268a65d8008a081715f002b9482ee82b4480016080568901c32c8048218c7c009c176ea400060490f800aa337c54003a01dc70021047be90011a0844f0900045c805c1bbaf4009a2a291000b0c26fb001d4080011b02c668801208026ad015acc803a,
  0x81202b00340881da05217c012c354d44013208089b3000f7880300729180384080c9050018f0803c08001cf7bb988801a141b24006a08002a5031dd08002085843b000074800c07610c001e08002ab02b988803008001c1084ec8800677209c002427a64c005a0803139009d70800a082daf700015c800809aa32300001c80301bfae4002808002090182f480540801583002c3480aa06a2a0044a182dd4004c692d5400aa368ea00006080058f0a4df4801004d01c002a08013af06ace0808a16830c010408001a5080028d028425012c080100f00e16482bc0857b3f00012c8036352f6800080800eb7001778801c080002b27f60080026a696c00281ca25c000c1eef1c0036080c4c9000f18801e2b4514001e08003d760093080026b5954005208c0a6d000018806c0854d0006608014212550fc80ce080159704bb38803401c020000e082de1b00011c8010,
  0x4bcf801980801cf90479a8801e6845ec00cc08010a5261fd4801608001c90723d8806027ea48000c0881c5f0000908008ac22e00016080038b02436c801e163b78003c036f00009c2a4968002a7644cc001e0bdb2800d408005c90050b0801c080005908000650bbe19006246926400664c4bb8003009bb0dd000008802867e888003c021f60000c08030ef03a27880cc08016d30030f0813e08013d5048a5c83b40ec16c00e608046430006408126086adef00002c80421dfbf0005a08007c312c6a480d608000f123f8b081640800e95003548800a482fc4002064277c00100800745003e4c800605c02800261539940012116bd8004e08006c502f93c80180800c07002354802e100008babaf508014028c48001608001afa4129480320800d6937cf5880280803edb000438802608041f3002554801801bb44003408c18400567976380208,
  0x682f800018c1a670003008013910338108014061dc8001c359e50000e0692b400122787b0000408155290014e880140800821089aa0801c0858780030080052f0bb788803e083df1500011c806c080011945694c802a47e9a0017808010250a629080060800833001c44802c8ae1f4005a044f68002401b8b0013608010910121bc801809ab6c00180800067080010f81aa7d000805026c00fc080164500349c805208000c14073b880fe167b3402160809355003b3080640806aa3001a8880f6089f01d0000cc81400e51bc00221ce25800b40479d001c235247c0026080061702954080720800c410c9bfc802e08000c102a3008018080004905121080260b4b8400820800101c9d680806e18a42400d0080058f0e847c804e0960dd100001880146770c00034084b641000078802a0812e0b0004a48032080ab110033a0844428cdf800f008030b90095a88060,
  0x8008f90420188008206a680006080a0c900296c80940800283373194802a264de00030d14000001241148c002c01e00400241730a40004677004001a0801b550109008046a61c4c0044765bcc00c405df3c01b8048374009c080041b13cb1c824408001fd066594823008061b5002594805a05096000280800071025530803036b7f0017408044450003488018080246703a6988024080521f00a050800852a600006a9d9f8c000608003f5009ba0800220000110d386480460809887008490803008002f502157080260b681c002a08c4b00028080002b080006d82bcc1000e034c0c007608c3f31000018801a165d5400783c3484006a03c84000e00800277009e80823a01e28400106ffffc0636aaec80004a01bc7c001608004fd713f408078080045d0e5fb0805abe440c00140809a6100b1448018436abc0022,
  0x80008b08000b51085050030080025f1da8948018080138b001d1c80f0080472900039c80800865b7500005c829e3c52380020080398300281880401080a8020cd69ae000644de548004405b810017211eeb401bc044c940018080076d6f56dc800c08018b90a0794800e022eb0003a309b9400080808a5b00049c8012088c969000038802808002a508007eb005599005607297400180800679009fac80480800b89153fec800c08111e90041e480463de318006c08000b5080010f0235510020080187f003cb0809c4586c800220c531c002419e504018802bc3c04d80eca540012080065b006738800e6185ec004c185e44001a080100f146de080220560c4000e08a580000c31fdc8001c216b7000080800bdd03ec608054080025905b6e880b4020390034c0680e80020081e71b000b68804608023bf002ae4801809a08c0038a04bdc000a,
  0x3b1ac018a046ad0006c694b780030159378002404c0b0002c142718000c0800dc70a87008012da722400360c33b0001295cd74000c080035f9cc934804c09675c002a08034e105e6c880120834bfd0000548060080534102a41480440801fe7031a5480161c5c9000680805d470216e0806a0804ccd0019d4801801cb0c0020029a2c002a0a92a8d000008830c5c1cd004c21742ec005808008530037ec81e20800151016aa880841b2b70000a08000f12c7294801a041998004608054d1000d2c803e080374f0017208004302628004a08075f5000644800a08027170dbf90800c08b5d800546bce500006045984002a0841cf90001b0802a0807685000234800e029d2000243c65a800180800fb502d8a8802208000fb01fdf4802a0b2ef00036080150b0039b480840800829001fa4802a0800c830060a880620de4040070,
  0x6649380032080254b0209b4805e17fc88001208002ab01b33c802a1b1e00000808002cf0226f0803c082504f0000c8807c080004f08000ad438d81004a0404a40072081f4930000e8800c395590004266448c00220de018005008008f90260f8801c081e4eb0005d08012046adc004408003ad021c2c814e555a08001a08021f50f245c80fc080075789e0f48052041dd8034a08000e902d1fc82e808283790001b4829a0801369000ce0803c457048000a080009d025344803c0805da9000a2c800e0800ef904e880804613fbcc00060800ed5012f18800e29eebc0006915040007608c12400a201d1300062165fc4004e06e5f0001608001bb008acc8012080011b080015107242100260803edb00075480ac3409a4001408008bf1886fc80221d91f00078082e9bd0008a080f6081a95100021c805a0b4b40000216747c0226080385f01353080d2196cbc0524,
  0x8003470448cc81205afafc00cc0808f4b00133c80e41f6e7c00e408021e9005144800608004ff00998880882d5a78004e0989619000024802c0800151080039700cebd00160801d09006288800605b02c007208002e30580f8810a08009a902a36480660c6c0801240800089080075102baa1003c0874123000108806c0802e0104fb90807808001b10c5ca080ba080048108006d9005e2d04ce0800fd90b055080020533a4005a08019a3004d0880960844afb000104804ea220f001c60a9dee700000c80445939540018080335f004954802e027c90002a08010f303f594800208003010bc198802e037014000cc0e064001a1466f0003408163f9000e88805a1c2564001e0f46c8000e0d19e4004c267744002aa7fc7000a808004c7023a00806208122400365a815000340800de716e8588014080015d080029308c74100cc3b04c801620801b2500270486dc080158f023b8c80f6080023b03e6408054,
  0x3fcb0c00ba22bc40003c0800d0f001ee882b6080067f0042248050080169701db04803a080165501a1a8802a08008290079d4804808003f127c8f4800e046448000cbcf4d0002a69e50c0012080263b0510b8801c08005cb1db380800e080023b181bdc801226a5c0010e6387740052b6208000080800d4f08fe3080d210f234005808006df01d154803c080071f0058ec802cda6b6c01c2080a2d100063880e8085cc8f000138817c080990d00c400801c080003b1a9748809c4ac550005c12455800dc080222b03af20811c0d1f98022c12237001101201d0000c0bd068000a155fc40024080166900da3480aa56e9d80018093f28004c080a075003a20804e08000f101da3c802a080033700cd50802c08025d9001618803ac4ac4c002a0b9a90013e05ebfc00560807295000508800c0801df910dc90801208143450003bc80340801b4f03d7ac8014,
  0x1d6158016c08001390630f0806e0800ad90027d4805e08006b9098ef8801201e29400da080448300040080040800065055458800219f7fc004e04eb080006080062324760c801e08002ef0250f080341e2238003c1187d0006e080067f136ab480182258d40094aa685c00660807051006ed0805611e07c00a008002950088a48210049c44009c0801c4500ff0c86860800cb306292080420800ce35cacc4803c08000b37159948022080261500d1a0803008001610705c08032082123f00011c800608000d340e6d0804c08e828900001880307e5028007808001016ab1388032080040f008344800a08001d39735908044080bcab0002f8800c08071f5002dd080124b535c000a080010d080013d0aa11900680773c80024080242902be8080180a3115b000010804c0812efb000d9881c25cf1fc037208075bb001650819204e6e40056084c7e90002808012173df40018026d640024082688d00011c8018,
  0x11fe980084144f9000120885b4001e08021410a5330804e080032904824c80c024c15c001a08006a3003c20805231d6340036549c3000e0080151f1add10804c0800e2104066881da98784c0636076d5801040808a0b0003b0803408046c9001158801e0a1d24003e08132650002b080061c8e24004808f174000a0800cf106dec0803c080a3e1000168802a6ebdf4003856777c005408011fb06fdf48048080dcd3000944802e082c11f000a50804a1514e4008a256be8001e07b1840006586a00004208156070004ac809406b8a4002410000df09990c801a08088ed000ae8806a08024df00cabc805a09abf0007a08018770597c480165b2db00044080263f0118888016080a8c70073a4801e08002830800295005941001e1798d40008c9ca9c017e08014bd000c78815203ea740094084086d00003c8228080038b008bbc829a080926b0058c880b0,
  0xca84c00106f3c84003208044fb045ac0801c0801391002e9881020802383009b64804e080012500c43880380803e63000ce880600544480292080229d0a5ad4816a08000b308001250b0541004608129d3000564808c35c2e403ba0348f800a80387080016080024101035c803c34d724002608015f7009f68801c67ed5000180800511026400809e08000e91b53d4804c080556300e2d4801408000a30800125096aad0034080002f080006704e715005a08000d31ecfa8805a1c8b940002080b5ab0021b080100800a930204f080b408001190987488038023ab8017a08070ab008be4832a0801541006230800679605400a0adc274002a813d50001408001510f7378808225ec0c00260aed40b000008803c99e420005e080b281000504800c08006fb028d4c8054060294018808004d51c21cc8004081449d003984804208050e30016f88072080207d0114e480320810439000d00801e080878501434480600813cb50000dc8016,
  0x5f7ec400120906000018146c10005008057af015050804008009a90045908138080011501cd40831e20847c0096a01cb80108199938024c07431000200802047030530800c05b7a8005a921df4007e0808cb100efd880905b6348000604de7c006608178ed001f70802808006cd02fa60802a080041b15719480cc080f40d0001bc801a07ba4000420aa53c000c15cd640060103e2c0004084301300015c80120803b7100bec8801408009590183d080640adfe80068329318003c080013d0ae2008018081bfb90000b080480e2cc0003008005cf01166080a008033250037e081ec08002c5005d488014080069d004ba0806c5fd268006427120003f208031390008bc82f4160de40024271154002802de4c0020080008b1201648010b41b3c002a08e3c8003c0800b8d001ef0805008005f3015a90801c280ea800aa,
  0x8023dd0143c48054081098b0016ec810e2e3cb0002a0803bc30008f4803c01ca7c0026080748d0003888006210044004c05dc24001408004ff0ceb0c805808005931b4f5c802a0f319800260801bd100241c800608003730674f0801e4f31bc0016860718002a080cfcd0009548002c2a43000b808002bd080044f008be104eed33de400de041be8023a0908ff700002c80661e4e28002e8ea79c008a08009ad0cdcc88018080310300e658800c0800b7b0a6dd0800607c2540048129c84001a29bcc000340804429001068800c11fdc0000208015c5009274811808006410029ac806008841a90000b4805c080042519cb64800a08009c71b6000800808046cf001a90800a1c90bc001808000830800313040195001e2c40f0006c0801253000c7880ec080038b0c3c40803c10203800340800ed52ca06080660803209000714801ead6b38000608003fd010b848018085009500006c803c,
  0x72e3b8001e0c9fcc00b40801079001914804e080064103d308802c0800c8348124080121e59ec000c0ea7fc00120862c210000a08018178c300036049bd4002805298c0032182dd000160809fdf002f94806e08261cd0006688028803478005a0a47cc004e2338f80408022998026408058f100c15080a808000b5be1040814a08003f10040ec80c608002d70beb6080021bea0400120384f8002a0800853608b64801608b5567000048805609913c004209d4c80012294434000c0800c0b003a94802e0801d2305a4b0802008064670031f0800c5429680096080047f2a938c800424a68c0050152cbc0018080ef7100023c800a614dc00026080062b045c7c803a080002f08001c106f00100060287f40042080881f008bb0803e0384bc01020802051000910819e081f31300154484060ec628001a0800e6b003214807627e4d8005a,
  0xb9db40032729280001c086e0fb0001688026080dff30006dc800a08092ab0047e8807408008290e9f0080820801b6b0053dc80084906dc00302a934c0058080003d039da4806e65200000b8080007f08000c102679101b0080072700e8b0805a039f3c00361f1bb0000c1236a804b8080507100062880600808e7f00f8a881e40800305020400801e035c4c003e089962b0000288096698084000c0fdae40028520efc0002d2ee90000408002571466b8800c080026b097590800208e88dd00002c8042080074b0d59e880160800e1700837c804a08005cf013c788018353d080036078d240088080137b075f0c800e080462700428080a80800fa70050f08034081ac0f000678801408556990001a0800c034ec8002808000c5080010d048e5900da03d4cc024401e9b401d608020ed001d3082100806253000eb082942c7d8800b208007cd014a6c801e08167ad0000d8803208049630006ec8016,
  0x806295004c8880240815b890000e080300804e8502dec0805247ed4c00240800805244bcc81160800d2b001e58802209db70500000c8078080073716122c81ce11089800d80d63f8002c0800a490017b080b408262450000688012080d15900449c804e080064100e6c8807208006fb6ee84c806c20a4ac002e0800a750b3eb0800c080220f006c488012080139121c72c802c08005cf045194804e8f7820049c0803cdd00052880962f67b40036a75590008c080a74d001aa8802e080fee9002f1c80020858f87000178800c0811b21000100808a79a594000a01ec780038080179f000e48807827ff6801300801ec5027a98820a0808f1d0007ec81020800b8901560080aa182974004839db74005a96600800121549b4003076b04c006408338b9000294805408083d700321c801a08000df051a408210037c60016008003fd08005a7009061021e0801f7b000784804e162d58003a55c4940018,
  0x7547c00940800c9500ab9c826408048f7005e74802606c7a8009608010f303187480ba0a1bbed000008808a08000b301cdec824a5d4c20001e10560c00320800649047b00804c0332b8001e0800eed0031bc805a0801b4707a088800e0805dc700199c806674a8b0004e08030590009dc80040a989c001420aee40024080263b0027448004123b7c00920800bcf0032b0807808005f300ff2083540801d39045218819e11a934005e080022d43b5408096073b3c000208005d10030708084572798021c039d70000a0800277071cc480062c3cd00054085f687000108801a080049307958c8016081373500250881980806c050005e880180804aed0006a88074080955700ac6080220997ae500000c80500802af1003efc808e3d7be0001a0842a670000648046c8f82001400805e2d00046080ca080f2bf0003b483d2080055702b098800208071210007b480420804ac30018e0800c0800035080020b07b6390030,
  0x800233410a9084d681cfd40030080577d0009ec80280800eef43e66c802c08004a3011c6c80721139a8004c3c3ba0006808010b1015470801608019971dfde4805a76f6b00008087c76500002080040800269bfe0f880300800e3b1513c8803c08002bd11f58080300269a0009814ab9000040abfd800a408078dd000ee0802e08020c50aef54806e0800a99970f88801c09fdb00182100006115703c818c080075500962c829e08001f7028998804a0263ec00240288040012234c58001c080289700aaa080020802b3d000f5c8034080ebdf00539480249c0a2c0066085ddb500012080122234040044148c9401f8051b54027408ecec006c0800265005f4c80180800edb00126c80120800ddb006db080080801a7b01006080ac06b238000c05e7d0001a080010d0df3dc804236b46800420803a4000a96d7a0008a02c90401ee9671b000c6,
  0x80af27000198801a03f38c0024021c64007802ba0c0004080364d003bac80080c3793b000004801e080297503c278809459493000a817e980008c2c6fa8005ea38624001208141b9000348804a064844005e0fe2c800de4064c400e008003b905405c805a14fb78011e01a70c000e0a4775d000010854007aab0003c08001610800469017c69000a0801b83002e5c802008003130a312480220800b2d005e20807e080009d034044807a08006170ad330801008009551b1170805a022eb400420cf258000e29b40c000608000c508000e32425310010080118300a41080480800c9d16c500802a0f195c002c08066cd002af4807c897144009c0806fbb015f2480480800e356f228c804e143298002c0de9a000c408007db002388806e157054000c080641500cea4800c04954c004c49224c007a08001f397ec80825008045bb0137a080021e6cc40046,
  0x816a770009cc807808006a150522480120806a930002a0803808009852f8f308018024100008808008e9037e9080143831980004088f1430000c0809e080a231000514801208009ad05f3e0808e0806697005fdc807806e9c402820c81f00008a97a4000160801c55060864800826839c0066140c3801360805e69012e4c808a08002b301f42883b0080132d0a18488076081fa330004bc80500848a1f000034804e05fb900034080144d0095e8805008005f30455688010080336700c588800e0800d811880fc802e080020b00b1f0802ca319d8004e080d88f005e9c802a702488000c113350000404cf38003846ffe8001008081df00dae88050252cb8006c19aba0008e5ae04c00f02f6afc012208078d90060e0802a0807cd5001b14802a0726f800787a1ba800f40800b47007020835c27fc0800d6080010f07376481e80b45b40034790b240006,
  0x556bb400020800e210012a0800a02b0bc004a01fd980010080b6b30002e886027e5b3c0030642a9400401c2ccc001e08018b300a0f88018096588001a0806cfd007ccc80368470a800040b34600038da32f000280801ef70085e082f4099708000e01ed9c00060a205410000108024081fdad000e38801c08004a901d730801e08d19dd0000848024d9e51c0030080028746fecc8008039904001808043b50019c480180c8b1c001ebc06c00072081ee4d00007c802a0806b3900a3888100213018006c0555900032134b0c001010a85c00261d22e0005a080cf19008aa480240d04b4006408003dfa7dedc80740c16cc0198080280d08d214802e02f1a80020022ee80160080445300dc3880440803c5b000460823a080cf4d00341c83ca100000d08000a72a9e29001808028f7000588801208006bb06b12480389d028c0010,
  0x80015b023694806c08008e980afcc801e0b3fa0008a080c29f00300c80360801fe700072080900cf60000020800c6119dcb481c038415c01da080044377e038813e07281c001e022a10000c081831100010880120801da500bcac813408020ed045ecc8138081cbf70000dc8040982734002c0821eb90012ec80600800841120cec82526c98c00010339c600008080158302e3d0800a57552c0008b82cac0040081bdf7000c5480925b82680030032a58002e9f0d5c00a4084e23900007c84800826f0f00008c8004082eb790004a4808a0800dd5008dd8803c08023dd0ec4908066067c74001e0819b0b0001088024080026900d7a0803016b180005632fe04003a0890df9000120808c080089f16c8388196024ffc00900802b6d0005f4804e080006b0268e0819a0830bb30001548048080be5b00149c8006080aa71006ad08004159d08007a0d5e0c0006d7f2580052,
  0x615ac8000255043c00f60818ebd000118801828b0f80012080009d0a7e94809618633800342346c00014080033bb496b880060dee54000a0814d85000348806e08001fd7aabd4803a0800049080044f052129007a08000c118129480ae2ca0c80042080116301381c826a9d4f000082084e4310000cc8018080074f023de48030080181d0525e4804e08002dd08005510052b100aa084180900039481321eb99802ec0800883ce64c08060258480000e08037f3004244800a168330003047d3300026080330700e3cc80040c36fc00300809f770003fc801e080045d0b13008062047864013808009f7048bfc80cc1a7c940060082785900026c808e07c2a80030080975d0063d8809608005570060cc802c0b2d8400ea0804bdd0367a0820406794800101448580002089279700001c805804e8f40050084e41500008c8066030128000a0578c4001208012970a59608036,
  0x803fad01f1e080222209ec001a08002e7013e6880060c1c669000004801808059890002d4804022d22c0030080121d038d24806208009230b040880ac080006566891080800b60900016080006d02529c821e080169f011798803a082d3490004748168080e37d00083480e4d2cc0c01b212d228000c27230001a2080ca93005cdc810a08006f7474628804c3420f00024081a2a3000348808c0803991010450801e0812d9100080c80120800dd55a4d90800a080d0bd00066c80b4064c1401500800be914681480440801b6b0016c4800c0df834001c3d518c00ce0807dcb013fc080e8080010f062d9080180806d930105c0809e092f84b00001c807608032ed0088688276cc7af403243f4c8c0008d180f4001214e3d000b202ccc4003c080260f0006b4805608001cf080066500cef90058084514f00004880201a9c9800122c04740012091e10006c080023b008558803c080955d0006208004,
  0x801bd90069f4802e3ff3f0001e0815cb9001074801a08002c5080042501b521003608007378488048042080857b0001f0809029b8b0002208023c900180c80e60802195003f808174102bf8031c01da600026575114001801bcdc000a080727f00f630803808004c1003ee0801610bef4002c080092500301480400800a49001fec816803b87400cc0801c1900135c80140800b5d0110b480308278b40004080131900753c800e08017b904182880160800515017cdc80780800de503294c807a0802531019ef880123ad2ac000c08246970006bc8028080199300621c806008008e10052d480b467d0dc048e4f3f18002808001a508004b100df09001a530c140012318a40001e0db64c0010080025901338c809c252bdc03060802fb300c3608104080392f000aa8804c080065b24c480802c084acab00015880a60802c390007bc805408000e9080010702cf65000e3cce480016243f9c0014085308f0001f48012,
  0x800139076008801a04363400049c12e4001e0804307031ef080084612a0005a0801d95001dd48084080085f0ead9c80040800f5b019b24800c4f86fc0002080127900380080480809fa300c29080820800115018504800808006fb0e32348012061fa800720c7604004e0823c2d000b9880763c990c005c0804f6300047c80121e5d70004008052c30007b0803008001d30d8ed08014058438006c3a0250000c9f7268007e2ea9e4004c06692400f8091934011e0801f9700a87882f408037450255f080380800f07002260807c081ab090000d8803c0800a1fd82850802c044b18002a08011c5013d44801e08005ab0bb8c8800c69fdf000240fc71801d8072948003c080006b0b9a00803e09c37c010e144548001683f22c001a08005cb00309880785f9e48001ccf9660001a12344c00300d7234002e63b6d000c2,
  0x80e8930001c88048064338017001b278019208eff1100001c800a081adf50000c0800612b0c4003c02c0c4008608007c9062f5080120801c45029ffc808ad4181800a84d07f8009a08ab9400c6080254b08ee18800c08010f3135b1080c6a3b45c004e080015b0a447880060b0304001415a09c0004444b7c000c028cbc00c604c00800380564f8016e080028701aaa48064080074f257de4800c06daac0062080922100269880123dce64002e0ae3d8001208037490127a4802a080004f05aba080060806e7501523480687d96d40010080033768bcbc803051168c0068080027705b954805803c834006c08000897829dc810e022e9005ac16a418004802c4180020023318004e01a6ec00067393c00046082388d00033c80b664a07800640802bfd030c008014080016701b788804008039dd0471d88078,
  0x67d9c001c0800125080019908b4ad000c12e58c001e080031313476080080800ce506b35080180800c0b011a20802e0801ba70ee41c801208003975562608042080d117002cdc80e4baf69c01dc080597500d9c481e069e83c0022080184904c4b880267b3d4c0016080157f1445a0800c079818009c080020b0800409013471001459238802460a9c1c031e100008365a220800a08000c1080029501557d001e5345d0000c0831d800088c147800280801471012138808c08007db04510080824c59b4002a08066c500136880440805179001d60801c1a18e800680800dff002128801624b2a40006080064d40632080bc08008ad020e4880240aeca000a00802ff502826080560802027001f04812c01e67c014408075eb00e56c802808002b305ff0480ae0800407005328801e183d5c00a26d1c58004e02e134011405943c006c08eb24009c080018501cc5c800608027370e05c88030,
  0x87e25d00005c804c082346100036c80740773d40054080c1730002848010080060d005d54806e025bf80012642a4c001e08025b10016e8804c0e6400004a03c25401ce0def7002e01df1f001ac14e708007e08035a100981481d411375c00c4a41954002083129c00040ca11c004e1c77d800300800371174648800208005510863848030081fbaf000d34800c08d5b4500002c80789eaca4010c17297400300853cb300020480480800cf701953c802a0c2e80005a08002b3173934802a08e608003208002230118fc80466c1ea80014080136d0900a0804e0212cc001e4160a8042cd45670007008039950006f080bc149df800283251b80012084ee0b00005480140802e33002d3485921c36980072080038b04d0dc801a080006d023800801808000f114af10802a08278b900008c800408ac840024080a53b006edc8020,
  0x664f30004c4c54f8003c0a3aa0007e080959b00093c8254665fe400280804a57005424808008008cb00365c8006081af8f000260804608006b903d8cc8042080033b068010802c165cf8006c1c72a001ccc11ce80062080166d005e4c83f408000c790684c802008011a70198dc80a6134f70000e08002dd00cbbc80300346dc00f60c1b280016080075102dc6c8032082c8ed0000c880041d5e30001208125d10021cc801e08002ef0bae10806208b0173000064801c080033700c99c804a42a7e0001c0809c490017e880a208003b314c49c803011c2a40032080011508002e30136a1006c0f80a80084082f54f000a0080360800b4700223c80360aaed9500000880ca0823e8b00092483240449c400e608010e7015f8082da58155c019e080771d00b4908024081b2db000828804422a3c00028080010703f09080020824e81000a5480181002640022180f78006c18f4200002,
  0x10000138d9c3c804208020110bfdd8804802242800560802029001714807c080e8bd00054c801a082094b000110802e08002e331fc8c828405f344008851bf64007e0806e4501de20809008008bf001f808044027fb8014a5bad0403160369d800da082edff0000648096080007f01eb688016019c8c00020b3d05500000880220802cef00129c802a08002f502247080a420c54800a008007c30056e880540801c8b0388e0800c085174f000078806805e408005a9969740216081e99b00033880101468f8000608000a70488dc80020375b8000a087c65100015c80f008004811daabc80560802947007498807012928800024bf34c00281adc84003c08006c5004b0c805020a574017a0800e6b0021e882d40810df500192080240802ddf005d48801e06999c007a0ceaf80034080c065003900817008046450330a0801c0800925004038800c24e8b0003ea8b0fc0012,
  0x2026840028080020b0711548054084faa500006c80a20800b892366b8802634f4ec001e60440000240827adf0005a8802e08001df080029300858d001e0e5fe0003608025430006e480601eeb7400240802db307aae4803208169b100057880040814b850000c08056bdb7bc020acfa180000a07a61c00241c701c0006081d4130007988012086d4d50000248024043d7c003601df4000563aaf7400460800e3b014fe8809c08019db0023d0818c0521e8002c755ae000540570380006141ab401680802b7b00cdf48204080fbf30016e4841208008ef060210806e080e72f0019e480240800a7b06c3d48022080129700af98800c080091d005a90805a08064ab00327c80066bdc30003027ae300032d4cd7c000c60f2fc006608079ab0115288034082785700012080740800175012cc88004080016f545130800e7bdcdc00640800377019374812c0800493081f84809c,
  0x9471c003608001f31d09588090080041920c598800603308400ce08006070112a080240b32b800340803f65054c30802aabdc44002c99fd840022072900004408000bf01538880580813373000138817606759400a60803383005010825a087eec001e08c38e70000a080b2ac8f9c013a05382800fc2735b000f60831f13000244801c0b50bc009cbccd24007e0800355011058802a0812b69003a14801201c200002c08007ed1f70d8806c080031d00bab081920603bc0028080283d01068c80128c4018001208100f1002f1c80ae0800f53001188807227e40c002a0803aa5000780812608150b500015c8006080025700c6488014080063d4e5c0080c6b19d34000608001eb007678804208028ed00238c801c08055e70123b4807a082a6770000c8808208097cd0001a4811a0f5580000808904330000508030455d700082080016f2fe43482ea080310900152883ba,
  0x80166905467880120800419140fac803c0805a950086dc801808001eb0271d4803e040e5000420800665018b8c803a0800853004638806e08e434d00004481ea08328e10008b8820c06da500196080015103e93480060807c81000288803201b2a4004c080174100486c8104080d1710007948018080134300182c801c08026c904f82480800817d0d000104808a436b28003c3639a0000c080291105e2b8809a0fc3e40012ad3f1000260c9784003c081572d00319c809a12c3d80008081036d000508823a073d540168081836d000a34827608ee289000058804c0ccae000540814801000378803c08087a100c6008044082f34d00011880b208016c30014c48048aafeec00080803979057434805e080009d08001df01fcf9001210a6940012080071f007a708042080081500717c803608010690028808036a60adc004476c6cc0082080562302a4688078020b98013408319f100017080043d3c98002a,
  0x80074f003e5880c80841e803961097b40214ce54dc00024ffe10003c080013904edd8807008000e301c2a880060803c7100729c806c05d03c00540800065270f8480081f052c0054240c4c0042080105107ab7080840810ae90004488010503988000602ec8c005a08000b508004c1027ac901d63a2b5c007e080006b03fca08016080563901538480961069f800200833a8016e0801085013de4812a080032b08f53880660efa2400660bc1c0000c08598ed0001c8803808002938b60788012092642700002c800462d38400500859b2500005c808a0800347907748802808002ab0063d8809608011ab00cfe4807808008db003bc4828208003a100b148828a8e4174001e02b568003a080a98b000b7c800c13c17c00081de19c0028080a4ad001e3c804e080c77f0051308014031408023a1222dc006608006c5004d0881983534b800520800a990042cc801e,
  0x80003b0800241069d2100120972e400de6ca980004a080269b0121dc8022855858000c0a40100078217e600026097830f00001c801e7ad42800460805b01005c4c80aa08011470022e88124080c3e9001ef08066c968c4013e080229d0007f8805008065a10052a883040800a6f002a008368ad6e90003a01d0ac00060807cdb0029d0800655f83c004e0800f43005a18809e396ee4000a08000b501d6288072088074001a0800d3f0597e0800c0802a9700053880062304d4003c049f7c009002ba8c006c0803b7101d3bc80280800277080076d00837d00440636d4000c0800a7f02650c80300c1a8c001613335000300800059626550800e0c6e5db00000480160800c410050b880f81a57a801361174ec009e0313d0000a08033f1003174803c0805a170013ec8050080bf93000b2c80460f3e580014a9fab00028080e6e9001860804a0522bc006a,
  0x80ee73000f8480fc04bbf400d40804bdf0003c4825604be1000e656d2cc01a208018d7000cc081be08026d50095e4804e080dfb70013288006060e8400880803d3f001c7480140814db5000124809a08002c500c57081140800a9f356e3880540800065080022304f3e100200820a4f0000a0803485f30800bc08006a124af4080303bd0200004080071f677a18803808067df00eae880e808003290071e8801208024bb00db84805014ed0c00a2087afef0000508040080003d080017522dd31000608000970fac44805c191f84005a03b37800b201f4640494092a6e500003481ce03d21000469ff4bc009010000296020648060094efc004e0364680024080dd53007b6080020551a400040812d6f000144801808011a5049c2c809857e644005408005270157c4801001c3a4003608003a1122100807e063c5400200fb99c001605992800120800e8f00213c802608334330004d88064,
  0xfc870010a08005cf1484448306080d829000670816e08018430fa0dc804e266d28001006a848004208019db001e3c80c6080029500d0688020081c9750000c880460230dc0096114270002c08000492018088028024d680006080043fbc70b480681b873400100a04c4003e080319f00155080300802e97005d70800a08001cd00e6dc800c1db3740006d0f0c80066143ebc008c226424048a08007eb082c2080b40800d010f24d8801a080046319f6dc802e1197d8022e080163d029c94803e0a5c5000220a7ded300000c80320316180042a97354000608005510193e8805808027d10b92c880321aea74007e089b4e5000058804059d67800aa0800dff0041bc80220cba9000b608018a7002f14802806096c009608040b7000b28803c2d91b000080800125186340803a07ed7400800802b27098ad4804208018e50422a880be0800059632ed48018,
  0x8007db3ae36c8056029408005a0802e03004924821c7d02dc0078080080f03e5f4846608007edbf6b50808c0ba5a80040080561701594880ae70d55c0006261f3000145afdb8002e0e9f94001208abffb000048801a088184b000074802408000e31956bc80880beadc00500877f090001048036091fd00010022290006e0804807021764803a08044d702a900802c0804bad02d3c880c60b89fc00220804723001488802408006fb2751f0805c0805d3d00026880120800a811fca5c800c431374002a080039700a41883a0080703300a8d8816a08099410029b480280800577097ddc801a0b8b5000460805453008b7482e20800943001f20803c080010708001c900f769004a01b4fc004c0802b9902b0ec800608000c5025a10802c0f8e18000a59439c001408006230031348174078d34010802206400b42abc5400060802333019af0809a0808d7100066c804e0226200048,
  0x800ad9030b2c80220802335005ee080240802e2d026c58806e08012530e852c808808007cd08f0ac80c28f66a80004080079f097ce0801808013df016b3080300803ae500c210806e03c49c00b80805f4700123c817c1d1a24017808001e7080025100ab5500960fa9b00176071d1c0042080101f015a4080300ed86000a00870edd00006080de0800a490112ec815c0800d693b1e1c800614bb60000e0d594c00060804f850124b8805404d630001001d730001e08018c7000c848056bd0ad800961f633c00640d2a8c002a0800b030909008080125c00004008043f900108081f85b2c90020a085ce5700003c80ea0805abb000408819a080025704026480180cffac001e31d1c80010061de8006e05c9ec00300815a910003bc803008013272cbdfc80520e87e80012080138118764480143802340018080058f0044ec8040099e040038021acc001c,
  0x1040a80052ca2444004208009ef00168080123fe94c010808006f700351c826a08000df08002090be1b900540842ec50001508044081cce7000aa880240829965000100800458639800060800e8700b8a480380815f6700020c800408060d9020ebc8038082609900010c811408027c5002c9c804e08005577d3cc0800408301090000a8801a0e6a7c000c0800e5d503714801e0b47d000040809e81004098801a0803bb705b16c803c082de110002e4874e080540d01e960806e0711ec0126080e33b00044880cc1a9f200006027154002208073f300a3b080660810d2d002cc4808a086fd2b0000308024150948003008007c900b05880420804633011d24802c01c27c001c16f5e4003c080013703797480543619a4000e124868006608f26d70000648066080396b018fe0806c08000e301f5b880e812940800aa0c80b2900000480340805aa3001fec8012080048b09e0b880920fd5f401960441a80032,
  0xa7d84000636d170008c089f6bf0000c8827a0a9104016e08242b90002588018100004313e528802693b5940016384ae00086db5924000454f41400080802e1f02ef5480cc88ff9c006cb3e39400c40800455605ebc80561112f8006c0804c57008c80849e0ba387d00000480101607c4005008002515dc80c801c0e12ac000e09e29d5000010800c08c5dbb000038801c08007c32834a0801e080337900f78c802a1f81b0001a045c2c002a08039a7004328802e045f54011a03e7d8009e08013d50014fc800408000e503e91c80480820dc100041483f00fb40c004e0df908001e08000c5017dcc8068080a469003224808a083fca1000158801208079f30021d480040801b5900ae6c8030045bac0056081069f0028d0800c0808fe10002f880160800355033f8480081d711c00160766500002081764b00016c817808000e909fe34816208009890a85b882d8,
  0x80033b01c600801208005030041148076088c9090000908098080014b394f40822e0809bcb00019480826379e002347985580074089e45b00007080460800d79024864802a0800cb510bd508050087c723000050801e0598e4003a074a600036344de4000203e5f0000a080164f00324c802c301b34002ad3ddd0001eab6ae400825a447000180800013237540803808004ebd2181080b8080010f072d2080260802e0d000a0c801c0802b4f08b074807208107650011b880bc080064100da8084c004020000ae0801093007824802008004d500d21c806408041090385d4802c0802c2f001afc802806ae0c001a057d40001c080033709e478801a199294002a0800dfd035200800c06a19800ba09131cd00001c800c7c171c0052080486b0009a8803c9084c0008a0805957005154813a080348b01dc78814e39794402ac201dd4003832d9ec001e02bdd8002e,
  0x8015d700599080dc4002a800240802fc3000690809e0a67e40034080340f082bcc800c0800167ab97ec801a083c0b50000408006080484700230c80120a6c6b100001080ca08004090acc2c8032081f825000d1880cc080033d07930081180807eeb0124b0804814eec000185c24d0002c08003a97be4c88046080013708002b3070c5d000608017bf002fa0801ab15954000a230e38002605e25c0054d936fc02bc0802fab0119648588080134f000cfc802c02e22c002a03d7f0005a080edbb000394805e08002ab18d140801806e25000300800c6d003ed080088de2a0002a16e4640016135c6000a85f37f0000e0bdcfd300000480043ff24c00380841a61000484801c08028db003d8c801e0d98a8000c0bedd00062102604002a0807159000f08809c08001bb1dede080b40867495000028801e0277cc00120cab2800ba0802b5501076c8004080ae1300036c800e,
  0x743b90001c4423980018080007f04cd5880180801e4d02a25880900800977005e68809e0808db50002e48028080094301e924802c0803afd00063480600800e21027934801e0d8ba80016080a1fb001e84801e080950900d5908066137a0c0036080085d018e28821608f80b700002480c843cb340208080018d033c248020089bdfb00004c80104f8d8c001e080005908001070285f100080800a311ebce080ae080092b05149c800a08003fb226a7080621075fc0028080020b83ec44813a075578036006ca58003c03fbf00004080894d0024a8801e0801ac918228c801a09e3a80034084254d0004b0806e257d94005a0800d8704dbc0804e100004920e9cc80520800ce306b580807803c6900068020740002e2a0b34002a08006cd02a4b080780806b5f01b66080206ad4a000220802273131fc48126161d30016e672aec01dc08001af00a0cc80fa08170800084fdea80084,
  0x8003f5645be880502a4e8800063a9c3c00ea08001b1109d08803c020f9000120802681021d54806c080202d00179c804208008510060d0804e01b6dc00c48190cc000e08e630003c080118d0025d8800605d9dc009008007795f42d48016ce96a000ea08001bb2e9a4c8038befd24004c028d34000e0803457015b68804601c9a4006213f61800a208000e503e794801e09eac8004e93f494002a0512180054080005308002391ef3810022080089f0074dc807a0804fff0004788162080615b00030481a80813913001adc802407104c002c3b071400520803fcd004ad0801a097e98d000014801c080007f38766c801408003df00433c80180800c952705fc802808666c7000084804430e864046e0801f4900a95882100801d87007e58804c08010a31ccd4080c8369b30000a080b3930012e480320843aef0000988022080ee630053dc80122a369000180800509027a208008,
  0x143e7002ec080e0710042a88104080136d000bf081b00802bf30087108004152f2800900800557043ea88002080089b71f56c81da083f93d00025081bc080076d009778805806d5d8001e8d705c00720802441008928801e0802d9d008d3c80080804291001fc4802415005c003408003df00396c804808003fd11160c80260889cb9000050800401b9d8001808001a500f888805627131c00fa025ea800e0080016f08e498842a05892c008a0c6db00014030ed800100800dc72672b8805c276230002a0806b7500e32c800a080ca75001a58802a0801723028efc8038045a4c001808028670010e480b408006650773748028106fd4003201db480010aa4b2801440807beb00a950804208001370c7434803c08000535ff51485fa02922000440801d23069fb8800ada7dec002a0815ad50000f0804470ead8000a0807b37009144801a08012fd10cee0800601b5e40016,
  0xd5140001008000d308005ab0148210192080659300203481460809a8b0003108022080139d009a44801a08016e5026858805a32a914005a04eaf0000a08072cb00764480c23bd5380366080047f0750ec826a0397d8003a08000b307140c803c960324000608005030062a0801e4da38400181895dc000608000e31b21a8803815b8280012081fb7f00025c800c09d47c7000014801c33cb1c006e0806db1000928800a08017f516de44801e0800df30098e88036598a64009808012972f834c80180800c2f0b3dac823e0800035080003d0f33f101200375f0002c081ab010009b8808a0ec8b4012a722c70045e0a78fc00400804483000cb480082b3d9c008a080e9a10003b0800a100041b02f424803c08034010006fc8066118fc800080802a6507328880540800edb0014208058080020b0aa5508018019ec00038080143b229d90800c0218d8004c08002b300bb20801a080f37700109c801e,
  0xa79b300036080023308a47c856208004a3016200801e307cd4007408299c90000bc80162e6710001e0800f4f00ae9c804408051a3000fec805a08004fd2075788016080096b25b1ec80260805f650004c080be0800833021e64804835a1ec000e08551f500021880360228ac000a0801f0d00733880060803d03004fa4800e080f74f0053b080cc08034c90005f8804880d3f80004080065b00d1408054080c7a5000138801a08000c508005d10389bd01cc0814ec7000624803808086cf00192480820800d13011c588032ac8e8400420800f4d00131080300802cef008e708048080001f09920080760816a1b0003248014051f4401e4080e98f00129c802008001c90f54bc801208272b90001c0801c046c0800f008009050b506881680803d190080e883200d7ac80022730f5c001801a33400200815edb000154802208000471372e0c0080800329080035900991100a613742400020802e070044c080dc0800095026fe8800e08025e10034f48096,
  0x3022c0058083e4e9000084803c0803a2b000e348024388d7c000604ae38004a0815c7d001bac816003e5bc01700802a6b07620480060801a3f168508804c0801511000b408008095410007208005a7520fc4801e01e670003a08000493a9a1c802a0802605004968807e080510700a224801803a38c00ba08038cf004c08812c033d5000560b10dc001e080032902112880b82c5428002c0800c5b02d0e0802a738cc40036c8332000340800dab172c0883c80802113000a48812405d66000f29bacf400340801b051fb27c80900800a39485fc4802c3ec60c00960801855153e90802a057694000608042e30497f0802819e6000062b41b2c002208012290b4d3880840283b0007e080025900fce4802a482160009c08003d1273b8880140801bf7000f4080900801093013be08064080074f018a98800835ca2800ac0800e3501371081701ad47000f0,
  0xce2900024024a18013009406800425291940012080279b00444080680800fb34426d0804e0804cf3034e048018080258d00136c803045da2c00a808027b3000e248036080047f048d48802e0803c970003fc811a08002b30baa38830008002bd04e7c8802c51dca000b4030838000a08027770008dc80620808ad1005860802e08000491ad44481860804d29019f98817c08012b315ed808144080e63f0033e8803c0800c7700568080660807b55002fcc80760800ce3004668808a080c4f70007bc80c6246348001a04210c00060e25b8001e04d6d400046a53540008080204700e8cc802e081d50d0000a880922c39fc004e08003d1017a388088038088004208006df02c34c803802bbec01240803bb700071481340449e4007c4bd5e40078084c16b0000e480aa940538044a080221b00118c80340800a6703369c803054fb4c00bc04577c00760801c81018ca8801a,
  0x4cb6c0002082b5800841830b00030080052712ac30802a6ee2440036798430000c0800985306da88048b4da08000a01f2e400380826af1000094803c0800b2303196c80184c922c001615beb0008a0866a93000024801a08002e7007ee8801054e8080056080236b000d848174086088f000134860a528a8001220885d8f0000348060080116f04afbc803a080074b11d018805c08025ab00fe9080ba0800119b73c34800c0809a1b0047e4804608003c7080089b00508900060802d61000e0480021f0a68000a082c34700012c801808147dd00108c811c039dc40004080038b00d56c8008080002917e814802208003f50800593008d310078080021d016ce0803603d94400c83e5994007c083d91500063c802669cee000400800dfd005ee08030080274d038ac08056082a4a300020c80fa086a79f000060834840fcb0009c0803ee70170b881081ee92801641cba0000420808ed300314c8036,
  0x7b8f800160801efd0062c480380b0be4001e2977a000521000a210190a4801a0801ad5000a88808e0800a6f1989e4800208121c1000998806c15b7b0000c0802c2f0011d8803a1482b40002434b000012080024108002ef009b150048085d1ff00002c80b4234b54035e09edf210000188116092138d00002c800a080050b03c1f8801a1fd1d40036080a0bd00e3c8803cc12d1000d8082c5310001a0826e718f2c001808000830341c480a8786084000208013ff030940810c080103d0039d880060800425160ee4803e080201d0006e0801e0801f4900080c801608008ef7fec78809823b11800120800c5f08ea8c802e0808e01000798800c196d1000442b0798001e0a519c007049f14c03e002eea401de0806f830002d082a808004c140fd80800a080131912618c804e0800db7006510805a0800ad900630c801813d5d4004208099f10009188054153cc0002a08001f308008f900746500d8,
  0xc1a11c00460801cc9000c008012c5e11c022e0800acf508c80801a0a85e40012309a18005a32bf6c00788226bc000a61a19002060803b81006c34804e8c30d8002208d260500002480480802c5703765c808604c4f8006008040eb046f48800a31083c004a13bb8000d80804f49003af0822c080015bca429880980800dc9001198804c3f6ff001149edbb8000e0800d79008a4c800c080b1410001f4809008000b503469480821a0b5001c2223d040074177604003a025110001e08035d5004b24800e080332f01acf8801e219574006408079a30004d4802413524c002c67589c002e05b8a800143e4d70004008008db04dcd0800808b240005470acc801de083bb9d00005483fc080157f00249c80f00807781008e1480381c5f7c000a0807381003d808048080238f09fab0802c08016c30143f8802808000d30267a88008,
  0x934ef000181c3f800006080044f0bb314804a0801b550016608078139a3000940801f85008838803814748800480802a89001388801c085e86100009080ba17a30c00421a5c98002a04d57400320867cbb0000e080c611ed9c00580805345012d1480c209eae000b208001fd10a4b4802a08005290628f88030080332b0075a880c208009771cc864806c0800335021a3c810008144402b804be64002c08003df08004c700d48d003c081e8cb001364801808000ad60acc4804e0814225000aa0800a01f4dc001221c4f8003e080033707777c80b8457ee400e6092f8cf000010815a080a5e9009b64830c080018d00a17c801808007e123a804805608012cd086df880285203c80032080022d1b1bec804e235748000408008e9add750805c03dc2800cc08006fb0022a080180ca55000120fef74002808144c10000b48030080e8db0009cc802c0800a970015d480303e3744000c,
  0x2a61f400281b28d4000c04c4dc00180c82ec003c08010c901f47c8012080026b01f530805008002871a8390808808002f50b7f0081be35e294011e06e6b8002608091db000254800c08305400ac08002a59f41dc8066069cc00108082197d000d50839e116fcc000608002c5011c38800a07f83c00501583e4006c18764c0010b8bc5401021c2c4800327aec9c001c0800b23b4c51c80a4250294003a08001df02cee080140805ed9000db8801c031b0000320800647003944803c080092502c4ac81b00aa82401e609c1ff50000088004080ee4f000bd08020080044f0889d0804c0800347152d188078c388680002361b14002a0802527003d7080400c573000686bb28000340801edd002f2884a6085b55f0001248040408bdc00780800cfb002fc4803e08000e3047c2080821427c4002a08017b900e3b88012133cec005a,
  0x6bc1c000062042ac005a0800089156a8080082af310005e0d0554000c08003d7008ba4802c4b2aa400041de7ac00060802065062670802a080033b018f2480200824b400420ecd98000a0801d71011bbc80900801d870049a4802409c36c003c1f60d400060803263035ce8805416dfd0002a0efe5c004e080003d05748081945a67a8016608001850152ac803c325d340020039f640100080187d03390c800646a8f8003c0809f23000930801809fd20002a9faa4c002a061638005612740c0006091ca3100004080180802e3901bb30802a0a0f3c043839bb9c02e60800ae78b1700801a085f72f00016c800a0800925c3a7b8800608485510002ac809c079a7c00305749d4000e2fb1080016760f740032080098f003ba8801c08018130056708044441d5800a2080fee90023bc81207e0cd40120,
  0x80015d080017b036769017006c33802a01d2ce800f408012292038b0800608000c501971c800c080f6dd005e4480320be748004c2104500018080069dbb5d80801e082fba9000444808008005a74f3b348004083934f00006c806c08e88e300006c802408001a300f1748074042b9c001c08000fb0b95ec8030d83894007a0801307007358816e08033730019c480180801763000de480120954df900002880d208004699531d485f208006170bee3080840800a57035b68807e1beacc00120477a800140912525000020802e09887400300801241076074801a0801393049130800a087a31d00006c8024071a240030047a9c005c855e2c0006089939b000050803c08000c7014ac8804613dea40014080c9bf00035c80fa08000bf08002bd075b71017608865402e8081a2a30000d480ae08025e1002158836c0800cb3001d20810008044db000ea0801e08960d30000cc8008080585d01537c8030080144d0042f4805a080dc7b0001408040,
  0x24b2f8002a080090500459c805408005fb2f013c807208000a31907288020142378000a51c5ac00e69ffd58000c04f9100058080010f0de4e0809008013df063cc0805608002c50d6754803c0814227000adc80180ef644009a08039e500208881f8060ee8013808132b500109883b0089038008e08013490d032c801808003374eb1e4801e08c010001a080025f00a384800c086c82f0001b4806608118c9000778801c08033b90007208056d7e2c4005e04e4c800800f3728001e07e2fc001e08000b501bbc08022c9290400800fcbec001c0812bd50001a4801409e9bc00f4071b14000601ab0800081e0e68010e1e2c3c002408060850008b480900800517007ad480ba1eeda001b4c41328000e080247d0006c4801804d5fc00de0802a83000af081f6080011b10d2ec816e6dd658001a057034001002ccf4001e,
  0x5e28800040805d41006e10800208001cf080023b00a325004608001f7013f20804a0806da5000afc800a0b0b98007808092f3002958802c04f4b0004e08024bb0044d48004052a04001a0f51680012179a740004080033b0511a4803e92e4f0003c01b53800f6a501cc001e08000470464b0800c049078012c080346d000c2081e008d8c2900002081000f55200002117fc400160801949006c3080f20801777004d14801e08029a70009d0804e0c626c00700800bb70018e48032084f073000310804c0566580078080a75900a0c8802601acb4009a0805f11000eb8803e052b2c00e408008050d682c80c40800a9f0bdaa4804aa8bd2801480675480108031818011cbacef003b808003291a0f40805a0802a970023dc80500e725c002a45492800700e290800140325100078080495503ba20804208070630137cc801e099b60001c,
  0x80044500b83880080820e2b0001e880060e94640054044b0c002a3e17f0003c081093d00039880160815fd3000a2c801e16eb70001e0394d400bc080f4a3001f7c800a034e1800360805777021e7c80420802d4d002aa88030080040f0800551008a1900180800b1b0087a8811608045e300664480960800eed00505085a408022a30322c8828a08003a101040c800a01c8c000127d540400506bec3c00460801b2f0331b0801206417c00301c338c004208000c701f5d8801ac4241c006c0803e2f003d948018024e2c003008245d500017c8016081580f000de0804808023330190b0802c03230800fcb46f40000c08c7b8002a083db910003ec8012ca2cd0000c08001997189188004021f9000500800c0700ef5080c40800b6f003528803804490800520821e6f00008484f8c9bbbc0240080510b00218482be08001df30f46880021491bc001e0924080018,
  0xb306ac03980371fc00520805419007188806c0811b81001bf08014691dc8009446a46000020801625002e8480b408120d30003f4800a88f32002c69bad1c002a081e44f000740800a0884ac006e23f270004e0800aabadd3f4815a360f0000489a83f000540800eb1005b08804a080045d00614c8016144a38001832fda800080817701000d8880160839d610001ec80c80558ec01200201ec0024636734013c40695c024008010a505c634802608011d700d6c0809a08006fd4b69fc8012141c480014080e4eb00014080b4081f3cf0010b8800c0801e170313c0809c01b4280028080034727b178801e0be434013a392bb8012c084362b0000b0808e0f56dc0006080094d5ba0b880140805e9f0244a0804e08318eb0000bc804803a034027407703402a8080015d08003f500e955033a95eab8001408013c3002560804003f720000c,
  0x80036d016db880260803c0d00323c803c0cc614007208079a3000980801e0804fdb0050d480061ff018002a081003f0009a4802a081e77f000530808a62428c01aa11706800d60990cc01020808a8500025880320800fe90341fc800a08000134bf000800e08026dd00173c800a2e3530001a0810ec10001048040084195d0000e4807408012710699c4804640bac80002020f0c0006aae3b800640801b3b013e90802a080022d51ca5c802c1fd87c00100964740306080ffa900010881d436dc5000200801ab101cc70815a882b4c010ed1c7c0002c05b438001c08000250b0790806e01c48c00240800949027c5c80b8080930b00183c80320800a1f053518807608001a3080064900d9450032045e98000407e5a000da0800065038dbc800608002e3033160800408016e506d7888030044ef80008080490d0062a880420b59e4003c083c6c00ae0800c77001c90809a,
  0x80092f02b43881780800c77037038812c080f56b0001b080b0080065300311081bcae19b803b4ab1bb000a232610400580b004c00480801a8908dd4480180801a870080c480020674a8003c03e6c0006c0af1f800040800d030d00e08042080010702b89c8014080247f0009dc802208021f10044d0803208150fd002ccc800a0800e21054be880320809fa300146c800a0802a55002700806e29090c001682da7800d8296b9800260a2e1400ac09137b500003c800e0807c67000958814a71eb74042028085c000a0800607221820801e424f1400660800c8370f9388006080050b011c94801a034bc8006c08370f300008080768f0afc0386080147504f7388048080107b012038804008044830005e88038034d0800221ebea40018080545500ac74800c080047f324aa4803008032d1005f1c80da151e6800280e9e08004e080017f0fee2c81bc1a625c02ee,
  0x2ad28000c0823269000110804cd94c280020080002f0fd228803a08024b500f5f4800e0e9f38001e08000470bc62c84b608017410045a080340800e8700250880320800c0b05102c801c05c1b4001811eb0c002a02dfd800327a0bf4000608007c3012548801207aadc00460800ad9222408807e0801c19006bc48042042b5800140da6b000c6080276b02fb54800c08366670001cc80948123640024045564002c034bec003407c9d4019aa6ac9804420201840134081165900016c805e0801b830566a0804808001c915609080320804253001654801208000c108000d3031fe9003c11c5900084087a99b00008880581fa118003c7e51600092080121d00241c80dc08075eb008f4c80de402018000c080006d080058103d8f1008408000e3016ab8802608009e30b402c800c0272240012080317f03bb60801c080207d03e9b8809e08000bf0858ac8018080bb2d005ee48042,
  0x8000c5046230803008001a5c11e5080180807d5900024080620802add0784c4800a0c73f8000c080299b007bf080a8417a80000808028030022f0807e080138b04498c804c08000490c3a8c8030b69b14004208044fb003ac8801e20082c003608133690017d08054080b2d3000768803c08008dd123030802402218800020b2c64004803da3c00282af114001208000c13abba080c608001c903387c801803a974001a06e4500046094206f00000c803802257c016e56993800c0b30ff8020ab909fc010e080c8ed0004b8803a080016f27c0e4800608086d10006a880607c5198003c02e83000260fe644002e0e8068000c08000e511cb50800208000a32852ec808208baedb000018805c080017f388cd0801e080a4f30052cc8046038a480042080006109450c802a02b9b0001e257634022e6f3b2800aa0804897005d5c82b60800277011a188038,
  0x37dd9c001e086e55d0000a8801a023564008a08019ed000a6080340804ac50007f8804a091024500004c801c08021a10d15448024080092500adf48078203e5c000c6a47e4003e0802f6f00076080700d410000380808a7900235080280e0c4000a401c2880006ad7e9c005e08002a1689e508284084369100017880700804c2d002e6883900802ba5025db8806c55b63000020800883b1e4ec800c080a8c100c104800a08000ef1e462080380808bf70093d080462c2dc400860607b800100800107080032902eba9000208010c905222c801e080c37f000328804e0800dd505558c8034a7421c00620800061080079f037ff100180800577048d408004095b75300001880c002cbc8004a080005317c7dc803a41aab0005a036edc0110c28784006a080023b00e9e880865c963c00cc044dac01da08044c9014110803002db90009008387bf000770816e066f4403ba0197600088,
  0x1a26c001008028df0010148044205a5400780800265008e34804e2d77b0013e08090c1000d1c813608c0e80020080655f00dfe8801e08380ab000514803a08010c9015d0880541440f003b608be4e1000034800c08014cb04dffc802802e1f4000608000619109b08014080076d01a88880a0080276d0091c88018080074504ab08806c080f75100012080420800337013b8480380c0efc00220820509000588801e0809e510015fc80ea08045f70003788014080768b0001f0802a31c51c003c08061130007f4804609098e5000048801808015970024a8813808009553a8018802a081b0dd00096c806c08029ab00146480541ca7cc023a0800b93189450801a039c74003c08000c72fbbec808208000b52ae7c0805cd8995800e8080146b087b5884b808114dd000178805852bc780014084357d0004108030057eb0000c0800b3f0e2fb8800a4a62440026021178003c080aa150006a081140803bf500d5f8800a,
  0x76bbc004c08018670afa9480140800e1d3ddc8c801202b05800ba085990b0001648028080101f0019d481be090a18005808003b303f168807408078350020508034025968001408000e96ffa408066cb8834008204f5f0012008199bb00069080c8080074582546080f40800fb5006cd8806802b3a800ea08010930b240c81660800dcd007c38816808002590075a88008068978018a080011506efac803801ea4c00480800277080044f0157fd01800807525000be4807c0375fc001a29cff8002808006fb4cfd288018045a6800380803325013b8880120800259069a9c800c08005db06c1048040083356b0000cc818c0806bbf00d38c813e0801ad70f32588020080a3870002c8802227cf84004808005812583fc804e080051b0570d8808c4a7ca0007208071c9003af480de01a000008a4eed7c000a080b3810002888042080e9950001bc8032267bb0012cb28b180226080091d0022a48014,
  0x8001df03bb10804608004936bc85c802653531803780808b0d0096e8801e16433c00e808005091d07cc80301c84ec00a26f0d38004a01c5a40046080e453000b58802c08002930132a0807c05c0b8009e0b9794030a080535d0133c88188080179b0c2c18805e08052eb000aec80182d1d640024080024100b8148062080cbe90005b0801e5e2a84001c89af6c00020813153000868807808002dd512588805a620a74000a081bd990007e0800608003a101119c800c01c854003016eec4007207ec18030008000538ff778805008059e900de58800c0352400010080050b003d20801405f4580006125d34004e080207d000e508060d638b0004c080078b0f1ff8801a0801a351c4c7480820cc24003180807861009f9083a4080a18d005b88802804d688000816f868003a08000a7080019102e3ed001802b2fc000837b92c0076077538009e,
  0x81618f0007b4801c17613c004a08010bb00fe78800a08057e5002c94809c63351c003017eefc003821239c00e2081d285000f7882ba08006834fd5c480108dfd8c000e01d738006607d6cc000c080ae230046c4804c0804e3d017fc4802401c1dc000e038b2800460860a1b000054805008366350000f48082080026b0c17888050862dc800221e47c4013ed70028049e08000e908002510315e5000607b870000e7f969c00120250d0005e07404c009e08fc980030080c547000cf8807808032f30284388168027e9802640802737009350801c145fc8003625698c006008022e5012084800e080028d00c4d080280822483000a808018083ca57000450800e0b75ec000604a288003c1095b000220800aab1c4b2c8006027ae000b08ecd0000d20800a3900313c801c0488ac0030138ef400188dc8340062,
  0x800fef0080e480d208012cd009de8800408034f1001350800808009230378208046080013705256c801e7e32b8007808009a90afb18805008f0da500002880dc66ea900008080dd5f00494080ca0c6ffc00186a940400141dbbd4004c080069d03cc6c80c004f1ac003e080002b284b40803a08324a90000548042080006708000d37c8c79003208051cb0003948282080052f010720804e06711400180298b4002e02de28006608006cd5a8c6480540801ea1003e04816e173fb8007a3f4da4024c03d414008e080132d0231c08128030bf000180e99c0001008008055587208036c1646400060451f8000c3349b0000208b97c00dc18fc240084080063d0236dc801208044d700e2f880421940dc0066ab11e8002608002515508148028024294002408026530085a480300805189027ad480080802c77003b748316083319f000258800e712e2c015c,
  0x29e78002203c0e400240800101063f9c80120800287017da880500891a83000038800c08000ef0341c080160800fa100d0bc802a0800755017dc080360800cbb001434830808738cd00011c80461a0b3802060800df31d76f480063672a000160801f67002544805a08009895f5140808008091bb0002c080be722f1c0252080188f00b82081be19615c0018514de4003c080269b0267a4800a0981733000018803e080034722925c8046080085d4f72e080380800e0906b210802a08006fd3ae85c801e0800043068c2080060898cc50000448064080028d1636bc803e157cf000160b2cec00d2080009d080033d07bb4100126349bc00729adec80044d476d0013c17236801dc45be00013208006498216e4806c0c385930000048034085c10b00003c809e0399200042db28940012441a5801ea08005110287dc82a8080f38f0001dc8028026ae400240c495c003c080207d000d8c8014,
  0x798f8002e57d29c049e080156b1858808036087acb1000024802608010a3339b78805a08092e70106ac8006082e663000298802408021590424408076080254f051ec4800808002f56954ec80660801f99008008800a0805bfd0031d4803c0a17b4000c08b049500005480f810385c003406869400603a0fd4000e066820031c0801e4d0080e8801e08ba1a500003c80180801f01010584800e08003715bf960802a08001a51205fc803a08067c1005a4880380b0eaef000008802808006d30f8988802c08002bd8ab980803c0803383000dd88006080cec90055c480600828c250009ec801e06590000040802b4f001f08803c0800a1f10c08080540814513001578804241604c00c669c528030e05595402680800805013d1c80020b0c24100000880886c1188000e730c6400060ca5200004075678002a081824d0025ec80560801139004ee881da038614001884f2cc01f808125d700019c804e,
  0x800287097c908084080050b01bb9880b208026f500ad7c81a0081e5b700009480120820e19000440806a44d80400060827deb000420808615fdcc002208391c100051080080b1080006c0f37d8013c08000e30b65b0803808115cf0008c0803476e498002a080042d022bfc802c02855c00240817945001a8c800a5aae90013208006fd016a948002080275f025b588064105c6000ce21c97c000c22a9d400c602cae00088c41af00038080228701c66084c608001fd007c5c80b409504c700000c804e080b1f1003570800c08003d10173288032116f9c0076080025f20b63880080804205000a5880d82f6e48003a544a94000c0a7bec00442e9214016e0800d810029a880e810000139b7a08812c08003b301a310800887d58000cc0ccd4800302fe2e8003653f594000608007733f6010801c0803db502fe98809608009550acb9c800e08014b7111550803c,
  0x80aa59005778800c05784000420802e85019a64801e080098f009d808030080aea7006060800e847184007008014210383ac807e08003a12554688012080189b0144cc8066080022d01105880120807027002d54800608039af02c3b8802408066cd003fc080140800dfd2d1fb88012b7b2c40004552e4c002a9c0468006c08051a7014040800c080d013000e58803c080006124c6308060066f30003c0800d210025f88002078a7c003c08888d700002c801e0882727000040802e7fbeac001e0803fcd01f878809c08001bb02b59080180540c000c075bac0002ad65294002009532a1000034802e08053990004b080300cb5500054080134f0f841880c6080e4170004ec80f209e3d800463461ac00fc01f7640042180000708000d33e3191014001cb10004e0803a870118848006081578700281880240800a8b41a320800c08077cf00356880100801b91052488800c2fd69001c22551d4027e,
  0x811939003d44803c08051230004a48024080415902970c8078080cab50044ac8032083ef6f00028080e410000c10fbc08805e2c03f4006e08005ab05e460802408577550000988016301344001e080008b952b3080a8080112d2cb7a08362080066500304c80ae0843117000100804c0804c0d010fc880180802a01015eb8804a0c5404f0000048076084fb4f000078802615918400d22d207800ac08009777363b0821c0800a49011aa8801e03620400300800f4d006fb4807e0851913000060801808000c508008590122110068080235100326080060800e2f004364800c080398b040984801e0805a3b00064080048a41b80018080fee9005b088054180de0000c0802afb0064f88024080002906db00802608008f9003004807c0801ddb125ea480e6080394d000f10816e080023302f2fc843e0802383000d5880644a5950006ea410c401fe1188c800040803541001890800616b74400500801dd700b764801e0855fb5000038800a3aba8c004e,
  0x80023b2b2fdc80180801b3b00082c8030080356500ccf4808412405400120f3e48011a29c72c03ac6e523c038aa961b8000e08006c5012c7480305a1a44001208026b3002828800a0800dd53b4084801408090530006f48036122b700030c9f8500012080a32b009164800c3aadbc00963ddf7800102480e8001e08036af0023ac801ac430e8005e01ee94006608030df000c3080ea08ccdc00c2080729b0022e880346033300096ccc23400540800df3018e4c802c07a714001e0384e8000acd98fc00d40802f1100a74480de28d5f004ce080160f001ebc82802d699c00f808000c1080010f03b09d006605a188001c0459c0003cafa988003c5b79d000080737c0001e080089f0040dc809a176f7000020cb4fe5000004800401b54c0006693708002c08006490216a0804608003d70609248060,
  0x819c8700070881860800a8502e0a4824808001610e1464800aa6bbb8004e0800b0301d19c80a868b62c016a7f8bd802b240e314001e08001990800293013a7900420231340006081b0d7000448800422194000240804db10023e8800601c6ec005a33367800540743700072080161b20ed7c80a208000592c82d880320801ec100805c800c080223102724480420801a9300788880481d95e804e0032968007c080051103de60801208021fb020544801801aa6c0078080a1a5000bc4821007e8ac01e80803f7900134c805206040800080801003006f68804808000351c77288046080626501de74800608024d9018a508032080c9530002cc803c03598c000a0801763028c20807e0806475000714800608000fba2a2d8801408008bf02cbf0804608031c3011e2c804a080130d0f3d30802e0255e400362c2308006e080058118fe54801c2d6fb400140256cc002a0805f9500a8c88042,
  0x2263c00480f827c003a0800095022dd082c00800a850cc05080be08444400140800bcb001ce4801014634c000c080061f3291e4807a0801edd1732a08018080dfd5000110807217c7ac003a0802485003e588026081708f001dfc8112054438003e0675c4003c080457700889c8012678190004c08088a500b598811c03e74001aa0802947054a0484080801c2d011f6c800413b324000808006cd0475fc802806aadc001e080afcf0035288002080f68900110c804601b3a800c208028510115b480281388340024052cd400320800283008c3881301ad2e8001413942000100800cb505520080262170ac0082464af000ec08014e70012c8803c4a2be000540297c800300800761137e2880ac080001d0840008056080bf5f000164801e0800ce36b32288066080f23300260c8004080032b67ff1480740800b7b0014b48016aff53000600800dc70165908084,
  0x8011470033f4826a081008d0002008060080b0050001c080900801615017f6080ca0800b9b07f4f480680cfba400fa0800509005dd8800608037c9000bf480a2081aa4d0001f88020081cec70000f8806c1c292000060c2c840034080bfd500065481c41d10bc0138088081f00007c8082080e6f30035d0803c080132d02b1e88054080002f05097081080c1740036eb6554400660dfa680154aa9850006e0878691000124803a08001510221a080083dcd5000040801d4b00c0d8808c0844c350004f0800c08002390b0b7881629a24f4003c08025cd003d84808898b34400180800065027594804282c99800aeb5398c001a08002e328ebf88060080004f0800097769b9900660ff9d40024091b44001604990800a20800137124e9c826a08000c707f53082ac1535280102080062b002de480320800359845870800a080098597bb4c8050085aabb00019c807870b3ec001e0801f850044f0804e,
  0x1109500016ad74ec0032080742d000280814260d37402284df5a400260802e97037a60804279bee4001e08004450a61208034080501b0003488026a21d9c002ea8ed9000e0080357d0005b08088080010d080026501614102c04cfac0001eacbf1c02040802e7901da9480a6080008308000e32872b1001401998800180800a1f0077a8801c09f4e00026080085f0bb4cc8018085436d00004480d60229c8000e080551b000aac803a080032902e7e880b4618f00000e03952400be041ec8013e0804ea1024f9c80aa801c3800e821025800260800425826a2481240801ec50007ec80e008235cf0000ac80de0800b1108f4f8832208000a31bdb848012080155f001ef0803c9d20d800ae08052c901b654800e082e06f000560802e04116c002c0804d2900416c800c41c8dc003c02c204001e24c3e000b208004ff47711480540801cb50058bc801e4c0f980062,
  0x807f310008c0808e1c5384001208040f90007808014080011b06c81880640800be90013b080aa0b94ec06760802e0d0157508222092a86500003c80780bd7a400120800c5b008898801e0806c910078848024067fbc004e080568d022f08801408003470056f0802e03b244002c1f5d84007608008dd0d485080300810d9300021080660801d7d003534800808000fb01d66c80060809751000868802408001df098080805408004d5015ea8801e0597ac0012037f48003c0800745004700804e17adcc00840367ac002e4eff00001a02e51c001e082e95b00007080d20802bf90035448144080c34900117482a43f8c04009e08002590adae0821008001c100b2c08244336af801887c38e8004c32535000420800133078bac800e62cef0000a025d7c0018080035f080041b016435002a0800e4b01a9b8801a080074b0026848030031d84001090e844002405aa140026,
  0x8088eb0016b4800c0800a3d0041bc820408000c503daa4800c05e39c00a8057d3c000a08067e5000960802a0801d3910c314812c15e274006e02ee3800700889d2b00010880ea047d3c002009566dd00001480040802627002cf4801a0801f4b010928802a0805e9f001354801e59de98000c18e3800030632c60001690b3c4001e08002f90098e8815008000e302938883cc043c80033003f4e000020800c3101b0bc800c08bb25900002c802e080025f008538800217735c0004179de400389a081c0096080019100a00080360818ad900091480e204a5b000b4080010d15b9b8800c08148d50007b080020800f9510d42c803005b664006008005d508a61c80060801459014620803c06479800300800167010c78805208006a111fb8c80da080006d08000b50503b1000c0803277000bf8804231dbac000c089a7350000748016081a25b0001b0800e2c67c400de6191a8003c,
  0x806b23002a848012bd25e0002a1f4c4c008a080654d000348801234e6fc000c0ac38c00480d9584006c080015108006c5018ead0072047cd00018082fa11000300805408d9f55000018800802e65800e821028800600804d2f0004c88066080012503a85480d4081c73900022c82380800f7f0881948296080050b0c9398800a0dddb4001e1386a8002a21f45c00140800d1f004804802408013270206fc80cab0670000300800edb0014a080300800107018e4080ea08033f10016a4804409412dd000014813608003016879788030080021d04aa18801808038ff0023b8804408017e9039b208018080510d000470801ed570c4001e08002c528bd588090080051b0cb668804208013c31bc464803a0801279025fe0800208001cd08005d100cc8d0054085d9590001ac82b6131fe800060806e89016704800608013f90062d080500800641c7ceb0803c0802519001a3880dc658860046824b6d0008a03c21c0020,
  0xe312c00e4080148d001b6480426273b0004001b870005c0583e8021608050350064fc80f6083e0e3000620801008000e3080010d04308100182a249000060808c8900281480a408031c30006ac805808004ff00600c802a0d17480042c433bc00180c28a400da080150b2576b0801e080013301109c807e1b015801d2083d52300018c806c08000fb0b190c80080800ffb0010f4815408d57c00c01a814c006e0804fa9039b78802a08193df0002a48006319228007c0801da500813080380810dd10019008450c123a000c60803b03004f3c803436d6bc005415663c0090bf97fc000c08033eb000f6c80c20d42b801260805afb009fa48006137110003408002ab014b68802c0f3e9000b40800371024ed88018287e48002208011a1013c5c804803b76c0018d6aa0c006695107800300cd548000e080033508003b301256d000a08202c70001c8805a,
  0x800d2b10f8a8809c080075502c76080562d1dd400040f255c003e42f6d002a6080033b080046900c4dd0016080c3470053e88014080010704d7108022080100300ba6c800e094d28900001080102e2ff000540802dc701618880b6081ba0f00017c84e616583002100ef690000a35349c000c01f884003223e3c0005e080048b00b6c480144dc5f4005e080014b080023b072de100200804c1b000860805e20568c002a0800923a2a170802c254678001c08001d302ed408038128330000a080010108003e504c255004208d8d7300001880081c8cf80070080098900ca38806c1b84300156ae1314008c02456c00060800709058660800c04b6980046080b755006e4c80488325b4011c0802f5100cc2c8024041d4c013e1ffb50014a8c318c00880800859209844809c0802b4b02501480860804a8100105881540801a4d0044a0800608030710090e480360800a4903c5588056,
  0x806f9d0002c480389cfb5c0016080060d0575d080de081e4250004d4804e882d68006608030290150e480502be3d4003403ddac0008080115f0b254c808408193b5000f4c801c08086170005c480980797b400180802a4f003514804c0806d3100197480320b32880024aeba50012c023d98011202d27c0132043cb0055e07f14c00722882700020aab130001e08001c9088e64803c080065b02434c801808076330002cc801c08059f5007254801208005e7268d10805c068f980012080064908006df002a1d008a092c707000040802a0803d03006a7c801c086a61b000174800c08001f37749e4800e0810007002000804c08008bd02a9188008082155d0012f880782b2f9800420801c190018d4805408040df00119c804807259c001e080047f1b76f0800c080100f055b28803c080427301d8a080a80833b00030080184d000e908016080098f21b394800c63c2640006080552b026b208144,
  0x3923f00084020608005a645bbc0054086e18500009480dc0806157024654803e080169f002558802207374c0026022708003a080022d018114802607ddf80024083df73000160804c08386c5000168803e0800065080013d0834f500be080279b0014d081ec1c1a7800b4080018d32c19080ba0c8d8400020803f37004bf8810c04ce000068080097740b71080120801b230e88a480480e5504018a080d655000be881040800f5306ab20814e06d74c0182074140003c0800ac1001a48802208004b10070a48020080028300b79480300803c6b00146c8076080159713e9a8805a08002770d587c808091b2440046199e78000e0cda9c00a009cfbf500000c800808e79c003008002cf01423c80a208009250d8f68815c14b5b00016080038f0293c4802a0800185080033d016951003802b780001e0809401000a84805208000ef0800137436f21005a05346c003c08001df010824801e087c0ff0001688066,
  0x834c1b0001f480184c8244000a08152c90007b0801a14a424002a42f238002e0825d030000fc802abb2c18009e06de4c002808911410000e4802a0802dc5000ac88002080175d002e84804c0981cc003e080096b524900805808a510002408001b108002dd0412c9010e0806cc70002c481be08004eb00ca30857c0800a4902034880ba080227f068204804e1315b80010063be80006080002b080002f324dbd00360206100080080032b00661080de052964007e02a058004e0b35f4005e08028d9002f40800c08006170039d8804e16034400506381940064080850900107480020f3e2000283ad5b00006084891f00003c80021dcb40001606357c0012080220305b29080241dde58004201c71c0044067334003c08059e300377c8364080047f045bdc8066087728500003081168c7e2c0028080059f03d194835a1ee160001830bfd00050,
  0x6661c003a08000bf02ccb88054081c4b3000180800e086d04002408058a9000ca4802e08000353d02c080ea09aa6a700000c805408001bb0251c4802404809c00081cb26c00120802ab9002378805e1af84400561ef320005a080014b015cd4805e08081890122d0805608166af000104815c08028ed000f1c84380bdacfb000004829816c944003c0800d870130d4805a08034c9010440800c080005924fd688032268a5c001008004e100fe4c806e08000e515524880220a80b4002c08f63c000601d0e00040081484f000a208042080018d02652c8018b479ec00480800043080034708d325006822ed6c0012477a280034080013d080032b013c81010266ae9c008c08001eb0073c4804c0850111000144802a0800a6f4fc6088032072574006608012af035d88828245102404900800f43284d248092080003d04ac00805208005650057e4802a0800265021648803008009d9163b1880200b4038017a,
  0x81ad4f0010f880240885900030a530f00066041c94000808141290000bc802a02ba20006c10cee8007e7560bc002403091c0028483a1400780eadbc009622c6f800f001e7080134387470001e0802a7300df9c8028080011b080062301374d01a40a74bb900000c843e2ce08001320d3824003009c4ec000c08037f701da24802008000ad080044304ac9d000c7565b40004080bde300033c801a021c70004e0826eaf0000948030044b2400540217cc004c0802af10185c4802608520e5000058806a779f940014080b21f00037c8042310bc8003c0a88900034096d44100001880200803a51051538803c0801ad5004db0807802b580020e09164cd00003c852a08175910012b0801e144c64004e08014e3363238808a080856301217c806607dde8000c04f840003408000b32f761880180356b8005a19194c002c,
  0x356cec00ca0804799001ad081040800a7f008cf880300ff99800b2080ae2b0001a481c40805cdd0004dc8024bcf9ec004655ff0800f0080001f08001756922c90002081260500053c807cacaf4c0356ac3de00042184bac00640809bcb0062f4801408010930016cc8018080aaef006334808e080009d0302a0802a1764e4009608001a319b06080120801a4d0070448008080164f006b0c800a038f28001a7f3da4000608131a1000668801611e5840008080370100733c800408011fb00a9d4801a080440b004a6080960803c5b0004c480e408066b500ab64809c0806a7501987483e2774a50006e091d1400a60800a610cdb78800e026134002888698c002a080152b01bcd880621f275400780e7fec0040080049381ceac8006080468d007ba8802a0802851008034800201c2b000c4080006502a048802a0801a17001194805008012bf027ed4800a080166d0032a0804e04c5b40006,
  0x80181d08c2908004080044900b32880480804b0701ec788090080e1cb000678805c45f740001e0802f7505b7848004080074543d1fc81700800c5b002fa480120801367039c38801e08040b705ae9c80040800abd04d22c800e080159b04eb788078028d68003408c6400072080d71100014480140bb8ac003a6972c0001a08058a3004c0c80c0089520d00008c80ee04d5b00020080c2ff00019080726f1a2c014a0805617007b288046080741b00207c85900802a010c15c48010080191b0025d4800e080085115de10805a0cc230b000004813608026ad0a3b908084360b28003cd4a7b0003c08000f14210f8800c6f5760001403b4c80094080112d004650801808003e5037f2080ae0800b3f0652bc802008007570db59c80824ac04000020804b6500b96c8096042110003a080c005005064810e0801f5113bf008026088dd6900001c800408005f308a27c80029ef2480012080169300578c800a19923000e6,
  0x800a9f0312b4806632e6f800560a0470f00001483ea0a7574d000008800608003fd05156c802e0800be90042c0804e1329fc007806915c00062f563800720bf3ac00300801979008214803608008e10023b8801e080067f1483d48018080031d24a41c800c0800a67001eb4801e080006708000bf1722a90036080089b0023ac80862189c0000c0801d7d02910882ca69893c01f802d82c0036077fa8001003e868000c0800347035e80800e08000a705818c805e930d3800560801f91005a0480a60819ff70000f0800e0231ec0022024690000608012d10e8674803015d2b4003808001c912173c80281014fc0066080259f013d58805a087dc2700012c801e753528000c57fe1000840809c2300e9b8800807ca68007e08001a56367b480d22035880118080504500058881380258780192b3952c03c0029ba4001a01cf6000340800b8d03b5388044,
  0x85a08f0000e8803602e5bc01ec98a47c0022040e90002c080c803006f588090367708000c036b2002ac080ace7001e68805a5a4b7c000a08000430800071281ac10036080035b009c8480ce15435800640801f6717e410801e1f4f1c00060800f5b0032e880420ec43c00020959629000020802a04843c00220806b5f0089888054ab852001f206aaf4019e05a5400236b730a4001e1e9e9800400800125256de8801a1d554c003a02fd30003e080529300c2ec80827e90f00018b40840004e08013d500d98c802a01ca10003c0800b930d7da8800e3181dc000608009e35a35f0802e0801387005a3c803e7844c802dc1596a000941725d8005608904f1000034805208093dd0066a8800e0458b4005e0d2e70002a08000ad3c3f84802608000d30445d08024039ab8001808080db000ab880060810001000344801c,
  0x3da044006c7559cc003a080006b02775080740800b6f529ca8807e080015102fbac80fc081f640282080445304559080101036500018080003508001072a540100180801af300423080420801c990bddec803c0aeda400c60d1d18001202bdf40008069a0400d808025ab00101c80e208002bd0493e0823c03b61801200800c958a239880040800bfb06c1e0800e099f32b00001c8010080028308b8248078ce7b34004a1f8ee0000a024cb400ea0826777000228800c022aa00026080059f00d41480100803d3701d61c803661b8e8006e6cf59c00e4059d4403dc05e02c0020080148d00350c8004400aac002601e87800420800d8b008d1c808219e030000c593b98007807c038000808046250099c8802e08277930001d480380b2304001608001a501a340c08008009eb003d408180037f40013008006f71b91e0806e08006fb0690c48006,
  0x881007000108803008006a30234d8806c08007cd0bdff0800c08018eb00b838808c080060d04cea0805e0800b9b1d7f24811c080147502d56c800c01a194002a08009771b4480802408003590084b88034065e5004a4080648d0002e8802c0804d2f000470803008115190032f08004080dcd3000318800e0800d1f0c43b48016080151f255a8080e01e4f4000760803437061eb481c204c410014a226fd400920c89680060af0e6800040ff450007439c8d80012058184000601a408006a080138b149214815c0800c610162848008027b3c00ac0803325004ee48032080020b07f2a0801e0801e710048d48012075d0000300805b190273e080780802f29000610800448be68007e080004f0f44f4800e3f7930009c085a77300006880460805999029b5c81040803a1f01458480d608004cf01f0c8807456c5f00022080832101013480084bf01400a80806ef900214c80ca080018dba3678803e,
  0x2742e40060d8198c000ea650a0002a07b5740012080008b031e8880dc02a69000c8532a60002a080031d1538cc804260f478001e08027370009c481080813b6b000a9c805a080201d14eb588510080155f007dc8823e08003df0112a481223f3008002e0b3c04001e08646d30000f0803c02f508000c080020918bac0805603436c002e1373b800180830bc50000d8800e0c8abc004e4e0a700004080782b01aad880ce0820c1b00008c80820800dfd44cd48803208184450010048012bb46e00010080008b25a100807808127150034b0804a0806db70016cc8052346908000c08039a1000840807e22ab2c001425a43400340742d401160757a8009a271c2c000c02d5040012201e2800260800fbb1555f4801c361f5c008608009c7097ee8810608002b35ddb9c81a4717354018e5994c8001c1c7fa0000c,
  0x1b180001a08011ef0205e4804809b8dc003403fb64001e0dffc8001e0802fd1000aa4801e08002ab00e8e0801e1580dc0042b0a720006c09a0c8000208449a50003d48004080082700537c80060800071080015107bed100126a8a14000e08031190297b0807e0ab544000c0a3e1c001208001913709b88004080191b0b6bb08044db959800480800bdd021cb8803401a5b0003c0802615000768802609901c002802615400b4958524000601a778001a0800577005f5c806c080006703aea480de09abf6f00002081f0041dc006d808012d1001710804e08013f9012354805ad98b40000e47ff0c0030081d25d00133c805a01ceb0004808006a3003a00804e37ae34000c048554004c020364000e080862f000808800408001b1d30cb0802008007e10140f0803c0277180028047b08000c08009491adb70804808043a901ce608012,
  0x16ab5000380800133070940816806667001f6080103903be14801a03e630000606c6a40010080448f01935c801808001cd00c3e4c006080006708000710245b9002617095c00480800d8d002bfc802208007373f688880380805c6f000758800406b61000183f5460005c422318002a0812e470000ec804e086836b00002880404c4f88010e0811705000aec848201e4780052080004f08001751af9650116080e83300195880a208026f500088480a2080070902258080fc0804903000d58800611cbb40058080004f08001910787a50066080001d080013d1be401002c0800565dc1d98805e05799c002a080088322c8d88030080352d00271880060861540006252f6000200af720007e409fcc000a099990003c0817249000228805c08006a1090a608054080222b05783880e418221002bc0801433014148800c616ce006440681e80006223d740010083f82900003c800807f894002e,
  0x21da80018080864d0002d8802a401d5c017208004ff03cc3080320dd0a400300805d550045bc808408cc2c3000014801c0801eef0033e480062894a00044b04c980010080c575005fe880321c844c007e08160c900047880120199f4001c0801d5300558c806c0842b75000084834e953fe802a20d463c00d2080083f019ba080dc0920aff0000188020080151700f02880de0f4474004243a2b8000408000fb39cea0800628089c0024080060d0301a48014080116900891480d8073f64015410935c004a08001cf009e088004849690001acd516c002e08000e901f0e0804a0f212c001c0812e770003cc802015c22c001c1a86740066171e1000420800089046e9c861a0c9778002a08000ad08000d313754d005eb72da8000c1b45900002080050965b69480a80800107024f2c805a02ea1800580804bbb000a68800601b27c001e,
  0x8f8ec000c0800fb50a0b54803c08000bf080013909809500544ee0c400780800ce510611c804402e664001005892c007a0e7dd8003a0800d0100446480cc4b0954028a05ee2804ae0434f4000808005bf8c843c803c08004fd01220c804689d0d8000611040c0006080690d0012c0808c0aa61800a205c25400940800a31170c648026080089b240290800a08172e7000a5c805a1b223800180805f3b0002b880c631e78c0012092a1c5000018800e080dc8500028c806c2afddc007208010f3000e5081bc080015b00e6a8807c02538000f609539b500002480545c6fc4001e08002e33c8790803c02b6980066080090743410c8014080454900428c800a08023950454b0807411b0e802ce066a7402ca1e2898003c08034690012608014474148007808001df0520b8806c08024d9001270806627b0d4001c08000170d2ec4802006b0fc002a,
  0x283de000400800aab1588e080920f931c006c105d7c01bc080746b0054bc80a833ff2c02880813139002b4c801608000977da960802a052ca4002a0800191080026b08a979017c34750001da0968bb700001c812c4352bc0040084abdb000054802a0822e730012608018080010db339708018080047f137ac080141a40e800283e18280024080bd9b000300809c2400a8004204f52400b40800acf003624807208001a527f6a8801a080444b0003d4801208003a1005ea08052080075501e6cc80b60801f0d000e90803a0355d4007a0ac948008ec2a1bc004e08007bb01bc30803c0b3c5800c62d9e340048080089b31869c801e5471a00024080166d031ab880600402d800620801faf00092c803a08003f1231ea0800c08ff917000018802408001f30084008006080075100375c81b8088a0b3000044806421a74c000e0809ce3003760808808001b7008af0806e0802eeb0004b48004,
  0x300f40042d217c000400884ca70000c080263ae854004242d75000ba08044ab012e0c800a0828af300046880083346e800d0080283103130880443fc8300018080071302a680802803b130013e0800101018f24806808001a3171fac80a85a0c64001e059ba8008e080296900543c82b20804d1b0013c881146054f0021e08119890000d4805208005513dc5f0821c080244d0014b88050084f5d9000038801e09e524003a0800d79007bd880080804c4b0006b8801c080007106600080c2080b66f001d44802411b7d4003602c818003a0808551010f2c804808000c10167348030052cec0224080032b004edc80a001a2bc03d87b84540012125e08000208001e70f8284800c08009a90017bc802204c7b8003643c0440008062e6c001e41839000180801c13000940806a6e0c940080055ff40022080040f046c38801a060c04002a,
  0x3d0bb4005004c454003ca66b14003c089b13d0000348018080047f0d355c80060801997009298804e080016f08001bb00bbfd011405f0740220080020904fa1c80141dafa4002e08001bb070890802c08d5f2b0000588028080127100c7c88020086d2a100003880e40800a67b787e0826ab663cc0252080d0cd00023880040801951010b60800204504c00280809271002ae48018129aec00440802b970bdbd4805808002590c0e04801e3697c80018080004f0698588170080035f0810f8805219e3cc004a0841c810001a0804604f20c00600714540042b35470004e37b12c0032099c1000522afa44016a080a4f3001f288042080c77300241480042bc50c003e0800ae50ce390801c051378012011212800300800fd3029358803c0805f1100390082526570e40258cc5d2401ca0c1d1800040802e5700b1f0809c01b0a8002c020980001e,
  0x2bd650002a080062f0081d4802803155400361000029080009d214321002c080a64b00284880480f7028007c2670c0001408000650ce5d880280800b3f00ae48801a02125c0018040ae400544988d4001608019fd099b7080440b006a300000880640678c0000816733005fa1c32d4014e0806217003c6080140823081000308802e16a01c003e08010f1005720800a08016cf01c3bc801208003f51e6b58802c0805e2d0003d08018082a0410009a0800a6390cc00723dd988000613014c00320803991000bc8802e0810dff000f8480560834ee300055080ea039d6c0088b0787c01ec1636ec00c608074dd00034881880801a7b007c78809c0800e6b2d20e0801808005cf86a0508016469fa4029a0800ce320a21081ce08022bd005f7c80aa0800d8b0012a08042356ce400ac08057130086c4800c08016d9049cec801eaab53000263f235c00280805f7b0019148018,
  0x803f9100143481d6080201b0008608028d91b50009208039eb00550c803402b50c014c08211e1000194835e082ba5d000090801823664000500816b77000260801008369650001808014152ba8001e08048790063d4802808016b5175c2c804a0813a8f0036e880180806b5700960880160801fe106ea8480600818a3f0008ac806278d0a8009008390a900024882dc62d980003a16278c000808000830232e4800a081e4d9001248808005c528001618b514003024fd4400360801d890049b080620803d9d00062c807008001eb017d2480980800d2b00112c80a605181001b60885e370000cc83480807a57001314801aca7a200006080327b000c1c8022080007108001a5042211002408002a50defa8807a081946900037c80dc92c3c400381247e400221b124801fe491a0c02944c1b2c0020080025900641c800a0808eeb0004508008020ba0000608ad34700002c805a0a10200018,
  0x868cf801100800a7b007198806c329cf0004c08024c501d6b8801401a5700012080028304b64c80060812d73001a80806a08001370127a480ec03e594008408041bd00da3c81780802d710159cc802c149884003a0801ad506a77081d6080008310c354800408004b108b8fc806c080047f01c3d4800204b680001c0805f95002bc880120950c401860802ba50091c880c602be3c00f2080035f2dbd3882280a1797f0000088016801dec000808099fb00020c80d0296f1c00120903d77000018805c22e160008a08062410134cc8084080015bd0bb8c8192084c9030000e081500800d3d0040c0804c08008830b4ee88012080045508005b3007015002004c024020408021c10676c480220800d8d0077288042a4d33c003e083768009401df10004860b6400012083cc3d00003c80780806863000834801209303ff000018802c0805e210006d0802e100a34000e0877dd700015880d2080b32d0070f48064,
  0x102be000600803749033b2080ac1c8b58003c086970033802bf60006008020a1139160801c061bd800140803d7b0076008054081d0590001e8815a01bfb402160800e4b0164e8804e0800a6100bc34806208011a71c115880360c11a40102b60f08003a06edcc001a2e8200007e08091bd002f6c801c08068ff006a8c803c0ac056100000c800629638800aa01d89c00060805d5b000b18804e109aa4004c08017e903aa4c80240803dc10043448026080007f01d32082be094034010e082d4e10001b8808a1a92cc00461862e80006235b84001401f6dc0058094f44003c080249b007c148074023e0400d60801e7104195884b6082206100033c800e08066c5004f90801c0800e8f556248804802c2f800326e90cc0076100004377dcd88018215a78001408008f5236800801c08015970f5f58803e08029f30011cc8040080160900162c82b2,
  0x3ca3ac004008035bf00255c80a8054abc04760cb6c8006c10826000161332e4000e14045800280a9f98007a4b6be4002ac33b80000c4c54580018080a795000638805208001cd012da480320248b0001606b6040012080002508004a3089761000e0802da100c46c801c080103d00183c803c0c711c00a808007130bdccc81b80805395000bcc82bc06516c00b44d42ac008a0cfea000501a6b40007008001c123c3a080c2199a0c0058082b24000c08009f5263d54804a0800aab002000800c08000e923796880220a8fd8100000c804401befc0156080419300e5f083160805a4d004df48024082a7990003fc8002081279f0005688024080bdb30013908054080f9a3000538800a080074f0aaa0c801e08008bf004098805a08069bb0080c4809201b1a000b84369b000840802c69019ff880f6164e8c003208006790312b88070080013d062838808c,
  0x800067b3b3ec8002080017f6b736880303f50d8003c1d8640005808000710348f08026080292300572c801e05ef5800de080e04500094c81da1e3e7801861ff18400223c5f88000c2a1e30006e08002c50187cc802208003e5067cb080248068080020080127d4414b88016080144d01fddc802623f17000a8057bc000d008315c7000060806e0806aa3001dcc837e2000007463e6880e208010f3045c6c801a0e11100028082643d000600801e0800dab0bff94800634b318006602204400ba2508d800c0080080f009d08817c080095f19370080360800b8d02263480f00214b4014a08005953e5460809488f818003cc4128000060800233053b2c805c068e340022080c917000288803808001010304a8800408001fd0c6300801e021b04004a0823e670001f08034080002f080003d21e5f90174ac69e002ae085319d0002248024081f6270007cc8018d4a1dc000c,
  0x80001308002a515ca2100a40ae3a810000088150080003b0ae8f881020804f25010d8480c0080017f020ef480e40803d7500854c80b4080013d08001bb06a8d5028e26114800a008002650800425005fe900429ab39c005408042f10006fc8066080033d0bf7f0801a0800053bd4264800404226400361c0c3800721ab55401980809793004ac4804a08008f92c1b6080220800f0714c3ac800c45c234002c9badc4001e08007bbafccf08064080046905ec388012080008b0540cc82b408372bf0001fc824008025010007e4801c080068300234c802c05e0b4002e080010f08001b714c5510068093c13900002080c608060370044fc805e29aca8000e08046790011d4804c4497b4003c080062b5c696480247169ac008a084013b0000908074097c8801da07947400ae3505d8000a083fe8d000264806e31e0b800340800017105d80801e080169f003bf480f608003f1822cd880120800419013f448306129108008a08027a7010be480fc,
  0x800a8502841c83c20800151015d60801c2c5008000208001b70088cc81122e8fc0001a0803e7700085c802a0802e07012ff880640807f4300099080440800e2705c788800c080099b048f508012775a240034080236b0055bc8002080076d005e4080960c53cc004608044bd0022c8805408006232723a081380800eb700267080320848eab00035c8052d9af28000608003772c3fac80606a2a44001e27ed60003202357c00240999cc3000014801808012fd016acc80180385ac002206b3d003b608008bf167824826408545e9000074816c087e82f000174809208007093e5a6080183e91b00046bd2ae4008c110fcc000c04854400300451f400180802a01004684814208036590109e0801e0805045005f7c8030080dc0d00282c803008142870021fc80120815400002026c1400640801ad7001a0480bc61ec04002e080486d007f2080320864d15000034801822c51c0016,
  0xd97af0003e090f2c0028081e2410003e4803608002d732d70880c008018550025f88008081bb1d00080880460800ce3002f4c80ce0800443006920808a080050b1b2a2c8010080187d139cd481b0080003b051edc800c080007f08001cf06d89d002a0800647004860807e1ac03400720803bf5000540801a08375b50000dc80780816055000f1480662e32700096081fc1500034c81660801a0302ef6880800508b8048a080518f019adc800808029d50051ac80181382cc0028080079f00237c800608011ab011b08801808013c3001e1880060802aeb000a5c8014080187707511c809c11a8ec0042080089b0c627880360801b23007b7c803003fc04001608007ed04abb081a00800eb901441081de034a04006801c7bc00dc0801b7f06ad34800608050ed02a4808074082dc4f0003588004080083f3f20d0806608030bf00f294802c0455e400240824d8700008c80b8080f341000aa48038080047f080063d0035d5005e0803a6d0006788012c22c440060,
  0x36487c000c16f12c004c33d1f400920813af30004a080100804e8502ee00801eb5ee4c0012384120000203f73c003c0803455003aac801e15713800b44a8a80001c08228290006a88038c9b6d8001e080ddcf00059c80462205f0001a10000532ca344808a0800757003ec8803c0800463007810806408006c535359880b483d660028a08021c7121ea483f4080219700af8c803c0801b9d00594c80540800805003414800e08038e1015cb88042263204005e0805399000a98802c685c1000120803605000b54801c0810445001f7480240802beb00233480680800f0d001dfc806a080147500a6c880721a415c00200e1f8c007047396401e805788c00720800bfb3044b0800a0856ad30001ec80300801069012bac807a10a9d8019608016db02c66481220d3888030408034bb00de90809208029d7041134800c093a73d000014802802ccf40020219dac000a,
  0x80296f096eb8800688a1840056cbb25000a6080003d03a94482e40800481a4450c801c08357b3000054800e068698002abc710c0012080077335f3f0802808116ab0020a0800845a510001c08000e917fad8800603c72c00a80838bf700032480327fd518025e0222c402ac0804e910113548016080448f0027488092103574002807b084005408003df01ab7480c802fe9c0100c576b4001859796c0050081484f0013b4806a08001c9080029500a399001408003fd34c06080a80800595003f1080480802d0700758080580800fef0092108042080ea43004d6481046de70c0004601fd4001808002dd19326c80660800025080003b1389c100e608070c700043c804009aa26f00000c802c08006c5064c9c82740578dc00080cacb0f00000484a2080146b0103e0803008006d3cccc008026080269f00355c804008009f70068648008080ddfb003a7c803008051df023bcc813e08006bb009658800a35f34c0020,
  0x80011b080040701fa6500ce08008ad4a47e88012c4bde4001c038a5400540655140032080ad050037308018081641b000620803408010fd0df098803209431c5000014802a0800115026180800a080b98d000e1c8014152f44000696a8880054080fd6700013080e4027268005203056400ec08069010005fc80b80801e3d000ccc809208028db009e68808208d2ac100008481bc08b01b500006c8114042e7c024003479401040252bc00cc087af400ac3032340012080006b030c48803e0f92540012080035b076d0880700273a8005a081908b000564803c06d434003e08002dd0104908012080029504aca480040805a1f007f5c8026ba1c48016801cc5801560b060c005408008db4b8074805e163908020a55dd0c00a40800089080011b08d58d0132081bbd7000698823809e1480060080031304231880ec0805e0d027b30802e192d8c00620d84900004,
  0x80159b14e0fc80a60505e000384cc7f0000a080350900b0f480660800f95004ef0821812ef20020e36336c00ea080178d037bf083a22e5d2c000e832ff0000c0801d99014bd8800a080044501aa84801e25a2f8009c08001a30db6f080260a0acc00241ea57c00d205d9b80010080002f1c6d58804457ee7000284924800002080271701cc64801e7a2240015c080010d08002f902f2a900960800335013d14819c06adc4021c0800b5d0156e4809e9aa63000780aa44000040813b49000a688032080061f00f56c80465018b800502f6ca8003002267800580b4fd800b608278b10002e4802ab33b180100afd058003c0800ae702c8e080d801c530015c0800101ac1aa880624d9fcc00340803db5000aec803c080e833000d74803e08b47800b4080e363000950822c28075800500800fb3238e58813604473c015c,
  0x800dc919dfdc8128083a38700026c823e075a50031a08089b3001dbc80360802e6f036d9080166eca540056c1874800120803d970009d4808e080184906ff18800218d64c0006088526b00005880360807721002c5c803a08000fb027498800e7a929c000a0800c2521a6c8801208006fb00f6fc801208002230130b0803008000257312b080540801b050149b88096c70be40074531dc4005e0800f5307a0e8808a08349790003fc801ea980a801160808edb00754c80040581f40110089da3300002c8310030ccc002009eb79700001484c8a6b3c4007e4190380040028428000608007f70b0004800201c418001c080a05b00294080264a719c00427d4190001c47ad0800740251b00022042b4c000c0311f400060803b5906574880780800653005b688026080120d0070fc802e0801d1b0010b080380870a000408bc32000f008004a328c500804a,
  0xd4714000c1b48c40096045f8800401723f8008a081990700017480384e4f0c00060802ce9018c38801e080bf8700092c801203f4b8001606e07c00ae089288b0000308018080065b0823808014080138107b698801601d55c001a080009d026228801e0801f4b0008848070080644f000354803e1dd820003008019510fe800806008013072ca440816e08000fb080013702422500d87848bc02a6079fa8038a2f3bb40094087d68f0000848006080017b2e9f20800e2827dc000c08022730065bc8058128c4c00060801127000ed08078080065500c240801803b91000d21a5c14002442d14c000c080042d28b23480960800ac10798608014090bb3300002880181cf3e800460236ac001e0805437001140804204e00c0116080142f0029f080480803059000c808064080001d75163880e413abb0002a08013370012fc81f434736c015604bda80016,
  0x1030f800200aa8dd7000008800a080038b1f3b0c8008081ce050014e48096080007110c52880060a8d6401320800e216a49a88004021540002a0801993029d2480140808981000adc804808013c300467c85e209696810000108156028a1400b8080a07500429c80181a793c005406600c0024080130d00a0a4800e0808b13001a38800c168400000a27dd1c001e0800b7b4ae3b080720803a87002de48002080069d05d8188052080006b080007f754705002a080019109e5508062080135700955480283b832c002a08064150104888014081e39b0005c08028021330000828fca0001008001e702e440804808008711af31080020e262400100801e8f0018e48006080260b02790080b4026148005a5a5c34001208900fd0000c080121eaf8c005408247310005c4804a0800c7703472080c402509802e8499fc80060080011b05a1c8811408007b54d30a0838408000ef03f5e880480800dcd0078a880ce,
  0x804d6b00086c8118080399b0017f4800c082a30700093c8036086841f0000c0805c99356800b80801c2b02cb08806808001a30c11f880f40da2e00042080047f00c87c808481e64c0014028a8c001e08025ab008e30805408076db000ff882a40800083025f8080da2904a40064086c1c00c20e048001500802a1d08e8208196078e64003225501000427d4164003c0a099c010609058890000488024080012503600080f208006f108069c801e0870e9b0000a080280800097047c7080200800d8d02f150801e08001610229cc801c253cbc000c02b644007802832c005c06914c0046083068900045080c807a9000004082162f000dc880c0080801500e718805c08000fb0649c081f2020684025c03b7e401aa08000e908001af031831012008003730163b0821208017950cfc2c804c082f7df00042c80066ceb98002608022b7013ef480360801aa70ea530804c0809fc70002888018,
  0x42a38c000e176528000a07961400080801d950155a48034080006108001c924afed00260800265cd67c080840801d71000a88802808072b30061c8835c96b7100316087ffc0006544cf800320800a6f160c3c80540805cbd00e8c4800c029f440018080149f007f3c81ba08012fd022dd081c208594b300012c800828c1bc00ba902fa80012080244d006454801c01a7fc003008001c108007d30098f500240822e37000084804208001a500906080ea08019db003bf4803c11b9a4001408002813b786c803c08f7bc001814773c007c0816ed700168c802a08005e70037388042080007106ed8480260803e23001d6880780800119d922f8810808010030045f88114080011b080025101a9c1007c2eda78002a03bd9c00683d0d3c0088087b427000114809c08018ad0056f4804a08451210000b880a8080da71007798809c08001d3031ac080ca5335a4003c08003ad334f14826c0961d1900001480900334fc00e4,
  0x651f80030082b3190000f880a00806367000d3883ba080045d00b0c4804207c710001a100d0c004e080afb7003c40808a080030500669481ea698c28029414019000de0800ef900188480060a55e8000608058ff007eb4802603bed0002408015b5006ed88090080ae0500605880167bd5e40014080148d071d4c8046080089b17ac48803808001f301e4d880840801619009f5080d202a794006c132bbc01020504d001f633cbc4002c0720140042080489b0014c880285412a8003608010a500339c8012100002b1f372880060a131c0050080025700c22c811402cfbc03ac029fac010a056108003018d688004c8f9b5000320805b8700b81c800408072d9017b8c802408019330029c48054080048107b594801a0c3da0009a081ddfb00008480de080001708000b52b9ad100147e7ef8002a034f9c00760800f314e130881a43663c000c6,
  0x800a7b01d610801a0818daf00077c804c0802e370016bc800201b64000a8511d50001e0802fab090a9c800c08c40a300002c80240806bdb00149c80ac5acd140690080010702be6c822405e94c0006080238f009848806a08036d10005dc8008080169f000e3c8064080071f00357c801a08008dd001c18800427d7a000420e9a3c001e08042cb03e2e080060fd6ec01224d8690003609c675d00001c80180800287058f9c802a08566f9000320803a08082b100428480207570c40124085d71f0000fc8062080016f293ce0807c0805713003558804e3eac8400b6080037108a0e083240d5538050a0362240004556a1c00140800dd50018dc801e615d18001609edddd00000c8044cdee2c001e1511f8009401d880000e08026c30eeec4801c080a3d500c294800608050e3000ba080c0a073a0004e02a47400180804e37006dd4803c3e9c1c008c0800cf17ee92c804e,
  0x8d2b4700001c804c08011a7002b44800608003a1196338801e080f0bb000b7c80720800dab01e828807806fdc800300af338001e0800bfb97ca9480a808015f700918c802a08004ff0134b88014080427d000980808803c270003e0801e6d00ca6c803a080027712be808014080bea9000128802208010f30fe49c803209d7d850000108024080099b00c908800c080448f01d150804608097f7000a8c8012080146f0130e080320cd62f9000004805a080035f0041a8802e0809b170003b4842e2b6f90005808002ef099420838a0803e33000c3c80060802d61003300806e08289db000074809a026eb000182877c0005a080061115851480260802e330008c0807208691f30000bc802401b40400040800043080025f265735009e08039dd062050804e08023ef0085ac80460800dd54da55880320801723000c1c802a08010bb138d90801208292400166b4c60002a1f76ac001a080122302d2a880040802159040b30807808010690095a0807ebbef54008a,
  0x2939c000c080085306d46c803a080062b0057a8802a0260c4003c080008307bf6c80440801ddb00411480186c9e8c003a080bc77002160801432ec58000a086014f0000548038b26d14000a0801945004fe0801808005f300c750801a0556b4005e083e800026080045d06df9c80543a927c003004ad34001c0f7314000c0d1f04001a0801241003b088040196e48009287e714000c080bd5f0001cc80640d4d3c00aa08000f100ea1080ae080013d18dc1c807c0303e400fc085a09700021c801407b9bc00180800c0b07586c8046d21560000e5ec79c012c0800da300df1c8036082bafb000340803c0800d8705816880640802bf9013c80801e08058d5000ef4805a1c1610003e027fdc007e08000a7145e3885e608005113b07cc801e08133910022b0808c080026b0fe7b88016080227f00417c805a08001f3014ce8805c122260002408052c7001838813e,
  0xb5eb9c00e40801ac9007fdc854601c100004207b8b4001e2c6cc0001608000bf067f5c802a084cd930000c0802a08007cd0093cc80d808037f101020c800c1a00dc007e081e6a10004f8802c08045bb00c070801c03e6e8005008011810a8ea88028089464500007880a807c608003c08065fb0019e0805c08004270f1018801c08d1f6b000030807899b58000060809145003e3480c60800e9b046458806e080d51f000ee48012b1bae80090082b7e7000058801e0272e400242cdbd40076088aeb300004880140803b59016310801008001af04917080120800f4f00153c805a24e778000246bc94001e08009eb0024f8823e1116e400360801d7b002070861a08001bb06757c80a0c46be4000e081e4f90000808048080009d03cd70801e08068e100222480046718a40026080817d0007608060080969d001420802a5f242c000c080122903ddfc803a08006cd03cb408018c096900056,
  0x8fe6cb00005881e01cd70800580800679002b98801849abf80068080063d0fa088844e70fecc001808057b5010bfc8006080025900fd20805008000fb080033d0166c1001e080064793c574806608005cb1165d8804265521c007e0803d3700a77880400a4dd800481b67c800f22daf4c000c08021e503a15c80040802f4b00e1cc8038080076102f8ac800a0800bb95b452080380800035080007145df3100220800c07163c148038080163903253c80964a65f000281dbc8000a80a2ab003a83a00e0028a07f3c400b20805d6d0005e881f4080078d003880801207a314001e0433a0002a54ec2c001008015c1008484807208110bd000b888012080273700551480120800035080030507c081001409e29110000088004100009755ecf080ba0ec4540014080085f3b6a348040038fdc00380800a3100d52c802a02cfb0002822bd20008006a42000f04334c000e8d27530000e,
  0x1f2ec03102295e4002a02ac1800360800617197f7c802a0801d80014080183b003a7082700801087318610803a081e62b000084803e0800fb55054e08028125490008a379d04008c0801edd0f44bc803a028f50002c080025700e63880609496e8004608009354e4ddc8036080e6b70002a0802c08502db00008880481af108003a047afc002402bb3c001a05cfa800300be918002a0810ec50001cc80b8080018d017a6c8266080082730be7880b80915ed900001881e2029984034c080975d007884810e5a66f000200800f6b0a0690801c080bd190052c88042294aa400740800e2700305c802208020690138d880243892800068020e10001208021af0035e4800a0802dc700625880080800ae7001838802aa0054c0024080862f0023ec8096287020009a0806c3101a1b4800c026ff400440800f59001cf480840801147042a64803608000e502b6188018,
  0x1e5efc000c0857e3300005c809055a93c0006080089f005a40804e08082b50005448132077d40021c0807fcf013378800c0800097080015b268811000408042dd025c68800e04a5e4000a0628980024059370004408029650005a8801c08004450044708032cc595c000408007c3598e6c80ec7ccff4001608009d9018e40807808004c137de50804408007d30290188058080f9a900037884be2280c40016698a9000062c06dc00487bde54003c083bbe70000cc821208030df00393880a608000d3017ba4800c0810967001cd4801e034b48000e40fdcc0064080030599450c80080806fb500149c80580802fcf02bc8c802c080062300493c80184ad2a4002408001cd08003e5008c7500a03f996c003808009ef80893c80fa0804423002d0080080c991000240800d1f43cc588076ae57fc0002b037c800120809e27007964804e1aa068002808029c30207d880260801e250d67d48348,
  0x80007f0c3188803a0837b0100066c805a064080000808004ff0072b0800a080002f0a8ad48066080186723c73080320811173002d7480107253c40054403d4c003008058d3002db4808a0201f0000208000890800199385ff5007608000591a460080b007b5e0006c0805723000998803a0800101022ca4808408055790004d4805008166e100013c800a8d427800120aa154001808197bf0009fc801a17a4d0000408051a3012108800608000a701b06c80c00800c5b00168c804e1000007080006b71f8e100480821a2b0000908060081e137000150802c7683680028caf93802e208003fb34fbfc80021a5fa00006094b6f900002c80060571b8005a0881fe30000ec802e0807133011418800c080116930c6608030add180001432de08007c020a6000ba0581c402a0080108747381480a8084046500003c825208000b50214988026062bac000c55205c0060cf748400360800af301b9388012,
  0x8001bb0758bc804601b4c800061a97b400060861ceb000030809601d19c000e08149990003b880220853c290000cc808a0875e2f0000f080084f0e4000e208002ab051aec80065dce10005058ee90025c031f6800060802add0ba48c8002080d7a7001988812a0800a9300a884808008018df000fac81a408045ad000e0c828eaba6f0003a062cdc001810a67c008c08011d700249480469e7d38003c0807b37000630800e7642dc01181a5bb4014008000b50ede2480720a4f20002e106f14000606ded800680847411000098806a0801ac9001104807293be500050695fb001d80800049083d60800e4a390c002208037a30027c0800c0804a810038b880aa09a4917000014801c08002bd0050f4803c080135d09312c801a08001a3387850800a083f1d900015c80680198640034803a540068080247f05e5bc82040801a6b000e2484260c358001ec,
  0x4b9d3c00280a65da500000c80921b4e500018080018d079e408078225f70012c08000bf08001cf040bb9013c08000110800053a61d0100b608023830183f4803c02134c017208fbc8053a1885bc006208000e90227008024082928003a080013d046134800608007e107aa78800e02ad7c001c0badec004e08001b1158688802c94d870001c08090530055c8806e09ec3c00362caa70007808008270024808006a68b1400400802aeb007bcc800e09068800540807fcd000350804221b15c000a01d9b8001e080043f00342c806e6eb4800022080208900849c807e118d400096114e0400140817c2f000a948096036bc0007e08003f551d9dc8010080050300576c808c2960e400dcb34bc40048a01454004808003351a4084806e0805957002318836608022ed006d94816c082ba050003e4817408019cf04caf4800e0800d690067308012088e6c7000044803c,
  0x15f420002a03c3b400ba080002f051e288032080026b008e9480b40a2bd850000148372180ef800349acf8000380802b97002170804e0800e0904376c80460a45980048a53c78011a0800a130eb614816a06fe900028080001d14c100c03602ccdc00b4073df4000e0a425210000108016873204002408046450022ec80e409972bd000024805008023f90064c4801e08027b30c2048804cc317a000500fa9c0003a7dcc6400620fbd88000a2ae4b401527f135002a403d6c8017004299800240800cb500e7a0800a031134000c67166400540959c4001a47ad8803fa192ce400de0803497000ca880ea080006705d54c80360ab5e80014514340005a0812afd001b8c8018080201100847c802a0794a8000a08061e10014c4801201f5f0001a08000df080052901727d0024292e2c004c0800407016e54802c,
  0x84ba0030c0809af7006228802c0801a3f045950800c1c7b18001c04c560003203afb4004208a97bf000038806008000fb1539988016152f4c0050080a9b1001814801c080357d040efc802c08ad64b00002c808a23b9e801869bbbf400e20279a8000209b17c0028080028d26c514808603fc68002e08010f10507e48036080903b00327080a81096800098080dae700227080100802b3f011c10801201bd5c003c2b997401380f95c4001408001eb1d23c4837e17ae000100080002519c800801808000df08001cf05469100420804165000dd4800e0477d000420803cc7000dfc8082060888007a11bbf4024a9853200002090707b000014803c08003590c2e34800a080755f0026708066080058124f654805008007bb009e2c805271988000140896f80040024e580018080008b023a48806e080147500136c80821c6ff8003c080380b006ed08078,
  0x85a04d0001a8800c08058bd000b00801e0800cb903c04c805e08988430000d88104080a17d004a00800a4892f4006008024af000b9480ec1313d4000a0801421000b40806e13ca540012080026bbaab4080420812c01000a4c802e080009501e5a080187ecbd0006808c4691000020802408941c30000688012088fc1b0000c4801c080014b03ac14800203492801b008017bf24a9e884c20ecca4008a088a5150001408012085d8cb00005c80040c4a94004e080238f0009d8805a08001010947dc800c0804bf10329ac80080ab07c00040801f750072fc801e7f3d8800d2080503f0042e48032080059501bc70802e01ded40008080fe2f003e848022081fd3b000720801206c71400185dbf04004e18147000960800bb7001fbc820608003d102a6e88028467f5800480800779135558807a67534c0010080220f000a8c801408042dd0041b48012080742d0053c8808204c68c0212080118103ccb08178,
  0x8005db00267c802c04514c0024080254f030a6480281b27e4011c8e47bc002a08a16ef0000e08082080044f1c08fc800605b3b00008081f109000100800a21faec002a080006102adc882121832ec02580901dc004ec93a7800160329c4002a8322d8000c08000e501ab50805408002dd01b7f8805408048f7029c40806608004694fd73c80360801ff30102a880660b412c006608077c500df508008080684d000460800a2000005790dac8020080080f015f34804c16431c003c08173c900032480ba0800de70445f88012d6790400020800053080092f02ae61006c27ec9800e401b1c001b0083350f0003e0803401b1c8002603d3540016080a7650013808024793f38002a0197ac00020800bb700196080280d4c700006080b8190014dc803008007c907cdc4803c01aed405c4377a840102195ea000d239f1bc001a0800e9b000f988018,
  0x80e3290048d480663a03d001320846b6b000244822e030d70019608041bf0172d48050083131b0005e4800a079f5000560800b93352424804e49c8f8004c08358af000390801a03e0e4000a0800107080019909670900324fb9c4001c0307bc003608008270264608038af765000060862fc00040806c8300059480480807ba90005648002044768000603964c005e0806b39000480805c0804fd9000a488076193e9c008c080094f0202e4800c080615500082482080800a8b1dc454845208008e100b6f8800c082e53d00052080fa0800e27047724807e043890005008012b3001b70807ed4930c01900804369015abc8024bdb76c0012524aa80032080059305983c800601c4c8006a080025f16c77c805a0801f49002c10803e0f4bd400100800a3d021d4480028ed870003a3dd814002a1231f80062049ba40150080ffd9000be4803a54d110047a,
  0x8013491c94648056060ba8000c052f10008a08028bd0630c48012381ae8001808050770040b88034080025f11dba080240802467004b78802a080fc6d00207c800608023dd000d0880500801e4d005728809c105560014e08e98d9000024801809dfd40044141a5401ec083c9b300014c81a4080058100ae44802e049f5000a20800e1d00d494806610002e7197880800608001eb00f45c80862461b8005202cb2c022e08c2905000018818c081f2a10011108066080122b116ebc801e9b52a80044080a6f70096408022080018d39512480262412b00052319ecc0008080076100b66c8016080033bcbefb0809e081abe10000dc803c0cd1cc002a6395c8000c08006fb07f450803a6bd8c400300210840008434aac007e08d2373000070800408d60e100001880781caaa8003608001850cc564803ca6310404c208006b90176108020119170001e121c9c003c,
  0x8035bd00d6b08032080071f24e2e4805a0830e950006b8802a080083f05c6b480a808404db0000dc801211dad00040080871d0005708030081756d000e1080781a45a000322878dc001e080006b52b700801c504a68009633ce3400480800fd114e344800c3a05b4025a08003c71a7c40810008006d300b7c0808c080006d09c9c880f43849c002d00802f570013e080c80309100078087b815000020801273871c0030080ee190004c480580801fd3002e8c806608011390041a080180802e33012bd080a808000e3088620801e77433c004433052c0058080017f165984802c0800a9900272c801c044a0c006e080014b080041900c941001c08006470545e8800e08e50c700001c80300800c3100283c803008002cf0254ec81f60800aed013ec084d027dde000120f9574000c08002dd0066dc80100870d11000054802c0829ef300007c831e080292304db70801c08263ff0005b8801e35ba340006600e70001e,
  0xfd17c000e5d5768006a082ec03000594800c48d4c400c804897c0018081a0c50002fc8040ba5a9c002a080201b001158802008006f700a868808e0800bb701608c8036080018d00da408024251bc800780801bd103a998801a02edec012a08000ef0a2c008776070324003c020f2c0034080062f0065f480180802ac502f7fc804e0807c670001c880780228d8000c20ffa000240803daf003c78800e080aa3b004ba48006b5da10000419dad80006080016f0167c480480d407c002001beec0024080329f000d0c801e080b7d3006388807008001cf0276a880300800751028848803602b914006251d6b80010080bfa10091388038473f78003008240550003388078048428048a0804285004194827e79ba78002a9813ec00580802c1707b12c8056053498005e07a16c007a08091bb001048800490414001284559900010,
  0x69564003c60ccb4006cb85f6c00cc0800355080069d00561d009eb58128002a08030ef003ecc80248413b400a25c5af8009a080028d050b448266063c0801920808baf002ddc80be3e33e80002086d02700002c803408013d922548c80062e4730001ea66b840066080010f07eb888066ae0144008c3377a4030c40816400ea0800971016bf880184d44b800880800fa102593880060800dab01221c80540805b67000cfc809209a205b000020802ec799440030082675300018c802008043af00e254803008000c5080018d045b5d00520800199329a60802c639ba8007e080259d00123480ac0803d7b00203480080c7b64000a080187115da1080840897cc900001880601175b8024008003d7049c0883f008024f5027fa881d6080dea100010c8012088971d000118803c0263e0008a0801cf30008e4801e08024f7000a3080a00705f0005c148f48000c089b353000080802e,
  0x291b801f20806943004264829e089cb1d000018801e06998400060801da7004f808050070520007008001b100ff00800e08005cb6c365c80360801d9f0046a880b4391bd000e801fa40000c019ba8002608096a700132480485c2cb40010211584020008155030017d480525447580164080159b2a5d4080100890bd1000060805a080c09b0003b4800e08037a9000ad0802a11be94000a080094f065dd8803083d3d800240b60400024499c3801380849267000048805008005ad00eab880760804cf1026a0c81ac0809f2300683c81e608033c1018ce8812a08006fd080074f003abd00620800233134fc0800c08008db28eea8805a0883e400840d8b3c003a08d2887000048801208033b90250bc8036080030110675880540802665060240814c0810f370006b8805e01d9940176721d80002a01fa2c002a31b688013c08001c90db36080ae10a04c0062080041b0224c0800a,
  0x80397d01afe080520800e9b61b68480140f0304000c08004098aa8ac808a088070700006880061283cc001e57dca0003437e3a8003c08058f900474080bc0800c0700ef98808408000971174c0829408004cd00354881126ad63400c20bedb003940ce7d8000805b778000c0809b510009e0809a08022030127ec801e365310001401b068000c086a1a1000050801208b01b900005c8016d2c4e000660566c4004e0802a8b000bb8804a0800167083b04801e08045f500fea88018080521f000ab880820800617015c3c8128019c4c002e080496d002c8880180801b051ecdf880600849013000078802608050b7000524802e080150504d73080d277ff7c003601c8600038080a29100097080400810345001350804808001d34f3da081a4b56a580020080357700bc18800c080003b046fc080106f77a0005c4608c8000a01d3640050c6955c005208089ef0028b08014,
  0x422f8015001d8b800f00800dff05bd98806408033eb0008a0804e086cd3300006c804e082488005c08008290f0610804608021a10221ac803c035d24002408024170110c4803c08028f705ec5c801e085e57d00003080062df174005a05cd900024080154900778880080800151062df8802a03d66c0048081390d0007cc80780802333065abc803c02a304007640272000265f180c007008006d900cbac80e4046734004a080e94b00018880060d40a400eaa07de80142080fe4d00216c802647b6a8003a0800059373c8c80263ef9c8002e141804003608006df00246080860800a1f004334848a8c448001ee080152500313c802e0800ed5000f18805608034ff0051f48040230394000609baf000aa57be6c01ba2eca580060081538f0011e8800ea1c57c002a1edbc8004005eed80032080adc3000194801e26f888000c,
  0xaca5f8004808015250bd37880260800185020044801e08143c30001908034080007108001330a26190044c96940000c03147800780811ddd0001e8801e082ca8f000b74804608003b900b250802657a72400480804dd70005a4803008005c99db41c821a27a080001a02535400127eff28001c080170f003ed08048080068300cae0815c0b335800440802a650045a08066080325d004c7c80ac13e47400201b0844010008067c10134ac810401e42401660800c8900871881aa78645c00320800151080015b031fd100180a7e0000100809887008ee0801e036f3c007408163f900125c801c50415c004ab90b3001562a33dc03c01a3954000a0964999000030804e080bd6b009dec80140805bd5000844801c080286101002c804a14f4a000c40cdb180020080751f000f58806009cbed10000088010227778006e332b9400040800139080016100bfad005408302bf0001bc8182,
  0x80535d0329b8800808000df46829880120c754c00160f100800208e1d58006008001e7080037300bd3901449e6020004608066cd001314803c080132d0013d4803c08289c002c0bffc2f0000048054084ee3b0000bc802804665c002a08000df08001d3012901002c0800e2103e278807001e0780278080203300279885d0086f38002213946400120210f0001a01d774002e049a400018080105100399080147b150800460804eb5025254801e1ee760001a03f6a4004c0338c4001e0802d61006888805426b3b0000e04682c00a00e4f6c000e08005519c239880d819eaa800a04ee6280042b3d3e4001a02fad0005a0ddc0c004001da6c007e0801a2d0014a080a8648f30008409bd4801ce51fda4000208002592692b88114343a00006c08001c100875883520800515038a8480bad2b7f00024,
  0x800fbb475624801202576000040ff2e800308b8e880008085c93300002880163e8b9c000c0800f5b64b8dc809c08002a1202ca4804a0800b4707fc18808208776db000024805ad96fe0019401c4480352223824014a0808fab000fc080200800a854ce50080640800061063b28800e5ca70c006c0c8444001c08009fd68a11480c60800e9b04d8808042a629240030af316401380c233400bc0803571000944801682f15800320802ee70008bc80300c9de6f000004800a0576f0005c0fa97800048b6a700038080532300058080100809deb0001e0803208002e301db3c8054280fc4001e0803491003398808a05e03c010e354938022c08000673d6a70808404bbb800e00d35c8031c0800cb90694b08036080044f00354c804e039e88002608018770009ec8040049c44000608021af00d4d08030692e500024,
]

theorem S0 : RSFrame.seg 52065127000000 52065127997702 0x410411451110504555455554145555454455555455555555555550551555455555555554554415551515515515454515555555555545555451550555555515515555555415455551554455555555555555555415555455555555555454454555555555515455555555455555555555555555555555555555455555555555555555555555555555455515555555555555555555555555515555555151555555555551555555455515555555555555551555551555555515451555555555555555551555555555555555455555555555555555545555551555555555511555555555555555555555555555455555555555515451555455555555555555555555555555555555555555515555555555551555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065126991808 0x0 D0 7594 = true := by decide +kernel

theorem F : RSFrame.finOK 52065127000000 52065128000000 52065127997702 0x410411451110504555455554145555454455555455555555555550551555455555555554554415551515515515454515555555555545555451550555555515515555555415455551554455555555555555555415555455555555555454454555555555515455555555455555555555555555555555555555455555555555555555555555555555455515555555555555555555555555515555555151555555555551555555455515555555555555551555551555555515451555555555555555551555555555555555455555555555555555545555551555555555511555555555555555555555555555455555555555515451555455555555555555555555555555555555555555515555555555551555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065127 * 1000000 ≤ n → n < 52065128 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065127000000 52065126991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065127 <= b) (hhi : b < 52065128) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065127 52065128 RSData.cov b hb hlo hhi
