-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065182
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:36:50.838437+00:00
-- url     : https://prove2.me/submissions/9cf1b688-29c1-4291-8683-7e4bac049123

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065182. Every even n in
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
  0x143658001a08001cf03ab34800a0881ee10000c080086caf1000423724b402b8074b3c000608860e3000050803a080014b01cc74807e71b2c0001808000f1080025900f81100020a891c002a08003a90381e880280803b810018488066080050b0079d48096019830005a02919c001205c5c800320804b4302d044818656a68801780800b6f005c88801a09e2fc003008013af01f85c827603570803341a0d300008058fc0003c0219580022270c6c00120800d2b001b60801206fb1c001e080002f154500805a15f84c005414ab1c00140807a6500046c80ea08043c7000538805e080b93b000e7c80560266c000101df5e000240800e6b02adc8805a02dce400142c31ac002a080028d005d38802e084694f00008480180837c4b00006c80320805fb3017d88802ec10914003264cec8001e080178d019f0c817403ec9c156e,
  0x8074fb01612c800a023fb800480802605000e58801e0800f5b50b1c4800608009ad0c80a080440800a7500221880060717ac0024080134900c38c804621d518007201fcbc00ea04c4400002080299b01d36c80460800e3b0287d080cc080b885000f48800e019c0c004c01d67c001e0800c6d010f9880d2081340500033c8032080122b002ae080c60430b403de080f67f0032a883ea081058f004a2c822c04de2c00480802e3f01ef84804208006071204c8803c04ec60001a558a94001008042dd026bec801e0800e7d31d4908030051e10002c023738000c080181d117440801045fba00026080157f0019fc802a080663b007300802209bf4c002c1c11ac001608001eb0199388012080041b003f2480ba08065a5003ae082c00800c31001de080ca080d4e10051cc806e0243b00058080025108002cf050401001e0800a1311f61c807e0811b13000228808608fd62100001c816c08001af4c041c816e,
  0x1b951000141c5fc8004c276b70002a58fd7c0066081267f0002108012080189b005ba48518080d493000dcc8298305b44000c0feb8c00200802ec3005da48046402e5800084cecf8003408001750313508020389290004c085310d000078805a040f7400124ec720000e08303af0000ec80700800dbd00147c80b064fdd4001c080033500cfcc8048141144003e0802a6b001100809c7be7e8000c080111530b650803008037a3000430803404f8a800141d72c000525f5e6c00780800de71d9e74804e08005950130b08084080919900082880142523a0001e0a658c0066083599b0007788018080089b002cc880ac08008e9001b30822e7fea8c034a080824f000aa081a2085d61d000054823008001c90800595019f85006637cc100022da89d4000e8d079000180800455ccf0a0805208009350097d48054080027715c114802a417e40007a,
  0x8007ed0a7ee8803a71c904003c08c8b21000024807408230650001848016083aff300025880180348a8008c4f21900018197560002a08023e30015f4801202cf78002e0352a400bc080006b080013724d06500dc0819cb500017480246348e4000e0805c870210b88084176750000a0800e6b002dcc8036175fb0000c08d9780008b28ad8000c0802b8d0019f0808408000f1040e58834e08033eb004564807809e48c012c091c040480a1656c001c8ab46c00245fec8c001208a014d000060804e12b13c000c54dfec007e090693300003080020800e9500f0dc804637fe600012032cdc0002060478001c08074a7000900803616fe2400201807fc007e6ef438000a11f274000208002c501ba40801c100000da3e378801e080015b3d0a0480180ca86c0050073414005a46521800060833ec500058c8016,
  0x1d6f58001e08001b108ff04804808d054006616e3f000780800f2500c660803208043cf016ce4802e8992e000180800373080061f008311015c080024b01b648813e6ceafc018086d1a403c8444d3c005408000a70189a4805e6614e80018080038b0103f8806608009232cf76c808c690df40018049964000c29980c00360807de90027808028080001108004931831b1005004ec10001208001c133d3f4800603b9e0003608019db04be8480240895dc002a591b18001e080357b03ad2c8012080de290023f8805a08047e10077cc80480a8ee400940801a5100e9948036080045d01ede0801e080615700ba3c801a31acb0000a09a71c0072080028d080031d014b9900200800c2507d78880060810e470003348016080060700dbc08050080001d276860823809ef700020027ad000600801231001790804641c39400f63516d8032a0ec81402722d2f800054,
  0x998e40006c080006b9ed74880040801c5503456080060801c81012f0c805a145320012c0802a970019c88014080250100c260809608008718c8f0c801c080030101e63c81ce0801b2f12c5a0814a080139f0132cc8026080016725984080180800209083a5080669bf45c000a0340500054afee88000c0474f0000207c32400280800ffd05315480f0080143b00630c8344039d1c00a601978800423c0a1400504eaa5c0058041cdc00f2080002f216fb0c0fc2e1258001c65838000200819a6f00034080d072eca0006c03e208011008017b31a91b8804e0da28400640800c0b0fc39c8122080019903a400811a0800161229354815c035c44001e04091800220800fad0abfe480260802615001928810c0801091019fb08038034dc0006c440168001008064f10219788018080671f000a08805c137da0000a04203c005008001e700a4a48022,
  0xf28200038028d50002e8b8f6c009e282bf8002a13fd6c03820804b43001140820ab84214005c9177f400422c98d0001602bc8c003c08e29c00c003ad640192080e0d5000ee88026080386f0006ec8006096a90004808016eb00c940800c0800b658328c88078042938001c0808ab50007808008057f7000180801639176cc0803c0806a4b0017d88042080229d000afc809c0a0ff4009a27adb8000c08008f9003840801e080014b08002f901c5fd000203c9800012080009708000c5200abd00720751b80004080391d00531080cc0800593003e888192080023b02cd9c8038081f58f00008c8084080f535000a8480960586d0017e08024d90019748114085c2d500003c800c643dac00260894375000028804e1800025086f44801808013ed014254814808001a30936fc819403cf0400d2084366f0001a081900800ae5008f4080080801381006010804e08002ab009664802a,
  0x8003df003a4c803c0807b01001bf4800a080028dafed20801a0801f010420f4804e0802209006d70802e08010c904b7ec805408031210009b480849d3f8c002c542e6c001805f1bc048c0ffa7c0150086822d00002c81620820ee700128080f60800107080017f0158a5006666b9a8001c0800b9b0096308006083eb790002dc80780d3b840018080009501f5b480061e424800443aaa50002a03745c00243659fc001608003ad0056e8803008022e102cad8800c541290006608061cd0002f480b4080644f00045c807e2fbf2000120800b65125cf4801a08002510809c8864806f418008479e1100030466cd00064180b8800060800a9700501c803623eef0006c0ef62800362fa2f400f8080029308fccc801c03726c003008002dd552f0c80320305600022092e86f00000c80020a9e68001c263ca001ca3a97740016030f600060,
  0xb4dc280028089418006208001336be86484143abadc012c2ac71c006c0803e2f0025e4803a087e2690000a880140e5570000439db78001e08005c987af44801e080d1d5001e30803001f770009008169000062ac63c01860802b6f02587880de081bbb70003b4814608001c9015470803c08025f700f51880840807c690003708028081d37d0003c0800808015c10022708054837c5800060801fbb0784b4803408000492a8e74801201d0d00042057dbc0036080008301c0808002418b4c001c08000d308001bb015fb50020907a2c003021cee4009c05920c000a10ebe80090c0eb980042080030501b4bc85581901dc001208011050754e0801e080817f00ba54800c0e931c0026080236300e740800a34d424000e5a30d0006c2cbf880046080762d0085bc833605f040007401c1d8000a5feefc0002080004f08003f1046fc1002a,
  0x81db25000dc4830c0801aa700d0cc822e6da3f80108ae920801621bd4cc01da0dcdf0000c0803c710192c880580800035080004f046ea9000c08001bb0088b0801a0edc740016081219f000210801a080082300802480180a1e2400104585d4008408001b713158c806e08080d70031d8805204c6a4003c082d57b0001bc803008008ad224cdc805408000f1080011501c19500ba080038b00807083ea5aa92c01880360a4002e0b1990006e08035d5007d8c8012063f7000420805df10156a48022029d1800c00808b21005f2882a20f7844011879928400380803f0b00058c80280808ab3002c4c804404f714000c19db9c000408000c501487480260800dd3198c808010020820000eccda8c0024080155f00433c800c2518cc001e111778014a091064002208007270020108024080007f08003470b7f49000203aa6c0042080e6bd0001008052080179500ce7c8032,
  0xb1a3000040801e25030fa8804e08000c102202c804e04b69000180800a7f1dacc0802c080064700c458801e0cc29c00f6088fc2700004081800804541000340829a052664011e09b19003c20807f87002f2480060bcbc0000a0df2840090c15e4c0020080094f00eb048006080045501a2c0801608016c301956c80242413d40006227340000825897000dc06fd98001e1fdbbc0024080cb7100204c801808002b300555c8030080383306ce1c800818ce44003405aec400480801b3105ea1c80020a44de700000880040843300006080263b002874806c0a8521100000c800c0804fcf035f6480063000005357e28804e080029501aa84818208145f300047880360822ad70000bc805e0e988000060363cc000608335410002e8803004d778007808016eb2d3c1880a228aacc000e0806f83000368803419677000c0120e1000124ad8dc0020,
  0x59c38800141acde0005a0808dcb003584807608000c722800080860803335001e1c815408012410f723c81a017aca400d6080032b00b520806c026958004a080085d00568480b81ddfcc01d6080b2b70026c880887e163801ca109a5c004843841c00060257d8001e101abc00220802f5100cbb880781822c80038121858002808000df0bbc3880c8086df80082463aac001e08005cf003b888014037370003a57c5ac001a07d588003002fee80070080800f0071588018082731d00049880aa0639040034053afc022a021b6802a60c1bd5f0000048186080009714c470801037aa90005c0806d73005f78801ca53060003608083cb0074ac807e047ad801100803109047c4880a214fd9400a00805a950082d4802a0835d71000180801e0287ac00aa01d0300036080f3410032d480040805dc700bb2c8026,
  0x793ac4001e918de000360800b6500168c803610000292b41d883ba080a8a90092c4807e08068630019688024080085f0029708032085cd2b00028480360f11c0002442c898002449a1b000540801d09007a48801c08000c7334650807a49bdf4000a0808acd000c48808604ce94000a0cac680090080020b594498800265833c0024084603300044c805408018ad02572c8030080119b0a6474801e12311800241575d00268080254b00a0e0801e0e3dcc00260804627001468804229008c04f2080011b06a61080247f68680004174ba0003c2db6e8002c0803ee1029d708028080021d02b5008084080a5cb004308808c1ca3e0009423eea8002a080003508004550e4f850084085494100018c805a0ec718001e6a90a4006607a5e0009c0a63380026080ab890006bc811203d63800c00800cfb165618808a07113c003208018b301a600801c,
  0x31038c005a0801c2d124b6080240800c6d296148804408004c7039310800a05eb0c002c02b27c001c080023b02d03c800c0801bd90063fc802408e725f00002480540b4f84000c08050ed00090c80e6b5958002ca061084002a0c14a8006c080046300c340802808000650ea27080ea18cf8400126c4e18005a0f8bec0020080136d0142fc803408047bf00138c84a608001010231d081205e61f0001e0804e53001ed480460812f050041e8802a0800f670091d4800608005f3755058801408001a302864080780848af70000508082450ccc008a0800a13c15078801e84a794007e019b00003808060df0142308012bbb19402c8080085d0ff7bc80d2c71988000208014bd00e5548024080016108003b303f5250070080008b080010d0691a500120800449a43cb8800c08389930002d080263171c4001e08013911ea0a880708eb2280054080007174814080ea0806695000a5c8038035c6c0010,
  0x802359068bf4802a0c2c5000180306200006080224b006e74801e080332f000f588006080082100382c8004c7b81c001e080e903000408808c102e9000400800371c49cb0802038a95001d8080106900138083300800049080006d0b69a1000e09ef14001c1ae8fc00720800871068c28816e08053950003848014254644001e080421f0011f8804e08bb2df00004c8036475c60000a06216c0050020ad400d208e2b95000068802433430000ae503054002e0963d800200800a8b001dd881740962e00076080049308005db0061bd001e347bc80014080395b006a90809a080af5d001e6c802c080349d01608480420803cdf018940801808542f500035080660354bc008e080a6ff002e0881e0080cde7000318813408001c1046780801202ad940046073a10001a42f58400062183b0004e3df1b4031208001fd1908d081aa0800935526bc480de0304400016,
  0x56bd0002a080629500068c80a008004eb19b0fc808c08066cd000484801c1237d402600232ac02b212e0c800060802d1d00094480400989f55000024802a16a41800540800aab165780803807ffd000346459180038031168000c0845caf000460801c062f88002c0eb49000c4080f97700013882f048d1180016089bec008c02e8d400ac080580f00b0c48032080856f000338806003207800b208003ad005e1480480800cbb003ffc800c0801997012c9c80b4095a79b00000c802421dfd4002a02c358000c07af40002601c174007201a8d00082c5445c00087631b40012081a1650000c880dc080d0e70005a081b0080152916e0c0822408002c502172880ca08002870a830c801a022f70001004659000ce080305b01ad4c80220801525001530812c08002ef0062b8842e08002f503b0148010083c8bd00003c8012093978004a,
  0xa9902900000c8002080035f04d2a080040800083080052f069e590042329a0c00c2080bc1d00061082fa02ec0c02ca08050ef003b1880646d230000240e8c38006e0800551009fec805206c2e800a801c278001e08007e101c1c4800c08032ad065274809602179800987364980252022c3c0034032064004a2105680006080e311000c448034052a4c00300800335080042500549d0036449838000e082243300009480100a239c000806f95c002e8e11f0005408c1673000048802408023c900144084a60800dc700193480060801f4900284880040801837000ae0802a0848b5100021c805c2d9ebc0048aadc2c00a6ada9a8011a08d8e6f000024800c1dbb84000e0801da5007310809a01cbb4000201b06800943efd900026080232f00673480360809ebd0001a8803a57d7ac002008221b700020c802e08000c1021d68824e08019b51243b4801e,
  0xd2a6d8002ab6015c000a046d7000fc9f62e8003c01f6200056083499300088c81620fd4b003ee3d5714002c0413bc001208102fd00020880a80ab3c8d00000880880808c390088f8811c0897bd100004081cc0301f800f636c5dc000e0811baf000fe08040081742f0016e0800c080235902cce8800e039de4004003cd14003816c2d4001607fe90006838008000061700fc0034065e74001219a4d800800800e7d1282b880cc034cd0007ebccf5400340800e6b03602482f00c505c0264036f140040080c1bd00027c805021e21c015079a6fc027008050710016dc807c087f6af000024801205b51800080804c210009c880480745b80016140964003c0802f8302beb48012229b60001ed3cc8c001e0807cdb001ba880441683e00004195738000c080110b001200804e,
  0xf04d40044b0b9fc010e080599f00e46880346e079000269819ac00780944d400283ff6b4001a08022bd0019d0800a34f3bc00020802fdb009bc880e408018f5000dd0802ea7690400ae1440a8000c08001e70d6560809e080082106676c823e7f83d80458080009d04d33880a60803ba50026ac80320801bc5021ef8803c035ed00058ae5ca000540800cf777a70880060a515c000c08047890005dc807208007cf06d17080385db24000480800923002290804608afb4000c080092f001c14801e0e5710002c080049300e438800a0822091000204800c0916a40018080050927e6ac801a0801e4d004678801c4190d000862cb994002a20b91000760813b6d001c2c8062155c2000ae0800dfd00735480040801d7100c5dc804208a695d000018804e3317ac000c0226bc00360800f071069f880200802b330496d880180805a950003b88018,
  0x8001671c4ac0800879e47000303379d001e40800053101ec8819ea79b5c0086081b8750013c0802487be480132c9b4bc027c0834f7300017c821a243cd8005008000470800065044f69001008004ff0248b8801e222dbc001e572cd000180801e0b01308080c20806607016f3c80168c517000120801dd7002b148078061554001e080004907ae80801a080030500529c807e0556d0009c0210e8001252c69c019c08006fb01a69480020800115104038800a40f85400962d7f680012bb96bc004a0a60c000ee80537400c0080e1c10002f480ae68f29802dc109d7002100800d0100cc90806808077f3000760801e0801a0305ab84805a041c50000a080364f000aec81143c5cdc000e05e418004e0e3c24004e0800fa30284e0804201bca40012a80118004202ec6c0004080ae9d00207c8044080007108001370200e50004,
  0xaf318007c0800a6f0a7880803802281000060803e570012d480b8080195b014e4482c4048a740576dbeca00050080001f09c680801e0a3c64001c08006170fd9a480320800223170c48801e36214c0060080026900e75c801008077030014dc8012cb3f28001808052db0004f880240802b5502f31080140b2cc4d0000088048080625f002cd8800c02fe6000120748c4003436d37400a808004bd1019f480080865f1100011c80460800b5d8b3b18800608006df02570481703f746c001edb1b80001603102c007810292401f8080146b126e4c82ea087462f00002081aa08565150000dc8214066d2c006e843e68009c54c1f00016084c240012080aa83006e4080380800b8d76e7f080048043d8001a085fe6300002c80c601f4d800480800cb528cf18802208036af0028748006151ba8006c0800c5f002b50803095f1f000120b2a1c0006,
  0x1dafa00300082c22b000860840e0803259003034812c02be440036cacf40002e1de5fc004a08000c571b3108004080019918de48801e0883ee5000114802445ae9c0030080001d27d374c0660478c8000e080cce5003e14802808031c7002b4480c20811407000338800a53b6440002080433302bc70801c08003591ff57880067559dc00060b3ac0001a080cd1f009254805808000fb0a3a1c800e080017b08005cf0190c100ac08006a3386dd8803008003b3006b888008040ee800300817d490017f880460804b6500810c82fa08000a30d360881380a474804f20a77fc00f008010a3001a94800c084268b00003c805c081925f00181c806001d6d40022081354d001dd080200399d00018080127325a060801608ab1b100003c800e0802c09000b38800608010c1003c8c802a0801d1b0057888010021af80002080074f01f8c4800c1db894002a080230b004dd8801c0818d1f000b708032270214002a,
  0x3015a4004e080191b02889880a8093803700003880960d3e74004008009ad01dbbc809c9c7ddc00b038564c010c08011fb001c14801208003a1023b68800e082200300025c802e0800df3063e70802a080511100caec801201cea8003611204400060800139a7dd208008d4afb00048026480003408018f5000eb880140ba290000a080155f00581480060800cb3798c3080c2080307900db6480120804ce1002fa881623bc3e40436134a7800d48587d00064080428903b1a8805a0807e610001ec806c03b964015e080483d0005c081de08012970147e480360808cb10010f8805021e9a800041700d0001a08004eb010e448022080505301d1d8803e080298f00116c8078080011514c8b4800c3619fc001608004d50800565003799001a0cc7040078114e8c00400555e4001408000c126ad94801c7f2e4c0098080e8e500011c801008024f70033548192080055d0e3f708098,
  0x25e18006ca02d20004206e9640006080210d006db0804803fd8000f68aa524006e6be958002408685130000b08042041cbc00c001f8dc00a208058ab02d388801808002d74ddd28804c080066500c5a0801802ac90007a08002810066bc812c03f28c00cc49913c002808064850029c48014081fc630000ac84ce08183800ee08004b100d83c8048d452b4002c07be8c0010087f8e50001448012086afed000090802a78d824005602deb00028080014b00d7a0803071ec8000780a13d001800315300050045a90003008007cf16de10801c09a72800240802fcf06c4b0801e2dbfc400fe057b6800cc08026150077c08010019b6000980831e8f000190801c1373e8001808003cb07fea8809ed7206c007809832630000148030088d81b0000a480040800137050bd4808a08000e90baae080c808020ed00703083ae,
  0xd5e53800200803b89010fb88012081854000c080076d005d5c80720801cf318bb4883c408012410053d08342080020b01e1bc805a826218003c080099b040bc08026080016f094ffc8028080005908002870627b5002604ffb800045c01f0007e1cc0ec00201349bc002a080166f04b5c0801e0825bcb000094801c04ef0c0002080022302bcd880240801f990203808048080001f0800139144b51005a080125f1fd9fc829e08006830d5c00818003030000240800097451b18800808009eb02049880840802e19090e20808409ebc7d000008806c0845cfd00014080180806ffd000470806a38fb44005c174c5c00480b7adc00baae1a00028e08039dd00d9cc802802f7540042080015b2f8d70803008018e5007c50801808007cd004680804e0800e590013ec80320800a7f003e80803608011a5133bc48072080d211001a308018868f00002871b9b0004408030ef01524880344e7a40049e0d23cc0006,
  0x277f800200801b91002be88096262244007001ee7c006c08007c90066e48048192b1c016e0ef2980038a54c88030086a4580262080118100eebc8084023394006e08000f109a84080180800223080037100a071000c080166d001ec8805208003050253a4800c08001013ee17c800615b0d000c80800f590191e080540b338dd0000088042060874003c2309ec000a080e1d100511880260852ec50001e4806a066df8027c08001b1012cf08048080585b0018c086600804d65009780809e01eebc000a958590005a16eef40038080b6e30009a480060806401000400801e080095500ceec804e081f1ab000b0880309a508800120cc03400160489180008080037300c028802a351ca4000c080229f024de4801e1726c000060344ec00220bea10001e700fd400060801525000be880d262646c003e444d28001e0800463188404803a,
  0x74ed280006085817500003c804e08000df04e210800cb6d7f8001413b9100058080135d031e00800c080064701afb880020800cb977993c802a0888fb7000070805a055e940028080014b09f0cc8006080007f082c80801e080096b00d854806803020c0022080165500231080502e3c3000543073d8011408001eb035740828e01f58c02044aa7840294082f4bb00025c80e208032cb06a110801e239184001a02a1c00034401aa8002408002f505ba70803e080030102d6a4800a080042d005a00803008008bd028560801a08001df08002e700eef5000a0802af10903d880540804e3d0017d0802a498edc003e080092b01a920804e1f6b34007003d104005a0f73b000080800059162e20807652f7ac00060800d790226f880241031a0008a0833dbb0000cc80207558640022080095f004ff88018362e080054080109306aa70802408003f113303881dc0800295a311708004,
  0x16198800680d634800c0080006b0e3468801c08000e513536080cc0c9228001209e03400c20800b03022fa0801c07eaf800140800c0706bb00803006ad60004804f390003a28026c0014250f1c0028084152500029480a2087bcbf00006080620829c990000648036080021d02d010801208028f7007e8c80582c5fec00260f3a9004c62e9a64008c0804b13001e8c81564ab7c000c608054eb00196480300b99713000004800c08008e95deabc806c08001a5010db4801008ce2af000054800607960800440804751000790809c536d280022627d2c0038044af400f40800241080024b024fe5004208030fb0104888030091393b000018804208df04b0000248020130a7401a4085cfa50000dc800a02488805b808007eb0d4e3880126cbb2c002a08001c101ca10800608002230534e4801201a3400084098aa80018355338004a22f9cc002e,
  0xbfc580042e084875d000454803c08007cf0bde14803605df4000fc083e1af0001888006180004308b40c810ec56b60006c7655c800f4100000d1cd520c05620cadc00340808d79000474802c027fa4004c0801fbb05094c8048028494000c093fc2b0000248008059eb4008e01bc48001230b424000c0803a67070554801e185af0006c0800067080043f03e0e900f03221b8037a6e16ec003a08002690b9eb0801e082e4990001a48116080db670018f880160cb12400120801345006a9880143aebf000960811a730002a4801e05c4c8017e043224007208206270004f880421559dc00020801ead00314080160206dc005608009fd004718801e09a894004808003590247dc80700703740054080538700084c803e0800fa701137881740804a6b000430811a0804a0f00eddc805e0800469008940847a9783fc00060815745000b40805a263f040072,
  0x9e2f2000200800c8901aea080040801609001ae8801a0800b51003e44800408000f104b81c8060080018d0694ec800253a448001608101bf00015c8012080003b080017b04a5c9003808006df0090988034ae1230001208098a700a9a4800e9dfbd00006071eb400041d44ec002a3709f8001e2eee0400060802f4100078080360800653016b5480080800a6311a57480c408058d301dd3c8042080055d150f7880f81dd57801b4080af7f000660805c08908d7000028805834a7a801088105b8030808007eb60edf880dea2d924010c0859617000234800608098f90032b880d20789fc00320803dc90043f08012088d0c00240802285002a4c802467a20c002e01d6a00062080046308004a300ea8d000479d19c0008085bca300008c800a0800977003cf0804a080089b01782480a60815ac30000f080a20841615000114807abcebb800940a8d500096081c2250016ec805a08287a700009081c8,
  0x21468000e0808df7000a048028080442303b904802c05717c0052080050b003180806e080002b5e840cc01e0b06913000008806a05e61400140800eb700175c80400252840012080019102eb78802a0800b1b0019ec807208009c70017108018080321d04f260806608005ab1d541c82c608008f90991b8852c1cec30003205d9ac00280800a6100386480720816a410022c880bc080041b392f60800a0852b4008c08002932ed59c80040c9ad40036038a000036081569100050480de08001f707f30880064a8314003c08006df0093e48008081076500038c803692076800160802ce900126c800e080503f0005308010080042d08008290044d10008080076100dee0800619dbac003c08002c5010534800a080284901c848800201ab1c001809a504006488e3b4009c08001753f285c80b608035810260c8810e080310300095c82f40b7458700000485be165ec8002208000a7080033702d36d0014080002f28912c802e,
  0x84d9570000b480980800641322424802a0801541024f1080046d91e8007208089cf0001ec83a404f354009a080009508003c7031ff9004a1317f4020865085c035012f23c00040253d4004212dab800667a5fd400260a7e40001e2380fc002a07dc500088451860002008002cf0fc9e0801c07e2580032062be4001608afb730000788062955454000c2c2edc00160804c7f023010801401f0e800a20800c6109337481305f22e4001a088ec550000d08022080101f02031c80140c188c0010938ed40044080121d000ea4808a08068990054388034080044900408087b2080371b004744802a50ea480006080023300a9c48054080166d00482c803c083d18d000044803c0785bc004c057684004e0c6810005a0c0c6c0038238ae40006027c4000dc036c18000c02c190003e05c71c0046,
  0x64d04007aae9730001808004eb007ba08036080138b005e1c806608019c702ea9880b2080019108001990152c5000808c16a3000014802202b9500014080101f1554b8801c043410001a1b4e7c000a08015432106a8801e08009ef0d11cc800e0800fb5002630804c02c2f8005a08005770033b480560802231002d988010080014b7a9298802c080048101930080600800047080008b3a7b41000408001610d7fe8805608011a502e2ac809a216438004417c2f000840821703000248818c0801feb008e3085b2080283d00155c80ba0800a390082a8809408001cf080025905e171003e0801633245f24800a08005fb00c36080360812271001fd4801808165c70000cc808408080cb001fec80240804bf700297c8012675810003c0802047008808802a1f485c000c0800dff004f8c800c080a0c900381c8074080560f000f6480702b568400300de774004a9e3e88001e1ec464000408003e501df7c801408172b7001d848090429584001c,
  0x2949c025a080060706e348812a08027e300ba2480c2086b4710000708382080bb0900297c8018c38064003c486f24007208047dd012ea080680801ce100167080120ea2a4000a082d0790000788012082d5e7000054804824aa7c0062022be0004202c80c00780762a4001801b604005e08006171c43408008080023300c49080220563640014080243d00089c801c06dee40092080085d002a9884840801b8300156081ca9305cc01fe0800d8b00565080820811dad00072c805c16611400101c5a5c003008371d50000e480364ea998000608002930306fc80327b6cc8002215195c0038081e5bd000e0c808208007d307db80803880a79000a00800f290196b0801404a668006a125f34004e0ba438003808227a70000b8804e08877400101847f4002a080080f00232880c2080051b0044cc840c080002b4ba44c836002160c006c,
  0x31fd800340801525020fa0803808000fb219d308054084dd49000038802a57728c0100978ccc040438956c04060852a950000608056bb25140030024f4c005208000290798f0800612cfb4002c0995cc007608087bb001e60804e15a89c006e080da29002738802a0800371016c6c804e08002950c37a880046353100042080670301ded480140800191ce4c1c800c08000a319306c8012097ec8005201a5ec0038bcfd64005e080283f001c08803e03607c00ae0947007000020848c4440c8037801a06800362884b4002e0801c3302d690800c0812ff5000d38802605a67c0058032f7c0042081ab9f00130880061c2d5c00860888a3f0000e0801e419b6c00360803079006548805e080aa5d000c54801e020a00006006f0c0005c0812f71000398805e0812653001b3c80140e975c000a088230003808020e70006e080b2,
  0x8007c371cbf4800408004a98a1dc480380800455038914813608015c1095d3081a608001f70118ac806a080226700135080488d66c000020c2d46f000004811acb9f48032806d8d800980803aa9003c88807e0af85c00782d706c001877030c002e0800af307c6508036081b03b00149480602b0a3401ac0806b5900641c80fc1504dc007608d31f5000048800c080050b4a9f70800e08326cf00052480b208013df064a10801202e0a400960807fb500294080080801625003010806a0983c4001208000530670f8801208236ed00021c80a40800425008bf4812a2cff58010e0801645025b3c826a0803e05000ca88162b73b340026694f48003c080102504d980802a88644400100800035080031304ebc500540801ae30daed480060800167080019105ee490008080051500e2488018087db80028084dc3b000378801e0fb33400980291c4002e080009d01680080d40801a2100b008807879bb080030,
  0x80046901ecf88256082004d00020480200201d4002a0815871000da880f6080094f03b24c80220b62c8005c019fc0001e0ac984004208003590656808040043b000012080e08f004f148042080580d003d988002027e0c009a080080f027120801202145c001a0819880088080d7800f80806f11005d88815a08044f9015d14818803172c0096b97f08001c08000fb013f2080380ba85000723b2bac004c080224f000b1c80241c6f74000e08010930010308042d7dc8c004e0902ccb00001085c8080077300372080060801c4500129c803c3372e40006116430001e080904f0006cc8008d8bf54002e1cbcd80042074e14003608002dd0074e8800e2d97fc0006385af00072080564b002e9c8072080443f00068881507cf6580190065c28000c0806785000a508030230670000c073c08002008002c50226a88012,
  0x8005adb820a08004094cf050000188050c001a8001e080003508000c70489ad002e9463e000ae081792d0008f480a4080305b0524d4803c0800c2f0021bc806a1d9a90005c0807a7d002c38812c0597e0029875e5b000ea080014b00d92c800e050900003c02dc380064080006b02f340803208006f1035e04801608006c50035d0805013b350005a083111d00094480d0290304008001c99400520808d710001f882100862a7100007880661ddda401be1ea6100016080f5510061bc800e0808159000278805a08002cf0fd79c8028080137b00663c80b00cb23c020208000e308000ef3eb681000e33b66c00428f16e00088082255f0000f0815802186000c4080e2af0003488018080587300064880300e338800080800067055d4880c60f52b4000608003d7013ca08030080157f02150080466369fc003c08009353009cc808c0e70c400e20800a13125a60805008019a9000980800c,
  0x807b1900c9e880060ed64c0052756138002608001a5080040702d705000c265994003023c50c000c62839c003622ca30005a057be4004008fc8770000548002a451c800a80b814801780d3308029c0801cf303bcc080b259dfe400c20270c8004208002e7076b4c8096080a2a90087c88058493b18004208196ed00018c8006173bf8000e19a6b4002e0800f17007170806e0817d7100044c80280808f4b00be8c806e08002810d4f0880180812b6b0004a880220800949002064805009074c000c024e3c003a284d4801ee58942401a20237a8017009e7705000008802a0800f0706a8ec80340801b2501206c80260800b930015408154bb9ba80072086aadd00017480381598fc0016bce8d8006608002f53d32fc80d808001b771028c81260a443001461d37c4003408003ad01242c802608035090261b0800c3b27d8000c,
  0x8000c50131d4800c0805fbd00982c81080800481009ae480162593380014462d0000be08007eb00f92480180ee5b40008080baaf001b74806401b5dc01040801ec7006c0480960802f110044f88078080013718188884e00836a802e82254580006811f3c00460805345007e908012046914002c080155f077044801c0800281100554800c08013c301ca64801e0803325063fa880420802b4f001f1480320822ced000ec080280b193000c073cad000360adc7c00360800a990031f880d2106c5c001808407a500009c804417a30400fa0327a8008001b5980018080bd9b00ac2880580280c8002608050ed0124cc800408003fb02fa9c801a0800c6d013c60800a080009509acd481623889c8058e4e6b1c0126080035946d3a0805c0eaa88003021f56800161e0b7c001408385970000dc8034080010705f9048012188148001208004b101d19c800e,
  0x8624040060080031300525c80aa56459800ee0800b8d0028d483200afe94001c0801087002ea480b40800dd3008fac80f2082ca050000b882dc196e8001720c282c001e08017b914f220801a0801f7500887c800c0800cc70015c480280869ba500006c803e0808ba9007228800617852c004e080a6ff000260800c167218003a080002f25dd6c80c0080860900290480121725900002d39eec00120495b8000421e640002608016752803ac801612ee0800f608000c792f58c8002080009d08002bd02ed390018080489b000878829a14097401f235dad000a208059b1007bd4824608039eb0047c0801c02bae8002a44ac9c000608002771932d880660e7dec001e0815dfd0005a0810208003f112858c800211bef80022089de4008a080023905b44080840d4c28003604d40c000c080001f0d33ec80303f4dac00061a2848001208000710800371087e7d0014,
  0x801f9701413c8072080032b3588008062068a4c002805814c001403e7c4005a0800089080033b021891002206210c0024081283900012c804a080191514e6d0807e407cfc00fa041a00001e0801c730e10b480260800a57003cf8800401dc1000204e4910005e093cd4b00000c8002080028733dc908040aa8830005a08077d50003cc80265893300028080073700b8e080140801aa700b9a88088080052f016068801e0a59e40056080019908003f500a181007c0809b8d00d5a8801a08004430058b480064640d80040080038b0800607008a79004408090fd0079c0812a2bdd9c028402160405da080120d0074708008080741b000be08012080548f0044cc80d6ce109000140800f0d005738801001e978001ab8198c00120815fd90012d0800a1e30240024146124000e08073f30002188016059544001429344c000a08000c50652508038080113913b460800c080214f0c52b8802e,
  0x801e2b096fa8804208a32f700003c800e10fb8800040800655023c40802a08016c3010eb480027aca6800120bef3c00d20805f570244a0800a21035407d0080050300b0a4801c04df34000215f1d0000a08072b30096b4804e08005b300f3008078080188f001650800e0800eb1000f34801e1dc9f8001208025f900c134801608003ad03a488801208038470003fc80c60807e29000228800c08001eb06a86080140ab42800220807019000b64802c1d38e40060060f14002e0805d0b0003c080440400e8005e08003d700804c804208008c314fef8804a0814da3000914806464e00c0008080433900be64801e080049d079e50806408002335ad6388044065b00004c999c4800181bf9a800180804e2b0009488014cea52000dc2577d8008a0801fe100783c802c08092a100187c80580802be7035364805c0250f40082080529d006cf08050084b500738361240002e,
  0x80050300485081ea0d2d2c00441e52e40022047eb0000601e47400020594e0006405bd2800420804d410002dc8066118758000208001d30222d4801608018c7000fa8806001f9c80030081c45f00010880a405819000482b2c20004c084dcd7000078803204559c002a08005ad0073108010084f21700027080240801a6b041c88800e0d2484000a2ffcb8005c03c28000300800db700ad60802e11f43c001201abe0018e0821a3f0001cc8004356994001e5961c00144088de8d0000a885a008064db000858816405e370004608001fd00fa7480261e1b38002acb30e400300b8ce0f000004803008d15df00001480220800d3d022f808014080284900105880240879aa7000190801825e520008802265000267f986400160800cf7029388800e0802a97088c7c8088080010d0800301013ac500180fd25400ea08022850054488060,
  0x8103db00403080b2080687100021c816a08009d9028dd8800c0807dd500db808006097e1d50000148034472fbc001a27674800060803e87000b8c80282259b400420801a3f035c288002080010120d55c805abdd640004606da6400060821d790004c8807e081534d00122480e6080c1190007a0858008002efad436080d847c970005613664c0004084524b0004a48054080064d4ed2e480bc0ebe74000a18f3a800480506e8001a03f29c00045b47fc001208039bf05cd78800ebb6e040018080082700325c80048cba1c0084080048b0043a480300a7784001e8fa420004e1fe8ac003c195924001e1d23b00026063aac004208185ff0007c0804e08692c000a0a3e90009c0e2f380014080089f7977b08034080b141009c18806c080157f002d908036080571f0002f4809218c560028208dbe8f0000148144c4c57402e2,
  0x1000011725a24c03e051aa0002a092ef402ec29a1ec0096cde5e8001408033a100092080061e782c001810cb94000a08013ed09e55080020876c6700002c80a008001c100f7d4800e03f410003c08018131c14c8804c0b77e000f6041ba401560ff6a801dc080bd4f00481080fa080110b03963c801a080032b0ce9d880121069b4007003ae240032321800007c0801b7f01279880060810061000204809601afd0014602d06401ae224fe800bc0802b69004310802408008c303953880060804d6b00139c80780801c3d04766c800c0801345006d3480060e8868001008000e9050e08801808023ef005c2880180802467005ce8808c1a6bf000760801981001b6c802c6487cc00f60931c0055c01b0780006080a93100b04c80500c296cd00000480105febcc005a3a9638007230585c009c080017500df7480ec087d8400a2,
  0x80b947001338801408009351e8840809a098f9d70000248014080060d009dc48072080071fae368084e60833a67000584801c084406f0003fc8044080020b18abc480220f8d30009c081a0f3001c68802c084be00006032dbc005201fb300078136c80000c3c9408001e0813ba900042c80024a0978002208004eb011a24801e08537c70001f8802a5e36d400120803f6702d81080180800ec3001500800c08002ab00f0a8800e04d4c40064080048b210a14800c0816cdf000474800e08000c108001df12803101fc083633b0003d8803c083c80300006081e20336a4000608007550025d0804812ef00000c0a508b30000088030080033d00a768800a712524006008000c70134f480d4080cd0900017c82f808002cf9ddc1c8234090edc002c08001df3eb45480520b4ac8004a080576d0009948006c79c28003408000c101a5b0800808013bb323a2080040800f1701c3c8802649b464002e6b1e70002a,
  0x133914003c01e1ec002408005db010ac48056080022d2dc4b8803a1d03f4001a0805beb00cf40801831c1b00048080075119c5808018080002f8922108022080c70700455480420800a31001a5882ee1206b4003c0329640026082e21d000148800c019db0004001ef9000141871d80018080b2010002d88060081d6330004a8807c08020470d344080ce080a27d00892c82ac0801f0d00f93480f60324a001b001a900001e080051103320c803006887c00de080153d0e5bc8806408000672495a08030080443f0013808020b2ffc0003409203af00001880140800c9d53abf080ac184128003608040b100926480a4080b393004b5c802e28ae980006080007108001df1e5b5d00300801ec10075548168080128f1453a480de0800427008d308042080051500a62c80f208017f5002ee8804c0800329025a1084b208000b308000c5077efd00360800949300b80801c254238000c08181ab000450800e6fb5240016,
  0x1170bc000c08005fb00500c801c8d6f2400380842b650002a480180473d4001e08005570d0d30800601ff2400280a3f440006038058003008038dd0099188060080007f125b68802c089c9f10000b080d07be49000140810d630011f88022080139103b2448078080006b1376dc80602fbfd400da08085b70002008022080a4e100242483020801b0500ea6883b80583380194040520000c2d467800123f00dc0048034bac000450cc1c004e0803bad000b70802606ff04002808005770b447480d2bd9b1000364efe7c000e15945800340800017123180804e2cc9ac001e0815511001008801e0804c55000bdc805c0803d0d0008fc80d207c15000de911b3400760805387006e28800ca2c690002a07509c005003778c000408513400ae1af3b800500e42f800d05fcf5801ce11be3c03e4,
  0xb7c64400540825949000844800a03c4f80032d334e4004601cd2800b04496d800ca080368b0051cc806c0801b470277ec801e086fe7500006080020802501001d2480280801c450030fc80a28b294800b009e4393000008811408a3e9700004080182b0a90002e0801e1700264c806c08007c33de5ac80447c388c0162080031300f9d080d6080062f0bea0481320d608000181746f0002093a3f00130084fbd30001b0801208002f502e80c81ac194f240252021130006008000650a8d908022080385301b96c805a089421700004880120884029000024808c41b0b4002808002dd10ceb4806602ce8000080808cab00035080300228d0005208014cb0c801c800213470800a00800b2301960880420801f7b13149c805a080004fd638f08014080606b008bd8804e1167bc00a608042dd043f20815e08001cd0109c48042161f2003e8086398b0000f081f22419bc0338,
  0x800cb50b6034802a0fed300072093cfc00302217fc033c0800209008b748044080281b0075ac802a6f6238000c0f49a0001018e8800086c4bc5c002a02ec60005a08011e700cd0c8030492b0c00300800d0102c36c8142080a17d0085088188080a33100285882680801609017778804eb1ea24001e0815ee9001cb0806e080187f11d11c803408006f71f6f448054080044904e27c8096019a5800fe081d11d00188c80d60800035080006745ae9101ce08027a70008c4801a0804067028be080480801c4f003670800c693ec8004c01a5e0000e297bcc000408000ef01c89c808408001b7013b3c80440817423000214804209b46800580800463003fa8813e02b0d4029cc063dc00de0831699000668800c114830000c03d9e800ba0802335007814801c1794e4002a083c33100052880540feeb000421d552400ea080871d00058880f80f78b8038a,
  0x80103f102c208040085721700006082d808001b10992f0816047c6d00014233258001c080025701329081e808006ad021e00803608000d3080018d024b3d01980805dc101cb4c80400800dff10637480080807759003134803a0718e0004e0800cf100897c8014033b0c00220805e270299888012490ee4006e01a97800540800c0b20dcb080a030f990003808009fd009100807c08001cf7aed5880360328bc043403573400c4080002f766344800241b9d8000a18309c002a0802bfd057b40800603602400140813fb700017c808408041bf00622c80f008025bd00082481240800151599544816e080005908000714f8301002c080de190078588018a5eb8800107031880026080d6af000f3480e408139150000dc805a080299b0306b08058028860000608048cd03f5c480140800aa90019cc802206769800d49340400336d0da9402e08bff14002405b35c004e3d3ad00006,
  0x4dee000624e86240082083e2f9000558821250570c00e8082664b00030c804808000351d238c803e0a7d0c9000008806c034100001c48e478002aaaf10c004408231010000dc802a080227f009f588030080026916f8c8814a226e4c01f608af07500001881b87615780048024c080010021a980008068318007c08001d3c0ab90805c05f7e8006008271e7000758804608021f1003f0c803002919c006608062db0027608012080030501c65c801e0800139772200805409b05dd000018812c0802c57000900804e08021fb00f21c80f20803e33000e808240221c0001d205645401fa1746e8007c08021f500411080ea0a8c35700000c80200803aa500526c80a248dc88001e11f00c001c2f286c002c956b9c001e0d3b70007e080118342c28c800c080134315bdc48058029964001e10dd30003c0826c2700007880780800ce5016f088044,
  0x80dbaf003008855e0803a03000784800608000973be600801c08d0c31000018800808005b30d33d8800a080003d466644805a0ee110001801fec0001208b7955000024803802e2dc00ac0801d6903afd480cc086f98b00002480c6129e10010229070c0032080f6350002f880040801d3f0159c08068080102b01c9f080707516b00002615964004e0818e290016d0803a08003b311370c800e080059f0033a080e228d45400fe080059507f2a084cc07a058001410b3a0003c03f908005407f0c0002208024c50014c48036080b165000150800206f31c00280800aab068a6c806008089270030fc8044028c24005a080014b1f30408066080892d00af6483522b3b300036027ce4001a080229103ee90801c203c280024080002b1fafd0c02604975400160801d230111788014355790004eb19bd4001008c8140090074cdc000c08005fb00dc2c807e,
  0x805071007844801c575274001455012c009a0800cf77b7ab8802489bb6000080800989849910807803d6a000180801e95006d3080300802fed0518b080586e39a0002408006490fb4d880740802089031d3081de0800ae540b78c80ba08004ff0219c08024035e08001401eb90006605d194001e0600380010083308f000918805c0808ddf001a90800c0800449005068801e419a04000c06cac4003c0801327001e4c80220800ffd011268823c01a59001ba08d6cc028a080100f078b08800a02c07c011608074b7000a28802a0800fad01ab64802408001df02465c802e0399f00032650fb40172cae3a8009e0801733002c14803a08025bd002f58801e08006a31f6c74802608018370655d080540807e3500948880880807f3d000b588014080aabf00751080fc08055b1004f888040080654d0008b88018082d4cf0006d8802a0800b573d8bdc806808011a12afb9c800408001cd22314c810a,
  0x80147104d7b08226080046906b5bc803e08001854674e8800a08069170016ec8066080ca09000408805a025b5400320803bd1000590801c5eebb8001a0800337b61dfc80361730f8004284d75400400805107006f6c80d88194a40048080018508001bb01e3fd000208010f1000e30800c080637f01cb98807e09520400fc193b5c04ce0a58f8b00000880a20801f6700db2c80602739a4003408066610006e480120800053082848802a302f9400600801c4b0140ac8024081710d0002c481340bbf84003c0803ad50011d480c6080089bb9753080cc7c2958004008004b13d40888084053bb0005a080191504c7ac80482a14c400c0203c04003c080c95f001e24802608000c501676880481b5ba8003a06984c00082a3eec0028080014b04ffec80120800b2d1ce7e080140804253020de8812408013492e3bf0800c025308001a0b8a8c039a080002f08003f5135e7101ec0800049080006711c329006e,
  0x5481c005a08000256fc93080b60802d890061648058080002f08000970e63ad003e047fd800160801ddb08d4ec801a0807969016d78803408069b50003f0800c2dd6c80036117e04000617a6c0002608039ef03e7d48010080006b4af85c803c01adfc007e12612000b008002efb99b0080a8080128f000bf082a409592800ea04db8c008690d688008208005f307833c801208062ad00df20800204729c04fc07590c00140812bd5003874806a1b5a18001a0a210cb00001480044bb7b400bc080116f003044800608003472b13c880241a2960006035bba000300a40c00004080585501345880140923a8700001080280578400084080f6cb002cb8801826c5680036080065307d6c4802608000c504e6b0803c0800371039b98805e01cb6c00da08007ed0160d88286b725ec001a03ebd801da0800fb300c3c48190080088303c2dc80d8080005906c60c801a,
  0x84cf2b00004c825e0eb748004c08001af057cf0800605427c002608000f108001fd0125c9002e2789dc001e08013bb063f00803c08017cb22723880260838cfb0004948006081c14b0008f080f408091130038e8800c0947551000030807401d49800303dbae800a0080eec9001b788212a6ee14000417cb74000605adb00078ca9f80003605ff7c009c627cb40020080095f021f5c80e4080061101276c801801b244012a5b21b000f259eb9401960b19c00050080047f00f5e0805e080016f015cb4802608001df0bc81880a04af088004a44bb3400420801d71001cc0803a080bcf30004448048080035b301bb480540854bf900009c80503db8bc0036080015100b9d8801610acac002c080417b0053bc801c08004d50217ec815e263b7000060a1e4c057c456de4003a0803b8102bdb8800c080006d0547808020473a400018080135d00b4108016,
  0xff11c004c080f03500126c80120801951002838801208001910204cc80020803e87038060806a1397ac002462529c010408008cb1def04801c080035b01c8e480d409776c0004277adc014a0b0280009808001fd60fef0802208008ef00c5f481c20801fa50031088026080040f00605c801e131b00003c0aa6f8000a0805f9900027c80380bfc2400161603c8000e5ac0c400240808b91003df4818a08000714c06e082a804bc5002a6020e0c002a8bd93000220800709001f5c8002b9d2780034080018d080025700b1c1003008003e500e2e08032080c57500067c808e080ecb9006a208078086d72f000090803e0800b3f00577c8060080049dcab5d4817e26e3f80014080078d004df0808849a880002408009a300a54880680801ae300177880900805bfd000878810208bf4c001608b8339000048803c02d660003008000b30486c08048146a3000302620500386,
  0x801d630fb1e4803e08000490d295080b40805903000868802a0819649000784809a04ae80000608020ab00222c80064a55d80072097b52500000c8152bc512002ce1331340320338b3c004015b934000ecc62c800c408005091261e080080800137030b3080100800d55002a9080365153dc0012080038b0122a08068514bd0004608000b37ae5e4802401f284000c0801223019c5c802404fe5400022c6168001c07abe0000c08001cd01669880480801343005fe8802401a4300036080f07900624c80020802f4d01328080baa2ecfc0046062e80005408fe707000048804a080199700147480960907d800900800347004ef8805a0d1edc006c0803e0500058c80ee080080f1b2a9082d20800fa304ee6c8048080606500084480e817024400320eb5580010866d48005c08006bb00a030806a08006df01335c800e08001e7080026b0587e104c201f48c006c,
  0x9e7e401ac0893bc029e025f380164a009d00052080160f0842c480120800287015fa880d45d818000280800829004dd0807a08014710135348052080ebed00127880600844ca70004388008080bd410003f88064080099b02520080320802653007b7c805208003a900bec8805a50940c008c08c2d19000014800a18715800300378d8004a19f64c0066080844700161880640be1d00182a5a21c00d6080068583e0208170074f000034080564d028278806003f9a803241c55100236019c94000a080245f001b308008264100004208083b9000af4800408000e5370fec8020021d0400281c50fc001e080017b41f5c880261bb204000a080097700418880b0081979b000878805408004bd0979c080785e1810004c01d388008a64e1a4000c082c02700039c801e0800565042c9080381ec9e0002a0807183017b94801e0808d370011b080b2,
  0x24b1280148080013700c91880cc0807a57001d70805008048ef000710806c08381d70002488166387b4c02420398a8002215384c01ca08000f1080023b1402d1000418fa6800260803f0d0031dc801e080763d004360805203d9bc006e05e22000b20838b7300009c8062080dbcd002fa880700800d0108fb0880063933cc00600d6eb400ce98d7300036080316d05303c80b40803b8100f964809a080118309514880de08074b90025bc810eca9b30000c2e86a8007e0800a1f1dd9fc800e0745a000c608419e900006480de7d7cb8000c08008bf06200081b4080016701ed988282080ac610034d480060801aff010ed8801a081c9ab0000bc801c080acf700057c809c08000e9181b248050027a04005448ab1c00120800a758f66c880040800a67010110807408020c5006158808a1d650c01a82566a4005c04c774003a0801ea110864880140803229003370805a08270e90002b480e8,
  0x3895f8000e0afcac00be0804a23000900805c25f1c8001e08007d3272ce480460800853011880806208017e900095c800c1ec2cc026208b3bbb000060804a080085d001c9480d61b67e00024a676e80050d6bf68001808079390001d8808808545e30002888002080062f01b904800c2b81ac00104d5a4c00aa080101f2bb72880821250c4001e080198105e188805c0800f4f002d50800408001671c381880f601c584004e08008c32d0ae081c2080634300ee8c80f008235610000cc83ea5b7958009ece77cc00280516b4000c59adbc000e2c57f8000a0806b1100360c80bc0769f4001208013d5002ff8803608000fb2863fc800677ac4000d00803bff003d208002b7d5f4009a0810e2b003ee880120801b4700444c8002080050b075dc08012372b8c002a0c5528001e4da37400be06eb50001a0c91e400306a2c7c0162,
  0x8017770032bc8030080082933e4c4807865d25400120c2ef00028080004333f30080060803c6b00876c801402be3400180800ae706346480660801a05000d7080220803a3104fd4c8032080017b0800373009e6900307302680088081e21b0004c88098080132d006fb8824c07591002ee0bfbdcd000004819e2229f801ce085bd110000d4801e0800277535100805808001b13f65d0804204131c000608000a36ffb408068080335b03b570802402f7f8002e08009057660ec805c080b2c7000ecc80100800c6d0069cc806601f338000e0df39c0064303f0c000608001cf096ac880180800655328c988014080075700a420800a3d12a4007e08000d3021b10800c09e47800140809a8b00b8d0800a0b9094001e08000b303b1c080d81b1410004a0b0b04003a08000951fd808811a063e040002092c9001a2080037708005c9004f2d0390081ca7b000f848018080351705825480c21891b80010,
  0x800517007c588028943908002a1a2e9c001e080059f0b3b9880901cb3d800ba08001d301113c81c21376a00546080705700de0c80b00217b400305d81ac009c020fec00300828c8b0005fc80be0800281855180806018504000380b8ff00040247bf0001a080267b000fd48018514114002404480c0072205b400016080374f000f3c80120808b07000e7080543892c800380800c9d013f2880660801ae301e064801c080025900b6dc803e0802113004bc88012089b47700001c805208005150087f0803c08001914ee5f8804a0800821001bdc80241a6b340036099ede500001080a66e832c04562a7d58052a35b634001c01e8ac0018063564001802292c000608005a70d4fa08050080028d031fc0800a080788b018f84801e08010a302bcb0801a0377e400820803fad003e588012080156b047e5c801a029060001008003d100c6c0803e,
  0x80085f02964c8024083a08b000684808a0bcd30018201fd3c000c08096350021d48004080dcd500039c8014a11c44001808d9d40010a081bc002c4dd854001608007f708a390801808016d302e920800e0804c4b002f8c804805ab2c024408000c501a16c806e2c303001080802f0b000e00801008035e701cf20800c080028700ea48806008054d10014e8800203c0dc0004080002908004e118123d000e080033d0e78e080340800359080048100b47900680800493239888813c3d8c9000aa08008710156bc80e40820d6700083c84b4081949500240c800808004070c4d748022081dd590000d880424439dc006c08005ab0cffcc800c03eea40054088ecc0012080a289007818801a021b3c000cae615400720806c65007e88805408005cf1f87c08028341c7000ba3b6e2c00120801d35009f4880082e6d780030081a33b0020188036083154f0003ec801e08006c50028c080b2080026902466c8002,
  0x82bce5000774806ccc6a140030080121f002d0c8038080046927d30c80cc1655a40034080022308003470120fd006c219cfc00388742d400780897e6d0000f480940337ec06ba0801d71000930821008024cb008af080320800dab001094800606afc00006081b37f0000bc800a08005bf0650a08012083525700060c8012081ab13000708801844b39800960803ee10040bc8024085b54300003c803e080214112f848803c0800301005fc080480b381000220801f0d0a09bc802408001cf0800281074dcd000e08005c900405880e80fc558000e080233502bc6c802408004cd0e482c800c2c77c4005a08015f7005b48804c08008059f36f0800208003df5458948156083e3f30002c0805a134b540012125e58005a0805fa100a94c803cae13ac00b8229014004208004195e03f882848888c004a279395c001e4ae5c0003e364fc4004e080244308d428809a0c762c002421c6cc0030,
  0x80357d00aea0809601f30c001c070e2400504ef02c001e086320048a080006102cdfc802c04f1bc005406620c001c12c30c002605879800040207000008080285b02b570801e080c7a5000dfc8018d4808400780807b190003148040d3f5b4009c24a1640042081631f0026e880bc080097700f22080fa5a7584003862837c0004046c2c00200801db30009c4803002efc400540810b790007ac806c0821da500017c80820852f0003c08001073c7ff8806e09bba2b00001480ae4bfe20001c0804ed701d958814c08128e10017b080600800b152dc0d080cc081792d000bc8807c12ee8000fc234b28055424b060004617568c00620805a4d001df08096080a3db00394c801620cbf800ce590e84000c08300650000c4801008020fb00ff548018040adc000808440230003ac805a0802629000910803a50eb840018,
  0x8bcbfd00005c819c081dff30003fc80143f5e6c0046701fe8000c9e7420000c09df680078081cd80006080201b000ce4811a030708002a0bef2c00263335f8000a7626fc004289a42001500800067275a008078282510002c07db5800067b0ba400720800eb701db488006886fcc01c6080118d1cfad080aa080c2ff000db4801602be300014024658003c080aefd0041f0809040db9000dc40579800062c804405b808017b91bd314803c0f7974000e0800a21037238802a08059ed002a1c80360e10e8001c1f4610001e3b9c1c002a08006a30056a0800e080028daad65c80480805efd00134c8048080741b0078f480a84cbb0c00168a544802d608013df000b94800608c669d000090801a2508140144cee8f400180801cf9001fc48016ccca6800cc080010767e480802c080634f01d3988024,
  0xb3cee000d80840ccf00045080a80806e9f00c960800808301e1000410809a10a67c006e21c440005e08058c100171c809c3636b40006da6c400054080052902ac4880c20503cc00d2551890001608006a3021e9480a82321f4002c08000612057cc80a6080013908007d3011c71001e080047f00d44c80c0080006116dd8480da08002f94181e080163d51bc005a0800101080013d058201002a1b237c00960800053105d80815008537670002a0820a09728400aa080160f05a7a881300801acf09de7880540f38100024265ba8007408006f7003d40804867a3b000640896a33000018802608001513b450c804801f9c4006608bf9c500004081841f8168001a1dc24c0018054aac002a22eb80006c0f4f4801b608006071a9a8c80120d4098001817f498001c0809787000c30809608072e300029480b601c2e8004691d184001a162938041a,
  0x80153710479880060801fa503784481da080800b008a3880100813283000228803008123eb000a6880c008007db002e9880b4080b17300027082c01c44d001e419b64800da106f9400e841cf64009c0800209007bb4800c080079f0601bc803c13ef0c00440800cb5001c1c800a08cf2f90000608002080130d1ae7bc806403017400e00730ac001e1ec5c8002408005cf049570804e045bfc00100b67b400e01e5a04005208004bdaa0cd0801836924000260800d3f00d6e4808208001af398790807a0801bd900266c82ee3b3ce0006a080014b08008290106bd017c080022d0103c4815c080685900083c83720860ab10001b8802801bbe8001402ecc000046981a8004a01a2e4013849ea6c003c080f5b100035c8022080041902b69880060800043080006b5e45d500120817daf000138801a08130e1002a74800a0814bd3000a80802c08b2201000088805413e280000a01f6ec0006,
  0xb930801000802e8500c948817c0800035080017f05a401033c172a18003408034f10514e080b0086929b000140804e09e7bc004601b3d80024080205f0017d080bc6534c8009c0801a210033a0817e080009d08002830632f5017c8fcd5c000a08005b3010248800c080eedf000a80800c077dd8001227c4d4006008ff1c001a08006530198d08012080142f000c4c804e1125b0001c080abd3008898800e18000116e7dc4806a70813800600802b6d05fce8821032a4c80044058700035e0800e5d0cfb4c82220800269040200805008018c102c3e080480800083208a508048026ec0004208001e72426fc800a9b01a800924428a400040800a3911aaa48020080018519cae4802a080025700b738803a080944f0003fc804a0800edb0169a0801001d4c000aa080156703352c802a0800599053848804e08078590026d48036085fd19000290800601c19c00460cbb3800180827fcd0001f88068,
  0x80025f235d8480841ba44400d014571c045e0800c250aa4b8815a0800293091b24815e08077e10012888022080063d35e4c4801a08006470073d080be066ad40050083817900004c800a08026c90204008024157db8002608146a10013f4800661ee60009408baed100004880740995b0009a08000433e4abc8032064298001e1a9bac002e04cda0004a08007cf006d0c80422253b8017208003f5285b1c81f4c3d144055008480400b60801e250371908004080067f03952880260802fab0040dc80460810a830052b0806203df7c001226d9380010080008908000d33ffd090006677c1c003c019e2400184eb8140014085f5630000d480b2af91e8004205817c001e0818fdf0012a880024777b40028080148d0031ec80b66396b8008408009f503e980808a068a2c000c0800db7001f9c800a0801d390009c0802404c9c80050080280d00e4988030,
  0x803e810092ec826a080177b01f0408078020530002808018b31f24808096043cec002a080065b2a5a0080120698ac000e0807577000ac080640837180032080010f1f448c800401a424005401fd6400060800b5d00f828800c859bc0000e082094b0000c4800a080021d3656d0807e01f2fc022a2a46c000544159b800b40805b67000710806a320b5c00d80800e5703861c804e08000a70256b0809206faac011801e50400fe2266c001da061c54025e08007550cba5080060374d4001e318d880010019ed8002a935a24001a4af5a0000a0803191008a9c805a048ac8000c06c480003610778400060c2bc8004e04c344001e0800b3f003870805401e64800500823b7b000088806c939c70000a01e30c00540db84c001e0835cc500013880362488a4009008b41c0008,
  0x80043f5a44f880a808001df0b0b588192080efc3000e14802a4c6f40001c0800be90926e88048080013d0157c88024080125f1378b0807817124000122da46400320eb2c8004013195800b604a39c008808a354006c0977577000024809c0c34bc00ba0800aed15e3e8802a07f23c000608008531e457880020801d530139ac801e0812761000118801c080e6570007e08068052f7000d001ac7004580801609001fc0803a080007114b734800e468590001c08001af1ea518803e084bc590000ac809c08005151343a4800a081846f0000f0804e0800eb7327f0c800208028c10009108004080015b0369d880960801159176e8c801e0800151a2b2e08018080e329005d90803e084bd1900035c8066ce26a802fa24d3340090080050975eca481442d334c0046caef000030080457d00186080660a377c0048080107940d154801e0804333000d08805633a00400ee04c9800176,
  0x80085329edb0803008001911189f080a02c9550002610177400342e96ec009c0802e9300b1fc800c08001eb013344800c08012b300ce648050179dc4010c080000d08002951464b500f20801ec7073fe8801201da4c000408022b70008c4803007c464001a080268303be58804c083674900024080300800269080030100fba100600867055000120803c03532801a6179e04000a0ff07801e20705340246049c58031008005c900f198800c20c4c0002608050030058dc804008d4fe300005480ba47e800005a130df400060813a570006c0800881c7f000100800ab50137d0802a08031ed00369c802020ef3400100265bc005c08001c9082fb48046036d08000c080098f0183008050053860002408042d30003b88010081ca210009a8808c0cf7a000783365b0001808010392c80c0805e0800c1100131481469ea0080112080013d4d759480c80831c8700007483de,
  0x8001e74ea2808030080080f01946081de03ca2c002c08000ad056dac801c08007eb2a867c8008080033d007c9480186b747c000a0800fb3001980802408002690a5d38829445ce1002f40808d9b000ee8829408009f70de900803203f8b40030080387d00050c802447ac7c00700800469004ac4802c08006bb02814480720f5458003c080d6bd002020802a36b7bc0028080007108002931a4f3d003e0800bcf0083c080060809cf100097c801014bb3c001a48e860003c0801a6903b6c8803408000b309db00801a08010910091cc803c400a0c005aa76060001e1c20f4002e080384b0044b8804208013c3002814804e08016d32cffe8806e080015b6f2f9c80360800aed0239e0803c0b704a500000880fc14b03000760804c8d00f534801405435c0366c9ae10042c08254f50000c8801608005770035f4801e080079f633570803e06f044004c2ac90c00540800a3937afac801802f064001a,
  0x7d204000408863e700009c802c0354f4002808022f7008bd484d0044d6403960802c87008648800c74c3b00060080006bb445b0801c0801db700280880144025b0000a01a7b4009c0804a390222b480242ffe2c0072128e980018080134311ad38802c0800f430404b0801e08006070dc544800c071384001e01d7a00010c19bc0004e087fa4d000024801e080017500a548805c08123df00091080160801e170051b4800208012d100130080880801f0f0163508048080002f08005f3050e21016e0e8524009c24798c00d89e613c01620800e1d020ef880ce07867c01720859e9f000078817408004c110b27080b03b785000240802d1f00ff5880760803457027da4802a08003a1006a38801a019d84000a08006f1003fc08066134f0400507ae904001e0424b8006408002c5014a308062080005904009c814404e3c40030374594003c08173330005248096,
  0x82dabd0008e880540471000134024cb800581493580102086cf35000174800c08c7c6900003c8008080201b0008bc801e080080573e0808036080031300abbc80c68207f800fa0803cf100ec7c810408002f5022ed4807803f2b400d6080bc990036f0821608021b301dbbc8020080015101b6d48078ad690c00180800ae519d98c80223d272000aa022d0c000a52ca580050191ee800c40c1bf0002408032750044e88026187fdc0024080676f003bfc804c08007c31b83ac81ce0800a3916ba80833608010f10011ac80a82effbc0020044554001e024e98001e08021af01a09c8060080096b00b02c80120816c39000178800a4647fc001a4ec2200004080024b10f3c8801a5a81d4009ab94a5000ba08097b10001d4803809999400de08003df018410801208195ef000ba4800c022084002e0807621005058800edb5ad40076080015108001bb013dd10086,
  0x8024f7002bac808e08035ef0081a88168080020b009f788014670ff001480800425005280802008002592c564080640800427006e58807808012cd2b0c0880bc100002f0d47b0802a16205c002a08010e700d058800a13b2f4001208036e300291080384648c000340800db70a9308805408004190035d080ba0ede04028a0809b63000fc8804e2e1384002208002a10a8c1880300815b41000168800e05e1a400787aa1f40102320608029410000ad254ed0801608012df03f15c8146080011b1c4cd8810808052430003b8805e65d15c0006076e60002608055fd00997c805206e4f00006277cd4003c084616f00003c811008010a5004294806455efcc005a0acb90002a080004708001cf05e6a500d8080e7490005dc800e4f88b000041e6348002a0807bf10023648048080a5fb0022a4800c1759a401c8080282100477c80180328740032233c98000622ff24000a,
  0x458e7c0022d59d08001e4b38ac001e08025b1013c20802c08086b300111880420900dc008a0801319029ad0800c170198004e0827bdb000074800c0801543220cfc800a0857f05000090809008000f108007f70160b1001808006a30653408030080d12f00816081f4080009d0c2c1882160800df32358148094080ba550009cc803208008a5004f4082100800191130e2080e40511e801440810a030002b081d407d848003008001395f8c48800a08012c101452c80600802b97000e3480120800083080018d0d929100080800abd2dd34080340800b2300fa38800608072d900809480380ae8cc00283856a4001e0871993000030803c087a3f900004880120806719023d54803c03ec1c001208017cb0f3d68802608001e7bc098c800a08003ad04c7b8802476e8d00006084f5d700003c804e0276a801103ccb9801d808000e3068148803c083680b00030080248b2dc800489ed978004401d26001cc98ab2800f2,
  0x15efdc0044080374f005d2c8010080337f01620c80446e1c14001675a2f00008080150b043a60809c08023330031b8802a064424014e9a49b803b6aa82ec010207977801de080986b000474806c080015106317480200b9dd4000a0800595006360808c0801c550210e8818608045d9001cfc800a06b14800020803a510046cc801e11bec800340800191011f40804e16e9240038a37804005a0eb300004c058308001823a10800022694040064080263f049f5c808c26a49400540800815012ca4803a080023301f48880e6d82f540082026ad800f0080094f296bf88080a6970806b8080f21b001ba880120801381001c148032074d7000480830745000500800c081120d0002688046b41f1400a80800d81069ec4800e08041cb002fb080b43828880012080085900fb8c80660eb0b8004e08002bd005534800a14a6480026,
  0x342b100018244080068c080019906cdd880060800737008cb48040058074006808060e901b46480349c435c0084056f4c001408092d50008b4806408037df000d7480f2025a4800ae0801ad700764c800402600400021e83600040048de000780800bb974157080326cb044001e08035e70004d08006a5e92c004608006d92931a88060080018d0514c8802aa4ff9400269f6028003608014d5001dfc80120805281004198801e02ed5c00880802b330150fc802a0800935001d8883b4332c4004da04fe8400502bf6c40018048844004e105560008aade2ec0046080087100780080080800b23109490801604e444003004c9a4001a752e9000640800fa70060a8809c7d39d0003e3d207c00420800607007750800c08032cb04f3a880040800b510d3350802408002cf035d188008083b315000148800c080011b15aae0800a,
  0x8002f5164664805a080266900c1508008299f000064034f0801d0080110b0081b880540801145007310802202957400142b65a4001004de8c0054080629b000444804430daa4003c3195d4008208de66d000078806c02c8e0004808046c9027150805c08002a108004ff0080a900c40800abd005c1080ec0ae1a8014a45f9dc029e0800dc9011d488114378fc0002a0800aab005634802a08039fb04d628800876e3e8005208096cb00093c801a1cfd90017a08002232960b481a81d984400f225df18002208794b1000084803204ba6000ae0c32077000004802e08002a5077ec8805437038000440d4918000c030860004e080595d0016e480e806321c01be0800b15009e08801603d914008c080151f006914801e08015bb006748807c113b80009e57b8c4001c3dfa7c002a0800a9f033cd8800204651c002e08063770005288054,
  0x514bf4001e481a98002a08120b30001c48034080eeab00024c80061000257015180815c08010f300373880060801d9f001e2480300806d610015e4808a08000f1490548801e07d6f4004e08013f9003e708006443f4c00320813c69000100800a0668040024080097749fd04802c0801b2f001ab4801008be0c0026075be000280800d8d02d3908204080020903eb388240656b9802ac874ad001d408060bf01834880500346b8001e01f03c001c0d9b0c000208311b3000170802a0802c2f00115c80547256ec00460803aa5004518801aafb34400720474100010080540d0343b0806c525df80020086e180072b2ac0c000c0804483034594803608055790147708100080b7f500ad7081d60329ec00042e3d04002c0804f2d02462c804210fb20000a0801b05023ae480621feb08001008003b3050448802008058df0005c883ba0800dfd034d9c8058,
  0x80409101f0048036086cee30000e8801048d0c8000c088ef6d000090809c080087101dd188020029518001c1a77e001100800137014000825002cca00006080033500606c801a080164500a060807c080085d0089b882e8101928002408006d91de8308002080089bc184dc8064080013d0116ac81040845697000154836001f664003691bfd0004031f950008c06f21800a2061264001c08000df080028d05bd6500121c9d28007808009a3005d4880180802b7b019788805a080034700d4c4804a0855e430001308022080eab90021e480202d0f94015c06995c0024080994900043c807c08004c70181bc80300809de70010a4800e08011d10049a8801008001fd9645d8804e08002f500537c8066063e70006c0802db5022a28802a080039703ec4c805a08164110000f08044080ef45000688809a0802d6505d1a482122b4890061e024f5c00040800709009e94801a3f6e780096b697740084,
  0x3562400b849638c011608000e908002e308f34901b00a869800880801279006b5880f23f994404fe08004a92989e88036080503f00d3b4803a080308504999880300801ab10048a8801208147410007d480180230ac008a08006df00c5d0807808006bb26bec0800c084c5a10000d8804e095b14002608005172c71c08006080251909230c8058080098f00351c8008080337303cc1c803a0daa0000240811f2d00058880c201bc0400060825ad1000178801c30000034de390c03e0860a8500004480400800b3f0470ac80201988cc032e080d493000798830010747803620801ecb002aa4808e1b3ca80002080060d01526c801e08025ab0069f880421bce74002e769638005408008ef005430800e3493ac001e0801655009ba8804e0a1d74001c1333a40018094aa7900002480320802e57000a30801e1b265c0012080079d8489b080900816f61001d50801008009f7037d70802a180005313fddc8044,
  0x69450c003c037a040014081385f00010c801633c7200008081f547000310805a0800f4f00e03c8088080715101758c816a0801efd002648800408005990058b0800643524c003c08000ef080028d0ebbcd00e60842efb0003208028023cd000080805209000ac080e89046b00078080098905208080aa08fefe3000014803c08005db002bfc8034042f6c00f27a0de80060d5cde8000a25ad3c00720800ec3651870806253d6dc00de08007b501729083462ffb2c0014b6000c00f034585c006a7c5a0800480800c910057a881d008004cf00707880dc0800115035fa080f8080ae9d000250806608005776c083c803a08016d3004890803202db24003405be2400420805999000960801e08031c306a4dc800c0809a4f0001bc801a0807121000658800a08015051d9ba4804208003f100aa4080ea7f83cc001e08001670241b08014b3ce1800180afb139000008802ad70bfc0060,
  0x6236000be02e7c4003e081d880010081495d000258802601d4bc00240800b1102018c800408054a900039c82340e00f400308087ac001805289c005a080048108004fd00318100800801ad7001880800c0531080054080085f00ea4080cc08010b11eba88801c080d1b1000ff080c008005d100d530802004af500040080c8570001508020137590007808000b5080046902e18100fc0830e090008d8817408016ed028b2084de0871a400c00bc90400560e564800ae150c4c0010021ce400027c3af8008a199b74001e0e3e5800040467a0001e0800a850187ec8030184e6c001208002f900d1a08018081edf9000090804e5a71ac00080bf89400288efa4c005c0eef0c0076085c2a90000308024080235307dad88038080d3c9000668806650209c0012080022d00b8d881180b6b98004a01ea8400ea03b41004d2,
  0x801e4f00180c80260800515db251080100806a8d011d3080200223d000580800f7f001980802a0806e89000a8c813e03bd9001a0117bb0005e087fcdf00002485526940b0015c08024170011b8800e025664000a066c480026caa29c00660803d1f000490802a32bdcc001e2c3680002808001af014850800e0801d7d005b3480880800133063ffc80440c7e63d0000048076080e08f000e10801408001150800151013269000c0cf05000060802ddf04bb8480d80800c61002914801208016f7011390808a08023c5010fcc800c1f8a94000c032f84005408048f70277fc80664b7d78000c08006ad7cc760801c080031d0b69b8805c05a1d00028082bbe500036080240a3e18000c898500003c180000508000675a472901080802a6b002da885b4080e97b000bf0806c2413b8001e0809acf00086c801e745c400058028410006208096a7004084800c0822225000f1480225d56700008,
  0x8001eb0b57d480d6030b70006e0802e970b20e481621ba0f00046080047f0360b482360a416800241a671000283a8ae0004808058c10004508062080244101d2cc80a20801367004a6881b6080a057000e7480780800c5f66538c8004080028308002d70087850014080142f01cb9481121761a80018080082171f148800208008690130ac805801d6ac0012080011b129f30806c08fce80048084d51b000168800e02d20c03c07c2c94032ab093d801bc0800b2d619f00801608b59c000e67fe88002e02934c002ac3ebf80014251ae000160900f3f00002480560808f2d008db8801caea590005495aca800140801bd9000800805803a2f00002080233300889480c4080031d2bd574809608006a300f0d8800225ba84002a1784c0000a35bcd4005a082093f00037880a2080f6050037bc8072047490001ea284b4009808008e9003b9c8004,
  0x8037f100acc8800c0800eed13a4c080f208010fd20b484864605571000540801609017718800c0800043095df081027ba9740008249dfc001208009ad001d68803625ce1400160801db7002640803014cbe000020800dcd1b14b4801008003cb08006550078b500840b7744000c08a6e40086b612900040a3bed0008008001373a81d0800ccacd980046080003b04005c803e1bb650005e0806c9100266480ce080bed900021884e6b18ef40064be38fc000c08009d900f30c806e045290000c08013ff073ec880c60aa56400343128f4039e0883f5f000038801008020110efdd8802c82e350004608002695266148006084df8001208233b30008dc800c0800d210c9c3c801a080f9a9001b088012082399f0000c4806428f38c0018217f2c0002100002923d238803c0801051033650801c5a3d080006080876b0072b480c8026f8c012491cfbc008c,
  0x813c79000378806e02f2fc04623fa8b8005e0801b3b004764819a080063d34ff788046038e4400780802669001014819801dcac000208179bf0008d88010180000b58d0b8801408000f1080023911be810082069654000289dd78006c080042500d660803034f84000340832a9500007880120a9a49d00000c800603e718001e080a53500044480600800241066954805a0331f8001404a0b000a8081466b000980807005046001ee0801625026a4c81a201e180010a0802cb300308c808e08004d50800511002df1038608286e100088c807e120de80066084264300006480400804b6501d9c48018080110503f59480360804613003120804e38a2ac00f20800ec3067120802e0801e2b019d1c80204ad92c001caa9a54001a0801237002cc88010681258000e2b8e6c0018080010703709480107d6c4c0080080273703148c812c1095ac00a208039dd0043108060080071314a5f0810c,
  0x8038330009c881e601ca8400280fbbbc002a5505d8000c0804f1901ec0080300800043080033d0649e1002a08322c0060080664d01b0e48036039ea00080080cbb30003a0806c11384801a4080017b19e100802a05cd74001e089bd7700007080a808007e1016b2080483ccd30001008002cf0152d080d80801367016d40804208000616409ec8626080a65100985080f602024c00163c7d880006080028108002e701c705000caddedc00320800ce3911d1080120803eff049b8c801806c52c001611f7f0004e08004ff6c0dec807413f4140190080033500fb34800208004a3027da88004057ae00054080546102fa1880244fbe70000e0801d4100eb04801e9c54f8007c08086c300036080020801d5d00293c801c040fd40030023154005031a894001602e87800b00808f3f000788802205b9ec012008009352031cc8008080067f0053248090080006d020cbc802e,
  0x67dcc0022157e48009c0802beb0790e081440800be10071b88464080002b080034706cdd1011e0800a1f23f93480500801241000ea4801007533c00a808440e1000054802c84a504004e080e377000410814a080076d017aac800a0800119131c588036080006d05d3e480061e357000ae0800c8321e8ec8024080014b04331480260814cc90001c0800a080205f00f18c802a080050b0785288012063bac002c086d555000194801c55637400020662200024585c38004803afe8008a3dc0c40084ba48ac06ba5ec8c800100211f8000c0800025067200806c0800b93002fe880060f138c0026080017508001cf03cc110012080464300498480b2080526100af98800c080062f201ed08048080186700a1a0800c0800035080010d068b69002cd6ad5000660895eb700010480e808000c108001e71015a5003e03bb58006a080022d020b5c80021000029921d408028080102b0011108048a667a000c8080606b0008b081a4,
  0x800841156ab4808a080745d000fc8815c082a839000260811408007c30077f880820affbc0032a11190009a0a3fdfb00000c81ee080028100c400806061f5400060080004708006cd037181005e08002d708003a900ecdd00de081b6eb00151882ba033c2c01060800977180fd88014080089b002120802208004ff00345c809009ae54004a40df6800880800a8500217880907115e8000801a7e800720800d810046fc802808001a508006fd00c1a500860801f3900645880c0081068b005078803a4ba95c00360800e4b0028f880e408004cf00d5c0811041ad6000060800af100250486b4080562f000734801c088b571000084803008001070b39ac800e03af28004601d5bc001a1f8e98000408041f901e6308054132678007a71f58400820483f0004a12abac0024c3ee0c00840801a6911153c8006080260f07876080160836de100021c8030b4b574002c082702300011c8016033330001a,
  0x86edac0024791f940032080fc9b000118801c77c940006e24479c000402973c006e0803b7b006c80803a0800b930065048080081f607000b248006080021d014b0080060807aed0080d4802808016af05015480f20810c5b0002c080880800c310198308006019be4000e04a4f8009a08010e7032b5c82540947a3700001c80064996a00024080003b55fbb88058080016f089b388050123e1801963a09d400120802fc300ea1880020800e4b0025648006080653f00b2e8804808005090489c882eca8e940003c080008bd97ad880860809f3b00e26c809a0801dd70012d8818811960800be081c62d00012c803005c4240002c9d5880022140f3400320801d7d00adf080880d30e0000c080ddbf0001f8806c08001b700843080320806c8f00024481480800c0700953481380800233007e54801809eae400742d73dc001c08004c100e4b48020024a04004003c9e40008,
  0x800233015cb4850008000b501e2cc823e5b43a0001403b2580058080004908002a505377900180804511005418801208000b508000e90a7c6500260860179000028801e09a18c0028080139f243aec8032080bc230058e8800c9277600034895668005a03414c003804ac54001c08001a500ec1c803208035d504b3688028080004fb3c9b880185101380066661b3c004a06b0980070038ce800360807ba90001ec800e03323007fe096f1c006c06f634001024fa8c003c4922ac0042080127d0048c0803608066eb00a254801404ad740066bf31a000040806c9b001b78802c0801d69053600806441e788004a080a64b00772c803a0800581103fb0803c26ca78001e0813edd00102c8014080060d12d7d4801e080075502dc588016060294007e14bfb00090080002f08eb308092d5697c023e0833043000090804e0a143c000808038dd00624485b0,
  0x8052730024c08006080393d019ecc8006080065501eac88032080534102038c801208093010001a08004080b04b0001f8800c0800833d8d680802403e14800120807027000d2c8006339228003629d6fc001e0808ddf00a920801a097347700001c80040800dd301c7f4800208011272139a080a208018b300186480064694b0003c0807e7100c2f880403bf2c800f009e41800de0f672c003008004cf002fac859c0801cb500fed48246080001d086858801606b94c003c35ca0c003244dc10003408223ed0007388036081f10900009c807408029bf0013f48004080d5b9003b7c805a080742d00220880060835b25000114801a08038e1026f48801c08074dd00e820801a0800409008474805a0bf938002408046df01fdb08072080091d3c93748036080011b011fe0801808024f500557080ac01ab3800360aaf4c0072080018d00e7a8801432b3a0000ac69ccc002a05eea8000808008bf0092488286,
  0x81381f0001bc803e2cb2f8003a0824c37000f54814008023950007b480d656af4802a608063c1005f64803c081e1990003fc804e06e838006808001b71d6038801c677eb002100627300054080980b0001c880063c7ac40056bbddb00030090a9000842204f8001e637e740006080029308002d7006fe100660bc415700000480a808016d3098594805208007ed271920801e080af4f002fdc8008082a6ad0009c4809602a87800586c8208007a6eabcc01feadc2a80078080170f00ae88801203e3840034080151f012da48078080241900af8c808a08e06800c8080094d0218c88072080017508001fd05db45003002713c0064a8573c001e08044a1007cb0802a2fc0f4003e080e6950030e081da01d75c02f40800a2103a59480180800e71059d1480820569100006080aceb00131480722e9ce0002a313134006608025cf002400804410aab8001c,
  0x80690d0008c8809c07f1e0011e068a9c01b20bd500003a0803ebd00359480b60804813001fa080040803a2b00bb38802a13fbb4002c49acd400f6080159b006b8080ca12feac037a0828fe700038880de0f131c010e08556fd0000e0806c06e5a8001208016e500422c801c0801297104784800c080aeb900021c80a2067ad0001224c4bc000208016f900107880160801b47000bc4809041f8bc00a40b54a4022601f72800f809607cb0000288018080a8970019e880040802e57000660801a49f664009c08036e90023b48480037354016e083baa900008880040860965000090800c0837c6d000498801e0800b6f1df4e4801201ffc8002401d73000c20778b400120800c5b0831f8803c08004bd05ee70809606facc005e080004908001cd4ad31900060800623004a4c8018080197900ce64800e08000a7774ad0800c8acb680094080025734f410805008124b500101080be,
  0x35508001a0df214001e080004f080028321ab89004003ecb800740800ffd14348080a008008a500bf408564080009708002d702b0990360080146b000b28803606fc2400020fd68800301e74c800182a17180012ae3a1c00180aeee400285e23cc003046c5fc000ca165a400620820fb1000c88801c0819e670001e0800c9370c80020038cd8003c0808c7b007db08012083ee970001348030080f547001964806c080d18100304481860800e9b009db8816c080005308000c50f6d51010a0c7234007c01f17c000608723f1000048808c0823773000fe0800c090f380016b2ce5400140eb054015001d5dc0052019d70012202496401a8566a8400e60339d000240803fcd04562880dc08028f700933080300222f0000c08002570193988036078624000608186790001e080144681d8001e08c2bab0000148004080085f0033b4800e,
  0x95e83401380536540010086664001e08000bf0800295091cf900200828b97000068804608005110564e48032080675100c80881aa211afc045a0802c2309c210818e080377f011f448046080136711d0788032080065307c6648058080ab710027e480360eb788007e082952100059480540be5fc003e0aa858001208007ed06edc4801c082211100012c804808041bf004a9480200c28d1d000004804e080ca9d00110080241ad1b8003401df10001e08000c70d63bc802663a38800460801ad50064d48006068e500032080568901e22480941f5a1405240801a21003c0482b201db18000408021b300237080a8080bb91005be080020800409008b64802a0802a0100d2e8800a080275505370c8054d932fc00380833c7100037c800608105830003708018080079fc92320805e0800da3001074800608046e501aa7880720c6a2c00560f66c8000408043b503c1808056081e1bb000224804c08200f50003fc8072,
  0xc96fc3000004801008130eb00195c806e080595d0005208304c7ee5801762318bc004224e078000c020950005a1b889c012a0813ccd00043880140805da30024e0803a065c7c000c08110e3000384802a080020b01140080480770700006530e440084080059504821c800637fa10005002bc700018080c800058080029333e910803e060c6403ea08003df0050808022080fa97005a6c800c08000c54351d4801e0613c800140803b8100104080a808004cd0192b0803c080080f13397880520ae024000e083a195000658807c08001a30372c08014075bc800b403b27000a6080085d866b748236097a18001c08181d5000e4080321e9d7c001e0800b93004120801608006d9002a6c8008080943f00a8dc801608007450dc2a8804408061c700029080040800ae500b328801e080ba7f000eac809c080ca09005b5c80d808035c3008d84804e083145f0001c8800608016d306aa3480a4,
  0x81279f0002fc809a08ede80012087afef00003c800ec6ab6800226626ac003c878f64002a635da8008c2f2c90005e17462400bc08017f303c7fc804e080b82b000aa080663684bc0010080114700465c80060978ff10000188054032ac0003c08109b700073880204a71a800161b20940014c28fb4015a0800083080010f12b4010212080491f030314812408000df010f2c80208b13a401d425c18c03240811905000874800409bf37700000c80726ce718000c08005e727d7a08038084c38b0000508028080033751c660806c0813c01000138803e8171440034067434004e08003ad0800511007c390008080013d08002870140090004b5b750005022bb500046080247f04131c80261a29a8001e080567100adfc801e08026d5045740803408004cd0069188050c40378001608f8473000054801a01bff8010c080316d00054081e2329fec01a80801619002cdc8008,
  0x92417d0000348034a4d42c001e0807c690007f8802a080214f0012cc80260802d43000c088046079b6c0090080023b00e424807e071d90027e080157d047e7c806a15ea60001a024c5c0040081c9d3001b248044089633d000034801208000fb27ec00800a080509300201c80180840f1300009c8050022f0c001e049ba000f634394c06341546740054082661b0006b480020800ce30050e0801208000ad0acb74801203e468000a0812ee700021c8054082140f0000848008025dcc00100803ec3001074806008007e1005a8480060800373051720806c13b408018008309ef0000d8819a08018ad00496c801c0800757002bd4802030053c000a0363780012080081504707c804a08005991922f0803a1751ac000208001cf9a61c8809602e084001c08011f500474c80020889900060a02fd0011a08006410cdb6482da08001072e99f882dc080a9130005d080b00428b00012,
  0xc904800021510940096080050300b15880f0080006708000b5142739013e0728a4004c96bfdc00181f0ee400060f95e80018997278000c0808c470004b080029990c4000625be20000408053e900166880420867cbd000024818c0f9e1c00240800dcd07e14480180dd37c00384b2224001202533000280801877021120802c082942f00015880700c3a38002c095977f000010805408b11801f608006d30025ec8122437f48007c0d17c0018602b83c00860801cf302240880d008009a9580cc8800c08009f5029eb0802a0801d39128f94801402a04c00be0801ff30a690880620814c23000214803c2d5b9c0030041bf400a2080166900a198804208405c000a08620b3000180803e080023b080086900878d0120044f9c0208080025fd1dd2c82d202107000940849f3d0001f8800c08001cd008d90801e080018d08001c908a535000e08029e900486880ae,
  0x225c40052081565b00031880b00808a350043b880700801f91000ca8801e1e75e400120811407000138802457f39000bc080052f04c4f8801c02e860000227431c00660801c8b000890803c14ac3800c60803c9700c43480460800a9f06f24081c40800593044ee8802208032350007ec802a0659a0006e0809f73000d8480841ced34002e0802047008ee080365fbadc02828ff010046e094e8b900000c80c0080067f00425480080410a4002402b12c002803468c000e080094915cf50802408008db016978802408001995b16c0804602817c0066127bd800380804159020ae8800c080041b0074e08036035aec0030105314004e080030108003d7006e7900300800469a9d3a880242da99000280800e8f04338080060800e5712a764802a080ef2f00042080440803d7b000b188054080badd000ad080a603951c0584080f8dd00019c808a08000df080052901ad390054082dc730005608004,
  0x8c8ecd00001c800a46bba000a8080468b0015908054080475d00fe58803ccdc290003608094e10001bc802008229c90008fc80160800337016368801e08365c30000e480060801c3d0009f0807a080215f01c55c800a0801147003408802c080094f6c8a708006b7f46c00a0080049d01f91480d40800269007b4c80a2a615d801d40800301157d50849217fb7c00523146580024080035bbbff80801e080170f1e9024801801dfac003c50f55c003808005ad014adc80f408184eb00033c80540806fa3006b648042080610f011dd8803c0800ae500c36080120cee44002608008ef00bbd0800a14d35400260800e57002950801e0800f5900139480060804541004888804c08244990000f0804e080a4c50004a4800ea0ad080024cb42f001147ed6d800220800d8b00d11c81440804d29000e7c811408018d90a7b1480500814281000ddc811408006bb00218c844802eb6c00205e69cc001c0a3c140014,
  0x260f04001a4911b8003c0801afb13cba0802e0260c400180825357000084801e080283f0ae648815611f18401fe08011150c9270808008018df0015b0800609baec001c1215e4001e14dab0000633ef94003208001515a080080b8027f30039e082c84500013c804801cfac001804f3c40006086f38001235c78c002a08298c3000cd080be0800089040e0c80140800481015ff480160800709004bc0807808003a10086d0800258583c00220924180020080b1e50004d8817ea4ac8400600343d4003602406000aa08008db012d84808a080004f080006d034c89017409c83000d808000bf083c60805a18ec74002e0d8ab000420800065aef54c8036837720006e0fd01c00c408001850800665015e65006201dff8009a080341902652c816a08008dd05af1080241408e804320811fb3002dd4807c0800e35015534800608000290afd408026,
  0x8072770032b480340800b510065648014081e5b7000afc804e0806b5901a63081a408a908004808005db29378880c003485801d20861f1500003c800e080033703a1a8807c080042500bd00809608026690007a4802a08000137b04808018080443f01b870810807b6c0000e78c9d4006a9a68300024080208900667881e602dc6c00da08018fd003848801e8f2e44012602aa00027c1a09980060024b38000a09321c009009cdabf00000c801e0fd398005a021c540018083c78b00042c80320800abd0065f081d40d824800160800cc703840c80d8080051b3bc9f48032d59298002808000ef08001b10213a9003c0214200054076ff8005c080170f007e8080c40810e4700025881b20801aa700fa54804c11e37400cc083c0400922eacc0003c08025310015b882285d983800660334f4000408a49230000e4805c080031d062d04802214c3b8004e,
  0x80156500f1048022100002508000a7163441001808032e90010b08084a950d800a21ac16c000c0824197000084805460bf6402be23dc7800da080be7f001a5c802e38041800aa08033b9000ea48004080aa590020f4800e0d8980003c08001f74ef218802a08018c10e32dc800413b4d400602102ac0132047928004a08006df01669c822e08099e500105880ee0870e410000b480120827b8005a97bcb40024080bf870001448068023144009c28930400720800bf50022d08066754e1400cc0800d2100b494812a0802eeb0009a8818e08003ad0139ac805808003472e425c80501253440088097b3c00da08004fd00f6f880d0039be800300961aa300001880a20803199000c6c805c1e42dc004c02d45c0002083388100023081180b7c00003ebd9ed4014208029470e2b008206aa07d400ca01a3a0002408001330333d8804a8073940024,
  0x80594d009b0c81ce5ef510010208033a303dbec8028082d9400020eef480012053bdc00340801ddb043b0c80da0800257080030103a4790018080161b000c2880f0048ad8004e0891bc50000648040080ac930009b4808ab96988002408051070251d0800c081ba4b00025880120800fbb00a11c80d4082a2f300033480480c088401320859ee70001e880640801aad0cad70800602607c001811ab4c0006cbb6080006080f2770003848032080017509f538807c20dc0000240801d0900322881f4100002908000710cedb105500801b37002fd0802c1f6d18002208003d700afd480420bde1000260800257036f8c8010079704000e176be80052509b4400445924fc00588ec95c003008006490309b480140806037005cfc805e249678006001af58000615c7bc001848717c005c082777b00006481ba272640007a080457d00aacc801e08001f30d6cf08006,
  0x801091002580803c01bcd8003202964400280800b4701bc24804a0a3dc0017808000170800409110c11000c0800c890771d8801a080927100177480060808bdb0046b8802408212e7000370800412f64800127519ec00500a86ac000a08073e700081080a80800133080065501b30101c46d3a98063c02290000dc08000b3048768801e084b7b500009c801a08011e70044a880120807357000f3480700803a4b050c7c801e08027c500790880ea080013d0800175037d4d0020700904003c0800a93001c0c802202761800145223a00006080470f00134c8004080a2c500024c800608157a9000780804e080067f88d304802a045510003c038388003e0bf2540012080017f04fa3881540800cb5174210805c407168004610224c007808005d5009f8480e4d7b194021c0803749005604808633a910002e090eb1700003c800814a734004c04b114001a08002dd91afc8805a027704024c,
  0x800fbb0d6754800a08049e1003c78801208246f700006c800ea1ce7800960502cc019808011a50d352c81360800151080018d02a031002a0803d3700dbfc803c05bfbc004e25b5e8006c08091610003f08248080041bd4d70080168801f400084e2a1c004608002b3008d78827c080230300114080ec2813780010140d480014080095598a62080a84cfbb00054028568005a080cbdd003374800a0ace60000c08077c50063a88392080259f0d247c81c66a33680014050c500052019aac0054097d10f00002480c0080022d08006230075e5000e080401b043fe880240832ecd0008c080220825e5300036c800607b570004a083272f00007480ea0804a7d000b38801608000f108004ff00f6cd0066c01b30008008007cd0d9d50817408000a3051b688028080017f0714d88060080052f0ac6c880600801ec703bc2881d00801871164f0882400802329001898829817a7980056027644000404b15c002a,
  0x7df17800321d2f840004174fcc0006080038b7ef3f080069aba8c0054080333501afac81460800a3d0037f080460bd6b4003208009491dab00802a0bc59c006008001910138a480f003e64402cac094580330190178004008007550676988002080010706b43480580800515b5481480785f5d64008a0800a8100b220802a1a24ac0056b5816000101b0cc0001e19545c00440b42cc002e0800e4b0013e0807808001b702a810803c2cc118001e08008ad008b1480140806221007e948010d1811c006251be70001071efb00036cce484002a0808f3f0016b0802c04ea780082027714005c6e1af402520862909000068813067bf18000699597c0014080b45b00025c802e085439b000078807259a38400f02ee3e40104beb1ac001808107b7001a9c808e080063d065e5080201c09f00012,
  0x8001c92b073c8004080c4b700527480601783ec00140197bc002208006cd0343208026080cd5b000f5c8016080120d001a288012043c5c008c0800ffb0220e4804e08001910b333080360850c7d00005c802e28381802c0080283d0032388436063f8400840809991000bac806201d4d000480593c0004e0801b3102304480e208175d5001ce080d808016130bcc70803809de40005203822c0038080078d07324c8006080e2d90006a0803c3f9098001e0802fcf042974800a1a8ab8006008003013388f880480819acf000198800808017b302ac38804608001bb07fcec804a0800089049b6880720805a2900085481623913f0019803908000ea08267670000c480ee0830bc5000150802a080023b00bdfc809608077b300dcb080184796a0032c08017a5006fb880700356b8001206d1dc006c04c5e4007410dddc00100802cff00263480fe0202b8007e0261c40022,
  0x80391d01654c8022080028d1daa80802608007db00350c8046080050b04b438819a0800f0b00116c800c0d72b400520801e0b02d13880060800bb901b68480960805f33028c8080a22c70fc00023d0a38002e08005150047f4809808000a302e0348106089752b000060845208089110022c482280801b65000a7c801c0806b41002364801205f9d00014090bd80004080c2cf000ba0801a08535d300032c80180808fe1010c9c802a121be8003c027bb00022129ccc0018331c44004408015cd00238c80340801cb70a30bc81380804d5900044480c2089bb210000888022080ae230002648008080035b0b52d480760f98e800c0032a780294080199700c5d0811cb941e801f0076cc801ec0805a950207c0809e080031d00aab4802a08005272ddf10800c08065710205788012080ebc10005fc806c352294000a021f48002024ffe80088086898000c0376e000aa09e2731000014803c,
  0x57e884000a3c0b70002408015cd0168d880560db49400820801d7d0527e8812808000c7080014b2a3ed9014a55be8c009402f61c02a00801237000ce4802626d46000520800097080009d0271150036a68cf0005606eb54006c97d74c00189d02d4004e08010f3012980801e0801127051b6c80660a1f4802fa08000d3be4f2c80286ad0dc007405ff140028080083f0246e4800c083401f0001ec803c080b7290012b4802a080012501f75880ea080021d008a5480060f604800966ef73c013a08001cf080035501743902e60309e4009608000e30e4de0808005c720000c0800119080040f020559001e080326f00080c801c326514001ad3e760005a08009770068a480040853aa900036c80f675238800420e52cc005008d931f000014826a64bac00108048a9002da083bf1100006c802a09a2780012080006506f8dc801a088250001808005cb4d3ae0816e,
  0xcc88c00069107f0004208002cf66164c80400801aab000864803013d4fc002a10d4a8003c0337e0002404ff3800aa080050b00f424809a08008c30789908024d72b48002a2401d4006e227918001c08148a3001fe080184303b0001e080468d03129c802c7136d400060512b000c40803259000e888048080aea7000a98823c20ac40015a223d64003e7a04b0001c08003f50080e8803608009550e2bcc804a08052c700ac2880360804c1500c8a480520800347024ee8814456a24002d6082358b0002c480bc0804b0d00b35c802a31ea28002402eb80000a08012af001374802a0801445000af8801408001df40de10802a226e44002e0807a150021c080080800cfb00a07080ba0808867007ad4801021bb8c003237773801b608004fd00f04c8138080002908000430c0045005e24ada0003c17e66800b40e58c0007221c4a4002c,
  0x2d57c0072384c48000c080019900dc80801e0800a99028b24803211c9600010080015108002c508f34100146a6198000a05d354004a026f300040521b5000480ab72000962a98c40054080cb350002dc840443ee9c047e08003130800577008269009605964c0012067458004e13fecc000647457000540802cef0233288002080020b01e064801208015370154c08024080264b00099880b8116f580006080085f00d62c801a08016ed003ea8806608029e303c37c801e0a48c0004e08003d705986c802204cda000440800dcd02d9f880121d8cc40046080059500a9388032025fe400de2d72f8002e080ca7f000444803802bc1c0004ac87d400180806a75018abc802a02289000180800329023e80801e0a1d6c900000c807208001332a762081b897f19000dc0804dd70007c881ac0800a99003ca0828e080fe410006bc807e062d6801b6,
  0x41ae8c00220838fc90002b883a4080154906040081cc08009552758f88002080011500d75c80a012d7dc001a0806caf00049080546f375800f0083e0d10002388318093c50100003880102041f800124e860400180ab493500000c8042080041908ff408006080030501ef0c80380800d85004ed4802816ba5c000c08000e542393c8030092a16900003c801201e1980048080215f0027d88062084de330000a4800608011830056f8801e080b54b00983c80ee0801709001560801a074b4c00cc08057a10039d4824008059bd00ea2c84240801d99002acc800208092f3000b18802208013930045fc8284083f94100004c80420c8558001c2c274000262398e40004095514001408030b90064e4800a6749d0003605ec44003e1d6d980022080044f2a152480122535600012407e1400180f9144006c0803857000dbc80302444c4003017a86400147107d40028,
  0x25f0e4002a0cb9f00028080016f713e80801a0800a6f001834802ad26bf8001c08002bd0084c0800e1686ec001cdb9264001e080001d08001cd0d7551009e0c5787f00000480185fddac000a657810005a08009eb02103c800804220c00700802b33001c2c8012080134f3320e8802c278390003a02e224000809b8669000014801cb88e34000608021850042d88038080022306060881060800049080013717562d00620815bdb0007a88432080415902ca7c809c1d27fc014e0313b000187c54e0002a07685400849fdf2c0062082388d000500800408006fb265488801e08334090001bc801811d09c00540801fb5000a2c800c08022e50007a48068220fe4005e0800e3b004440800c023e98005404d280006e0956e40040080015b050cac801a035150000c0801d3901d0d88030085ab69000098803608001390248a4802408d9a6500002c809a081638b0002108002,
  0x8c516800be0805c7700470480da080139f0010d8801008098c90080888036175824002c0b96f7d000004803a08000c1054d8080500800059ac2e20803015a780005459c758001606852c00ec10f3c40004097ac4001e42a11000c60270b401220d3b4001c834b7d000160825165000474805c9f7f940048080d1d50076e48448096ce40018080e00500039c8074080a14100026c807c08001671b6ef480900819649000da4802a08016af056478800e1d577400040832f9f00054c805008759d900003480ac0800e2100f8ac8072080589700b808802c080118d0088108028291c00001e0802add07e8dc800e08c6281000038800c08020ff0242f0800606f004001c07c554001e08079f3002eb0804208004a92c832c800804930c008208ae2c30000a880200827523000218832408067ab011890820e2addf400080800dfd002144812a102ed0026a0800287057c84823c,
  0xc5358004ec4905c001208005b3045678806c08178cd001620821210353400e208001af00f4088042080072700a80c804e1d0298003e080127d00fe9c80904d3c54001c7ffd4c003e080a4ad00cef8812c080074519981081fe63c2b400040800d2d02b404800c03adf40030080025700c414801402a8e4023e0868a7f000030802a080051b04abec810a0b1698006c0800c910089f08016086f1390001a4803c0800ed5034c74802c0c73f0f0000048012032c90009608066290066d48238080115f0c6d2c80bc08011c304af5c800a080152901951880020805e0700e8e4803a0260d000241309f80012080f11b00156c803003a05c03020800dc900d84080048facd8001e087d845000024800e080055d426fa080be08006550055bc800e08419b900053883b20802fcf00204c801e08005d10b1138805c02ee5000220800df300f594803808005fb006784801201fcb80010ac79880038,
  0x802e9d000a1c80243f39dc00a008189a10000b4801402b214001c080844006622ec7800121b8a5400140a2d4c0112080406d0059588050080032903269880520803d85034ee4801acd94c00052080ccd10065c48236430e1001f6080071f048e7c8108081c97f00036c80f0080280700b22c80140229b40258080014b080052701526d01360824319000570801a0803c1100788c80160801c8b0d80f080020800da330676c802e080059f0046508026080283f001ef480180802abb00a4448016673ed800860806971002fd480520dab38003001c6f80086083381100073480b208008cb003b88822a080363700c4fc8222286450014808000c50800137192781000c91da4800020801d4b0f4eec804c080280d0077f4803608001cf080052700cba100320821e2d00089c807002681400440603f4015aba9420020c285b08006008bf18001602d56400260800851002050802408116f30013788028,
  0x98e2400100808d0d00044481280800eb700142c808a078688013608034690009b4810a04e328005208009ad3f915c809608000d308001670235c900a203bae4002401bd2c001a0b4653d0000088010080077902a468808482ecf0003803cce0001e33bb6c000608002770090b8806a08016a90132548014334bf4001608004cf033330802a0e82e4006e08fb24900004080960a568c051c1104c4027c0ee3dc012405b11c002c080c4eb00013c80060472e80022080064d009b7c803808004c102d71c800a09a290006c08002cf2bea6880024bd96c00180800c9d1953a4807c674f4c00061cf1a0005601bc74001c080703900411c801814b5e4005c080e78900082c81720427b0003c02e7b8006e089d2c00fa21a99804220808d2300221c81000818d8b00039c802c081542b0003f480a80867a4003a12e2c80056,
  0x8fe093000010808a08000dfacda1481200803059002c0c80f65c5630024408006115ae328835c08008db066c7080720800ef901b39481560662600030092178d00004080460829299000a44801e1e2a7800022ed63c003c08005bf0800827002d8d0046080058f06ccf0807201acf4000608002cf130b00801e080014b1ece7c801e01afb800de083c481000054801e08004b104f110801a0801c8b0dde6c80461bc870006e0ccbd4011a0800011080022314adc10192083962b000434802a0ce7b801f808022e10df2f880b8080833f011478802408005a70800757004021003c080019118fd3880660800025080003b0c8425001e26b920006c0dd2c8001e081c675001b3c808c2ffe34001e1e2818002809c258009c080017b0be890808a08068ef00039c81500800b8d00b03481a60b18f00004081cbc50001c880301349880008130768001808129e3000308806a12555c0012080023b08006d3007231009c3c7e480026,
  0x36c4740012080003b080009d06c79900500886477000038803a0ee764000e01ac38004208007b52bc65480224d7030001a080c253000514800a0800b990282a880480511680056080e81900031c8060080078b0a2be4800632bcc0001c0802a6b00148880548398e00024080281b000f1880062264f4008a082254900097880020906ec007801cb7c002e6fb148006c01a550006008d773b000030824008002dd00f2d080183f64e000a445a018000408001f70ada30810e080047f01559483a8042e4c00b00806a6700073c80240e77fc003055d7a400be08001eb080029501e061004231c0bc0026292270002a08100490014248006080010d080011b31d031001c0803b2d020ec8802a27180c006208032f900a16080c4142bd8000608049ab001734801402e054004e07554800360806f7d001ab4801208280fd0000c88052025fa4001a08023c90024a08018,
  0x7e10b0005a143364000203ddd8000c036b800010080014b080016102bce1001814e53000620825bd30001f480160816b3b001d40800cc34278001a08055a9000fdc802808000a71338b4803c090adcd00003c805c099c34033003e3a40162080166f002230824c12d1a8022e080258d0493e4803487c33c00140272cc001801d714001e6c06a0001c080079f00fb2880422c58540048080028d1b37bc801e080020b02ccb8806608017b301fe9c805a08005d1004b18808408014a1006ab0802406a338001208054df000aec800e02b5c8002a08023ad001484802e3298f80020155bb800100800313015fa88006b054c400180803995000c24800c193d0400023aea6000ba0807be9000404850e080022d1f4d9083f20883e0d00004c80163a914000680804bad016b50801e08066b50009bc805241c850002a0801d3f0031a4801a08112e5004a48802e,
  0x80281300f620801008036e3000e40802a3a01c4002c0578fc0100031d1c003e0801529024cf880a8080249b0069c8802a08002e717e08480760800bb73fbf8881e02336880384b45640029408c7133000078805c033aa000300800e5914e100802a080375d017b54801208013450030e8805e85d42400080dfc7c00160801edd06b3708038080003508000ad383561003a0a3a6400361e4a4000140800305004ca88034080077901b39080507a60b0007c08847db00004880420806f7900050480265670c8001651d98c000833838c000616a500001e08002810885dc801ed56dd800880cf2e8005a08000fb1340dc80240800cf100657c80e408002e300dc2c80e0080f2810014e480300bc7dc006c08002ef04f874801e0896b0f000080821c08006f100242881c218240401c2080008b7f4440827a0596340030080179f195ec4800c0804fa90065348008080357b017e6c803a,
  0x259e5402a60800a3d015900803019c3e000022223c4007c080089f03e4e4801e898ae800501f131801200804ee90329688424152c40000808001910cd3708012080035b00b0fc80224a05f80038081d8af0000b88078080009d031b08805a73bf5c004208055b70012b0800a0822e790002348012091a3c5000018804248dfbc00480822f070000b48080081854d0007dc804c080602f00048c82cac2cef80024080074b1620f080140852475000148805a08006ad600e5c804608001f757fe28809c08000251ccd70804a2b160c0018084584500004c800a08d5e80032080683900073480640800d8100114c84c808001b70168248008080245f017f84808a041fa8009c0801d6304bce0803a080042574838c801a06a20800101c1a78008cd1f2000036080077922b5d480460800595007f688068080475d004fe8804808051a1004108803c080678101115080103e58f0008c2abb88000c,
  0xc08cc001608019c700cba0808c332b78009a0f94bc01a0080018d00b45c80ba108a60004008007e118fea08162238a04000e0805400106080217d001ca4810804d31c03a40800397bedaac80f40825d6500081c8014100015d00e0448028cfb8440006080378d000e10801408016930051b880281045c80018080085d004518800e2b286c005a846de800040817e57000b708008081277900032080460801aab017c6484940800049032e3c80e808106310000fc806c0801db302136c800608032c9012108803805f278007c080026b08002d702cdf100500801ab10015d08018089b8c90000408006080198105e994807c0803d9d00e5d4818ed0f2a0005208000830374f482782e7524006a0803db502fb98800e08000b305281c800a026da8001a0a111c00280801025003e9480200803e87000454804e082ea71000118800c06f7f0002e0800d8d07d6648050080a765000814812603a85800be,
  0xcfb70002c13db28001c6286e00044154078000a34cd940008081ff99000134800a02baa0002008000d3019fa08048080045d3dd6b08010071eb0010a01ffac0208080076d082fa4829033c50c00c008010852072b48250080022d2c6034807e081ae670000f080141e2cd80082080010d01ea8c802c129a54007c08000e9080031d036b1d000c06633c005c2c3e6400300808bff000ab480720f97c0002e0812a2d0003fc800c2b5dec00504ca9540066023020000a08007bb002a3c8060080003d080033b23ab7d004e080235907b8d08068080227f01f960819208024d7000ae48004080a4d100a95c83202e8a3c037eb44b68000a35562c0026180000bd7fcf880700800139030588801203bf4c00087a816c004608000d3029b68800c08003a103c9608002080876b00047c8070080092300246c80061a31f0002a019f74000c080bf6b0004d480bc,
  0x807c3700579480406af74c002402d29400aa0800617034288803a85833c00180254c4003c080b0690054cc80426e47c800925199ac00220366600018080398b013170805a6baffc03c602f79001c4035c7801f6c9aecc003ec025c0002e0805455017d54808403ee7400c608001df08002e702c1f1013a08048e500074c800608d7a110000508052080100302de04800c0800b1b07893c802c87412c0018080215900380c80d20802ba507b518800a04fc7400303e76b4003008036e9021e4c803808480a70000a4806c0b09ec006005c98c00ba080446f00162884249eef5000080805a11008cc0800a2a561c0056160e80000a082355b00063c802a0806a87011058800e08011e71fa43480360865d6d0000d0801e0811e2b00032c800409738c006001a8bc01dc0800f5b00e8f4829e05f08800e4063e1000240bbb78000c,
  0x4ce84000628a658006043e978005446bf0000b0080a1110008208012080004f49760c8006080ba410020f08090081f7870007f0810e08071330187ac87264dc7c8001008016f7003ee88056080006b065af48052080817d0011e8800808000970f4d0880167d19fc001e0806647020a00810a0802239000e148052080002521d3388014080025747432080520800b657f2da48042080037101a5f88038651e38001e2c989400040800c5b02e44c8006080016100c88880360817131000b1c8038080813100b614804608005171057508008080283d03fec0810c0800cb30083b8804e0f1a4c02840828bd3000364853408017d5004b2c806a080170f001608805a01d31c00180802ce9002334804a0ae3b0003c4d66f800280801391000f48803e0804b49007094804608022f700ac808014251458001e02231c002a0801499003028808a01f8ec0012108950000c08014b109d5f8801c6669c0003e,
  0x8001df0c6170807684b91c00ae3e75b8001e0c0dec00360800869024ba0800208051790251fc806c0801549000a6c80169656b80066036fb4001e1af9d000260800805238bc4804e08004c700bf7880520800647638f94808a0831465000210800e08052430004f4802e08001f71bc6d8805c1f6940003c080102b0537c8801c080010d080035501a0d101740801307000d98800892e8b8002e080f529000abc804e0810ad7000120822e265584048c0800d7904a09480d80837e5900012c800803f3dc008e0800b150e01f0800808013370016c0810820b7b0001e0804df9006d0c800c08a7af500002c803a08000830c07c880060d620c0086039730009c81cb68000c080001d357500808a080e3d1000d4c8006bf46a0005e08002cf11d87c806009dc8c003218e000000609e71b300001480cc08158e1001544800408005c9004a648006080019106afc88038085a16f0000288052080015d0145d48060,
  0x800dd31e31ec803e13fd68002a4de5640046080042d10d3e880080b60680024091ea000060800a990029ec800618b8e80004080c59b004e0080740801d7d195e38801246b6c4002a620b60008a0800427028a84802a0800949045b788012080085f014e34809003eefc000a080274d047be080746543c8003c6f3e80001808068c50119f0803c08003b94c27b88016141984001a08000ef0186c8805402f7700024049fe80012070054008863d79400087df5e4001c6733ec004e49899000380803419002c00805808015b5043ef0834a080024b00d09c81bc095db2500001c808402411c009a08bb07300001880b008218b7000118801c0815a51000bd08020080013d03809080220741b400562f0bc0000c68c5a8015608008c3072f4480e47d76dc0030085691b0001048052046c5000060800a8b0127ec80420837b650001208008,
  0x174bd4000c0debcc006a0800b890a6350800c0508980090080031d023b98806203f2bc0006191b48005408079cf012be0804606a7040042080b041006330801a080b4b500055c80280803c6501fe0c807808119e90003e4808a0801279001818801401aaa000063e4d3c010007d01c001208001250c31508024081300f0000d8800603df5c005608335410005f080b808003e500e7008216080489700474c80f2080330702e81084780801dd7045c0080b008015f729cb60800a0810e1d002454804a0b66833000008805a08091450015dc80105bd40c002a080025103c7b0800c081439f000588802628c1b4003a080326f0037c880021a678c0028080023b26fa9c803e08431b30000f8803c0d17100078080064901174080ee0514d400f008009071df19c815c08006fd04697480260a5d000010080244d0add60802608509c0010080160900510c8138080002508000436aa0f5044408001df3f7ca481d4,
  0x81a5af000834802a01cff8002a080187d00342c80180802b4b01fd1c805008007d301ba0c80160800e210109c88012080024b017bd4803610d74800120806f1f0003848014092cfef0000148040081e76f00017480904d9dcc00960800cfb0137a0800e96fa4c002a99b5f0001208176b900023c8012058ef800364325d400400985ad900000c8032b5f07800c4d67f10010a02bebc0322781308014008001250b4038821c080007f080040f030d0101fc0800223d87f98800e0800511002bdc800a08e45e1000048807203cdec00560800053124048800408077a7000e40802a085cb4900003c800e01b07000300803e29001e708042080ec7b00034c803c080082700c674800a0cb0a0002a2e863c006e3a43f00018029200004c080bbf9000e88803e6faf3400a077148c00c6080035f006ae08120080010107c860807e083db130002f4815e0802c3502907883de080452b00752c82b8,
  0x2b9e0009ca63ae800420800ad9014b2c809001cfec0018291a740018d285bc001e084df5f0000a8800c057ff000080806857000940808211288400060800083021db0800c08075b500796880961432140018085cfa70001ec8018058314000c7bdc5c0036084fb250001c88006a53bc4000c0800c95002a24806001baa4001a082153f00059080ba0802ec1005bcc801608029c3002070804229d444019a08012fd0044c880aeb719c4001c080ce93001644800e08004190ecdc8801c5e7f100066047664003c080aed100075c806880e2f400ac0800199024c8480440549dc055002f55c003608006d320871080085f2ee00012cc6fbc000a2e6c98003208034e100f254802a040330002a02c39c0094080210d005d84800c352ac4005a1081f800260b88940028080035900594c80e6383b00000a,
  0x41e9400220800fd1288060803e85d824003004627c0010035364005608078d30057f880a00800355c99258803c0804679003c0080200801ee3007ac0802808000e95eac1085f002905000240c17a800660800ab51e196481f808005ab0037c480cc21224c001e08065f30003c88046cf5d6c00cc080009d29db94800c0a308c001201f87800020804c99012a9c80060800b5d01448880d20702ec001e0802cb704922880220800dc703d40480361b7398005429d3f0000808016af00b900800468cd7800300684a8000808000c708003b9023579000408007cd02898080ae2e1d840006045798006c080025fc6054080e60802e85076e1480766c32e8005008678a7000028807808002414ae8b883f60554b403780800f290a69fc8006080464500bb108018080018d1c2920802a080094d0425b48064080741b000234800e0b1859f00000880340800005a02e40c02a47388c0006,
  0x835789000068821053fac8019268896c007808072a3000e2c80240813f03000dac8012083018b0005188054080efe1004690806a2d702c0020080e903000104800a317bf8001408003b315aea0802a080134300c7348046024b40000612a4dc00420801b6b02aff0800e99784c008431d6fc0048080796900032c80341ae764012c262e5401c80800a8b00f564853408653d500014480322c13e0000a08014b701a3648002138818001c188610002608052eb00698c80640800443039d8c800808040a3008ecc8034b0ebcc00140cea2c001e4a416000ae08170870004cc805a13dab000060807a11006554800a080312700069080b608000a708000df19a7dd00068ef4f8000c080015102e720800a08001cf00b61c8068080ec0b001f1c803641f75000221693a4003208006410497d8803008000a3276ed8801e7daadc00165990a000148871f8002a,
  0x8172e500078c801a1cd1080004080006508001373d2a81001a12226c012a06be380128033308000a080051102964c801a0802fe700bc20805808032d1000b1080f60323dc038c080044320f53481c008154090008ac801e0806f8f01bb7080300800c410038d08018080685d00126080440275d8000c01a7400120073280011a0805419000ebc81d408003d1080051b004ead00a20800a1f1d40e0804608006470032f48006d89df8002c037cf0000c16f5e8003a080059509eea4801e0800b03003c488066080cb29000624800e080144d1733c080040808acd0058c88026080150500e81c810e244ff0000a08004250050dc805001eab40018bf215400040800b51010d0480661d206800300801a4d010b48805a08077c500023480240800133011e448062081fc6300029882bc080038f061b00807e1000059034d34827c072cfc0006b13f00001e0838a430000b4800c0810ca30024848030080071f09c48c804a,
  0x7f8ac00843970c4005a08004bd171a10804e03e54c0004d5c6fc0002757d980036ab3afc01300801bd1000864823608021b3014e908124080038f345be881c407a7a002b8080014b080060d01ed11000a08005172ea5d4802a0800b7b0023288014083013f0000a080160803dc1001f8c802426fc7c008427737400020804b85001520808a0800257187acc80a0080567500047480120800ae51bffd88014080089b013e408046104fac0060094c2c001208000530521d0802a02244c00260800685939350801e9f7d140012082f879000050803402dcd800f65d7704050603c7f000b408a48a9000058803a0801247005d3c816e01a448009281317c0060080207700139c806608028bb07d698801c08029e30013b0800c08051f50002b8800c08006658c86e08056082f11f00035c800405f6dc000e08007cd0e18b0811a094d9a1000014802277557800aa037d240064,
  0x965bc001008311b30002f4801408d5c6500004480222000003100000dd063110032080166f0b1a8480225abad8043416a84000060b9da7b000004838a08029a70017208120080010d00d5e08024056f08001e0808ff90003148040183aa40006038d30000808004e1289dc0802e0804273000594806809c01c001208065e3001090801c080366b014328801e0806a67013014800c07362c0012692f400060023100003606fc6c007e08003355b61288054033f3000500800cb50017b080040801edd000d38806c080013d0a5c3080200961d0012a1fd8440072080048b0577f8804426c830065403de68000a080016f0efa6c8030080011501e654803008021c700324c803e081a7d300039880f449ddf000440241b8008408028bd0454008022b6e44c001407919c002a08003a10076c08016080305501acc48014374ad400dc08012230058ec80060814017001de8806e,
  0x8005cf06b34c804e08006fd0075a8802c08fe38300004080240801e2b0016a8803c39418000340806371008268801443be90001e04993400667d7db8006408ffa00062025c3400240802405058b5c8006080b4e500a1c880120546c400880800f530044dc801a0298a001720806e450002c481b2049e68010603fcb40492080000d080029314296900f00e26080086080015105e3dc80100800d2b00adac802a082ae80002202abc003c08001b108001cd0908fd004e08003b30256d0807e20d9d40084080083306b1ac801665f280002a0808dad004d34801a3acb680040080430f02ae888024202830003213720c000c367ba400304a761c004035cebc00180801a2d001a94800e347078006608fd4c005a08003d1067ad8801008006795e5a3880d2080429d03b7548008080362300cf8c805a0801021001e8080063fe924005e080004f08001a303f9d9006e,
  0x9294400de0f6ab80016237a14003e15d07000a65085fc0002080050b07f060801e08003010185d48024078acc002e02d180002c02e5080060287728005e029db40018080064d37253480c023c19c00e6082b6e10001d0802e0804a3900486c803c0752c4007a082146f0009e8801c080004f08e71080483a33e00110080371b00098080903538a004c854f2b001d82272e000feaab184005e3f0348006e0304fc0024498c440052032fa000300803e0f0009c080060800115318b64807808003470083dc80500354ac0058a1dc240032164a7000100d0b30003c0842aa30000488002083d555000154801e080472f00e03880581abb7800ec0801733068a7080b828ee40000230cd34003c09f37cf0000148082080068305a3c08264036888024608000c50c2c64806c035b5c00f0,
  0x846aad0000c480540800277159b6c80660807633001390802808001510149a0802c05c318000c100007f52067080b4378bd8003408027950019e0805c080321508fe28807e0bb9f4003a080007f3c553880240800083080009d1e3691000e08009ad44e49c803670ffd80006080a5c1000544800c0cc40c0138255de400843b146c010e080c82700013086cc9241d8004c08012730030c08030080df67002460800e08009710044a4804e08313270000c8800c0847e3d000350801001bbd0005a59fd9c005445a0440030080019900a794801e08005150052f8804e06a08c0006063270004e04dab40042080079d0071d0800e082eaa7000404800a080215901488080840814953000198801a08571d50000dc80be08077e10192a8805008000df06119880042d1e60001e6c287400860800ce3002e48800c0802bcd096140806c119228001008116a100013880fe08002950dbb2c83d00af47c020c,
  0x18ad4c00140807991000254809016903c00be32022000148da4d80034080035503039080447519b80018081656b0006e8807013db08008c080c5ef00166080d808002bd00f7d0806c080044502b52880ca0827bab0000b4820c08ac2fd00005c82a64b82600372080541103211c802408b640b000014803411b0bc00080800371080059500d5d5003a06dc38000208ee44700001480220800577015b408024080015126e1e8802608044ab03cd54808e0528f0000c1800007c09f4880200803dc1009e18802403f9d0001e08000f101e62c804608008691ae75880126a0d940098214f1c0016080657100df0880d2080bc45001d0480020809af300058080e40800053044f68808ed31b8c063c0c3834030c62ee54002a791358000628dd840014081b3ef001d44802e0814e8b000108800e0788ec001e08004cd495c70801e0b6924002e08021e50008588042283c140008,
  0x1dc0401b20800b3f069ef0801006d830003608006490afee4801a080045d004150805e04fee4001a7b75a000ca02d1740078080410b00177c804e08000b50d3e0080f20801543001e7c84ae032640017c0d35b8002a066c7c0058081223500047480360801aad000f18803003f2b8003c08000e51ffc8080200800313041bc0802204413c000e08034810004a08030080047fa6f1808054084caa50001a880780800a7b0086c8808a08f6b3b00002c810208056830007d0801608073030029dc800206a8a000be515a6c006c0800a3136cd2c807e0800f5b00df5080740907f21000038805866e4180078080568901027882760f6aec043e080042500f2a0802006b2600040080073711b6208024136938001e9b60f400147718fc000c080004f080038f030be500060a355fb00001080488d11c0005408184a90007e880a00a0428002405db1000201ebfb00016,
  0x16ba5800100a2408001402d7a0009a08006d30026f480140806d3f00115c801802134c003408005cba0d9348036038c400132126bac001402cb04009c3d82cc0130080006708003710450e5004208260c9000ac8803c080028307cce080aa080014b09374c802a0827b59000aa88084080157d080dd0803c080040718bd08801c080017b08002d700ad4100500801795004d20801206df4c00b89b0b740036080021d15762080980801f75046a50802a085bb0100004c80120aff78005408031d500b650807201ebd400100800e710025ec8032080103f008768803c0803bb904d1d0801e084f4c001217a130002a277bec00ba080f97100011883460800c6d002f4c8086116050005a31825c00d008054e901d5ec801808009eb00c264801a100003b08000a303c4d9005a08030d100616c80b208008a502c820804a488d6400060800481291c40806608075b90029cc800c080d2b3002794803a0802501031218805a,
  0x5bc97c01c80d1c54000a1db938002a0800fad0023c4803e080030100e8e880a63ae0e40014657dcc00220801f91002ac0804e0801273006c3c8006224a78002c080a63d005e40803a081c70b0006cc805c0d6ff400580805b670024cc80300b5c8c00667e4a28028227b96401160804aed0057f88102080174100154c80346eab04005405b764003808017770bded4803a0800047483e70806808004a302d040804e02383400180245ec000a080193304e8a08060085020003eb350e400ca04c530003608020ab11d68482640801b470047048048050b5c004e0800407080040900f69100e60d93dc001e06cc28001202cf2c013201ec2000b40801a3511b2f8813002515801dc674f2000be080076d2d6ec4817a2ccd30000c0802a6506c618805608020e3007954803ac05c2800860b0c5400120619b80030,
  0x80e4a9005880820a8874e400200af64c002e08004ff012870804a08173750009bc8030bd89cc00120804a390004188048bdb6680048080013d058018801c08001a526b560813821e1f0001a0e6a4c000c049ffc0028a3f944002c080c81d0005248064080d7cb000144801a0929000052080043f00531c80c80810a7b000694803c080183b005b0c81ba030ba0004a0800f17003334818a0800a75002a78807a305a2c016e08788ef0000c8829808003133db588800e40c6cc002208018e50045a8800c8070c000c208004630275a4800c5287e4003a0ad130010a02f89c004005e5fc00542d3e0401c4,
]

theorem S0 : RSFrame.seg 52065182000000 52065182997316 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010110510014114514414544554555104555550514515514105544555555514555545555105155155145555155545155555155555555555555555555555155555545555555555555555555555154515555155115555544555555555555555555555555555555155555555555555555545555555555555555555555555555555555555555555555555555555555155555555555555555555555555155515555555555555555555555545545555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065181991808 0x0 D0 7533 = true := by decide +kernel

theorem F : RSFrame.finOK 52065182000000 52065183000000 52065182997316 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010110510014114514414544554555104555550514515514105544555555514555545555105155155145555155545155555155555555555555555555555155555545555555555555555555555154515555155115555544555555555555555555555555555555155555555555555555545555555555555555555555555555555555555555555555555555555555155555555555555555555555555155515555555555555555555555545545555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065182 * 1000000 ≤ n → n < 52065183 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065182000000 52065181991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065182 <= b) (hhi : b < 52065183) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065182 52065183 RSData.cov b hb hlo hhi
