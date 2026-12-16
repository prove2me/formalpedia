-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065086
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:26:21.274519+00:00
-- url     : https://prove2.me/submissions/c52097b6-f7eb-49b0-9e42-e985221d9f3d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065086. Every even n in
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
  0x2e514046e858430007868f2c0000a0269dc000c06db8400600802f7d01ae14801208000710b9a30801419374800180800af101e478808a405a9c001e01bff80004a83a800008ab5ad00010080097721c3f080b40800239018bb8800c08009ad093f3080020809ce300036480a808044a504cf04801c486384001e025668007a68cedc036408005290456fc80060800b1504ecc0859608023e3001a0c808a0801b3b0ac7008024bbaf98000c08022ed0012208022081244f0002c4801e0800191025c20804203fe1c001805edc400081f4914000a09fd6800600814e7b000108803c07bf90000eae430c00100242c4001a0f69e000360b27e4000c08002e708004810075450036039a10000a17bd6400140804eb50026cc80100804e0b000ec4801e0803775000d98800c080011b5ed4008020081005d000ec0804608032e9005874961e,
  0x82bdb000445a0ba8009c0815bfb000a70804008112f90007b0800e26f5f4003a08007cd01176080aa080f3fb00071c805a0806ca101a6a881da0832a4900009480a60801dd7064de8801e08208a30010a48050063a24000a0224e800841f0920001aa1d3dc049841419c01325db128002a20b2bc00ca080038f0088b0806c080035f02caa880480812143002a7880240800b935b7e808012081c50b0010bc800e0800ac10502c0803408012fd02dfd8803c08031030532e0803c080002507156880e60801d690169e4802e0800eb9025bc0808a080061f39953480603c9b7c0074b5fdec000c01afd4002e08aeb65000030802c3a754800243d54d0002805d4e00006080026b01256480240869cd900003c80480a3c90300000c803008002cf03da7c800808034bb020704801e0800ab502ef30800408000c10caf688084080010f181b00802c0800067080015b02a21900040800d4f071a608384080609d0002b88146,
  0x42978003c081033900087080440800ad9089bd88268080164f00cfd88050080023304be4880060800bb71c811c801608040b1000fc0806c1c94b800140801e170134c081740800be9002fd8826a0827d250001f48004108d8c00aa05733800cc0805003001b50809008182b70006b0800c08000e502ace88042c0e02c0016029358004808001eb0e0e68800608005c9041b2c802a0fe3e800068bb51c0048a8d824004e080025f0800503005e810036081e0f7000144802a0812fb3000cc0801ab82fa400820800515003138801202979c01920468c000540818efb0005e880140805ca7000bb0802486526800580800c774e934883600800b6500d2a883e6056914001e08005e71cd590800c36ca58002a0801bd104510c80060800161040358801c080065314130080660803605004344801823fa84009c0909a7b00003c804a080574d00a5f8804e0804813004c3480120894357000118803a0d31c4002a,
  0x8005d10fb3988018080293f0046e8802a3a804c00240800d5504b3ac8070080f93100039c80440aee0c00b80801871006e94813a08011a50ca54080ca08002a5bfc30480480800c3100318c85a81c0534000a080138b001428807a0801693004b748010080026b00bdfc803c2086bc008408000fb019a64800e08013f3134fa8803c4c303000282b2540000808001752f52708012ad2ec400540800c5f006994803a08072fd00057081340800b23015ba88126080033b00796481720992c49000018801e6f38c400060800295009150806e0308cc0040080fd6d00018c800e1cad280060080c6650004788060080290506b648803407fa1001e27fd6840234083347500005c819008069d3004b2480380255f400960801b4100567880060c484c0016080990d009d5080120800071080007f970be5002a1fc0f8006008037a301627880aa08ec840004034e6c0038080417b01b04c8034080003d0800167054985001e,
  0x27462c009e9faee8005408013931e52908006080004319fce4800a080006108000a704e39100a4080036d0074f880e2214e54011c4a062c00e20807a2d006978808c0800d2d143c5080400883b0900015080141b4d68001c14d51000080804e67008c0080040803f5f000918805a0801c3d00188480180802a9d00057c80b4083c64027c3e8e6c000807c55c006c08003710df4bc809608000ad183260805a09525400160814b7b0000c080380800c7310b070801685b2f403de08005cb002aa8809608334430000b4819e06ed00004e0800b9304bfcc80080800923054fec80120a6c3000244f9a08001808000350800061068af900063b5db40012216068004284816400228e7f40003e01df0c00b2457320011a080115913ec9c804e39fc900002081caff001a8c801c08016cf00141c80980800fd938c4ac807808b208100004c805a080555b001f00801c0800e4b33c3788038,
  0xaee6b8001e2ca054001e083c4690006608026080753b0001f48430080099b340e0c810e08165c70003a880140803925002f50804208000b3080010f03788d000c0d6b640040618354008c0a8f940040080abaf001314802002f774001c2a22d4004208010c100504080b0afad2000780d4530007c081afbf000768803608005f3005a0c804a027a28007e0e7bec003c3248cc001621bad80032080384700bcd480a008008837567148080b0af44002a08070c701a860804824b45001000cd3b000780806697010e60817c01a46803107e0438003c0c0390000808000c51e974080302e7ae0002e08052150011048042080001308003b30c3f0100ea08000f103dc1480080436dc003c100002b09a8a4800c080df6900014c8010080028d04dd3c8096080085925b0c0800e08025e1007084800608c256900002880360a00940036080019902e9c081fe0801eef00073c8298,
  0x80163d0e8c98802408002832a540080f8080049313cc108042373e3401da1ec1280010080138703c678800c0808a3500582080180800745014c108054027d3802181a9b2801200a253dd000008817a089e9ab00006480be0800be917c8988030083fdd9000138800c0800fd105fcd0801254da34006608006473bf880801e08001df00d41c80a80801bf7000b4c8024080172700c72c801e089d33100003080129037bc0026080036d021200803a0a479c001413425400900b517400340801b7f000b34803c0800025080005308961d0242089ecf30000208198082d41b00091080220aeb1c002c0805227004ff48006080446500243880963fc3f40100dc1ff4001203ebc800060f5d54005602170000460ca0440018080004708001a30424d5405002b84402101398dc0172080a6bb0008a08078565cb0001a050b84004203ee7800043bd4b0005a09e6f40072,
  0x80092b00765c800c020c7c002408030590006b4826608002d700b58880460458dc00302980ec00f0122244002c045b6c0024081594d0002bc80120804483001d4880180914ca300003880349cd1100006080c9790005dc80480a94c8300000c8042080011b03b4f080360805bf30002ac803e082c2800780802c3900371881a802d2b80638080051b0616e880360812503002a64801c08005d100611480787ed2e40044420af400120800bc302426880160a599c00180cc4bc00621963e80010080161902c5088006080060d092244800e08054eb0002f080520800c07005f64814a080001f0800239239719009614c814000e08005994d6450803c1bca58000408018850018f080363740ac005676823800c008007c943b1d88112d0f13400440800053080009d02a76d006c0271b400760800709038088802a080009701a7fc80360dc7b80008080003d169378804208026270052ac8046,
  0x808b9100ec4c804a0800b23036d70802e61a5d40030080028da3d7cc803e200fd800966c51140028146154003c02e3140026048818001608008bf03ca5c800e0801bd10042b080cc08000e3073e5880300814db3000758802a080033504b9148066080149f089228803c0809c01006c8084a4080cb99000548821a0800b1100558c8002221600000a0800dc900291c80420804115001ea880241a976000240800257021d68802a29c7e4003c0a6023300000c8002080018d0090c8806c0914f0000a34467c000c496a1c00e0080078b25ac8c82b61595b8007a0803551006f748028080033d0513cc80084128c400160800f25002808802c08004ff5ace00802a08002e30056cc80040801f3911a7148006043968001e080132d01ea8c802a08047b10039188026b6ebbc001c08067df00faa480200828b2f00008c81302bf47c040409c9ec013e08001a300c26080480800fd90ca9708076,
  0x852a630002588068080661d013018804008013f30121c8807e080493d0015b4818609dc50000603d19400480802dc5002acc8044080f0e900017c801e03d8b0000c08c15d700005880a208185f900239c80a6058548005c08001b7080036d02f3310058098940000e94ec14001e0324680118242cb801e80532a8016008018a7000d68839609badd100000c800811065c0034954864003e0800b150021b88178082a901000078803e04141c004e090880000a084817b0001a4800e0847c9b0000708012062d94000608000c108000df047b61002208123eb003b1c802a0800185009a68800e0806db10035cc807c049af400660800829003558806c0800b290721b080380738e001060802f0b008a84801808011ab0035c481bc08001fd008c7c8450080009d0a488c80d208023030101e880127804740014080013d8c012c80c6263ab0005abbf3cc0016080422f0060908062cdbee400c4,
  0x80b3e300224c810c080038b0268ec81820800d81003cd081fc0809bb1004c08800c080432505130080183f981000020800a8500c4548004080296501574480066c2b68002c1b646000d80804409003bb08030bcda10002e0803661000ad4801e082ae8017007667800340800f6b02aff08056082fb1f00026c80480ef88400960803cf100cc2880d20ddf7401b66235180138080025107e9e880160802e57013d7c80685cda4c000408000ef01e00c8006080166f0037f8801805b93800240dcb00002a58497c00300801d5300deb4801e0800dbd024cf082ae10ff6c015a080000d155400802a7981ec003806e614009a1951c801fa0800185080020903ccdd0004128634006208007f7351268802a020a6400340535a40032a02298002e0800eb7004344805a08552f700007880200800e7d03014881de080037126bac480aa02b8b8003a08010a5007fec8066,
  0x635538006608002e3013aac80a807047c00020470a8002e046b840054080b81900b5bc8024a7733c00180220d4015e080692901e9a0801008000c1062dc08072080026b010c14801e080038f0044a0800807661000182601e00024080016f046348816c0800bf500ccc0824008021dd0021c080aa0800d870046dc805e081c41d00015083ba08222c100009c80a403f98c0016041f8800180806a91001b7880240515700008092c38b000040802808001a538d3f0801a03ab3400ae0800c91009da080601527e000781514f0006a083349700045c8008080a5a3002eb4802a08024df05e1a880300802cef0601e8800c08001991e67008022c8de7c00f019aacc00020800c254c100880d64f5b94000e080b45b000f70800a080049d00d2fc80208151dc000a4c7b380026080a09900187c81120800a49004098816e08585af000084801a0800d2d00317880280471780056,
  0x3738800360b8aafd00000480100805689008cc480742941f400280800b5d0bb92c80e0034bf400420800097037b40808405f28801ae02e14c03cc08003b9081d7480060802f0500133880140803feb0007d080185a7a20009a01fb9c000c0cc63c001e0872580050080017b1211c8809619300c00d00808687003aa480600800985318834801a081410d00011880fc09098000b202aa44007a08001cd019cb880340800f0d001140813208009ad852a8c800e08576b90001c0802e0605040032080023300898080461020fc000e059b180064080a22f005fd08018187b60004802d2d000441bbc18007219aaf401b60803b9f000a2885ac080063d0297e081024979ec0016021c300002028cdc006c08001eb417e14801008003f500ba84800c080135d012714807a0826b49000698800c080131900c130803a080184d018714800c081706500015c8006,
  0x726748002221390c0038080020b0198dc801008030a9018e7c808608002dd00501880422c28bc003c0805d79001f34804c0801b31000bf4801408000fb08001a3013f250018080065b117f048012089b6c50000588006363e1400160800abd0c7dd08002080ed1f003f4c803408020ff0054cc8036080010103b6e8801408f906100001080660800e2139817c820808069b500030c80da080154301a06080ae0806a67001aec83704f72ec02280868f7100002480fe247d3800280800043047058801a080f5f900021480280800a390ce76c803c0800f95000edc8008295f3c001008009ef3068ac800e08021f1005ec08010080079f6de420802008001cd01996080160a4ad5f00000c809202d4900022080266901c3bc809e45ec5002b0080098900189080b00272b00072030a64001e08095f9006dd0805208026270005dc803009fd39300000c800608550e5000060801e0804e19001f74803c021b64016e06b67000620828e110007cc8042,
  0x800151011f9c8456080b0530005f884b008007c91ad3e880340a24e0000e15157400226a7280001808218dd0001508002861f4c00b47d0d4c003a084733f000090801a08467ef00013480180c75eb50000048010080069d00fffc80482f439c00140800e3b07e61c801808016db004dec803c61b43c002e0803335066d5080120800ddb2000f4800c08016550010a4800c02bbfc004208000f109d4e88006026ea400246d2e6400200800da301022c803a0db150000e0807c1b0005d4804602a3d8001e08003fd100f1480ba3cb1a801860800751006b1c80c0119c6403ae1d1d50042c08011d700244880140f4070000608334f900007c800c74318c006665aa600006069c4c001e033e9800423ce6d400040800295005c34804a08006170104a880160808f9f00339c806008006831ddf6c802601df000046080dd390048cc804a0c26600024,
  0x835af10001f8803c461670001808000e93905a0800208043ed0030f4804e08018d104dcc080065a7a540004379974000806002c000401eabc00b09d6e94000405c49c00da080007f08000b30fa92900060ff59c00360800551006200805a08012c1162d64817a0800b1b025468807c18b52000b408074e70040c8804208004e100369c802c08000b502e8f48054080075100b06c82580800481006034823e01b228029a08023950007a480540800829005d6c803e080059f00b39080582571c0008a0800aa90160bc80180e84c400502214ac00120dffd80010080658d0020e880e6080430f00082480420803f0b008068801c08016c300237080200317b0003a05a8dc0014081a3050001fc801c08001d32be9cc8020080547100e554809c0801b47001d0c8034080003d053fac80024badc80046080a32b0077ac803208002cf199b98806c0806ee3004e70803408019a9013cc8809608047c3007d4c8074,
  0x80023902fbfc801c080481d005cdc80140802047006214803c4002d400a201ae780040080078d0085f8820c08122390002c08144848d680052080243d00852c8024304ddc002a4ff33800302145a800967f62b4006c402eac00f608001010615d8837463364000a20a71ac00b4080396b00076c80040800fe9066834800e0201b000245fc2b8002202d33c0042300360001a0800cb3004c7c8078080128f001c8480d0572e8c00c8080079f09cd3480be08001fd036e10808c0800527361328806608725a500017c80349f8f4c00200801499000ebc80960908bad00003880b208006fd07278c800608033670033a8802002d66800160322ec001a2481e8001679e03c000e09cc80010207eb2c00fa0802ce3001ff88288080610f000348817019155800360207ac00881e609c03ba080031d008538808a08003d7014b2c80c6,
  0x8033eb014004852208044ab0014b882b80efce8000602c5ec000801a1ac0022086f39b0000d88002991ebc001807535c00cc082684900007480240a9c3c000608036bb00d01880061f30c40046093c60008008c36dd000020800a0802a7300d794802a08007bb0699d8800210ad14006c0800115080016701bd3d00301187a4008e080120d15a4a0803c08011470afcf880020800c9d00d6cc800c0802add00149c804eadf990004608000d3080019902daa500480ae12c000e08005f31984b880160804e8b002f94806e14e3d00028066c6000c80800049080032b089ad1002a08001fd45175c80ba085c3e70000988024025b80009c080745d002648805208002a10e1aa482d208009fd00bf00811e066d1401b2080029313f0a082a415c31800360daa240026080025700bd20805808023d5019050800e02f87c000a029880004e0809d3d00f7ec808c08ff44004615a8c00026,
  0x80059f00f87080981c172000100802bfd0094808002053da4005a0806bef0005c880160465e4000ca085dc001a08003fb5d04d08016130c8c002a0339300072089970700008480a26818e8000e0814033002c2c805459bff4002e08000c10c4458804e0b595c00260804d9b016b208216183c44016c1150d4000e02548000240801a1104f01880160804a57002e2c8018035184004a48ef9800b4080bce10036208052080006b08000830714e5000c06fd14008a0800b57010b3083f20800fb54359f4818a33a038000e01cd3c001008002930562bc800808019c70060c48006054340004008081310045c080300800e571087e0800e08008f503f9ac8078d3a1640082148dd0002606ba2c0010080a54300759c80140a298c004003093c00020803380030ca5518002e02517c004a08002a503f26880582c32380126,
  0x28b1c001c0806c2b00acec80661c5d2000080814bff0033b0806a4185cc00200812c6b001f7c800a0800cb5114f18803c01d970003e0808c3900049480e40802479002a44852c08000b507104c832a146ac0000608bdbe300003c80500804b1f00c56c801808027c5001c94804e080580d000bf88076086c9770000b48002796588002a1d5f1c001c07c9ec0014080760f002284801008009490bbcbc800e034ce8007804cf58001e2312a4004e1697200004080142f00b5c880180b48b800380a3055100000880060800af1009484802a0807bf10007d8800c7ceb800012080013308003b902cffd002a080050b07af78801008098c90056b880080fe4f80018b95dc8006aace7ec002c38a8bc00602b3954000c08008835245f4800c0806a2b000f348006082b289000080800a1a34b4004a08011ab0026388024080095f0034108306042c04010228118004d8,
  0x8009f70085208008080280d0121d080169acb6c0072080025f02a600800808000c5132fd08028080029548b9a0803008006172178c0800c08012b3013728807e0801e4d006bac80d20800a394ead2885480800595036bc880a2080074f20bd4480f69ea2a800360a97ec00104315a4001e039c00001e080024b08002a500dca50036080051b064c68801208003290cdf8c8008b12b940010621cfc006008017ff00201c801408141c500044c8072080bff30002988078030e78004650eecc0060080a5a9000384803c0803b03026ebc800c164484007a080bc6f0007e880e23f2c1c003c0801d69004ac4805c36da0c000697ce98001e08007450046cc80dc080005908000e30374f507fe0800ceb0a7a788054080021d2b6f2080202a6020002a08086750036d480240801d63000e8c800a0c8fd0001808008517f98c0805a026b5c003802836c000cb4800c002a0801273008a50801008677650002108056,
  0x80247d03c3d881f4026a4003ac0810d1b0005e880061cb9cc00145deda40006aa50180030637f58002a3856040006088bf80012082ff95000094800408004491afeec80260810187000910802206e63400380eac2c001c13a1840002080002f0800257580c01000a080040f022ca4801206eb38019201ba44001402be44008e08009d902d3608404203258004608028510017348020663344001e3ccd9000a82e0900001e08000d301a054806c080240506875c80100804ad5019044801a0803bff0014c8800a0809c0100326480120801df90d0860804a08079930040948028082e64b00036c800c04bf0c000e390bf8032e080033b13424480024f64c8006a08008f523f424803208035510070d0805e11b20c009c0814ced000bf4816a0803b53002048809c080268f010c90811e08505f9000354800e080700f0003c8802a38773c0126081385f000218804c,
  0x801fe7001420800c0820d2b000928803c132410001c0805273001e488008082c0570002088066360004001e077180002808005ab0800655004051005acdc53c00320ec908003a080835100137480120800fd3116880808c021ad800228bbdbc009212220000460416ac02128352500052080002507d334810e09add000aa080377500044c803408026c900c18c85a0080f689002d9c80420800133080016101deb100142423d8003c199550000c080148d00c5a8803a080f5030002048060080114500351c802c080410b00e7dc8006086b4000102b6ce000a801a7f0001a0863c7300005c80300804dd701691c808e2e0da0006008001fd00fd20804e05f844002c0801f490022ac811e0800ed1555570803208f1f3d00001c80067421c0001c0834e9b0006a880240803ee1000540804210955400720804c4b00e3e880060af494007e6065d0013e08008830193ec8216,
  0x800fad5243ac806e0825d2f0000b0807211555c01a20803f65003318815c335430009c08010030027488404197890000a440ba4004e01e5a00012080008915b3c4807a405f88002a0a42dc0052080041bce3850801a0801ab1002d8c801c06f6fc006854d64c006c085a54d00010480d2080027701c8b880e8080467f000d68801a080078d006f1c800a52ba80006e01abac00040800eed3aeccc80ba0ed7f8000e060d7c0592611bf800b40840031000480807452dc38000a080af99005e1480860803023001ef8811e019e3c00baa4cdd800660a03ec005c081f0f100178c8078080263f001064803063e3e4004608024df001728800208001a5061d54801c701ba4000608000a7036960800e14b58c00060806f8300032880cc06bc20001236aa9c000c289c3401c05f0c1c0212d40f80017208000dfa7af6c821e,
  0x801619127040802e0814539000144806c08001bb12f90c809e08008bf00b45080304284b0000a9813e40020080276b0008fc801608005bf00489080bc1b4a6801301038780068300218005e07b50401980872dbd0000b4801e043620000e042b3c0006043fa8005a080004708000b50536750054a9ddec00121a0b78001208001a500f62c80302e9ccc0082081a7710017d081c8080032b0800823004c2104b608002e30f4efc800c080090502efbc8038046e1c001e08718670000d0807c0801cf904edf88044080220f0faa50802208003470050f4817a0f36180092081da070001248024034574000638090000480800bc33f0dd0801e478e74000c510f440004038dcc0054c33d440182211b68004c713370002c3041f80028080037126d618801a080075500200c80124207d00060080159b006ad0802a0801b7f1d82c480480667040010,
  0xbad4800822589b40056853b5800f408000170b18108024021228003608010c100b97c80180805615001a34801a26acb800781248f802a646d20401e6653db000880800db7121e00812808000b508002e3018a11000a08178cd0001a480300e2f8c002407529400360800161019458800e022c4c005808023f300065480620800eb72b562880ea080015d0d355c803a080f667000690815e44861c0070080492b00059480620800d3f6db550802208008f53d353c8006100004fab3600808c0801e3d036808805408016b5003040804c2ae3880018086d9550001f8801e0800a1301f1048032081278b000128801008016f908de288072080151109be14806e13b328005807baf800020c19df70000048076484a2800060852c3700027c800202cb28003a08006d900a2b4807a080010d23bea0807208526fd00004484c80299ec002208006231150388062080c461000bcc800a02eef00008,
  0x9b539f0000188024497820000e02b7bc0090c2155c006a082dd7300051080f608020e3001824808a08a2e8900003081680804801011100807e080049d3402fc809625dbf800140eb8b0003c59d4a800361d7f1c01302bd8d4007a080b8190002988010080ec7b000528805c1918a0004207156c004809425dd00001480ca0803a790045a881fa08061c9001a8c81f608000e30800199055cf900fe080c211003ba4814e08000c1080028301b18101c40803d430014c8801c0e3640009c09c738001e0800cbb0a93ec80080801b4f0741a48070080028103c71480861d84500016080003b0a14b48036080db6b000858801a0802051001c34800429e614001e0810cd5000240802c7773680048478858002802bf98000e08016af0417f480188e1144005a0a9798002e0801223008f7c80d8080363700792c802a087c13f00013880c80800599381da8820e100001d86dcfc8006080135d003ab08014,
  0x5924c0001c0800049080006749324900840800463038a00804203270c0078084594f0001bc800c0801741000dd4803603e02800240806bbd0003c0801208115eb0017f4801a080155f0044f8802e08031f70016bc804e1c2930002a0800a9f00308480200800d2100a0e4800c08030ef00068c801e19c7080010084880900016880080806f850020188024080027708002ab0289910022081be8f0002dc8066080000708002dd1fa40100020425840058080138b0031ec800e102010001c080208908e9f880140800af10167908030bb07b0005e0800de514daec801e430758006202918c0010080040900372c8042023310000613a394000e18fc580046512dfc0006080052709fab0801e08000832202cc80480800071108ce4801a6afb100028100001f20be00801a0a842400224ba7b801ee2fca6400161cff80006c080062f002b688030080074f0043f8802a080187d00d34480260801d63000de88040,
  0x4eadc000608002a50beb688058383c28003c08003a91ce600800608060e902535c80560800ed5022bc8800408523b70000c0800e0800cbb037c548004101034001208029a10053e8802a0800c2f0031d48012081117100348080ea1ab20c00e4080dd9b005cdc80060814543000858809008eb18f0000188146080221b00476c818a08039410205988294774150002617a67400300329d400ae0802c2304ec888012281234001608164a7000e58805c08064930111a08010080023b12534080140de508001c080049d0241e0801e080091d00429c800e080075100a7c8800a020f64006608000ef08003e5028279001a22e23c004e0800f31009c28800c080475d000640801e5b5ff4007c0676d4001a08003470161988004080902300099080302676f00002080877700028480300264a4017e0800d13009b70803c2d0af800122c6b1400420800cb30ccd50803e090b9cd00001483722aead00528,
  0x8002a1007e1880661d0afc000c09945f700000c8008080aced00398c804e08011630c5a08801808009e30097a880c408089d100fb40808c1625d80070522b5800080804115001ec8807c0801ead0ce940815808037f301345082fe0825da700027c801208005a700a530809e08086090002bc80120806f3d00101081ae08000c1080051b04686d001e08020330a7a48800e8504a4001c0800709db144c801208100fd0001808014591fe80052080df9900021c802c0227ec00360800815001cf08244025c980174021480002a0ba2c40014cc15bc00100800ec3003f9c80240836bdd0000cc801a0807f63000cf8801e08004bdc12bcc808208029830036d8811c5d7cf005640800dfd004168802e08005f321cbf480080800cfb0289fc802e0800e9b001560804208007c37a23bc804e080011920d840804a08102bf004bbc804e080a53b0072108034457cf8001ec1d5ec000c386484004414e1fc012c080139104873c82a0,
  0x291084003811dfdc001e0401500072081c7e3000a9c80b82c358c06920803d0d001838800c080107902ce008016080103d0021e48018082e8490000e4808c0844a9b00003480060805e07004180801206daa4000a08009ef9341e88060080576d000d6880180802e1902a2e88012023d84001401e24400720800c8901f168808a0828e4300025480be05c1d8001208001a5031bb4806808e5c400280b961c003850e11400460cf37800c2084793500022c80240800b2900d73c8040590cac001e0887edb000030801a080cc23002a44801808000c509fa3c800a0806d4f0004f880d208001af080079f00d80d0042098c1000180a0800009e08027c100569c807808069c500067485ca08ba60b00004081da02c4f4000409db9c002a080184d05a510802608128150006c4801208001910094c080280883ed90000f0801272849c000c0b17ec002a020520004802a2d00024,
  0x801a230be3b4801e202bd0003c1651d80084080089f0bb7b0817e096ec7700000c806e080df55001fa8836c1021a0002e08b822f000024801a01aef0000a080076d49848c80260800977003dd080040b413800200800bdd04bdd88004438ba0003e0c407c005e02abb800cc115830026408001b700b74880da49e884000a080004708000ef272101001e094122d00000c80020810015000140800c08af817000088800c080003d03d0f0c09608356400d892ac5c034c06c3fc004a08002770233088034080188502ac60800c3934f8001e10c2cc00780804c0102562c81a60804111000490801e064a24000a08000137c7640801e1ca42400360806871005358805608021dd0413a480e20fb7480098da7248001e0800dc900a7148042080097100806880340879a510000f0809008006fb09ee5081aa04d10c000c080058f011f4c8032459320004c08001df0ec0588006,
  0x8018b3001d84802208015b5002be080080a60900112080051103a40480382d65cc00a0080015b08001751c59e501940803cd1007f3c811e0801eef17b6c8806c300a80003608000bf302004816e042588001a0862bc700023c805a0800c31001f30801008003130098d08002209474002e08011a502f4f0801e08015650122f4803e080199700c2d881fe099312700001482800801da70024cc8008080007f080043f077595005e081d1e30001b0802a2381f400544e6b3400146291c4002a1e9998001e080159702ec84803075c8cc00ea2b7ff800e80800a6f03754881b809489800760800fe9265cbc80d2b0620801980800425007ff880120830e270007748038082580700052c809a25fc20043237244400020800b6500329880600d8a18001e4ee3b40004080803f00971480060807ea70025f880545c0b80001a038e3c000a080078d5a0078806881af2800a80291e80006,
  0x800a6f0106d0835408009c7027a7880240804f3f036f2080480800f2902c83080162ec98c002a08056d5001b9080120801d89010e6c80020819c1b000bc8801c7eb190006c080d18002a080007f035f04806c08001671b62dc805a08018a70a00c8802a0929f0b00000c804809dce2b00000c81f4c070640268980b5c0066075bd00042084956d0000e48098080832d000a6480300800dff0bde6c802e0800a670e00a080ae4f46940290daa25c007c0801b7f026f7c802a7cf218004e0a04dc002001c28c00b80216cc0080080988300f97c8006080102505e000800c080081500f57880940540c0006e08031670020248024052114001c08080e10065ac801a14233001f801cb40002e5f820c00320820e9700038083ee081d7bb000174802c04915400280e81f4001a03f33800040800acf0656408014085008f00012880040805a9d0047d08024080a70f0011888032,
  0x168d1801e408005c904eb4080e601e2a4000cbb373c006a0800209057cd8823c0802b4f0029b08034051258003c26e0500038099340001848815000241b474800ae0801b83023f2c80f6081a245000280812c189278001e08025730027ec802208023d5029a48804208003d70318e4800c0275ac003008001f300b07c8012082f94b0000d88066080820900290480e05d634c00c40832a6d0004ec854e0a65880004183ff0000c8adea8007e1ad5c4004a0801565000d888004081fc0900072080b0081a0ff000ac0801c0800ab552d8c88084080045d01278080080803eef0014b0804c1ee238001814be18000862130800dc080b8850005a080ae4e5334001e91a4a8002c8feab000788eed0000dc113b98010a080135d00a1bc80303b9384003c080bd9d001ccc804c03327c015e0807080054095418300002080a8,
  0x2e650004208005ad00c864808a0816cbb0006d881220800a31006794804813e55c001e0893b8d00002882aa085877b000054829c0802ff5000cbc81ae080c0f10001e0800c08003b3005bf8800208006d30df4a480420825d93000140806c151fe8010004414800180800241122f588024080f60500027081f431c868002e04a13c004408024f702ca7c801e0800e1d00bfc8805e0204e4002608014a1015c2080480806811000770801c1f2f4800a40800665009b3080a008021e901689080420801c2700111c803e087e6e500013081c00e781003320247dc005e0800191484e90804e080078b00d3a481260613f8000e86be5c000605e520006088d060007602400c000208003b3055550803605410400109b55b4033c3b3514000e065170001e0800259022d2c804e081a4dd002288804e08129d900397c805e08000470460e080426544bc0002afac0800a8,
  0xfc058001c081a0f3000a20800c0805aa9005208800c08060730182d080080823ea30000a080460aaf64008608022e507daf881e6082384002a030b78004e01e35c017a08007b501d428803410000710a2d50802a206b4400660d19d000140801a3f05ed388010156cd800120801633006da4804207c4a0003c125058006089014800123ff09c000c0801a6b09ecdc8020080a3e1002e2480a02a861c00da0800be100aa788288142a7801c208006d90027a483f4081f07f00030c80188662a4004e0450f0003208008ddaec2a480280808eeb0002048044063d94000a0807a59002ee0803075cfc0002c084217500003880a884d5c8003c08000bf02ed608046080775d00576c802a0802abb0009c0806e0802ea306c1848046082a16f000768801e081f3cf0001ec801a166eb8006408001f706bfa0806008008f90251a0800808006fd3b67708034047508003c,
  0x8005170043f880200816e80058080060d06f9788002cd4dac002a0804df9010e408102082662f000bd48120080283100574482f22a652800320801fb500074c804608077a700037880320371d4001208008f5150920802e08357d90000fc823c16795c00be081b473000c30802a4ff5e4003e080534b02a400800408000a3019c68802a062fac000208058ff005420801003ca80000e080296500419c818401971c0194ad359c000620c8a800a008007cf0d3f68804a9bd95c00609c0dc40084a28e34001202a5a800180244e80046d24464004e082d8d50003f081880803653012d0081a803d5f000ce09b66c001e0556d800040801b6b02f730807a08005cf0078648058081919b0001bc80060889200024831378008408044530009908032080be5b0009a485284d65cc006ca606e400224fc500004a081dabb00074c802a,
  0x82d4af00070c800608002e7023ca8808408001750333a080240c5398000c081a25d000140803c357a28005a080150b00184c804e29688800042fb4100032080349d001ab480c6080046305c08080041189f8000e08094090029fc8004c2a4bc0044c73abc001c7344e4003c081b0dd000d8c805083990c01a8293fdc0056080044356c1808010527220005a03198c0054081d3c300062480024000002cdf294c09608007b5002c74802208001250108f080541cf0c8001a2e1dd4001008004fd01c854801e08001074e09a8804e4e0e6402e837dcac0002027d28025edc2044059e0825f910001b08002080028d12302c800c269974001ca8ee2c001e060ae0001e08044fb0502bc801201b60000062d53f4000e086d1c90000e8802808008e903b2f88048080015100ead8800c08006a10e0460800c0e7048000e081c2310000d48052,
  0x2f32f8000c080062302f9708060080e5cf006e10805c08001330398c88142082be400da0841d0b000320803602548400b80291fc00146ed10c00966a1a100016195f3c003008012d1174bdc808c0808a5b00f9648040080063d05dbdc80440800095bf903c801601c8d80092080089b003ea480460943f45000018802a03ee2c008a0800dd5049bc080140800ffd0157b88070080139300e808801e080149901b7ec801e08000a708002091692c1007a0337f402d6080080f00c16081b012214000284148d0004a01fe7400ae0800a49151900808408009890a85488028082e3a500070880b606b8c40184080002907ac4c806e082652b000fc8804008003b304a418803c0805e2d001da08018349ad0003608000651b94a481926791a0009005e680003808f3dcd00001080184f94e000a002f220001e0804ecd0115ec80966bfd48015e542f8c03d687d4d0000e,
  0x806b2d003e54809c07c7fc006a0444a8017a2c2b84001a080c3b5000970804c080276b006d3880440249b00018bc1440000c0800257080058f007079001c08aad91000090801408012cd080ab882506ce0b800e60a0864003a08021f10040f88026098ced100001481180800293011ae481b8080c51b0027c4804e082801f000160800408022e1000f18800c08009d9005f408038111c50003a0800e35035c04806810002590bcb1c82d048449c015008018df0042c4803c08017770077a4803403f0840048080023b006fe4801e09ae60003c08024790068b8800c0c3930005a4bd9140006080033d0a1c708032080439300599c801e02b930003a0800b8925c1948014080142106532c8040359dcc001208115630000f0803e01aa5c072608007d3001fd880a20805a85000524804697db98007e08044f9001f2c800c0841ef70000cc800c117d5c0018021c8400064089f00024,
  0x8124b100038480120406380098080038f30329881ae3f09e405e408006f75a927480288c48040002569f00004624480c000e080c3bf0054f8800401d0d0003e0818b930001f48036030698000408011151d9d6080240803ed7009dc8824008001af03e238802602bc7c00061913c00024080089b029428801808c1037000088804c080341b002a30800c08adb4b000018805a080037100c57c81680838e1b0003b481521af590023273c974018c055cd4000e081108100464880307a5d78002a191f0c00060806193003f28802808001a3022668803228267400104a8b540038080080f001c0c80b804f2e4009608000610af90882e20800107017e2c80380800b6f3488ec80600e815400b8246564006e060a28000c0800c07001d60801c0cf5b8005608000c510e0d4807608154f1000b10803808031730015a080340543a80078080ff8b0003488242,
  0x859a110000bc800a4f752000180800a61586c5080240801d21005e988032080a35100e6ec8028080099b04fc8c800605a6480054065940001a08096fd0001dc803c0801b5900aa6c800a080ecbf001500802c08005db0137f880a607197c010201d418002603c604009608006835e9160809408017b300121880380808bd900111884502e8d280432047a5c00465d39d8000c0800185028b6080120811641002394801e99dd400038081cba70016708028080086901ea80802c08046d50005a880166fbd6c005a0802a890254e8802408001cd009600804e08008bd12632480241309a40012080a1fb008f288062097e59b000014800c48734c002810c19400263d5680002a125f8c000a0809f8f0083888014080041b9c085080761364c40050080556300071c80040a0bb4f00000c80060800d85015f908050080115f002210803c084d64b0003988022082a49900068480b4029db40060,
  0x5d90c000f00800de502da2080c6ccad4c00800827a57000244800a0809041004740801e0822b1f000834801208000e97c2ba0802c0f52480042404e84000410a9ac008a0802225007878806207ace4000a08012310df5f0803803dbe0002838c6d000920802ba500ccc4801e3c45b00090093f8230000108594357548012a5dc744001818084c00ea098eb0007808079b10002a080209bc8a000340d4028003808002d7006628802a08be5c00dc08013c3020724806252691800161254e4000c0802a1d001fec807a080483d001ac0804c080044350a528802c3a8790000603a19c00520800aab003ea0800804565000f002ae90001c0804b6d0086e883929f2164003a0439e0002c2043c80006021afc00544deafc009008013f901009c816008004076ec4cc81fe0700f8000288c3240060,
  0x8067790014f0805408033d300f9f88054651e6000661a5004000a08000b5053340807808085e1008430809e0876991000184804208017c9008050805e2cbbfc002c08006f122c4cc804221aa1801180813139000888801e080b5ed000144805008b5f4001008000711e8844854e25c37001a227810c006808071fb00196c801c0801a2f0026c4803e0b07c4b000008804682c6a40018cf11dc00140901681000034802a08005d5043fd0804e1fb064002a0eac40003424b298002006d0280004a12650005c081e0cb0002a880760b38ec000e148850006a082d7c70000cc800e080101f00166080c67d774c003003d4bc009c104bac004208024f70016a8800408021dd027750801808059f500330080200801b9d0008c080b2080003507d43c80d40800d87037a3c83ba080004f4bb8c081fc13d358000c08004cf003c3080240802263002b98804a0842f650001dc800a,
  0x639d40076d3429800325ec0e40024678d940018b978e4005e0c3ae0016408009ad0029d8818c0803ffd044d80817a301d5c0024080040f00f43c802e08f1a83000018809c0d7af0001408034a5003908802a033bec0016080010d080037702f809004250d69c01ec0807d1d01215c81d60800751067f0080240ba2c8003608004cd02536c806419101c00242c9874002a032a78000c08000b3527e50808008043f10243b0803a0804a0301107c83362f8230018008007b5007290803808002ab1fa18080cad6ce6c0012080187102587880260800e7501b934804608000d356931080020836d69000064800c08042f100aa9c802e657078005633277c00b8b2197c0014080668b007934804808000d36ca2dc80120803e2900088080240803fdd004208810c177a2000f60800d8d00e79c80660823377000078801204001400ce082b0e100005880720804b43000584802a,
  0x28d118002c01d3c0000ab624f40060100000b080006d5820e5403e1498300012019f9c061c0802b69004104806e08040eb000e0880dec82e34003a770778000608012bf06636c801808001cf01080c802a080016708002f9047869004e08010c9021dbc801a08000e508001a302e22900481ecaa8002222869c0078080969d00c72c8036089acaf000018806e69bca40082103ab8011008224770004888012698c6c002e08055670261a880540814855002370801a343b440006056810001c2afd3800483cbb0800267b8764000a08e7971000048802417a360001a0308540028080e70500218480a2080019108001f703a8a900aa0820e4b0000f4812c2e17dc0262035928009e0c4dec018401b0b4006608000a308001fd048379002a2e5ffc000208009230b908080100a91a000b4024d38004e67844400d4080ef950006048136021e580032,
  0x20ba70003c2af828005c0800b651f98e08208024930019a081fadd000374807008146b7000114804e086d0f9000060805a0200f40002068818002e1f20fc007822086c002c08004cd01b5a480308bd6e4006a1c209000b00805689000530809608007790fea3483dc0801bc50020c4803c0801c4f014724801e087e8410000d8808c08003df008e40800c63add80054080010d1a0480801e3bf9b400487b730c008e0803857003348802a319a4c0006c174d80054028e30001408315110000588018b1c418001e08328bd0001c4808e08008058cb0e08518080111503c7f0806c0800dc9005ea88046082b50d0000e4803c4a562c003c06cf9c00561ff5500060080049db147f080040800f95000f188006082a97900015c800608583850002d080b40f3e58001401d240008e08000c502ea4c8044080552b000d0c806608167f9001d9083180803a130009a08004,
  0x100044f008aac801207cac0001608000e52a8514801804b96c00f6081d08002a140cdc003010cb9c002a086f9df0000308062080115900d1ec809662f20000162df3cc0002080704f001b5080040800071080010f0efdd900b684f6ac003a08272800021869740004052bcc001208000e30e527880560804325000b14800448dfd400260801f970abe788034a68030003c68c118008a6e70e400c8693afc002a080aee30001a0826a1080c401e408000590800151189b0500540804369033a8c80fc08000ef08001eb010195013a0800c5f6b5cd0827c0d44b800285fd2280066082e19b0000548060082cfd700009c802008003552533fc80400803b7b05badc80560820095000410803cc43f8800161e7e9c0014080fceb00043c8028029b14005a12b220003c0800a8120aa688014021b80000a0801609004b0c80021800e8001008001d3372918803c,
  0x80088304e5c08228157a9000c60800397297afc802233ada0004e4e08640030d178c400301ebe5c00240800cc703bab4808c96d0f4003a0800107080081500f5d1006c06a9c8002028b5f8000a4a46fc0042080040700fe4080020658c4006c0bc638f0000048022908a6000260806571000974827a1529a000f00805c6f012180800e085e6f90000ec8394080007f080048107db750006c42b1000c227d4ec005e3d3e30000e0a52ec001e0805aa3000598800caf4c80004e09d70c01a2bfbda000120e727c0042b2c818003c08002dd0139808008929bd00034050f880050cf6718004c0825c39000c308012112bfc00240808a0b001ee48012080635f000540808003c1400048080acf70001708010105a5000a4067ce8000c0802c23002c3080b8080094d009e40805008001392a34a086ae084f57f0001dc81b0,
  0x807b010007d4804a08006bb057e2080280807589001050808c07509800160802195000d5c80080f8eac00360802cad00257080101d283000360a7ec0b00000c80300a206c003e0af388001c08007c9059790804a0802467001cc4800408000c108002c502889d002402813400721ace6800380802f0b0013e8805e0326c4004a080095f0080d8806408000e301c4a0801e0204b4007a136990009a0804e19000594832ca29dc402f208094090001808072073d94007a080074f2c463880dc080293f000870813e375fcc002c0493b4000c1229e40054080076102438c802408002831b1514801c7c827c0008640fb4001808005fb25aec48054080235904448c80283d125c003c0800529064a0480361929c0008a085000900003c80843844a40188044aa40114084903300008c80182052a4002208001f702d978807404e01001d21c8d7401d6,
  0x7ba4d0001e080007f080023b0955ed01ec67317c002008004455a101c80ea0800bcf0043d88004088ec00026026c140096080071f028e3880dc037050002a0802b4f001e9c800cd30bfc00380800cc7006e1480661012e800e40800b510163a0837008002a508003a1013ec1010808000e308001b10a4a31008a0807e5500b904804808004c141f64c807465abe4002a0a76300006080098f1573ac802a0802ec1000550801e08000df08ef6c801208026f5007db0807e0b212c0004156b1c002008d567300001480708b197c00320800a670118d8804c080002508000890ea751001e2b18ec0002080034769acd0801806b98000100802ba3001c208036213ad4001408533b100029c802e08039e500771080a8048a2000b4ad683800b41e7b9000563107b400646cacec02480805e0d00d43c85fa080004f08000534b0b9900ea0348440034080009d080010f07a84500085ce7bc0028080020b13a79c8084,
  0x80005302f178802408006bb092a3080080800869002840806641e82c01265b53680018080cd5100018880880b97d800fc08004a901d790843a2ed05401cc08024fb029ea480205f4a7c003634f5e8009a088267900005480067e4128000e0801cc90030ec804c02505c00200800aab00751c801c08000c708000e512575500201008663000424805a1850d8001c61f920007e08010795211fc80300801999010e248038081eff10018f4800a04c7400072084b76300014480f823869c001e080006b080040f07a171002a0805789005dbc80c408062ff0058ec80c2084c81d00029080de054adc06301ebc2400d808005bf0041d4801c021fe400380853e40016082f69b0004b0805401c8a8000609395d700003c801408001c1080024b020f4500160801a8717893880240424e0000e4392c40010566e74002a08000c7021390803008019a9009810800c22c33800ae0628d40006,
  0x8006ad00d6b080e0080058f0992b0818c0827ef500048884f6096ec4000e3581f000240800dab0e50888018049e280040080259d0055f88018080373f000b588002080336b001c6c804004e894003609cd017000018800c0800737006f608012489894005a07ad18017008004198e0cd881624bafcc005a0804205001690804c08019ed0008e8802ab4cf0c004408001e7039b5c800c0214c4000a0808587000330801e021ccc004e8e1c28005c08007cf31a800802e03b91c020c18c83c012a06097802d809f5f8002e2a2ebc006c0806d3100cbc48038c8bb8c00220800251080031d00d26100601718a0004208006fd03b1fc8056331030001e080cf7d0001cc81ce08182890027e8806408024190061b0801208000fb01dcf4810e0800295080068300555100365ea2d40036c82998001403cb50003c01e998000608009a309bb6c80240800cb913126c8076,
  0x8029a102eb88802837bfa8000202272c0022080078b6fa980804e080337f058b548048b221bc004a295e40001008001250f13e08006422cdc00180801279132dbc80180876f090000248072ba1b90000808052c300c1c080580804ac50272708020080008b048530803008020330103d080de5a49fc004082ac4c00120444f0002608006f108007ed0027c5000c25f16c00940811da100210c8054ca90ec011621ccb00048a6802000ae05ac7c000a0a1370006e08005e704075c8246081421900048883b808012b90772c880846a2db0006e06bd74005406606400e808011c522e5ac80860891a630000d0801c0db1f80006080e663002ff480500ed9ac007008021af02fd3c804e1d6c700122099064007808148e70008cc80060800af313d39080400820bc9000ed0800c08005e761eb5880aa08067510002448064082cbf300030c803e1f11e00058,
  0x55a58001ad1573c000650955800360801c0900cb9c802a01ce08003008153e3000da8800a4ebebc002a08024dd00f5a0809808009f7002230801008ecfa100003080786fdc2000840861b7900007880b4086a5b50000f088520800a814afed4804e080394100501080200800e750018b0801866f14000100800c11010fe080362a2eec000e0d2428002e09b20e300000c80362e1250000c0804b85000348807a080526d0047b480240804b1f001e74800608130eb000b50804e0800239036f5c8010559a340074081efc100088c800ac5008800380805c050146188004080013701224080921236bc00400a0fa2f00000c8026080160703961080064f588c000614933800300343e8001094e2b800020800955054efc80840802113008bf4801208c93800a2024104023a08097c30021b0846067bbd0034ad3f4bc001808e67c004008001af57dd64801a,
  0xc904800060800a313fc384804a08091c9000b4880b208006c535c3c48024080009501f5b4807e812dc000061300ec037e0802b99003df880ea7f914c003e080017f026ae88070091292d0000188024080089b00e1c0800edaa6bc000c0818895000344807c084b75700015c80961d00b801c815e268009071a52800380804307005b5880ae0804df9000e3c802e032c70002c364e98004201c394001201ed300016080082105393480680800a9321553c802a0810843000140808e50379c016422f83401aa58d1680036080ea71000efc80825a676801a608001c10484f48180080cd1f003734802e384e1000620809ebf002b948016080395b000780803c0800047369048803c080052f007710802a0802659003fcc80c604425000080bfe600004c7e3d800300c6e58012604b3cc001408002ab12a594807c0800fd1180bf4802008015290026848052,
  0x57dd4009e1000097017d08801c222360009e08017f52506c4802a08002ab03e7b0801e08013eb1f23a4800408137290004d4806e08000c1024610800a100004906944480440801933001094811e080548f00058880cc87dec004e00800af3403080806c0800ed11e10c8800e8fb87400301d57a400362b04c000182b981000880800425058f808036083c9400360824cef00037880200808215002f98803608029ed01108480c0080024b0ccb3c818a59bc380168028608001a61f7ec003a0d8b10003e021fd4001e051ab8001695a6e4000c081cfc001a9379c00016080a2230004d4806e295e880078d340f8010e08033d302d694822808002dd00dcac80ba080413b00039880787743b8015c08009ef015dc080340800199018df8803008000c101fc68806e08cc54b00002c804008795c500015c804201e6d8009008055390003a880ce17eb44006a,
  0x8063c10002f8800c080245f001420801c0800185092a188152159874000c053e9400040801f0d002934803008008bd0078fc80fc2ded5400380802a6500e18c83f008103a30006ec82b8055f4c013e0b3f50001208004930ffeec8012081a1d100216880041e00c0003ea0081400300805437001cb4802e08152ef0000d8802c01d090003499019800a808001a3064f08800c08001f76d1e20801a08004e10631dc805808004a352788c801a08000e5080010107e909002404d30000340804dcf02abb8808a08a534005a080fe5f0000f0800c01ab98000c184c200024033978002a08003c7048bc48048a4f28c00244bea24000c11387400240807ef70148ec800608016f901ee4080ae0810bf500504c802a0801105063150802c08113570001a8872086fca800c0080092f171ad88064047c70001e0800137013e84800c057f54001e082c3d1000060804e0609b40018,
  0xb765d300000480222bc4a0000e145174001008001c900a8b480aa0800257058490803610c6840070023184002608101bd0018b88030022538001c2b116000060e760c0056080057722c838803a080178d03de848096085a73d00004880320800cfb03829480400801343351c84803005e16400200801f4b0dc45480062adf48000a08029750073ec8078081118300401480b604fb2800340800ab518a0e08020180b200012d66864002a0800bf5008f0880220238740104087178500002c805e080440b016920802008004bd004d2080b80842e3b00051085a20805afd006a7c821a0801dd7001fc8802c3073a0008208005030fbc94805a064e4800420801931036594803831a7dc0028112d4c0008057bcc000a150000000208034f10666dc80280e724c002c0eb3dc002e880db800bc08006a15492808046083525b000084804408013bb04603c805a,
  0x5622340042033c68000402b680000c3d45c80032096dda100001480660f98d8002a0edd0c000a5fbfb0007e64592400da08194e30001a0828008026290dea2080540305b8001429a9700024a82b8800480801a7d06ec08800a080f269000474803229c2000036087f0400880800347080058100675d001803153c0074080c179000a64816c080063d36914483f20800ad9010e10801008050fb0002d0800c093ad5f000018803213f154003c08058f90005cc8058080016708002b3039abd402c0800b5d0036a480063905f800400800313004f98803c08016db00ec7080180808c27001aa08024103968004219ddcc00d4124de4009c327b6c000a080ba41003420801808002bd03acb080320823f35000bec813ea7d5f00046082c0bd0000b483f608005b33cded882ba080c7bd002c14802e08f4bd9000018802a0800b3f0e89a4802c083383f00025c802e08001b718d440800e,
  0x89dfc0102be0fc800f211e20400ba56a850004201e2240064080010d014c7c8060080a10f001af4800e080048105f42880d84c5338029e031bb402c60a22b000400800dcd4d5dd0805a03b9f4003c02730c005402e7dc002044f50c000c080038f79619c80281a6514001e7860480020080680901c52880300800a1f00195880580809e810007f880180800a13009fa88410080015116c618804e0854eef000034800601f510007c08000894cae68806c03de00001205925c003e3787a00034025308012806e6f800ae0800bcb9181e4803409aaa7b00000c829a080095f0048308014080015b220b2880540809497001f60800a35fab4002c080538100078482f207a070033e0e326400dcae3234000c01ef240026da56280010abdde8005a04548c007808000f1162b1c800208031c30873708012,
  0x800a971338cc800c0210840012025f2000240800511003a68802608185f500020c801683ade000420800bc300954c802001fa240016bc199000e4080010f58eee8802408002bd006d20800e19757c0010080088300750c802a08000a3239010800208034c900c1b480ac080259d005214805a08957fd0000c0809c2c92c8000808022e105316882b86da908000a084273700006c801a08009e30b89c080540aad6800220464940056080103d009328804008001af080055d019bd90002080631700238c81da080036d00ccd081020805d55019094838a0800fa70135f88022b93364001201f3b0004808021af0c19e08056081016b00406c8136019f98001e08023c5002d2480540800e6b069f24800c08013c3019b6c80380801d630df3f4805401c564001c080018d048b94804e08000891d4a2080120817b7f000ccc8002080040f013498806c621f2000c48cccb8000608004273e7f2480a432309c001c,
  0x875a3900012480b2089bde500007882a2163acc00c6083dd9f0005688028080cde5001818804408012b501e550804e081d843001b2c804808004c700e90c805226d00000020803e650014cc801c0d2a74002008169e7000cac80401fab740006080a5530096a8804274985c001208000490712b080480800377007bc080da0800de732087c807205021800e408034af003ca083100800aab002340843e080044511f72480f21dbea000941531c80014080016f04b050803a080176312210c8006081254b0002108014080770300023880185a0298001e0800b1116b59c800a020268002402532000360582e4007a0815aeb00104080780804ffd0372d0804eb5fb4c0022080a6df0096908030080010f11c0108080080169304145080d8080037100ade0819e0800b99005aac81c25283a0009c08004cf0b26a8800a0be55403f0c281f400061b8b38007e09fb94003c0800a9f01595480cc,
  0x55544005e0801021016158809006661800260800d2103fe6c8054340ec4001c08014bd00f48c804e0810a0f0000f0802006fcd0000a080009d08493c80a8080015b080026500dc1500120801ca3054378806809f671d000008802808098f50001f8800208045bb00539c80540800de5003914800c08001a309e5ac801803e84c002208087a1000390803c08000430800047d7137900a20800337012264805402b35c01e8407d04011a080538f000508856208004250050948012080021d05e380803e0807039003a24804e080157d002af880b217c0f4003c08069b50002ac801e085bf0001aa2ba040076081972f000270802a0800d8d108d2c805008004a3191c2480120805179000908804e0828c790002e480120311f8009a9ff1bc018801a4c4026808003cb255e7c803cb17524000802140c001608013671be310800c27040800080827b83000208800c09e330018c118ce8002802aa680086,
  0x800fe9002f588020019d3800d002f058004a0806f1f00eb6c801209857830000108006080142f000f44805a01f190000a0c432c007e08105e30056a080420fc7ec0012213d980006023f0400b008000971edffc803408003a9009b7c801e0802b55011bf880120e0d6c01c4082418d0004048058084240300003c86840802a65000dec80780e850c00140800b7b1d903c802e9259b0002c04fbe8000c249aa0001808018d7000a30801ccf373800bc08009d91c7b4080fa0801a0301638c802008011d10299a4801608001e7015d2080740363f80030101458009c080428901f7608030100001f8bc000801c080033501fab880aa08032ad0944448058083fa8b0001d480140656a4006402bfa4003e0800ec36271b8801e49f084007c038eec00300d93740128080026527c65c80fa083b84b00018080901641600008084079b00023082dc2f66680282,
  0x80b2810003d0804e150a7c00180808e6300047c800a0800c110459f0804e1b5b8c006c7d733c0050080040fa330cc800437725c00567feab804b40800095245a60811c023b580006080fdeb0015d4801e0276e00018080385f03b750800428daa800845ddf2000a40805e57001d788004080083f0086d0802001f57000040832a490000a8801a080ac9300709c80280800a990263dc800670fb4800200fa868000c0805413000860806417e8a8000808051f5000ab880a0081d2790006488012334cbc001208000178af600801409672800ae3859f4006608dd30003a08011f50053dc80321d7128004803e2a801140800955006860814406252800040263d005fa0531b4004abeecc80034030c6000060801ac90a1d9c80aa795f4000186fc3d0003a82914c002a08000b5019338805a0536940006,
  0x329830001808003cb066b808064080156502b698800808018b90055a8812a3a7c9401c44b5ddc03ca0800449364938801a08320e90002ec800a02bbf0002c02a6c8003085ac7800520812c6b00060c800c01c8fc009c95f6dc0332080377f00542080060801e890023848004081147f00291c80201a57fc003c0a783c0018082a4c1000184807e08008f52289b88016100002fc5c4cc809208de1800d60802e25000ad48042080055110ea38800603e76c004a1a3e580052081a91500012c80261c6318006008047870006f880100800059027fd8809608047bf004074817008001670800377031fdd007008001c1080025700f12d00140ec73400b44e355400946dd2a402ae08301fd0007b8809c08049630071c080220800cb900482480740617ec004008001510d2d2c809c080f455003ad481b0080dd890051e48002081dfcb00120880ae080789500f5cc800608027c500169080240250a8000c,
  0x8ab9c1000030803c0886bf7000048802608000a30800287015d25022e080036d0b08f0833604c57c002208009e327b9a080780a29f00096082f96500048c801808431dd00006c8018617cac0084030f9c00080517cc0084080166d001454800a08018a7029190807e080002b080009d0fbf0500360288d800081aaa48007e080d925004ec480169d2ab000360803d85024b7c801408010030dfed4811e080023300ac808072c714e400080805707006e6c8154027ef4007808227e30002ac808c080b0ed00019c804e08004bd014140804808080030075b080d81ead0000600802f2706d040808a0b5de400126282e800340a626000a2080013901824c818c0805827005d84812653ee4802400804a4101b64880360800ed10117e4802c02863c0010080b0870051848068080addb0007348162080b2a9004d00801209a09f300001480164a0c100008054e20003008025190181c08036080019100be1c8012,
  0x80010702fc74802808140330003fc802608014d537adc8800c15e3c00082080047f0111fc800c08007270518dc804809b7840012045ff0005c0803e2f003c0880d00394f80050069c6800429b0f9c004004a1fc003808083d50050e48046104ad8012808033cb00198880941b3a80001a18d9c406f4080d72100027c80680acc6400120a95b000780803b5f01388080be04a2a400320800f470579e080040801d870084d88012080134f000d8c800675bd780014134e40002a20f59400641e4704002a081f81900009080300824e0b0000f0802c0e30c800ee08081c7004c748012082ad4900007880806322180004080871d00351080420801aab0014948006081dd230013808092080d855000a3c80c00804c070009f4803008009eb0a5e748004082b9a5000b948006080007f060798801e081340500012c801808096d100aaf48036080f175000390807e151f140012,
  0x80dd6f0009f880064b0efc00123f4868008247235c0030080077302ac9c802a080cf37000360805a0801ad70d185c80740e2c9400422a3740006a498e6400022a2ba8005208000499521f480500800a573b1644805e079c08008c8e15d0001e080135d0018dc81bc08004c70c383c803402ef8c026c1de9040240080090502496481261093f00004080030532f358806e080158f264ca480728f74e80006080187108107c806a08006170561d880600837a9500007880440800aab033b2080462f229c00481795bc000817a20c008e0800a490e9fe8806c08004c7007680807208003d102b80c80080459ac007c08017331f06a4803602c23801a40804fff000660802c023588012c470b9000d20f675404a2080071fb88a6880f687b2ec0038a9d51c001208269770000f8801e08001af08001e7008d5d000408015971e8a6c800613d7a80002,
  0x80588d00be44803e08000653fcaa0804608000e301dcf4801e08001b701c36880120800e870cad3480420800101078990816203d9d4003c081a25d00039c809c084342f00015c801808296dd0003e4803e0ca99000480876099000040827416a328001801dfb80014b65900005e08042c50120e4801e080222b071358801a2de9a400be052068048e0aec2c02281c48c4000c0800de5003efc800a0801ec10e94c0801202199c0024080091d0187ec8054c75cfc0008080023b05ad34800a0808ff9000258802a390b7c00500801d7103bd2c804c0803fe9000624810417fa440004038ea40038068a94002401fda400300457fc0016d90128008679c21c00162d78f0005a24587400320801039125458816c14e680016e0803865000834851c072a2c0032084018d0001888064080043f031d408020118f0000a808016d9000c5080b4,
  0x19e3c0042088332300012080020807907000514800a08003fb0065b88014214760001c03c828004207d454006c080238f037584800201a7b800300a590df0000088006046814001e0f21a000069d97b400ea0854f1900004080480800577035e30801e08001cf01276480123db9100018080035508e7e080242f65d800b808005cf08005f3004db900de080b6a50004448038080cce500652c808408168cb0000d4801208002a5991b5080045deb0800060fe5740026436010001eb07c2c00061cb0c800a078b6b800444f68e0020408d17ad00008883c6024ab40342080315d000c988004027c000096081564003e080045d050a38801001e258001808001af0235688030080aa35005bf880420802a970084cc8036b099280008080184d00606880947f6680003202246c000406a43400562119880006080244300358c8040,
  0x8009c70072d880a81e6e58003656ba0400308fcf64003e080a40f003f80801c6a28b800082bd8e801081d727800160804f090013d4804a124d6800480800503015568804e080064130f6ac809c0804bf100dcf4802804452c006c0aa16c0032062ff8005811659802ac796a1004a60e9c5400fa08035c3033ed08090080031300d5308002080472900ad8480360644e000246def980016084c71500009c8074080223100113c81967f075800240800b652c7f90803208002935b8a4c801c0802a6d001044801a0800b5100a40080120ab1fc0010080002b080dfc801e084958f000180802c0597c8012a0800cb91034ac80e45cb59c00200800161021a0c801e0800e87013790800c26c458000c0805e750007608042080ba2b0001f480360802e7f00cf50801c3fdc08005c0800209177880809a080051707da8482f008002830133e4806603dd20047e,
  0x77a1c800120800083080016f07307500f2c8f5f0000a086b53d0001a481a6931d3000104491f00018080398301a6a08026080a79300067c802a08008db81a000800a080061103120c8030100004760b724804a0800bc300f0e88186d0b8a401bc2a559c001e0224f8013c0237c00474082cbdf000288801210000291533fc80ba08001af13b8408060080015d08004bd010f810024080002b181fc8803016ca28001a085d2db0002a4800a0859deb0000308162080146b053c04800c0ec5a4001402aa94001c0819303000d2c802a565e00000e0805eb7006efc80180cb95c000a080057723dea0803e245f540018080068500a88c80301153cc004c08006d901871480740800ed5004c24815a080136d098b20801405507800303bb6280096080f20f000d9c8318d0861c03241cd4940094080026504686c80ba08000c5080027703c4f9006e08a9a4000c0801e4d09be4c800402553c0042,
  0x2804000ee0800805108c5480180811e5d00108c804e080269b0011e8805cac98a000061f7ee4004008079670018b480440800d79030184803c0807825005a5c80460827bdb00040880380797f800180862edb00006880ee080258d0029f4854e0937be7000010800c0ddd38001e1203f4001608100b100033080140800d4f0021f8800ca358b000460800977261c24802c266714001808e8ec002e080032900d080800c081732d0009d880e61d185c000401cd1c009c2f720400300800d3d01329c804808003fd00ec0480e0041404014e81003000185f1060003e080033d00578c80540800d8502fd5c8018082afb30000a480dc080022301eeac80ec05d8fc00060801b590dcc90803a080013900d82480260800dfd0036b0805e3c147c048c15b7540020dbe32c00de083a4f50000e080b40800b6500ab98802e080010f014c7c80380800059080024107684d000a9e71380060,
  0x48224003624c53000be080080f00d884807e08004c704e13880c808154510000c880040fcde000262d776c00600802ce3001b04800a0800a3d28ecc08006c90ce400420808927004a1081b804d6c00018080055d003e908058080058f097560802a084b0a100009c802c0801ba706ac3c804608069490075488014080004708000c725e0810006082b64002222b63000e0b6b090026e0800515255cfc83ba08fb6d100006080360b68bc0002031210000608089c30001f4803407914c00140aadc4002a0803f9101cdc08072080ad450007c48060086b60f000074803a02e638008a0a06a4008c9eaf5c00d20813ea10001b88046080006b080028102be6d00140800665055834801c08055510104c480561be0c000900802fcf020560817e0803b7b00ede481c208003131f2a2080de08004e105439c81a60825a650000b880e20801069015edc8044099c3400420807835000518811286ab9401b2,
  0x809af70066f0800c08dead9000078809e0833e40006096f10002808006fd0717c0851c0804a89003348835a8c7594002a08018df001500801e080093500c00c80200bd7eab0000048042080002f34d000800a136104002cb902c400280a9c740006080004f08001c1071599003e0801f99000cec802e024420000c080b105002328804417c5c000180800035213a10800c01da9800180d505800060802077002e3c8060081a5f700026c805a01d218006c080043f05a2b080e808051cb000d2080fe04c97c007e0204b80028100000b0800107427bd9001e0848abb0003fc8066080540d00231080140803dcf01874881aa1b811c035208001371a92b0825a0800cb3007f6c807098be5400024973c8003c08085a3006620802285a4b400060809b9f000210802c08013af2ffc988046db2c1c0006080067901bd20800612b57400fc020c94001a081868005e0803b8100a0d48008,
  0x801f910daaa8828a5a90dc013c08000a7080011950cf1d00020fb2b8008e080380b001164800e0802ce10177d08046080020b6e703c806e08000f18728d880f4080043f02cfa0811008000b502f1408100080002f0675c0815c1effd8001a08002c50800329036a6d00120800dd30b9db0800606abdc000a1efd50007a080395b013d4480040802419003fcc801e77ea58000e080c047001eac807008011810013ec808007765c009008004ff02a1e480a0081280b00054c808c086dced00005c800c44543c027c08009770033a481cc08011050075e480c2019c48033c08069e50077c0812c1c68680070040e78001808005d1080064d006049000649edbc007e04ddf0002a060e7c0080084768900008c8022080052f011fe880241d0b500012080c43300696c80140800eb706f40c805a080100f012cb08046be6bb4001e0f50e8003e0802b3d0082dc804008002f51a81948072032b38001a0ea74c0112,
  0x6d4c80003c080026b0066c88024080112d092240804e0338a4002e08084a900091880200802b1300dd188066081b9c500020c801208001d3019c5880040801bd100a8f0803823faa0004808072e3004f7080060802c9f004c9c80642cae1c00060802da100189080240eeea8002c0830b0001e0800abd0019e480d80609dc00580807fed0017f4802a08014bd26e9e0800e02b394003a37b510003801e1a00024080043f339dd8803a01e87c00920800a810b4c40806008031db004a8080a801feb002be08003590046cc8204080038b0544fc808208004a3080069d004d590066023274000608020a10038d080181858e0001408136fd000158800a08003fb1ca88c8080082f54f00017c8028080017b10d934802a0231c0000c0850c4700019880303508380096080297503b154803e2f7460002225ba1400360819b350007b0807e0805b3d000ef4800208000590e96b0c0040800949ac3c688078,
  0x8016f70a74d8817008369950000c8821c5404c000b804eab00012094029700000c80060800f4300696081220819c9300025481140801c13001a6c801c08008f9004134800c5a9a2c0026daa038001c08114a7004920802a080094f00591c801e583230003e050a94001808ba2d100001c801e0210380016080a1fb0074f4805c080079d0a3cfc80a608000537b0348819e080d6610002ac831e2001c000080a1a2010000108060703610001c2c41f800c6084f59100003c84fa0816b3b000aa8800a024f9c001e2d8da8004402ede0001e088f8d50000f4802a0810ca3000430800a04ea2c000632feb000080207e000220804681007cd48014080562f00089c802e0df698002005e8580018080023905b2688036082599100074c804003fc84002026882c00a00802923004224804e1a89e00594080078b13f8a8824601ea2c003e8b52f00018,
  0x8001a53833a080200810c790009e080a801f690007604bec4001460d40c01080e0b7c0076d6ed8000329aae3c005a0800f6b013f5881ba083235d000054805a08011630015c0808a0808e2500de0c80e6080af8b000a6080c60846db9000064804e01c7480060b6cf1800e20800d3d00902480b60804b0d0023d8829a0304f400280e7a14000c080184d0026ac80308835540024080aae90001ec8018080234501d1e4801406169c006a03a21800b090c1580022082a947000a5c801808019450f17f480a208006df006540826a0274a4019ace6cc801c80881d8001c080018508001df017851001e068a0c0008c8689c0018cbee4400100807759000474803603c3780026080220f00194c805208329a50003a88056804814004e08f5a47000010811808003b9068280832608069b500032c801808010c90168f4800408190510000fc801e019d4000b4,
  0x8016a900ba7c8004077964001a03f368003a080157d007c44800e0801e3d1264d880700838c9500019880443b20600024080033b0111b8802208006fd00c47481be020b7802e80802a800460829861000d14808c0806cb3016a5480a2080051101bc20800410b6180006098244700000c8068086cc8500004c802e862e60004e0800b1506f9cc801e08007eb001c08802406114000740803ca7001fe8804027aed8004210d1fc02240beae4019808e8769000014803608009071b0f10800a16b6fc00ba08017f5257cb881380ca308006277ed5400360812653000e48806a0800a49008bec802a08020c5004860808c08e768002a080288100083c807208022a30d54f08004080431f014b9880c60f936c0068080e177001cb480e20572880108080285b000d388054147ff0003e14341c00360803d2d000bf881c006f7f8009c145ad0001406af280004,
  0x80ab05000dc8800e080136713e704802e1000071083520806e02a164005e1062a8003c1a5470000c0800449008d1880f824a4180040080303700514882ee09cbed100000c818c08008bd0495e4800c08007cf00fe4c802c0860c0b0000748004034ac4006e3491c0002a0253b4000a080006102bae8800e1483dc00124942e800100ab588005005a038000c0800053080016f085fc100303404600060080020b0287e0804e17eeac003a0803e23007cb0811c05b0580010080003b080042d059e99006c230e200032083bfb10005e48064021b7c05d208821000480800b8d023f00802208003ad51ec64802c080155f0608b480180802da109b174801c1a4384004a02f1280010087638500007880080800593003488802406217000223655440020082b12100008c80300803bd10065fc80f6021da0001c08002f9006ee8800c26fa300204c391c8019a,
  0x81a23d000b0c809c080094d8126bc80d001ab8c00060805bc9006198804404fa8001204c07c0012a02eaac02f408e554001e1377780026080081526c29c801e08d3d75000040809c3f7fe80064080c72d0045c0804203f1bc0036979e90000608046090335ac801aa2a990004e04a40403900b6e54005e080009508a8e8802633b3a400160810d890007e080600801609001860803008000b369c9008002081ad05001c0c800c44900c00281936440080b59c1c00b208002dd00a950801a0c2f140046c339f000ccc648a80360080028709106880f605007c00180801f4b0059ac8008080028110bddc80040bc4b40026753158009c0801cf90017e08036082723f0005cc81180800dff72618c805008002ef08005cb00a79d002a2229b0001e080e9c0064080017b02efbc806c156294026c081ce73000134811a0b01280028,
  0xaad28034207a194000a080959b007920808a696aa4000c0a014c00da0800043038a40803c080269f0674f8800408003fb7587c08026be41bc0010080bcb700117c803808005db08326c801208003b90073c080c4497e68008c0800161029a208186080055d005dbc80880804c8d00249c80e608008f9079f5880d608007f700852c800668838000ae0eaa8c004808000830800115725395005456a87c00ba03bda8019e167e7401bc0800683004e6c808c1195fc0052c84ee80062766f040036068a98001e0800a57004dcc801e08012cd0232a0800c87765800300802db300668880a208004250331b4802e1000029a01fb8c00c08023090afa1080480202e00050a51f00019857ab5001d403a7c80022064254001e08010850015a8801e08069b30002c4806208166e10000f8801c9bbd10001e080628d000b0480080800d81055fcc808e0499f8000e,
  0x216f800060803a790022348066080b6a50026c0802290fd5c0006c140d00050080015100cfd0801e080a3e7004de4803c082273300042480160800b23001650801a08041ab000c04802e0800b03106f2080725907b400424ff3c8003890a9480018085600b000068803a96a1c400440445fc001e080014b08001b700cb21005808a32310000308114080051108006cd004a59008c01e710046608b97af0000b4815e082d341000a7881c23073fc0016c80e68001ab48a64002e0800d3f002598802408001bb0a46a0811008004bd04bd008028080c7730003f0800c08003d72b6c988006d4ced40002080cb170089c8806c0804a0300f230803c034378007c0806899020ac0807e080014b26daa480620893dc90000808022080205f000d2c80bc36fac4000a289bf0002032a0b0001e177df40034080004904b1ec8060159c6c001e08001751126508030d8111000d21620b4028a,
  0x8003050476f480cc080678100141c82285dcdbc00bc11ef94001608049e70009788030b30b9800a8bbfd28000845d2e8003609388400120c18b800120c4f923000004810608df5d1000078800e2cf6e400587d367c003e08039e501b7d080a608000fb0f387c806e0811a95001c48801608001df02b2e480a2080027700781880bc08064c7000400813c080036d031188817c28eaf00054027c0803d2080b98d00094c807cc7e504007208009851258c88020172208001e091bd7d00001480340800595440d3c80660800dff03e5c8806e0800c6100f6648040080427d00af5c800e0805035000340804808000713d36d0801c5d835800480803be3015618803c08bcb0000610000491bd794801e080107304ef48802a0800167013df4806208000f10115d0803c08008db1c865880c6080774b00037c819008001370e0bec821808037a3009c748286080001d08004550d02f10464281ff8009408053ab003e408014,
  0x8016c300100c807008000df1d54ac81160c86f001141b903802a40a14000120080085f07b2408032080055700e9a48040082a3fd00005480423816d800200800683bb9748802a0801949007984800a084b151000090804e0b0c34006808213fd00038c804e080254b0054988174080071f426d40827c08003a100561880280800959006e28804803da28001a28697c0034080078b70fb0c8126082450b00060080c80af61000180b5dc0003c0802615075b68802e45cc6c014017788c01c805666c00ae04180000ea023c5c00180611ec001015bc34000608041e7013b9080540802aeb00373880720800035043f74802408039bb0006e4802c169c6c003a08001fd08003f500a9b100a8080014b076320801e080727f000234803c080f35f0004a4804808003a908004cf00b8ed00020cdb88003c935420007e0bf9ec0016082e66f000078808a09e1e402a209860ef000020811e,
  0x8000471e1410844c192e98008e08003557e9a8c807a0800f2518cf3880a0368838015c08001f700fff080366128c4004a08011fb06dc70801e0bd254700000480c0080de77000fdc800a0807d770005a0800ec2105c003c37110400c608006651132c0808e080074b42468c804e078fa8006e198c04003a033b580032080020b2521dc80840800e35004054801608032a7015de080427e57840026080f035001750807c087c4800f20954dc01320801231077470811a08001194e6c8c82280812ab70008bc836a080032b093e28800c0abae000960800151152994805a0801541038f40811608000df011cfc80727c4330000601f24c000c08001c11cbfc4805208007d3014e08800c08003a101d250803c0803acd00bf588012139f74000808004d57f70ec801c080010749343480500803bb9000a248004af07c4000c40fbe4009c08015b5013ca4803e0802d71000928801c0808861013ec08062,
  0x5e36803540804b85008370811604b0740088b7b88c003e2b8478002808000ad016ff8800e080e2ff0002fc805e034770001417ac980028052158009202230c006008046f900dc64808e080028d041b0880f28cf5cc03245db0e4001016c284003808005810066448054081c9d30000c480047a106c001809097ff000054808008016db00341c806c0801d35002374807219de0000580800d2106153080260800ab5048c14800a9c66f000540800053329fb8801285fc8c002c0806631001dcc80460351c001be07579c0082080003b07bfc081e808009e3099a108066080003b080013713f4fd004608005294fc6f88018079d28004408003a1006820803a080040903177c80025ab6d80046080175d05262c804208284c3000dc880de080a5cb0006cc802c08f675b00001c809619ebd8004e080204d0efcbc801008950f900009c807a0800c6101f79880b80802653008f888054,
  0xa6e2b900000880661fa20c000c08032d100163c800a03f0000020361240001001ad60000809d2500018021220003a080392500bc34809e0801d53009cd0802408098b90054f8806a080560f02fea4815803f5ec011208031210a0a40809001a2e0002608007cd001fcc800a5c7240002c081053d000568801c08024430012f082060cefa4014a0c341002881df200004008032f90187808024078a380084082ba690000f08002080db1100118c801c0801247002db4805a08004fd00d5c080bc08013bb06f458800a0b78ac0050244cfc00280e9904009c1d6b8c008c8e55b4001208008bf053d108046080236300084c802608003f5003d18801c0802d610009c0802408075a701870880e40d31100084024a9801200800a3d0d74a88210ada4f8001e08030bf001d4c802c038a64008a0808ba9000ca08006350b84000608096c100ee188058,
  0x3d15c021c65a754002868a06c001208009ad1b25b08012080887b00033c809c3e811c0038083aae10001f48054080109d02df34804c04b564003c0800277011184800c02972400620834f4f000230806c08029a70049d88156080221b003494808203cf7801ee0bc4e5b00000481303c18b4001805096400380803db5002a34803403f53400a2080226300264081e63f057c000c01c32c00500800ceb1385bc801e0800095080024b025d0100787dff50004e2b81540004081670500060c8026723ee000820801d990096b48008080521300281c80d80800a1f00280c81a202c47801a4080230306ef70806023e4d0001a080df0100059c802408002ef32cd14800a05d48000200861e07000040802a6d42ac004e080195102bf1080580800089080015d326d610002968ddc00a6080344500b9708024080553d01cc98859408000a3023760800208008e9072e4480123c09580060,
  0x94283801ae0889d4006208110b10006688070b8912800120801a8901c2b4803223a410005203bc340024beb7ec00b008012af0067cc801208006ad01a960812c019a6800c60801c13006e3c801c0800af10154d4801e08045050434e88002081217300017c80340821a9100153c8032b34f88006a0485f4001e0801faf001db8800ca8309000182ed22001ee032a9400820800373243a8081dc168b98015a080081516d8d48012080049d0063f080cc67bbe800980800a9700303881d2a88784003e080008b260558801c08000d30555f080ae392514001a0800c113c35c080180bd3b0005e0800d8b01542c800e087b66700005880160f480c00f8a7d46c004c080dfa30001448006087e659000108801a1fd81c004e85eae80066086de3500008c80520801f010092e88104049f10020e0f8fc40092130670000a02481c0080,
  0x799b90000231e58c00960800b5d051dc0809409de18015620e29c00de0846dab0003f0803c0804ecd002fb8806e2deabc00600800b5704d8dc803a0302e8001e50681400061271a0001408443e3000068806a081fcaf0000b4804e047f88001a023fec00120807d1d00059080c00806719001610801e088e53d0000448046080001f080020b0f8da9010a056cfc004808003f159560c813e080267b006068846e02e274003c089f74001c080100f0146dc80123497e800f0023898000808005a700846880420801c3d004dcc807c0800e9b03ad648006080013d05e260808c080628300107880463af79400060800f4d4760d080300800b290461d080320e8fac00480813ee50002bc809a17dd08010a08026dd035c3c808a08111eb0013008010080025729d8a0805402c2c800361839b4004e1313700018080adf3000300803608003b90054fc80c8081da8f00029c8216,
  0x8003fd00699c806e080598901061880a07272a800b408000830e98b08050080058f024910807eb6872c000a080d2f1000120800e2688ac00360805ebb0003f8800a0393cc00300803be10006548044a280cc0036053ef0000a080064901dd5480f608001e768685080c20800905001fb4875608041f3016300802a14d77c0078080044f20c44c806434b1a4001219e6f0006c04732800028299fc007808226df000d34806408010a30036248026cf5c3000100804601013cb0803c17a078006c0800f53004f80803c081437b001788803209a714002408017c9003b84805e037f20005a040e6c00241abd04001420d1fc007c08000f1080013901f1dd001ac51df0001e020cb4004626a4c80048080efc3000258806c08001b716bae080a41913c80016053ae403961549800206080009708000f1468945005437994c00220801ea1001818800c,
  0x808cb100372080fe0671fc000a0a9a70000608001a504b81c804233a8c00080b0b340020e080d03d001ecc805a084b02b000090802a080854f0010a4804a0d7c68001808523790001a88016080026b1a99c480264e392003220800c31002094801e125520003024e10000960800581026c7c80060803e0900640882ba20d4e4001e1b6628006c0803d910233c080120d5a9400160854d0008c0803fcd0007a8800c333a40004ebd478c008208038a70063608018d61fd000bc08003354fd128815408026290027f0802a080260b00efac8086080017b091790801623490c005008017ff00166c80a0080013d1205ac804e0804121014a188038b7aac8038e1226940038080296500652c841e083aed3000090802c081dd5900083880060835ed90006c480227dc3b8001808000ef00ee38801a6c9d04000c081c7c9001004803a08009ef1ecc78805a05b9440078,
  0xa6bc60013e08032150020dc80b614ee98016c231660024808025bd012dd0804c6ba8e8001a7aaea4001262faa0000a0c315c000208596650001b880400b94a8009e5838dc035a080007f03d1088094080004f080006505e17100180cfd80001e01b444000c080097700312c809c08023c9004e0c8014080018500da5c80180811a550035ec803c04d0d40072080120d127e4080280803d0d011d90811a0809c23005244802608002513bcbf080dc080018500a5d8802c04b6a000580801ac9000c3082a2080bf87000a1c8006052b20002a08082b1000a7c803c0800b1b0cccec800a08012d102778080801bd280003c2b42d800940a1be0003c080062f00712880fe2ba9a40276080008b08001251dd98100a031194000200fb200003a0a10a6d00000c80b40800f070030e480b60802e2d005588807e13711c002a5ae9780048069218006413e2700018,
  0x80ac6100a3a080b2087e92f00003c809e1ef08000b808015370d173081e60801979001cec8354080062f0928ec8008084075f0001ac800606d580003a0800c070040d48002080326301f138806c0801795001210803c060f9800063e2684000a0805b9700ffd880241c3ad000320804327000cd4801c0800d2b0566f48002037ed0001c0801949001548805a080041b0120cc80b608010c1043c18801e1060ac000408313010000e4801a080010f080015b039fa100240814d71000208842c0800c2f0bce40810808085eb003650824a0ff0540018081856900036c805002e5bc002a08a3009000088803a080f9fd0003b4806c08009ef01818c81ca08009c7002ac880160800cfb31329c803014502c0018c0207c00a20800347036d68801206b7e4001a0800be1003a4080400800cb500b3408056080131900da44802208009a9051cf080080800577cf97c080160801c1301266c802608030d10652488036223acc00a81783e40076,
  0x80015b015e6480086eecfc00400800d2102e4948074080b963000ddc80c4172194000e08011c300a0a880220800b2300176480780800a7f4f161c803e0a0328001e0800427005c5c80720801d1b00db68803601ef74000c080f503000434800a08008f5006c00801811d0900024082390f00019880fe08233a10003448006080039708003b900b78100c643945c005808001cd03924c802a0800ceb0015f080e60857a4042408038d500075c829a0803d2101d6b88122080af13000404802a03eb70000a0be62c0054086d5f7000114801a0800133075760800a08001af0eefd48030093dc1d000024803e08037490014f080940ce17800240863b290000c08038081fb000160805c8901bbf4801402fb6c002a021848000408002d702a060804a19f69c003a0801181044a48800e080048b03298c80be36ae00003c50563800920805a3b004f9c801c081196b002004801801ab74005c08042cb0062448012,
  0x80019914cde481ca08007cd0028a0837213d7ac004610000f11dc4908002081adef00014c80360800acf081680800a080332503822c806612d8600008b77070005a02eeac0124028b54013e08021350c06d8817c08010c9005660800c03c2a800460800509005dfc80120814485002fe8808c08018c1009140800c080c09b000848801e3ad11c005e0801367007110809c080193100e718804e0802479032d3c803e08008692e7b60809408211b70009788282080010d02ad148044675c2c00f008028c10190c48078080745d017594802201e138000c08005c901da008032080298f00b26c8004089791f00005480185eb984002408008bf0048fc8158080178d01516482500800fa104d43c80560a47e0005e08017bf0047dc80c808032170056ec81f806478400060800b1ba6fad8803c710ae0000408204d90000d880de5846ac002c080154900364481b408030910034bc806694d5b000122d8f3400b4,
  0x2c5ea800200801df90334e8801808001cf008f6880ca065a54005408002390123e4800808022b7001a1480242069fc00668dba58009004a55801c61797b4000c0800a7b004efc8032047590001c0800c95003888804a84b1a4000a3dd490001a44702c009c0229dc00220800c071d80e0800e37c74400522621a00018090dfdb000030806808006bb094e2080dc08006d903b05880380d790800180802b3100149880240d28000052211164010e080016f01284080203d49000238a0e6f0000e0800c2f24a1848018100002b92de6c80c4084aee7000054845c2566ec00d2080be2500582080bc09c548009c080195b000f70801808029bf01148080820ad664003e212000001e0800727006be4801e080a247008228801c0800043080017b03fe71001a080c07d00395c801e0813d0b0000e080040801a110bd22880020c0ddc001607aec8005a,
  0x800449003ce4806c0802eeb0004ec829608016bd001138822e08003cb005b04c004083247100018c801a0f8f200048211ed000be0807efb000ccc80307c223400500801efd095c5480b2080cd0900063080323fb8dc0046080005318cf00813a7ac4dc01745e565c000a02667000c208001a3075064801012f564000e0809881000610800a23199c009c0200dc000608000c10800191106ff9000c04ff20002605ad0c001208004fd1e7730804830f020005e08108d9001044809027b18400c008008215017d480a808098bf00255c80c2082a8d1000070830c0824c170001e8804e0869e95000064800a0804dd70310388014036c400040080163d000fc0800e08d639700001c8034080856f000a148002080ab0b0008a880161000029200a3c8074080145900dcb4806c080445100821c80a022d67c0146081f4ad0000808028043050007e08000e90614f483cc08045ad019aac800c643eb4004e,
  0x5495400c0080086900cd1480b60803feb00122882220810ae900277c8004080026bb22b4c8014043f3400700804bd9010ecc80aa08004b1052c0080100800db7514320800e01cfdc003608018f5001468813808ee12f000028803a86d5f4000c08009f7149f4c802a080003b0db9a880320607e400580800fbb00a5b4800c080179b00cec48012169ba8007a01d28401a2080003b08000f1153d8100b6080ab5b000f74826a2c1dc0001608003d70058bc801a01a2a00022d56f54001e08283a3000120801a0800a7b05cfec802e4c9cb0002c08002337e843882b2080277300730c8142370b9000a808000830d4c40800623916c00a80224640038080707500d30c80220800dab0117f08044367ce8000a080045d04ee1c802c14335c001818d9e40018081cdc30000d4801c6a002c008a080906d00d470806e080af43008d7480185fc09c003c02269400fc0809f7d000874810c,
  0x858b85000054801e16be280038086ca2b000028803408761b7000120825808000b30800265014611000201d87c001e926590003c0450f80040254208001408009590f17f0801808045ef004360810018816000840317b8003011a678005c0e8e40004008001910216c083ce08003cb007964803c0efa3400180803f8b00924480668775b00042093ecc021a07e378001408307670000b080400802f41003690800210747c00180893c8b0000f4802e08002870107408044c75b4800160b0c640038019bf4002a0993e8024abf970c00ae4154b8001208002650a6914805c63862400340801df500296480420800e35009c90813a10db4c009408085b7001f1481ca01f220016c67fba801ee20a374007882bed40042065d68005a8452ac0012022ca00046378d7400200876f3300007c8040,
  0x8056f30030c0804808010c9008970804208026c300177c80240809b9300339c800e057278001e05ad24002808277b50000e4800608002e39fd830801808007cd050400802c08ca2a7000038800c080c7f9008350817808021c100cc60812618f7bc041608964800121c62940046086095b00010880143407300028023700001e09dbb401bc0800ce3007584806606fa8000786f5bb0000e080005906b8fc802a081de210000a08090080448301b2008030d914e0001c08002f91e9a388032080032913faec80120800cfb0061a080ca0800049093c9c81ac084dced00005c8048041474001608000c1040d88800608005bf00329480140800eb900193480700800fb500bacc803608000bf0134b880bc7cbd40035a080008302301481cc0800bb7001824820635f00800520800239190974800e029458002e080071f025ecc804e081370b001e3080381fbd40000408007eb089a18803608013430f0024800c,
  0x8025ab05d20c800c0800959d0bb8c808e02952000140805441004898800c51ac6000120804a8900dd8c802e0baa2000c8081806b000a108004080694f0005588024080001d080016f09dc8100e60243340048099f5c0154046c4402340f58a404020559b0002a026064001e08008ad08d780806e472d9c000a382530009c284688007e080227505c64c80360baf300060080051508217080cc08049370004c8800c08001c108ef80804408028df000568803c4ea580000608017cb0d0c84801e080480101b62880060c4aa4005a0800d1f030a48803c024e000012080146f0254ec8006048430003c4d5228012008092d50018588468081093d00101883040800e4b1d72408030049b60000e04be3c0010062214000e0f95c800580800f6b032748801a3ac414001609c6a800020507a4010e080bf5f0042f8805208161a50000fc80ba,
  0x80775f001dd0803204c18c002e080c8dd000150802c0803fad01b868803a08000c5302ab48054080025f01da6c800e042fa0001633defc00680803dc100a9ac8024081248b002bac80c608248e1000070800a2053ec0020083529300008c803a12e65800181765f802cc04264000828d38c402f002fbfc026408002950d060c801608007c36e578880420802c9f04499480a85ddcec0014082a45d0002a4802208b1197000018800c080226700345080aa28327c00240805273001c0c800abe4e20002c040b38001002eba8000e12d0e4000407a19c00060800e5d004ab8801e1881cc00cc0800949037d4c80b0084ff450000f4808808008e900335481700235840052080c3c7000870811054cc10022c08053ff000318829a0800fef001e84801e053bf800240801645040ec080a40804ed7000638802e08027b9052ddc801e0d7820005c0804513009e1881aa,
  0x810e490014ec803c0800b7b0374b480940940a400620968c0000a4fa0c40002080079f00a418800c030970002281468c00200802417008ffc802a088b2800645f60100048080f731001260800e08c24c00220802501002b80801a08087c500a52c80461c254000381ed9700006590aec005a257dd000cc08010c93a7ae8809c0802ce3008fc0804e095879b00002c802404d08c001011ad140026080020b041e9080660800cfb003cdc80d0717c84001822452c002008010af0432d4800a0803afd004680807408006c50170988012324dfc00362933180064080058178b940801a058b7c00720e2bc800606310d8003644e9dc00c408ff42700005481dc080014b0852bc83e4442564000a0800737089b20805a08001f3021264801e01c2f000140800dfd000fc880040800d2b0011408008081ad490001f080480805f7b01a1a08058,
  0x13e8a40040239604000608005e7d3b558805a080267b0596648014a6061c002808001a30b7a5c80b6080f835005cc0809c2df838000c08001d308003c7038771001c0800095b269088048080121d2334a880020801085001564800a0802e57031230808a01979400440802f4b003f64801808035510006c48100083ecf90000e4806808006bb00352c80be08012b300862885c60f76fc002855a7e400540804ce7002e8c80540810979002214800cbeb75c004a08bc21b00002080405abe20005608b3bbb00001c80060800c4103aef8800a15264c000c389f94003e0800c0702da4080060800b29003ebc804613f21800a80805afd00181881b0080011b547ba880320814233000f8c806c0425b400c0090ef830000148016841d7000140804f490005a8808242f1a4004808051790005f4806c0800679303534802a02176800e038abd801f603f2640384080006b0a3f5c8048080123722d0f48020,
  0x8000c108001012c8d9500cc06f27c00660840d29000078803e0817d2b000484801c080b747002a6c802a080064d14a540815c029a18000c1107f0001a03f9040054096394007808002933225f48030108efc044a478630002e21edfc001207e1b0005c55eb08002408496f300019080e40803419003208835e085df400c0951a2c0026107f20000a080336b00102c803e094b700034067668000e0817cb300086c80041d655c00b0080ed0700013c800614cb580028080501b00085880aa0459ec0042973c90001ca7b9c80050323f680018080002f0800277071ac9006a08001b109a3d4802a080002508340080bc080fa99000c38802808003fdbfb9388374100006b1a6110804c0800b5704f008805a72212400380821d3300100c800a08005510217808092567b9c0016463bf000300803497045c9080120801c8d00185482aec75c1000f6,
  0x2e4fe8006008245ff000e8880a2cd7dcc0032080396b02a4f0803a20000058f64fc80a406fbd4001208004fd06e630805a0807b9b0007f482c40802b31034f1c83662a14a80282080055703227c80521583a000300801ecb001ec0806021f90000509993200006147284006c2e98c4000604d050003408003a10046c8801808076b700f738801e0800c8349599c8042080d5c1000ac8803009251e3000048803c08002a501494080320808c6f000e54803c080df69000ca480ca08000c10827d0801808000c7086ca0804e426fb4010e08000e308001f301bd09047c0801615012610800a08004bd99b9ac8044080312100958c80480800f1701942480ac080ae40042080010d9c2238800208024cb000ba480dc1114bc00080817a7d00029c810e080045d00980081ec080118312194880520a00d4001e052ab80014b75320004e263504007cc01464009c08000ad08000fb375b7d004a08e89ed000040800a,
  0xe9b8c022e08001a508001eb0e0d6102f60805aef00058c801222d110001ec2f2ac00425686300004a3a1a80036717e1c0002b2e0280006a597cc004e09f910002202b8fc00264678a000ae023dc401121de1a002302ef48000a0233940002408053b9026268804427a3f0004e080007108007db0281cd0022997ad00024026a48002a2aee44000c08013af149c4c81200801b4f000ef48002080b5a30007b8806a01cd040018021ef4012203e87001e08ddbd0003a08001990a59848030080006d08007090210fd001e08002ab0d098080264f7744001e08001fd030b088204080b0fb00071084d20801ab9143664800c11243400120803bb701719080326bd314001e0807033012550802e0819495000264805a08004cf274ce08036080038b17238c80669734e800484afa18002a08103e1000144806e0c0c280028,
  0x745de00042080263f0035e4801c08006cd071364805c14e454001202b088008e04bf2400080470bc002808fb4400068c1fc00038080285b08527080be098e5f300000c818c192d14008a08000c504c00880021b0ecc002a2b64f0001008157e50002708048953b200018080266900c3308128080009d1149a080180800599787b50803c0809f050009b8801e083be0300013c800608016bd024ef08102081027d00010c804008009ad030a1480b4080020b0293f480320823167000ca083660286c4000a080100f009180808c0801069078f9880a8080028d2da4d880162df5ac00d808012cd0079ec82be5dbc4000980817035000ad080420802717045d84801e08004d50b2790803c04db78000a0800b6f2d9b048038136bdc002e2790480014080204d051a90800a08005f311af6c801208ffb8003e080067906ae8c805269ff48004408015830d787080540a9fe80046,
  0x8054a900bdc080a808007cf010dd080480c312000120800c2f0053c480300801d4b032424805c0801d7d013d0c80a8058a5c00640852a4100012c801805f7b4004e08000831fe0c08056081f3cf00096480ac03ce4c00620ae4780024080120d1b301080040fc5e8007e08006a100246c800e08001cf0090d080226e4cb400ba1d12b8002008007612aad78802a08f11c01ae08fbdf500004880c0080457f0019688062724c9c01420801fd3082b6081acc476c8004c73197000de0800a6706e60480ea0800059034fe080508800002714b00c01205cfd400880802e07005f04807a5b3498003602d3a4003a08001990107b8808a080055d00756c80de137688001a1ee494003608155e3001088801e0803463003d2480120804135024658806c08053f3005b7080880cc0c0035c2803280184080028705e080818669be7400320808759000f70808a1c2a64004e,
  0x8a299d000050802808000b3070800803610ad3c0018080b7a900027c805611c978008a080189d000a7c8262080011b02c520812008044c90193208140080420500e92082bc0806e95003b88812c08058a301e0f081c25683bc0008080058f04e47c8022080f28003e01aac400040808b5d004dc4805a0800455057540803e9f7b1c001e080006d457978803c080715d003e30803a0812ed1000234800e08009713e6c8080060800e5900e20c80b4080073700663480ac080023902ea7c800209002fb0000108088100000b6a1fa080b0235fc0007610173c008c10a6fc0150a7f9ec0208731fdc003605946000440279980174080061701759080dc085ed6b0000a8809208005fb002e84811e019ab8002408026c300285080362547e4001a08502550003708028080002f080016f2dfd21008cc17ed8026a08008272dd814803cce11c40040080058102b20c80300800b8d16b53480500807f150018c4805e,
  0x800da300a4e8816e081dd770008dc80980900ec01600803cf70010bc801401a13400120800233044f20801e080041b00b89c803a08007510d16d0802c38efe802e20808df500547480720803c3500f8f0800a1bb964001e0211e0000609d13400de0800e59009b58804e080021d13c5cc8026abbe10005ea0595400d4240bcc00fa065a7804b80825fbb00015880120850dfb00006480040897c670000548042080061f004218802609b894001808010a357596c808a080618701cc7880480800047062108800a08016390029dc80060803d3700eb688006080128f0042fc801e082d563000630801ed56c6c0006312b58003208348c000a08004813b7bd0803202bd54003a0805b4b02bb48808c182fc00114080010f00d2f8823a0832dd100005c804001bcfc0078070bb4001408019c70085b4802a2472280034080245f003a50803828dd200004897be80044,
  0x49ddc80006080804100955480060806209001a90800a0801b0504185c800e49640000a0100004f0dbfc080b00803e0001807d3f0002208000b5080013911e5e5000c080664d0056f4800c0363cc00200c87cb5000004806c08063430006dc80e2080006b0421e080020aed94000408039dd00779480e4020de400021f5e68005447c8a0011201b8c40336021a50004408006bb003c9880300806fcd0004888054080bf710011c0807c08005510ca8d8813208047fb0169d482d60803139007968803e2e3cb4002a6aebd80012086529f00011c802e08003f13e65c880de080015103a944803e0800aa900193080160424440014080703901243c80dc14e02c003808005c90261c4805a11ff8000e8081c6df001b9082b80b334000480803847000ff08014021ae8001809052f30000388022080008b03c174803208000c701efb0803608038c5007fac800c043cb400120800373018c988028,
  0x6f20c012002f8cc011e0801471005148806065d58800141658f0008208000ad080051104ebc5002647d28000700800581064320805408042c500dcf880080800db71b72e88012080d565000f148028086767b00012c802a16452000420810691001134802004c05400340802ff502beb4825a083bb9d0002c0856a080055d00e8e480124eecf8000a0801051004a1c800e08051f700af888094080009d01a8b080180c9fc00042082d7330000b4809027ccb40050a7f3ec003c32e0e400042381dc0042d777f8001e020bec00260800c830083b0801e03084400d2261730002e02768400b608757550000c880220531b40006610ff800300805a67002da8803e04d9cc00be14e1a0000208067c10235f4801c532cbc00720824ec5000a808036039294044608e43fb000038804c1c7d30000c8420880366080042da52ae48062,
  0x80017b0e572c800404ebf400aa0800ef90020e0804016e0600014bcbf18029a1fb93400d81c3cfc00040b6424001e080049d005c7080ba08039e5001e3c803290206800a223152401ae089aeeb0000a8800c08a90000322263cc00243b2acc00520ec85000060806155027d74801e02fbf800181882f800426737c4001e038e380020080198100507880162621ac001202b638002a404ba400380803b5300e21c8042080621d0005e0804e0c5856300000483d00802ba5052f5c801e134088003e08027550037dc803a01d6e8002c1ab9a0002e084c3c023c082956100026c819208004cd5ccd9880ba695b9c001e0fce08004c024660005608113c008e1b2a4800300811c80018080214903f2e8803c08005cf0ef6708030288810003065e050001e080becf001af48050,
  0x80f02f001230802408ad39b000078804a0800223103d3c83580800fad5cebe4807208004a33d6500808c080099b147188805a98c7c4006a080ba5f000960811a081ad3b00158483c63cbfa000240f8988006c190980002a373074002408007c3016cec800808002c563dd2480062d1d48001807eff800060803dab00191c8006172280004058e600000e0802881000a4c805a08000e5049210800c0800869103538806c042740002808001cf20d210802c348448004608010bb0039fc80781d715c04560880a530000308002080bc3b00034c80122a59c800241d8700001e0804fcf0026cc800608003fd04f6e880a01d70d801f40805411009df0805a03b17c002e080042551a68080140800623002af8801c6ac260002a080c3ad000654800e029930000408003f5039d0880200b4578002a0226cc0378081f421000514808e0809539008388800c042c30001a,
  0x28b9c023c080277308d8ec802a080179f099a78807008ede4100001881623b30ac012e080393d03ed28800a0f3d2c007a080031d00c280804e080d2890002bc80c60a732a5000008816c0804bd9008b8080020806421000f9480c401bd14008408175f90022a481642871ec00180d7954003a372a80000c361188004402a760005a08006650315748016080001dc4d40080080853653000050810c027e58014c08028d901c34080480822a0900011080163c7b9c003219cde001e6080079f0065a481de05c658000c0800097019c8080080803f5901ecb080240800f67005d28804c080151f03a2f08030084be4d0000308048330ea000a4431b18009c080352d0069a0825c0800823ba74e880440801421009b6080d0025bc001400801475043e408040080083f7e6fc0804208004fd006c0c8002088468001e087130b00009480820807a2d008da8803c080051501ce008026737bac0022,
  0x5bb1c009a08003f11d8b90805409db780042080238f02094c8056080503f00ce68801e08153b90002e480040802a1d04083c802c98d224003608006550321b08012080310904efd4802a0813dbf00176882f808082330068b8871008024a1011c38801808015370c3c88802823884800600801c2d0f60188002080086900277c80100801069011844802408000830cdf4480140728b40054080035b008dec802402de5c005808001af5061b4806250177000700800061041df080020295dc00240800e270093bc80220289e0000e084eb4001e01cee80036080022d091b94801003a20c002c134edc00840804807000724802804d25c00260806a8d0178c080600800821412a00805203ba9c002c0828f5b0007f480889be0ec000c08007bb04ed74809808567fd000194808208003ad080051b003d0900d80801039130b78804e0800fd927032480c00800cc700e48480c07599e400f20800cb9084c688112,
  0x1ac0c00180802f270021bc803a08002930105308012081485500056480086d8cac0084080078d006b6c8034080d88f0080f480120879d8004408058c100f5608060083d3730000e08006a80a34005208003011730108096081cc33000c2480b601d5a800302c4418000c0800a938b3060809a080097109399c81640869e4100004c825e09f7b80054080610f00134083c6036ed40022080007105ef5080600800107057f30800c42e7d8004208186d9000204801e120df8000c08014b11cb240801e09f3e400b40803ec9001dc48008a2f514000c1bb674001c08016150dcc8c803e435bc0004008006ad02fdc080260806fa3000bec801e30cff8003ad5771c034a06c35003d008b33bf000030801a08011ef0a9b0480b208eea27000018802008003136b5f788096073174000408009231ef534800c071d54002a05b098005a8fc6340056080051701ce98802a,
  0x802795000b3c800c0819fd3001f6480060803457044408806c0806e4501c010800408027730257e88014082f85d000080802ecbc3c40282080035f099660804a45facc00240802063156f1c814e1c1478019803e1d8035008017230909988118c6d158009e081daa3000d24801801dc240028387a7400b00800da30023bc8054080074f005b24802808040db00e91c800808a1c400286cbed40026337e38001604b384003608009c75ab9708024976c38002c0800e21042170805a08008f52106dc80046e25fc002a1813200020080038f008260803a08005098e4a5480020fe4c80084086c5290001a08058080007f0a4cd080120800095328f5c80c6390480005c097d38004808000c108001992b1a2903222f84ac0576082cea500028880de11d59400a40818b9f0002d4802808035bf0011ac80840dcbcc003c671cf4002008014e70054d4801e08101a5001f788012,
  0x86b699000030804209867b50000248006080001710c20080e008009351367c080280800c5f0270f0810422f438006c09000b7000010802e080011964d39481620801871004d70813208000c708000d309659500e6096340032e09c493f00000c81341bd03c00409b5e540014116b04004e473438003ab604cc0002080013788e4c08010080055d00786080240802291001998801a0800097018d1c803c02d514001608003e509a2008042027dec00ba080040902c2388014080a099000f2080960213dc002e047748007a26422c008408002b312b6e48102149bb801500800a7f00371883100804f07001698826a5467bc003609994800e64f664c002808000b508000c71832ad003c08025e100fccc8042200000308001af4bfb4100120df014007a0800bcb012cc880580c0438003e0786f400180c752c0090100eec011808035b7013854803e08032ad003700800a080792501755c8020,
  0x80012548ae9082f00818e6f0001108030083d735000050808409f3b97000008804e08eb5c01120812acd0004f880681d6f08001608198e5001824800c3269340042080051700c0f0806e1a1124000c09133401680800dbd02e43c8120083ee3700040c80b806cd14002a080042d39ee6880a487b8c00006080b4650004ac801008011ab00684c8014b1bc3c002a69a88800100e2098003c04c080001e0836eff00033c80ae19c4e800980825033000f3880dc0800dcd3cd500806c08109db0005b880e407242001b80801a1702f170803668d10400cc080010f0800685011735003408038b700290480bc3105d401e605ac4000c60805d4f00a13c823ab31f400042669e54006460c57c000c080b0fb0003fc80b61fdf9000460801aa704878c80420620a0000c01ace8005c2322d0002a03efb40046080008b03b67080540800bcf5e0248803c,
  0x11a87000182393a0001e031104006e268eb800520801e3d16aed4800e2703e8003c024670028c024108020c080091d007be0800a080c4c90090b48006080076dc03000800c0800d2d00f858802a080043f00426c804408003cb0436f480480805df100061480940809e8f002e5c80aaacb40002400802cb3057c8081ba08056ad006d74801e111b10008408065fb0014b880440800449016940801e0801fb5000ba480ae223388000a028044001a05f1e001683b53d00046af27ec000c0680dc00c608001ebbe91a0800e0801cb7000fa481d40800a8b0032fc801625a31000d80801fa5000b40805a11583c00140816f1b0001cc818408001913e955c8018340554005002bc84000a08433f9000048806e689bb4002eba5dc00036171d7400263f59a800162bb68400240b8824001a5ebda0014e663444002a,
  0x8006d31bbb348010084bd1900036c801a08004d5048418803625831c00244405ac009a3deb70004e0825e73000ad480c679ff6800445f210004f20cf1e4004e080281300a48080460c52440026080052709a0d8801208001b10a39ac803408004438643cc8026049c700042a5514c000a08069e3000768813415ef90001c17cf2800727dd30c001405362c0006083180001c03c4c80006081ac3300107480600809725000294801e031ec002d8119ad00010085361100003080900801471272490819216f8b4006c03020400380838a9b000074808a0313f0000a080129700423c80260800a75391ed0809a01c59c015c080aa470003cc8030088834f00003c82dc0800281080037702f8450020081c861001a3c8006028820001808008cb001c308004080e917003768800e4909b40048080088300e23480cc6e446401ce893078001c,
  0x80007108004c7020501008203321c011408020b101047c808c0809f8f00331c8130036f84030201a81802ee08018c1055ccc8144085b4d100005c801c0803f0b01c50c800c080383500045c802a08010390012f080542390e8000e032674000aab3fa8000c0807603001560800812b890007644f124004415c67c0028081f5cd0002f480200803cc70217dc80462ce5c0003e592d3c000a08002e7006f308074272618000a08011c5000e04807e08006d36f71e8803c02fac00074080006d08000e906e66900a008007c306079880a2acf97400ba080158f00e0a0848808001df08002dd0120b10082080dfb7000eac806e080118d2143d082021761fc001a57fe98007208000a7029c2c8030080577d019f648016495558004497e140005a0807bb301813c804608000c17e9780803608060cd0063e4800808f7291000034801e089bb8001603117c009e0b48e000a0080406d00e760801a,
  0x8010b10018e08022080457f02712c80024238a8002a0800cb32a9b54801601a118004e0800151163df4803c027534003208004bd5a38208012091dd85000014801c080715f009bf4800c08024670132cc8062080d6bd0002d880541000083060e8080660809f770002b4801c0851fbf0002ac804e080109d0a9920800c0f84180008080a04f00020880fa0d0fd400360800049070428809e0245e40168080307901e274820469325c045a08dd7bf00003080f837c4e0005806b010001405b3a8000c080002b164ef0805808003d1003f00801808009711bf69080200800d87059390806008023d50b12b0805a02150c0018081f75d00075480a0081db1f00081c80361070400018080024108003a102f011002a020f4c009c080016f3a965c80860800287009788800408074fb000e70800e0825c6700032c800c09d99c006a063948001809309d3000018801e08002511be82c808a11b128002608002ab00616c804e,
  0x183af800080800fbb00b308800606d43c00580252cc00d2082c5690004f8804222c4040002324740005aacaddc00785c731c033c0c23af7000004863c69fa4c00280801f7503de9c8012094551d00001880c657fa44003c094d7c000e038de800240800e571071b080168810ac001e6e9f28002a0804faf0016a48006901938001808f55b50000188072022b0c002a294d200008042230003608000ad01c25c8012080047f91e100801c08067df001c38805a0809fdf00dddc802070ea7c000a03c3c0005a080503502d744800208003fd03459880880800cf701e1f8805c0807ea700064080480800fb303b4d080167f3d4c005408e153300005480060800269006b10801a090acdb000014834601b39001ee07f28c006a2c63a0001873ffb0000619e17400482562b40176100006b27a9b8821008003050990b88174,
  0x10163c00486c90140006080629501b71080181ff520004e024904000a08001750107108008080404300bc2080480802dc70017b0800a314c4c0062080539900aca880220d6b5400b008208970002e4802a366440005809e610008610d74c006c019afc007808784d900016c801207e7e800180803e6300e188800601ac84002816568400a40d65ac008a0809cd70008f080060802fcf0195448034080005303f0fc801e14a0000026080093506509c80040801fb500107480ce0841e6300011081dad083ac0106080096b003270837e1debfc03380bc84a9000004802802168400205ba1f40018080003b047014802a08004270059b080280803df3008e80809801de90002a0802149001934800a0804bcb00f4f8801408000b5024ec0801008000077b98a0803608001c902dda4801483584400460806fa30004808006c4593c001208000df0a8e70800c,
  0x80218500e2d081ae08001bb010fbc82fc0899b6900001c803c080059f028fcc8010080d73f00051c801a0cd73000340800059645cd8800c08011c501cb3080445ce858001e0803daf0021ec819008001fd0287dc80260be64000c6080768b00030481440812f8300025c80a6080013908005cb00cea1002a0800737769b8480fc080952100309c81fe6fa188003801e458004208007519f11d480600830df10001f4809408766c002c080d1410009f4801e030c98003422a1c0009008004cd62aae081e6080585d002f0481ac04acd40006056f300048080019182352080283a89f000626dbde4001e080727f0097d08064056688006608b597b0000b4814a08000a308001df13b349030e087694500004c8030080089bb3ba1480180803865052994803a066b58000c081406f000930806cab54d80080080017525302880280b95c8004e05dd8c00180d65e4045c080391d00087c800e4d82b8001e,
  0x802e79000724807e17b71800180802527014738805a0800aa90467d48022d6d220001436ddd8000c0800b3f0064a0800c08004c100cfc8801e08035bd0177ec800c080058110b914824a7bba60000295b07c00280800fa737a34c80260800083080010d429a010016080644300039c800608004e1109f0881380857cc500007880842044b0006e2dcab4001208017c900aa50806c0800e87001378807c3cf480000208022b7003cec8018080909d0001e48048080051b3ce59c801608013ff00bf70802608107f90000dc808ab94e90040008001f7080058100975100123a2744001801bb940060881d3c01382819c401320800eb90014888054787aa0006289b1740004080247d0104ac803208000830b47f080f00da8300036082824f0000c480460d7dd800920801349004d14805a0803f6500b14080c421a368007225665c000eaa0408003609e21c0078081f6970013b48066,
  0x814e8b0021848020052124001008028510421ec80b001ea9c00be0800649010380800e1d96d4000a15cf900054098925d0000188020082a7ff000718800408002e308002f50055e1002401c2a80026080006104008480460800503004440806e080036d0086fc857001f6c4003a080c1ff00075080500c0e50011a050d8c016e08001d3d01ba080c0080078b016fa081540489d8001a080032b016dcc80163e90b8000c084ba130000c080060800529007464802a08000295362e08012091074002a080042711c4488032a265fc000a587af0000e08028df0bc134807e085b24f0000288004026cd0011601fd8400462356f801c20778a4007e92f0e800180800ab50021a8826403f8a0000603708c00020ef03000840801b65002978803c080db1d000fd081720800d7900219c801e0800551002af082e824c9600068083e30004e01d2cc0018,
  0x8699af000068805eb696c400060803c0d04f1d0801e08001eb02a63c8056059a88017408001cf08002a103eb61001e3fc9dc00160991413000018807e0800e6b3744848026080690b000250806a080bd17000e048062154058003a4ecd5c015c4506240096110280000c080179f07a238802607a18c004806d31c014e0801c4b001b90801a05ccec000c0ab9c4015614dd780154460ad0024c08075d1003948804e9236dc0014b0246c002a08000ef0bb9a08012080080f001e8c801e0800a57146cc0804e2c366c001608062ad00796880024a7a3c00880882cc7000084805440d0c401b6085f0950000f0821e1a006c01780800b93015e34802a08005d559f01080540802add00b8f8807209cf3c00140c1d6c000c084a16d0002e4800c0816c4f000c5c800cb2c40c00ae02885800f0083354700009880b408015bb03fef081867ca92c0034,
  0x614b0000a1432a400440807cd50027f48088062c1c004a0802a6b00af90801e1e5fd4009c0397f400340800fd100279c802c0c0e24000408019150a4244800e0535d8002a080079d4e74cc84d8080467b02cc1c82840800fa3001ea480220b9f58005c0800fd3002390802408005c927ac18807c080183b1aa570801ac09be4000434cc1400540801f670089c480f60800869004a408036080021d01f1648078080098924dd64800616b7680038080cb3b0013d8804e325b34000a2536c801a6080009d0800125032565003677f1800012080332f0023cc8088295704019a0800083185b4880ea080a24d000bec800a0b0d30003208c8e4000a080007104b048800608017230d5054802a08022b70bf1a880140805a0101c5708078b507c00270100002bcf9e20852208002e314ba9c80042bc76400440800a310031c4801c080022d04e4748054080d855004dc48030731964004a,
  0x802987002c2c8024091afc00160801d2100573080bc9969f80042080036d00ce248054908d340006449aa0006008176cb0024e080040800aa938f3e8806c0f0a80024017dc0002840f03c801f60800653006bc4817a291f180002080017b053b3480246685640028213504005002f8b4003c0296e401560802e930019e8801687672c00180800dab134a9c800c080a9df00b0f4801ebc3fb8008a08002e701a2ec801a369c400030080155f2ba720802a0805f3301090c8012080004f0800097041979002e02df9c001e0802965007410803803e7a000120823bab000074802ea35360004a7f629401426afa58009c1c6650024619cb3c02c40a637400de0801d890a6ec081b008006a1016b6080320814ec7000b74800a080006508001b7036ac900ec0803fad0023508012a650ac001e237bf0002808e5b95000060802c82bfc8000c,
  0x807277011d28806608176e300023c80a208057c50056a8801c0802383001b60801e13ac1c003017091c00020801afb0014c0801606a944006c1eb9c4002602e810001808001cd07a8c0806a0805c2900047480305fd1d400780fcdec003e08013872832a0803a4cd334009808024d70104b4801c2a28ec002a08009551ce21080265c9b4c018a080285d015e708066080021d08003b3020695002c080298f0100e48004d8ed6c029401acc400ba2147b8004808011e73fb8088002309d7c003008020470012d48094080a63d003c2483300800101080023b05c7e5004e08008cb0058508002210f7400360565c0001e08353dd00014c80a2080042d1c4440801886ac7000240800a61037bb880180800551008848801808001e70ab0988066080999b00143c8012243818002a0808ab30001cc801e0f5bb80052080050b1072748042080283f021cc080a4080b3110017a880160cf7bc0044,
  0x1f0f1000100800dbd80175080480800293036f6080140808ac10040d8800a08072d90024cc80a2080026b081ea0803808035c305ecf08010d28a90001a08179b9000154804e1bd100003672b20400280800dd500d44c81340800a7502f56c805e080510d004aa0801e019f5c001408004490df78480360be5d0015a023004024e0800175021b00845c08006c500bab8801c08005e700fdb0805c023398008488d5f000b204b5640054081d9c300060c800614cb98005a0800c950074f480080800abdbe110480220800067023fd080500ddad000580800ab5003de0801e08000350c9c848078052f44003e080035f01a638805a565a14001c0800053080013d02f88d005c08015651ea81c801608000c11a02f8802c063f5000285a75c0003e068704001c8bce24003e04795001600802fdb02847082361b42f401ae4e38e800c20801a3500d9c4803a0800c3137929081f4,
  0x804223034848800828b7a8003001c22800301f319800060802a4f007a74801c08e71c0050caf1e40030131f8c000a0802acd0025808086080a4f30038e4800a080275f0520208092113924023214185804b2031244001208001af4c4e30804e19490c00669e6968002e0a5129f00000c800e08052c7001c30804c08089270009788024073a70006c1be35800140814cf5002f90800673027c0048078014001c0800aab003f54802c0800641034cdc8100080026b0560948024080009508000bf1de77d0030080013d08004ff00ba3d0026080147104e2f08094048168003c38ab10002a08001c902d6cc800e080103f00206080820a3206300000c80c2080bdeb0064a880601d343800060801a2d00256c802808005150047f48174080590300110481d60800fb560971881ae08d3b4032c5af40c018a0206a000060802ab90008c480080989b4001601b1f80044,
  0x743f4c00180339cc000608003ad00df988086afdcec001e58490000040715f8002c08000d30c3da08016080290504a58c80e40c729c006e7281d0003a0800481070a1c837a1fd67800d608043e102f64c800e080010f4cdc2080a0080003527d1a080546dd77800320926fcd00001c80961f8d1800d82ead2800340800ae500609080542a7c980008080139d0016b882b29a769c0010080016f0340a4801408002590d4f3c80340801517022c2c800c2afdd4005c0802a130598cc801c080bd1900689480060800335c8fd30807208005fb166ddc812cce4c54016a08004cf064160811208cf18d000024805a294f4800a2080009508001fd06426d003e209eb8000a336234003e08335ab0000e881900800455d0c308816e08018df003084800818da1400a20b54c80048652ee80066080041b21acf4801c9cd104009c0802353095a3c8228080122b0038f48072,
  0x8001cd0dfa78801c08001a5024de080080801e7105cd508022035acc001208003fd00c528804eaec4140050080049d4ea534800a08005950ce29881920802e9d004c8c806008003d1a74c54802c098f54007e148c6000c008414d70000a083c00801fe702c1a0805e080787700a83c80ae08024bb00691881620800c2f0018e48002080204d01b140800a080557900fda480120805b3d00f3a8800c0802d4d076590800801ea60006408005ab01504880062d37bc00480f57e400b433d68c004408030e5001894809621ece000ba5947e40036080005304fa008022082164003806886400900713440034027e040032048ca0004c080ec6f002b98806c0800071030e7081b20800517019d74828208016eb28cdf880d2080605300e9bc82ca1632b0008208014bd032d9c800c0800b7b00486c80020b6090003a0808461015dec808408294d90000cc8128080006d080017509a6e500340800527145974803c,
  0x4aa4c0022a13850008a0805f9900042c80ba0812c490001f88092092590f00002c802e080043f08008c30046c9006c0e1b70006008008290416d0802607b22c0088aa700c002001a48c0018084b87b0004048058876b64006c404ebc000231abd8002408016ed04fe5081aa08019fd0034dc81d4081e1f30000d480f608012c10035a8802e08027b9000fcc8012083029f0005b8806208016db0030d480ca0801d3f00543080120808ee700e39481680800425045c54805a08004c700aed8805c0b255003ac0b31d80026080055700c9048030831e0c002a023bb8000a2232240014081d11100107c801c0845c190001d4801e06b89800b40fba0001a0080b65f0055c081fe05548c009a59c010000e24565c001608010b1006ee88036080743901506c80066c3e70000e81154c002a0800871054a60801e0800eef030bec80221015e0009c08010f100b4788068,
  0x86a04300016c8034080010d3975b48018080430700fbdc813a43f130000c08002950386d8805a0818b3500014c807c0a824c0048080307900729c801811700c005608002ab080040701180101da037684053a08002e7b4a19880248ecdf0000a08029870069cc802a08002f505b338808408001850d7ca08074abb4f8006a08003710069fc80440808a85002ce480060512300052080009708000fb1746fd000e01d6b001b6080014b05a284801c080013944262c803601f500004eb8470c002401c2fc010e370e00005c10f018001609cec4d00000c801208078d9000258802c08006cd0043a08060081981f0000a08040074e200096080bd0d0029c4801808026ad003924800c0800047080015d0a97f500300804f8500b244802a0845be9000168805c0bbe80006403e7a8003c0884400314080834d0001b8819201b9bc0084a362ec003c0804f7500d5a4831c0f2184000c05e4040008,
  0x8008c3001f14800608000e9441720806007f1a000c80801f010f593080300818ba10002b0802808053ff003f6080d4b323780004037110007a080042700420480ee0f68a000200857bdd0000a080300839d5100004080040842007000378800c033f6000300216c00012080082908af0c80023b52f8012aa3cf8c017a1ceff0017402e248000c1e5a30003829d46000480636500004084e41b00004880440800223c25640809608000e308001a3169afd00120804679001630803c0801741008cc88040083abcd0001f881a07ee668002235ee6c004408993bb00001c802e08010a3510c908056080277700958c82b808a3fe5000064837e203018007c343f800024080028708003f5010cc900320414dc0006081002b0023c8800a0951b4008a080745d0002a0801e0803f590005ac800e08a268001e0802f270064e480b2080007108002b31029a9002a08048010269348084080800b0144548008,
  0x5b518c0024054ec40042080017508007c300b40100120800a9f01a454800e08002511123408028081002d0039f0801208010fd0012fc814c08016250162948006080051b1cd21880ca08001eb0dd5a4801208029c300b910800e03a3fc002e080069d03ad888086081a4c700050c80528cb218007453b06000ac0800ae500394883fe4d1b8c01c60802069002100801e1501ec0060080349100e1848006080011908001bb017869000e080c3d100217c800a02bd28002408141c5001680805c080010735b5f880a0080a475000b88802608058ab001874810e087d5030000a0805a080db6b00067c800c4c2074002e0889f8004826b7b800d217fc64007a0801d53001e7080600da050007298f8ac004e2f7f1004a41f0538000a08001bb022adc8114080db8f001e2480ba080214112b9e8804808056f3023fb8804e0800f290c3b7c803002c01c000e080193302da708012059efc00340fa824003c,
  0x800b1b4d7b88802a0800a7561d49c805412f864002c04d5c4028269da2000481d12f00028073bc000300800de5003a20804e5bc07400481345d4002c160dd4007e0802ccb007ee080660800cf7001a0c8010080472303fb64803c08002c5080035b00f2f50032088f26d00005880a0080b4b5003258805c050e6000340750480020055058001e080b903000df48022092f14f00001880540790b0010460a7c800d008184c900043883cc0261300008080003d03ef80804003d5000024080365300043880f80804df902d6f880d60d0af4021e0801d2103efe0801e0818b5900220c800a0800fd900333080600800053080011b04a79100c638d954000e080341b02c798800c18ad5000360478fc00160f38b8005408087a90059d0804e08052b10002ac803201a3f001b60800b3f021d7c826ad3183001e0081459d002570800acd8054001a019bf8005e,
  0x1e60f000de080008b048bc480180803127006294803e28d5e8002808007eb147a088032080028308003c701c69d01ec081c67500058480067e4490004c01e4c8004e0a6d20900000c8060080353300141c807840a16c00c0080017501b9cc806808021410fa774801c080438d04bda4802a08003d701d9108054089910300001880b4080064733000080020a08bd3000014808e020a6000120848c3b00012c806e0800089080008b01b3a100460800a938898fc808c045574004002c8d40018082d3650005ac802408032a70009848042080045d195b40800808031f70097f080be2957dc018008007f78379b4809c080222101233c803608a8701000090800c080319901ec18801a0817fdd00166c805a08307bd000910801217873c00224fa9b801324b9bc4001e0800a3d001728801a0aab6c009c08005db2d350c8096403a30019e080a76f008e2482c442989c01060801871000ea080140802eb1009b08802408018eb001090801c,
  0x8006f7005148801e3e1b04001a0443180022080019908002d705466d0006080007f611ef8806c080131900a5c080b008000ad01ac6080880812e47000c30804407b718013202a62c018603db88005409fa8f9000010805e08011150125c481ac0800851055e4c83f40801dc50820448030090396900003c802c08005d5010a8480460800cfb328a10803c58add8001e2df3b40026033290003a0806e3b00030c80080461b4007216e128003a080260b0008348018049374005a3da5b000a8083be2b00036081160801ac90024a480280233ac00720800007b3670080601a07c00078080015d036510802607c4ec003c080813b00ceec801808018c700266c804608cf88d00003080420801241005de4800e04d59003c008040db006c50802e080dc9f00018c8006082554d000eb88054080026b021ae0800c50e3f800265207bc00480800aa93b7734812008003d7006614812c0815e450005d48022,
  0x8014cb020718804208d2f83000024801e080035f1df388807e0801247001b84804e0803bad00099080fcaa4c48019e0808ac1004fbc81463dbe50007e1772e4017a080009709c74081f037cf2002360800185080029500e09d00dcbc5c14002a629ec800120801d3f01e12c8044080010f0f55cc800a12b56800480800a8b009c18802c0802a8b000c40809a86d90c000e080081500ecb08070065250001210000a325c734800208fab800245286e0001e034ea4000a0498900062ab6f340010080013702dcb4803cb75cc40132080022308002cf00735100200802441073390811403e038011a08115cf00067c803408085eb000e1c802a08034ff00c6d880ba194cf40026080018d08002e70551490106080033d14418c82c607c420027044cc00001c6f5058000232c4140040357bc400201d563c002808028210040748012036f900042081704100045c805a,
  0x29a1001a8080201d0e3c408032080335f02dfac82a6089bc8100005082a01871b000c60385540022080019906b880802408001b70092b8801277c82c007408006b900fe8c804608005d551d8608012081fab700008480420802fa5095b988060461358008a080033d04abec8012b16c0000320800c41002b3481987aac1c00b4c23cd400e25103c000e4080ae4d001128801401e77000ee02351400da0257c0024a099d57b00002480a456f92400220ba420002408008a56391688018080eec1000a38803c032c7000060800b510a0d4c800c0336e4006e8081300078214e40005a2260b4047208002c520f8f88068163d08000c0800eed00e840802e86d8640030080158315e2d48024080136d0017f4803c08008dd129b94803008002331485b480084dee14001e4b6ec8002a085c9cf000094805a08032d1006f70802a025a24003a,
  0x1de34002a08017f5002f2080348d96d800e0080556700224881681c38980042080b32d00023c810e08002c501331881200a38bad000008800a0800f95147b7c803208013c3001ff08034a49328000eb8136c00be08000b50e8d70800608008ad02dfcc800608bb78001808001cf11b968803808000ad059858801601c4c400d241b8a8003c08007c988065080841e94c80104081088b000b0080e252e84c0188084a7550003a480a001e75c0008080357700152c802a85d3a802c808006790036a8824e1d615c00065d38b00016087d5c100014480321d0e40004c0410e80002632dc4000c08037f70009ac801c08006550ce61c804808004ff0e907c801a127f30000408003e50e37188038080066500951880344344f000f0100002ba41690802a080068508009230021cd003c15726c000808069e500968c81080862bcd00004c800a080197900ec70804a083143b0003f48096,
  0x1db9800d808002591e9eb8800608000fb13d454800e08006fd02b9f0801839a78000ae16177c002406d654001808007cf00ec9c804801b89c0006080062f032c30805a080139f04504c8034d2678c007a05dd000004080ca39000198806e0964fc00ca080004f0befc881ec0801105023130818808e6e0d00002081b6c17c8401b40229bc00020853ed90000c880163734ac004405425400360e4118000a6812040014080017f08004bd02807d010008d84c00a2080545300f82881f20802fdd03906c808499156c00088f339c006c080034700e1348018085a2c900004480ac25c584001a02be080004db4830010808006f70a4b808380057b80008a080448302fd94802a9faa9800040800bcf010050802008116ad004d30801c0bbf3800c8aaff68002a,
]

theorem S0 : RSFrame.seg 52065086000000 52065086998216 0x410400000110500114000114100000414410014410104104000000510414114114515115505155505145515555554514554115145141155555510545144545554145145155555555555555555555545545145555555555145555555555145555555555555555555555555555555555545155555555545555555555555555545555545155555555155145545555555555555555555555555555555555145555555555555555155555555155555555555155555555555555555555555555555555155555555555555555555555515555555155555555155555555555555555555555555555555555555555555555555555555555545555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555545555555555555555555555555555555155555555555555555555155555555555545555545555555155555555555555555155555555555155555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065085991808 0x0 D0 7591 = true := by decide +kernel

theorem F : RSFrame.finOK 52065086000000 52065087000000 52065086998216 0x410400000110500114000114100000414410014410104104000000510414114114515115505155505145515555554514554115145141155555510545144545554145145155555555555555555555545545145555555555145555555555145555555555555555555555555555555555545155555555545555555555555555545555545155555555155145545555555555555555555555555555555555145555555555555555155555555155555555555155555555555555555555555555555555155555555555555555555555515555555155555555155555555555555555555555555555555555555555555555555555555555545555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555545555555555555555555555555555555155555555555555555555155555555555545555545555555155555555555555555155555555555155555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065086 * 1000000 ≤ n → n < 52065087 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065086000000 52065085991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065086 <= b) (hhi : b < 52065087) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065086 52065087 RSData.cov b hb hlo hhi
