-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999663
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:35:35.194811+00:00
-- url     : https://prove2.me/submissions/17ea167a-4349-4822-96d4-34b38db22dad

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999663. Every even n in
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
  0x8003012eeda4800608000171a2f20802008018d91850e080160815e0b00015c80fe08615800660802db5024a7c800a08072170025f8801459d170003a14c34c003824d8d4001c094f2c002a08007b5150fc0802601b2cc001094056c003e3246c8000a0800095173b44804403188c004c080a09900186c80f8084705100047c81de080033d085638826a08183b3000c84840808012bf003cb4802c06d594004e04b260004e08006fb0034948018287cb4003a080b04100036080120806b2300594c805008001190b1b5c802808250f70001a4806c2b3ee400200851d4500008c807208058f90019108004171798000e04529c00061d69e000100800035a85400801e080b61b00095480269f6968006a08005a729f4fc80208889d400220800bc35593e080189d13d000140801d7b047d2880520965dc004a0801625000ad08012029764006a080067f536f289610,
  0x80900700039c801a12ed98004c080008983ec8080307771e0001401de78007208044bd00b6a48094080052f02d834808408003f10ba1ec804e01d178006201ce04016c0a1b9ef00000c803c0822ced0003cc80440801327002a1c803c080128f042e8c802a076d20000a076cd4003808285d30005cc800c02266400460804f750007f8800c08009c70347a0808c0e3708018c959dd003a808045af000d60811e02b32c002a08021f50127b080980412a00018756970000605731c00760800e351af6b8800604062c001e73509000a208094e1003a5c80020800b7b1cf378801074e548000c080073702be3080aa08010930076fc808e080009703960080320cd599300000480120801bf7017bd881240804855015e70801a02d38c01cc0d3ee4070a10595000120801e0b0009ac80060814a2b0006a0804e2e3b2c0046934f3800300421f80036,
  0x80d74500429c801a0869e9500014080709c79e0005608011ab00197c80280802479013d6480060801eef005178806208000c74bb18c801051b5ec001888ec54007e080092f98a52882000895525000028805877c9e8003e08001330403e4801208037f70114c8804202bc040060783b24003404b48c00063f9fc000060802bfd0015b48032080161500a010804c08004450043f8805408006170088b0800e0ba1fe9000004803c080ac4f008d94808232d978019a76b6bc000608001af03683884a202054400f2089b90001208142bb001a2c800a7790e80018028d28000e08007f7c642d4804008007e16f14c481740810a030023c480bc0800e75019d3c81b60826f8d000140801c0800503863da8804a08b9e5500001c802e08114d3000138800c081ffcf000780800c080c775002958801a0800bcf0026ec8090080cb9900329c8210080215901a84c81441b1db402d45bc65c002a034ad00012,
  0x801b6b022908819208008293fbae4801a0800097080025f0353e1002248cdec001e0807ba1009120800804931000120800e5d00733c808e08140d1000570800208030df001394803634aaa002320833f650001a480e60a8c50012a44daec01ec01b15c000e17f8780030606578002409f2c00048080512501c070802208078830005f480bc021554002e40426800b079cd08007e08002e300b2fc800a1062d8000e080a3a900167c803008001bb05434c804e08fcf000841572e8004e080079d4885b481bc080160f1035dc805e08023ad0221b88066026b7400541ae1ac001208002c5182be0802631f02400b86ffc3c00060eb66805b4080030530e710800c0a8b9cb0000088084026f50005e0887dbd000054802c0802da10011548088c959c4002cc2a91c0006080486b0074c8800a080875b0038ac80183249e400140800dcd004ba48034,
  0x446b400460801a211eb0888032035414001c081a1d100045c80020857a51000278804c0834745000780800208002f901111c802e0800af301962080c2026284008e0800925001980800807889000f02dda90001e08019151440f4812008e9f400f01f7a5c02dcbbdcfc002a08005db16ad58800a15d6d4003840a4ac00220ad2e0004203cce4005a08012d1008778802a0800d3d00dc5c801ab8c4600036080a1ab002d048012080024100b09080a003bb5000bc0804a8f03a5f8807e023f2c003a0804f7b01c1288012080016f080022d098b5d0026081f859000148804008003d178be088012080098f4bdc8c8008080202700136c803c15139c00523d19b8000c1f48b000600ed57001fa083704025c382b6c0018088fb9f000024844a08004e103c1e0804a08022a3001624806a72a038000208631bd0000ec804e08007510034a8802236b52c004e,
  0x3a1bb0001e3795cc006c140424001e0800529c59400802c023ff8000407b06000480800355108510803c0801a5118166880024e68cc0076089c88001e12e454003e2adab0003a08001155d4ddc802c08055b70012c4802e0801c8b12cac880500802d1d000a7880c03516380174066c4002760801b91048284827008b27b100001c83540801625011c74804015fd2c0018080c6f10005ac8024082d59900075c80060835533000168800c0805b1f009c30801a0f00bc005a0bae980022033684006201bbc000220803c430003e4804e0acaa00012530304008a0804c99002478801a808c24000408084ef0008dc800c080078ba6d22c800208004a30123d0800a04685400080800c9d003674801ec9e0f000b20a4a3c020a08003290070088174056610014c2fa8480076780aec036c485784002401d9640014,
  0x31cf40054081af030000948024080efad00010480222552280036030024008c0552ec000a0941ba100003080501a189000cc0731a800fc0302e000060512fc07200a01fc0010518b1400a80800e090b4624804a1e883000780836d4300022080581574d0001e0801dd700f384802c03246400cc08029870025b4800483bbcc001e192d80000203b59400042148cc00900800dd300b8bc803c08071fb003b348038080a76b0001b4804c01a39400120800061024ff080846e068800240802e1f014820803e0989b4004e0805903000c08810e080155f11c9fc8522080128f02e628805e91ebac013208000ef026928800e08623cb0002748022504f7800080805413000c58806cd6e68001120801885020ab48006125d300084080061f08ffe880020837ce100047c807e2a1a780022080163304df04803c3430a4001e,
  0x86c2b70000c481140803d75002a5c8286080009d03327080320800c7307411c821442cccc00f2080008b6fa00080f6d2814c01da01ff6000c410e52800b401f950000208009051548c4804688f560000c08a69510000a8804208001f3009f9c800e1cbc88004c08002b3050af080200800e4b0024d0800a0802c9f0060b4800c10000494e91bc80360800b6f9d1e68800647d2c4001e056f100014026588001208882410000a4801c52e75c0036080002908000950c4381404a25757c0022d89df8056a08041090003b482dc0800bfb02fe2c800e0800805006200802e02718c000e080153705dd78804e04281400068a4e2000780802e33001690803c08001b7080069d00eaf90010080078b023bc880780801999000c48800608000c5080027701b06d003e0cd8e0003002c380002a1bbfa4000c0800115080011901e8cd000a080410b054300801e08016db008b2c801aa8a07000480800a81a22c008012,
  0x80031d00e650809a08029230343d480600803bd10065048054abdb0c03500594bc026808010c1069234803202234000280f84900036715f44000c770e8c00380800ae500b734803a0bd6d8005606e6fc001c630da4007a0805dd3021a90805e0256a4005c0801613001f04803008206d10007f480240833cc001c0801b650194f4801a0800e8f0135e8806008192b5000188807208015f701a07480248186ec000a080565d0243a8802420000078a94e0802a08009e32eb09c8050080422f045c44803cc5dcc401de9c18780108c151c803f633eb1400fc0801b7f01cee48008c8b09c00040806c8301074c8008080082100a8ac802a23c24800280800ddb0063788038080015d00af48800408013190ae900801e363f54001e8749f8006208000c7080011962b7cd00aed1bad80006080b92f006b6c808e08027c5002040802408a66ff000018809c0800097086dc0800e,
  0xc729c0140058d8c000408012232685b481fe08001250800295087ee900720d8084002a20e1a0004408003f50800623004e29003008046f904e368800c3267a000580d7730001e035c640086080109d004be8802e0801a89012b4c80321b0b9800300800ce5022748800c080477d019af0805e03849c000620ee78001e0526d400087576cc002a08004450270888028ab8cb800082d42e800420ad06c000a023c70009c06ce5801e208abd8b00004c83b4d37ee400ea0802fed0ab2a88046083a8bf0001bc8030080009d040e3c8048080019901422c8008228c2c00420800cbb0232b880700ba798010e08018d10015548018a0601400420800049080041904cf6900620202b401d2d7a75000900314d0000c2241d8002023b808000c1c8b20000408003e5012f78803608004cf228744804418eb4c001c021fb4003e,
  0x412f00018120500011408013ed11ace8810e421d7401a808025b106ce348188080079d07e1fc8028080107b0073bc804e03963000c01489b001b808034ff000980820e077b8c015eb5ec08000a0800aed10c50c800241161000420800b9b00907c803411565c002a08837c1000030804207431c0036080395b00a860805003e3c0003008000ef03e4e08004080664d0095b88012080008308001a5076e2500d40808cf300052c803c089ec770000448042080b0cb001f908028080007fa8ad4080e61d833c02ee188dc800480801253000cb8800a083879b00009c80205277dc000a2dfae000061c203c008a0802fdb000d80806008001192822408026080e98f000344811a080383500a54080060359bc001865cc740004080314305df6c84ecb636dc001a1e2c30003608ab8c004c0804819005d248014032374002802112c007e080059900bdd880ae,
  0x2cc46404b016dd3401c00801835030d44801e081ae99000240800ea24dd4000a9bb830000808003df29fe008018080481300b170800a08000ad0356f48006080065345baf080ae01ceb400080248fc0024199e2c01720960a8003632784c007a01c02800460801da50052148044394ebc0042080067900e020800a08002810702fc80540b109c001e0802bbd0005b8803208038e3015fac802a043b5001aa0803f9100a3ac80fc4f1f840052bd70800036080173300303c8048080039792d2f480a291d640021808008e1766130818a13d8d40366080041900aef0801a080040f0649848016c016b0006c01b888000c0800d550857a0808079ba6000060801fff0b4a6c802403460c00302d2854004031953c00269ec5a0009408041bd018168800e0809247001a44807636fab00032080f2a700530c803444baf4001a,
  0x8000c5232e6080020816843000d0c80161192b0007407e578005208073610010a4801e0802a4f02b45880900802195068208808a01ec9c0012122370004e08008bd9d140c8074081943b0006bc800a08274e50000a8800602f36400180260c4006e0800959b6a02080821adffc000e08229eb000080802808008e9615c90800c1000007080001fd76a19006e080184900bdec810e6f3a60023a080254b00ff14813808121d50028ac803404dc1c002472ee440014080564b01bd64803a0801327409830809c081653d000948805008001f7016c18802240c35c0036080fdf3000588801e080010f0800593010b9d008a08005a70081d88122047b94009408001cf02c8d480ae080109d001890804808006f700a2c080140aede8700000880227491b40038083814700005c8076080011b01b2588038080016705e348805a0801a3f000e2c802e08003f50048d88054082253b00015080a40809ebd0036b8814203f1bc010238be000152,
  0x851e45000030805427a9f8003c0802e39017130809cb060b8006808091510011d880ca314094003c289374000e26b640005a080015100db0480160801181000d208014052cd8000c6387e00064036888003008001d37168f880800814f950036088004080015b030e10800608001bb1198a4800608031d5006768801a080015d5a14148106080215f0021d8853c0812b3f0003a080840e7238004c08001b717f7008030081f13900156080380800eb7003af0805a0801d950042ac80a6080028110a31080129b2a04001e080a5d90001b0801408017d5077618806a0800241019d9480320b30500006080035f3b5f248028080007f025b84808c17861c001e080006d080010f07ae4100465f6d9c0140313ae4003adc95c00020783700008208436130001a4800e0802e03000b6080a615f5040012080081500279080320802f4b0083d483128d5638042008051f50094e8817a7c3dbc000a,
  0x84009f000218809c01aad000249ab088001e38239400281cae74006e4b5d800010080020937d520801e080021d1b885c808a129330004a08005cf09501480dc0804bdd00039c860608053db000df8804e4bbe440002080151f361f5880300800c5b0049188028080d4a50001988048080008906dc38808010af780166081aff50001a48068498a0c00060800a850f6a908048d10860001c18c018000c08005110158d080300800745015270803208000fb0800371067a850058020304000e080064701ccc080a208018ad0bf6cc800467c2b4004208712db0000908014081ba25000458801008096a9003c78802a2acc240008543e2c001e08038cf00f3e880ea194c4405a6080072709675881440a1a20000aa65e34002401e924000e08021970038f8801c0800b1b0023d080060805bb10035048074080317300511c806408014bd000bac802408188ab000d5c802a0589980024,
  0x806efb0004cc8054c20dac0052081564f0000a8827607c6bc002c7343cc009c082c6c50004dc815a0821bff0009d880200800a4900d5f88468ca9bf800121f0b7400040806f2f00081c8038089dbc004602f460003208001910800259082cad000a08006f702629880200801073021b3880b4081c1b700014081cc0800d69021b88800e22fea4001806586c00402776a4003c0801f4b00105c810a080c3b5000610805a080e22d000d6480160b62b0002608000a308002a104138d000a03abf0009004995000843057a800240800095057c6080140800665003778801c0612c0002a04ade400a808001610d9c1480ce16b50004e00801bc5001ac0819021e5e0003c100001d262d28801a0800ab5523804804ca11e3400d2080026b0358c8804e6da814002608b9741000050806408001cd01abf88002387e8c00760800eed4d5f08803e080630d000394802e0800b652418c0802c,
  0x3607100048080137b001600802e2056d4001e0801ef707ed3880200808a5b000cc8800ac2ee24000c080020b0075b4803c0800fb318374480120322e0001e15243c00140812d870003dc8046136ad0002a0803c8900807c80081cb094005208016f70150d8804e09ed78300000c80080804b1f0060a480fa080103f0017e8c0e00801271013ec8807c3fc0900024082349d0005b880181a14380050103cd8009c08018b9000ec0805e05df24070208006a1058800806008000710800313090b41002008001753bab008048080245f0079d0804c0806221000b88800e032af4003a08064f90009d8804408085d50120408072c924c4002a080430f003c9880100806817000528800808000a358d648802a0a2ae40012d388e0002a30562400ea080015b00a7d8813608a30d50000cc800e083e7e90002f0800604297c00a601c908000c0813559000540801e046f5c001a0801525001ff0801e,
  0x80363b002f88801e0806ebd003d5c800e035440002e05fe14006808116b900088c808808026dd0018848006080004f0e0d18801e01d43c0012080a6f700e1a880060803aeb026e2c804808006d9021624800e089a381000020801008000e907e540802c01b7a8000420a5a00006085458100009c80240801d4103a5fc80128ec0f8001e080134500f24c805408033c10034a48066080ade7000228817c040cc0004074844005420800fa13b297c80e4089280900003480c6082bb610000c880760801cb50936b4804808002b300b61c80482366dc004208ad9110000188002080092543957c800416575c00b05219440028047d9c002a0800d1f00913880561b5014002e081568b0000c0803c0803e1d0176e880442c53c000100800ae7088ce08006080069d0465fc80360800a670351a8801808e21090000188024080027705fe5080e608070bb0036bc8054080b49d0006148678080263b00077c81360802b550166e08068,
  0x801e2f007380802c08aecb900005880600800125c113388060083c78002e08003fb00477c813e09e4f0003e08000e501e3ac80ca080020908003b300cb41049812bc70009008153430003f08014a03e98004e041744004608001df01e5a0802a0803ee1001014800257c2a8004204108c001258eca0002424c218001003b0880014114ef0018a0801cb7000864810408089f5006fac80b8080249b0055ec800c1ff5cc002603db2000cc0b4f901000008803a03c5dc00300800427031824807208002bdc3ea9080380818749001960800a08078bf0009fc8042cbe398000e0800cb58f697480360807dbf000f4080060800f670011b480be0801f39000f4880b617fe1c01021325a80420080036d01d1f881e6042e1400fc0807e050006448030051fa40028080276b09cf54801801c374006e03d9a8000a08000c5080028d02cdfd003c04b9fc00140803daf00e9b4805e,
  0x8024d900f4bc804425d70400100fa68c004201ac40003608001eb03509480d40876d6f0000dc80f0081277900445c80120819bad00158880240801a87011f20815c08001332993f880664a3b240358080083307a2ec802a080029546f3c88042356db4001e08005bf00ee3880b6ae340400ca08093b300181880ce63f2b4007c2c49b4016a10343000280800acf4160a08024209a1800020809b4500335c8016335808001a08029ab04216c804608002a56875b880987ec99800e408017c9000af08168082ff930000a0800a09ae0c000c080079d0044c4801a08023d5002780809c08078a10045b88168080096b007498811e33aa7c020609af90009a352eb400068f69100020080bf6b0014f0801846ee800028293fd0007e08082df00173480127463100042095bd9500000c8006085980001203449400b607c1f000281c70a00210,
  0x46ca400014089ed2900006880160801e6d004bb48032118a78018a0429e4014608016eb000a7881c20824db700026c819e0dce9800e41b6ee0004208022e1013cac804608005e7166bf080060800199c23dfc803c701c34004a080037700e3788022169a34012e0cb8e8004e0800295396cc4802e8fece0002408040db0596b8803608007730077ac807e08011e7107c70822a02a46c002a0387e8000a081b30d001f2c80901a1bdc005008000fb35480c80460834a8000608e21db00003c8030098ba40020080064d390fbc80460800949012390804804f6e001dc0cb018014211a9cc026408027af0147cc806e041e4000240804705003b18807e08001a51f1c44802e020760001870f230004a1d9024006608000250800035200d51005a080a1fb00eac480e88026ec00e6080028300c2c0821c080ca69005d688034080031d08003a9023d6100140b34580046,
  0x80263f051abc8042360768003208003fb00bf54800a0801d75000c30801e15398400a208527c5000330803018cbd0011a036b94009e080025700da2080ca08af70b000084803201c2380210b5cd18014a28463c00180271ac002208004d509b10080b408003fb009108801801fe18010408031ff0032e0803a080016f00ae9c8030019efc001e0a9e3000180800c31005d6080123000003d864ccc02c0b772400540bc09c02e608002cf02049080a20800c9d2b917c800805b7d4001c080064d00521480960801069001308802c4497e0000a05286c00481f454400620c3008000a01e4d400a2080013905d360815c6bb7b80096ba20dc00f008001754ce1ec80de08008e9007aa081f8080010d080c70806e172da400244b49640006541b40000a08001916e1324800e08015bb317030809606202c004288432000d0,
  0x83792d000510800208003a90dc0dc80280756fc009e8bc2e00028845e50016a0f63ec044e080005948af2080624d9aa4001c0800fd3003ccc80b408015bb00302480202e0324000a0803191007a5880200800b1b01c8f8803408012230010808042080230903a2b4800e246860005a08005150076f4803608002650d97c0801626f4e4000c01de8c006e08011c30493a0833a080020b080032900a465006e9ee91000164d48c4002a01daf000b0080075520c5f0800a01f62c004808138ef00038480369298e000fe08004bd01e03480ae0800745032ea88460954ac800063b4a7400420800337081be88032080349d013fb4801808006ad0a2adc80100836eff00033c803802d53c00360568280010080ff2f000168802c0838a73000070804c1e6108010408737002640d1968014a0800d4f00343c800c08123cb002d7c805e02d66000744a62b80046,
  0x800e17006224801608018eb0080e8800e3e59c4001e08005cb00ac90804c1b6c78001408367fd000050806c1301a800662581f400b40800dd500986c80181f4444005a8a85c0004c0800fad1e92b88020749b48002804c1e800240800d55226350806606f14400d430bfd4006015a99c007e080013398a6e0802e08006fd01f11c81ca64d05001d803ed0000127070dc005008053410312d480360801105006bb080fa080004908000670333b502ee0802f81003000802a09d86c0062080085d9a8548801e0825a8700031c8046d210200008080042502a530802808013ff00744080300e63a0002a0800ffd000e4c8002080183b0012388058961d880032175c3c003cbb42840046080016f00f2d080022f3fec00ba080116f0173488022b9e8fc000c080247f0078e48012100002f107478806008069830003188032625d9c01aa087702100008081a8,
  0x68756400603e97fc003c260ebc00c00800dcd1e7e6c801a0868f4b0000e8804c1492200266042df400ba16636001f8080015100bff0839c541e98008a8f866c00360807e79000dd8800a0801a2f01767c804e141f4800240f1d400020080151f333b00801e04accc0022081b865000180804a575054000a2aaba800140680f000180841597000380804608002230095f4805005a1dc000a08016eb029940800c186a68005a0b3634004e2fd0a800306918d8001e0800d3f0e3db4802c080286101b28c8010080083f43b3cc81a652542801ea083f92300041482ee083007700013880600800e9b001f38800ecc795400103cbc4c000208000e302b688800c0800e3b0038f080240800c5f001648801608000ef05b914819899e66402820806fcd007ff880ea08a9840014ce9c1400900805897003adc802e08004cf461430800e,
  0x80156b00469880268404cc00f004f66400220802d65009738807e080068300585c804419bb2c001008c930500006c807e08006d90e81e880784a0bc8001e089724000e6015500096102d6c0154372dbc00ce0803173000fa0802808008ef4c3bf08012080023b0fd4ac80960a1880000e0f39dc0034dc568400e40800bb95f45f48038071984054a533af0003209d72f300001c802a080dc6f00065880a6220efc002a095d861000018800604c50c000e01bc70000a087330900005480060974d00020080044f06aa90801876f9a00094080033d0054a880740801345028f3081ba08036bb02117481d6047590003c40f08800ee075354005a0c9e88001e0800859001aac80780800a63001bfc8020080065501016c801c08004cf5bb56480320804f910180e0802e080005902a2f480680804c0d022e0480420800da3002db080043360480042,
  0xb7c080004080fb1b0045c08038092710000a058af400320800679088c288034080004703f570805c08046a9027aa880c42a0b100056c59adc006008011c33498c48198082ea2d0008e480f43c15e400600800b570183b4804a080060d045a188426080477d0006ec816e08101bd000230811808000d32ffd008018bb8ab00018080050b047520803e1cb1b40004083184001208196f3000378800608041ab020664803808002d7051614805408001070800185013bad0052080018d0305708018080429d0234008054080201b0345488054081ff2b0005d081e2c803bc00764b06000014081739b0000f88088080100305a108806608453f700012c80140f2abc0034080349100cfcc80020800d2100279880720cd2edf00000484140aed5402c4c3404c001c0801d87010794800c19493400260801fe7001738806607c024003408f42f7000024800c0801d7b000ef4804208f688006e080615701e0648052,
  0x800ddb0ae150808420f1180044081a0a5000280805404cf28001c08002830094e0805c1f2898004e4d85940030223544005a1bb18800f0080048b1bd9888018080568f001618844a080374001c08003ad095754808a080038b08005ab0051a900500e726801aa08012b5054cbc8060080082101519481200ca4da30000048028080b2b7000abc802c080685d00ac248012059038000c08033470004d0805208b0b1b00002480060800049882840808a046a34004239db48001408194890002008022411e940042a8a998003c138cc000300834a2300006080420964c29000024802c94007c01420801b730015008588789e70001e2d06cc006e080136902168880043d359000180802a130016e0802c1c3258000c085bcab000170807848a3c000462ce25400aa08000d30301a080041b5298001e080161b00681c8086080ed950009d0801e3c7c540006,
  0x8007ed254964800e0805b19002720803a0e4b0400ec08000c508000e92e4dc5029e08000950ef14881380800805002f588002050e3400d801ed1c001e350998000c0a4f6000400802ee7014a6080741f3538007610000a74b069c81bc0800fa300b7cc8246080308504ad188104080164f01b740800640e05c000404c1c4002c08061c90002fc808408006d903a3f480161ff320000873523000460800a990103ec806206afc000062f03ec00365d16a80034090420009e0867f5b00004c83f408002ef028b54803c08009ad011a6c800e1fad68001e080279b004a3c806027b8ac003a029328000c0800035073e60800203458c00961354f000fa0808c9f008d6c82400733a4011a9077e8000c080044f115a108020080a1ed000b30804208005a700454c80360b4400001e176ef4002e01c72800300812c9500040880f008003d70d4568800c,
  0x1f22d000ae05b77c004a040fa0001c08000c504bbb8805406000000bab7276c005a0a9f380086080f6890012ec8042083386b00066880be0802a2f029d24802a0e9e6800ec32fde0029402e5e803ea080fe5f00404c8028080cd49000474801805f0ac001807ffec0020075314000a08060e900582080800801ebb00aea0809c1dbbc8009a079b24005a1018800038080863f000350800405c56800383f9a88001cc952e0002008037f70104208058026730009e0880cad00008c803a01b540004805bb3000540800ab513e498804405cb0000ac0288a8006c05133001740a9a5801685bebe800ba03438c0264080958f0004bc806208007d303e8788016bab64c004808000890394bc80aa08030fb00c3e8804e08058a300be4c80242128f400187d67f400120c4270000a,
  0x8b8c2500002c8052575bf8001e0801091009ad480380801387025d148028080c4d3002d3c800808009770131d480720811cbd001a78818408001e702742081800801c550149a081da0803413007a6480ea022ab801c808004cf00c0d8819210a16c0002080062b047d20802808001610124b08026034094005a080079d004f10801e029234001e109d4800180800949001a38802e08079a30024548078080363b02a594800e02c840001802947000ca29043c002008013930192c4802a08020b1001268803608010510014fc80b808001e703a70480f80800e1d04b79480be08001c100d3e080660300cc00ec0527a4006008008f90c058c806a08001250459488008020c0801120800b2da79b1480e60800a670025e8803c01d6b0029a08033eb0060bc820a08030910021e8800a086de2300003c800e098168007808057a1005cc8800a080ac4f00c72c803c01c734003648a29000420848aeb00027c801e,
  0x7dfb780048080076d007228813008097b700a8a88110080077929a7e8800c3942d0005208005bf0036fc8026080032916d120802e0800be1001a34801a243c50002e086ed400540fdb0c00080c24440016080215b0014d0809008016cf27dfb0805c43d168003601fb5c000a61ea38000802f0c800460983c4000c08009eb4157dc803230d2e000280809581000390800e93050c00180801d4b000afc807808032b3001da4800653b73800b447d860002a0808b0700044c809a081082f00010881ca08002ef118054811a01cdb000040ac128000608370450000cc801408001cf04a6ec8118080bf8d002c048024abeab40156080011508001512272510150082a991000b108180080069d0b0df0825a081d7eb000764802e0dd7c0001e0574a4005008093b300337c801e03eaf800220803517008484801a08036d1027f1080720801e4f00a72c8024080001f080010d0b296d0084,
  0x2e453c003a08000950800427072d210002080081502b6248108080024100db5c80600c06ac0078098ef4006605ab3000a801e14000d6024744002c036afc002a08001370800709017ae900460828607000b048078080002ba6b59480540bd83401462d7648013e035f1404080800b9b02392481bc08001a3080028303f11d002481813400700803983015ec4802a0803f5f0005e880060801343002724802a216348001a08291c70003c4804c081ad890000cc80081c99240046060c300006080490300045c8066442668000c0812eb300018080308bc4a001408b70e0000a1adccc00a209c78bd000018806c08915850000f08002082244b00034c80a007c8240056122380006408008f500b1d8802a1c96d4005a080004308000470807f1000e08025cf024d94804c2e442400864fdab00022dae86c02ac084c28f000084836c080099b09c114800eb45c6000b4,
  0x1a7200090080023b10a800823a05efdc010c12a1f4002608001b100ad988004080013d809d60801880ded0018202a944000623492000a00800313468de08032082dc01000244803c080926b0002bc800c080c98f000f2c806a080006508001e73804d9000608000a708001150155dd007e0801931007e90800c163878006237f3ac00821c6dd0002008009ad01c030810c89a73802ba0808df700eaf4811a0800223009010801c137fe8000609f5fdd00000c80a808054a900228c80243405b4012e03afe800581e42a8009808000359fbe8883180b0adfb000008802a9633ac000a08002330800493018cc10006080061745728480080801a7d0222dc804c097710700000c80440808ba9004a2c8058080024bdb38dc802c0348ac001e10000435f5840811e0241bc005c03335c006a091e7800205411680034cb7c90003c02ad08001a2144b400460922380002,
  0x800f5b056340801e080d535000ef480aacae110004c5f1978002c035ec000049307f8001e0802f5100be74800608066010006308012080005908000713b2615000c080085100bd5480500801afb0147148010080664d02565c817a08001a3009900843804e810011008013672affd0804e0e24a4010e1847180048080b7d300a89880780800d011138e8803008007271b9f0880160800db7030e94804802859c0002025358001ebc38dc0096080606b011a10800a0679ec003c2b3b0c00120801f7500090080ba2a58d40014080169303d904802e0832b2d0000d881b65be144003002e02c0020080289f031744800611b910002846152000200800089019fa0801808001750123b080120812a5b002d2c800c080b413003a24802e572f88003c080009d08000a30baae102e2bbcb54019ac2f4c8003c08006df0ff3d0801e0df42400060803ec30005d880060807e61002e54801e,
  0x805fa101bbb480060582a000160ab3e400380864099000074800c08115e700033480340cc42c0030080103d0012fc801e08040a90164b8804408016e10108e080c0021160007208391c30001c480c40909b9700003c8584102d0c0028080dd5f00423c80f00800419085c5c81500800107046134809010d37c003e0800779095d40804e0c9c4c004808bbfeb000034804055b9fc0060105f3c000608009250125e8803e0a8614000608066d100034080340800329141d3880080424580024052e8000280801a2d001470801408431dd0000688006080142f005834812c1deffc01ec29026c013e082b351000230839008197270000d08012080025f00e54c80700800a7b0556d4807e080150b002730802008003ad173810802a0804f3f01081c801208015670660f880280800f2918fee8805c08018f50139d080122c25a400ae740510007e0801bc5000dfc805208003fb00e850800c46d928003c,
  0x271e0000eb1afb4002416eb0c004e06e9200370080144d0e2500806c08097250010688018025fc801faacc394001c080226305739c80320843fcf00005880409991f800260800071075ea480a026a2dc00360814075000bd0800e08000a35f46f4804208004c10072d080ae083daad0002d48060080013302179c80d20800acf00e770801e205d8401ae8db2980068425048000608038c500068c80040810b89002664800c08ca3c003c080141b006e64801208062d5008820802a16775400140e8e0401540813e770005dc803c0800f170030fc803e287db806226e16fc003e1782b80006713c84003007f5740040080337f00924c808008000df048a1c818a080e807000fd88096063c24000803577c001223e1780054594c80003c08021490563a880220801c9900de5480360812c470042a880020ed58c0022164bb00092,
  0x80045d0b0b40803008000292f72e0828c0802f750004c880b466516000740700d8026e080022308003fb015aa5005c0d540c004e044908008208221e300137480e608000f113f628808e08263a100048c80120817375000528802606c4cc00100800119080016124cec5004a08f438004208014a1002354805a0800bc3064400805e080b44000c60fedc00200804bbb008974802808068870004a4805008071e1005ef480a20800e351511c8805e05043c002c04537c0648080052718644c81b6340478004608a1d40006106050000608000ad01ae8c802a08019ab0072f0800c181bd8001a08017a526d25c804856b41400e80f29c4002408017e10013ec801417b934001c0d96bc0038084cfed0000f48046080179f0035a0801e08001a514ed64810802fc64000208019fd1bc65080fa0836c9100030c803e0802b27033aa080dc0800e590014e8801e0804dd7008cc480603482640006,
  0x81a4800702d51180018456558003c080004f080085903d3e1002c0b5d68005a99914c037008002e3004d64816831848c001a7527b000d8080052900e2408094080258d0d39f88018080003b05b968800226123c004e08217bb000088800a08077c500020480140c0dac00c6080048b00c080805a19b1e40030085e1ef00025c806009b534002ecc06f0002608073df0083fc806a080020b0077d08068083cadf000160800411c9b8032a0800139081a5c858e083c98b0004c88102033bc4003e02327800364d389c001003f294005615653000040804451027b888014252a00004208001bb08001c104f7a500280800eef005fdc802008193fd0015c4801208dc29b000028804e08016d302b9fc8004080011906dc4480380806899002e6c800c660a94004608002ab0096f0801e026afc01d00808ecf000454805eb4b508001a080028d00743c80600800df300dad480a2,
  0x716454002402328c012e421df0054a08000610800347030685002440536c0002080015191b2f08046abae6c001403ce8400422a5ac80064088b8d1000030800c08db58002602153c000408000ad01baa4802608339950002f8811a0e753c006a0e679000241e1a58007e080ace70015548012080e3630001988024024e4000bc10298800480848d800768b52c4005c7f3574003607b7d80010040c0800420554c4002a5fd090008a08000f1010eb4809e0800c8300f1a080100802d1f091a408440030ec001784cf35000141a86e8003c080e61b0001d0805408040f9023248801621de54003881e35401fe77141000640804601001f68800e6834140046066180002408300a100016880500398c80094080033702121080180804ed10126c0801402265800661cb7940072,
  0x5069a803ee0804e0b0043bc803c08010872696348096080094f0b92088020a64d58001204f40c005a080107b015f40801e0801093001004805803c7740072cec190000608001390b0fac808c020dd400100803571000c84802c0801f97006ecc800a08006ad0ff84080207ece8000b408026c3001748803a08016450012b4804ad12570034e01cbbc000a082e19b0000608006190f74001e146da8001a043bac00940814c5f002f34800c080095f00a6a480140806065000cbc800acce868001208001e762ce8c848e08493730003b8801c080025902a15080a80800a93c20e208002080100f186ebc80643439a40026080028302a96880040807fed001980809c0800371004d58805008013bb006ba88034080017550db408170080160f1e1d608234065c08008a75b9a4005a097850001608045490423548014080f9b90009a48012080d433000b9880340800191102db08012080013d0c7854803c,
  0x38b10048aa9c50c002cddead400660800ed100b4c880e8080bc8f004008806c080003b080014b0a16d100328afe6c002a152488002e0810fb5001314803208043eb000ba880641e56100038080020b16fe20801cc8164800263dac84003c032b04005422aa94007e080a4ed0023008028081ce190000f080080800269032c20805e08014b700150c80a20a1b20001e0801e400600800e1d00e4fc80e66fdad80120082490b00033884840824997000570800e02b3fc00340800029080003d88fc5d002608117f7003440804c0865aa30001c8811408017bf00a500807256c664009208002e300584880840204d0001c024a6800300812d550010f88092080cfd100118c80d808000c10800565035e95001e080109d274a9880221e708c0008487e8c000a08004e1027360802008674590001a080940803c4f0028f8801e0800061dd2c44807e12e34001be080927d000c34811e08003130095888158,
  0x84903000320b0c8c0028684ce4004819be64001210cb78004808025430071e8803e2772dc0006080048b059350802808004eb019bc0804a0ef1a400280800b6f04ff1480840813c0d002a2481ca2bbf400424080082305e698800c08136ab0002a080140c1918001c08000a3080018d016b01006618b64c005001e09400120800c6d2faf5082f8080017f026b8080d803fd50004a080712100e74c803a6e0028000e2ffadc00062b94e0000c0da608006a1b3cb40092080170f003190801008003fb122550802608000250854b480420237a00012d8b77c003408002f50be1ac806803d6dc00788cfaac02f808030550008dc800c08002ef0ce874801e0800185047c70803e080016f01bdfc807608003f10118c8803e0b7cedf00000480705253540072145f680018080a057003ee8804440d8f0007209a93c003c08007d302590c8012,
  0xd39188010408001fd2231f080062bf1b40018064964003478729c0002080063d00e9d8810c0cd9b0002c2dd11800a8080352d0031788120081ba4b0004d8805a0803d0300e45c80300800989014df480340910d9700003c80a8087577b00018c81d687935002a40801237001f0881a4080034700cba0808ad7196c001a0609e800840c4630009687e95c0052080077340a40080120800611099e1c80020cfab80006080113904fe0480100802e97005e2c801824bdfc006608015110020d080200801591048650801e8e03fc001c08008ad007bfc80de0582c000260989cc009a1173c0007e080041bb5c1c480d413dee40024c57b5c001e0801f8500d1f882a40914b93000030824808eb7e1000040803683eda400f6087054300005880ca0be53c01880802cb70017e480c60802e1f034f58800436a170003208ea14000404926c005a,
  0x800bf504c2fc80901beba4002c1044dc0154437ff4003e0801a870a2a3080520800dff03132c803c086604d000144805c0448840540080316d004e648016ce8dd0002608492fb00007c802a45bb9000280800fd9001a40801408018fd00719880584297c8001e237bdc0024106ac400060886a5f000078800c0e3dc0003c06c918001e080438d00162c80020804751000698813c0801b83046d70800c08005a702afd880265d79c4000a080c1ff008a4880cc0e550000260800a81006994801205a050003408052bb02d978815c08103270002d0810215276c004a93ad08003008036b90005c88012144404000a4677c0000e08001511114fc808a0239b0007c39925803c60802d0700ec0480a8412d04009008003a102217c80bc080463304a434800c0826fe90003ec80660a1fc0000670e7ac005803cbdc00501acf240046,
  0x8006830f3e7080080b6ec000340800b47a762f8801a04d47c006606b58801180800ed541cec8823c1830100024080035b18f8a880180806887020098801c080c0bb000180800c2b2978009225367c001e065108003a08029ab001a9480b60800043080015b2a7f89005a08089d1007bd4812c37265c005808030c700647480480800f4f00f0b48014080013305143c800a508020005c0801b3b00aec88076080010f1464b482c00808e7f00ad14803c01fd5c000627b9d800169ccbdc0026b44d800084bc6f0800c613a9840030080378d001e04801804ac1400760800aab032190802a12231c004e030480006608001eb00f6e481f21a4a50011008004cf012eb08042d9519c007c071b5c005008012df11d224801e08022bd0060c88232362f1c007208011050036f0801408012af005bd8800c08008e1001a90801e180ac4003a218fa0002a,
  0x800a81120dc0802a9ff8bc001e08010a30079908090a982f0007c043e48000cd34a0000360801997006564802c0d7efc001860254c006440a8ec00f26477e00018081b6a10004d080420811183000a24809c0803899005104824408007090078b483200443cc02921538b800840acf8000680fb6500030043870005a080187d02ca3480520501a80054081a165000150800208000b308001f706519500368975e000580734d0000604002c00027095e000040802225030948800806bf480034080ce7b0016208008080051102377080760984cc01c40800b29002b04804208012d100e3c880360808acb0001ac803008001bb00c4cc80d604956000300803191000e40849208016a9000f6c825e08077210064e080ce0815091000d3c800a18ee50000808001511137e08006080630501bfec801608000e501a838806e33c37c0054080005908001995a7eed000a,
  0x20ec8005ac6207c00063a94b8001e08004438cc6ac802c140a5c001caaecbc005a0805c7d005388804808022f7088758828a05b06c03d0083390d0008ac803208580310000a080164d823c001e9b41f80008080146f0014c880460800071080013702817d002c041ffc022070664400ce884f080022078d14005c0805ed900175c803a3f7cc800060c87840038985a44001e080004708001252ff6c100340800425007de88002080017f666f048024153f74005a192788007c08005030107a0800808027350008b080660803b710004b480040801e13111b34803e1b3c80004e08116f300038c80a6a9ba98002c0801039006c408112291eac0204080060d00e4e486900800b150049a4802a08001cf0259e080188d0b10000e036694002a07df0000a00803f6502bd4080020803daf0187ac8006c497f000340876a05000078800e089fd250000348036,
  0x2990405cc08009d900ab1c804655c51800080800265a4e5e88036032c14004208427490002f880d60800a3904341c8012903d380038080a7bf000188800619719400220809fb30002b8802c364af0001279d02400c608001333ad300800402b008003c0803d03055f8080f803acf000220929a2700000c800e0aa89000785cd4c0000a0801087002a84801a0802ba30425a8801e025c940078080040708004cf004ce5004c7887b4000c034884004208022db00088880560cd1ec040e086493f0001d0837208016f906f90480aeb479f0012c3a8de8005e2110d40044128b1c003c01a144003008ab3c004c205f5c000604c60800360293f40024080f89f003d2c80260a71fd9000008800c08002e3057260801c08004e10053b8800c26f250000c081595b0000a8806008005930095e8806008cd435000018802405e2900054,
  0x8026350d0834803a08002950ca410812808022211069c083060810cd3000194833608002dd8c4e18809c01dfb001f20800b2d00281c801e08025f7011890811a08008a52a349c801c080024105dc84800c0800e870034bc802008011fb001a9c800a04ca58000693b7240002080058f14b658801c027db00020080164f0075d0800408212650000a88006080058100df5c80180803e0f00ab6c8056080009d08001fd050e61000a080020b00954c805405631c00260800abd00f4e88094a9da30068a08035e70046a480c80ef75c003c081260500289c80600f8804004608036cd017d188050456a2800d601b054006c10a40c0050058e8c006a1b2f70003207ed3400060803bc305b780800a080050b0800511005cdd001208020fb0084d8801e0fa7ac00600255fc000208003d10bf24880220801537002d0c802c080251900c0d480f40800af303210c80081d39cc001e085958006c08001f30329e08172,
  0x800035192f30801e2eb3b4005a04fb00000c0800859015648805626536c00ea10094800b20300fc0084446e14001e061d40000c08022910010c8801ed007f4000608002a508002ab00e2e1003c080076d0f3d68809070bf180038967a080046105d74012e520b50000602ce9c049e04c018003c6702500004588f48002408040b700816080120c915c001a0800d4f0078f8807c08033a3042ff080024219f400040a1c70f00000c8006b61a98002a0403ec001208023f9016f80801808083ed002a9080560804a7d01afcc812a0800c73001a70801e070a4c000601fb18003808055f3002dc8801249052c0052080008b08003b3098851001e04a8bc00365f9778002409a1a000867180ac00040809a1b0004148018cc2dfc003c081f8910009cc8096080962f0005e88002029654000408013af0020ac8074,
  0x80595d00a5448378080015b00c2bc807e86d478007c187d4001be1b819402163c37b800ca099f9c009c08000a303b13c805aae8c8800182a59e8001e6fc66c001e08c6d0004e08001bb00c45c8002692ed0007c080221b08ef98800c080204d02cc4080620fcc4400109417fc009c08028bd000834802a08001a5008c708026080044302056c803408001fd00ba3c80140800a1f10dce480f0024ebc001222f8d0002808007eb015ae08062080082700532481ae080e54b000300800e0801c19001e44800c2326c4004608005fb070ec080b008090430022608016081fe130004a48152520a3001c2042f2c04aa024d78004008000e9452b98804208014e300cfcc803c2cb5fc0030ba3e04004e0800115032dc0802a080003d08000ad05e8fd000203e9c8001e90b7c4001c080038f07601480082404640078620d2c005a043e400028,
  0x8d924c024e0801f39038e908042123a7c0076081047b00024080140800a13008668802e08049b5004c8c809e080023912b180803008001c100a0a08028105270001408227b10010188012100004762171c802a083316f00019080280637e0001e0806df70003fc805c0942440030030d5401ce0805cd700107080581647c0005008002c5031ba0805852eb700014ce87d800460801e0701cb54801a0290780028c941e800444da8b0006608252e90009f4800a08036af001710801408004435974188274080157d041f4081b608076030005dc820605b858001803968802e2033ff400ac080003b0800679048c85000608000e3042a508006080ef95000114807208015f7001f80803808007cd003e90805e77547c001e08032ad001008804a0801279147dcc800a0800b030068d08084080041996d2d880081c69880016080082100d19480320805f7b0250288060080023b08002f5038019002208052450005ac8050,
  0x800209247be4820608001e703f280803a08002e30d041c806208aa1f7000038816c080f7690001508020baef90006a22e5ac000e0802f0b01e34080043776b80074081394f000830803636c3f401fe2a0ba80006080be790017ec800403c15c002406ff3c00f805c87c00ac0808b13008cc48068080161901ae0480040e6d3c0048081001b0036fc802402c40c00de030978056630263c00100800751216aec800e08001d3020e10804e87ccdc004c5f8f74002414bb3c008c08047cb000eb480040801273124fec801a40f30000ae082141f0007ac809c0850923000074813c080092f011bd4809608116dd00043880686ba728001208051710022b4804e180a88001e080011b4b0a3c811a26cd880016117714001a02ab4800041aefe0001e080317f0033e480188377bc009819283c00160805d4700d848808a103f74039c,
  0x4515c4001c083b04b0000b4800e27a270000472ecb800241731c000360845d4300045c802a089580003e1318640210080010706efb482020801e130053a080688b0f7000400813b0b0001b080120800a6300e75480e405c99400022a7e20001808000e5080028103e3b1001217c144000c08040f9003d0c8054083114007208225fd000148801c080024118b910804a084584d0000ec809a3a33c800960807063000c0c80547970f4002008212400580809deb00063c83780800f2517daa48032034a3000760811f390045b4800c080fef3001a04802c371f0c0058080015d01a58c80260804ded03ef08809a23718c002608020a10886d883647a6d90017408004a90fcf7880329ddfe400420801efd0009a0802a08a22b300008c80120800161080025701068900420801a69005a0480046a06a400420802e6f000888801a028b0400120800ac10019c080281e29700132,
  0x80a321003ce8802e610a94002a0ba8e800322f578400120801c2b004f608078080177b001bd080b41e093800307de138002a207754010ccd5e9401c8080102b03eb448306309ea0000c6ea708002006da680094091aa000800802ac500e2a0804608168ef00039c80663252a802b408006bb038c6080660801c730071a4803a481ce0000208010030013dc800a0c3c480060190a28005c778d90003c0800e6b3363f8800643112c000c080038f00422c801c0800dab0038c4801873c164003c07bb940066080a1110010f88056025d3c00b4080438d001a2c83b4024ddc000409f0840654080017f032784800659adb000740813f0700015880120fd58c003426931c000e0805b010007c08006122e54000a08013af0256e0800608001d3025224802a08002dd07614080062eb12c002004a9d40048,
  0x39e7fc00f00800c0b33c62480ea5ff5f800e4080dabd000c608134263c48014ea587e402ee080098f208200807e049a34008057fc5c000a09ea9000140e1f08002e12cfcc00c82c480c00061900f00018080ddfb0001a0801087258000200804bad0004c0804892c0500096080352d00070c801808023f3016ed480460802e1900b808802c0e5a9000120800ac124c944804e0807d9f0141d080240857c9d0001e8807e080009708000bf022dbd007608000833f438080a208020e3124b84807a36d598000a0800511008cf48024080025901d64c802a080f667000258827e0af55c0022021df8007a092877d000034801e0805d3d000fe88078080373f000da8823e080090517430c842e08002090619a080060805ebb005bb4802e08000b5742368800c080047f031da0809202242c00ae7616e0001c3591480002080c9af0095e4805844b2cc000c08005b30047dc8002,
  0x80131900269480364114080008087303d0000c8800a1f101c00443703f400282a62ac00f208003cb00d778815c060620045a0802fb30109a4805c37ddc400ae104038000614fe6c00e208005bf002aa8802c0806803000e9080420800089080011903ea1d00040823ff900006c807408049e500bb1c801888795c0100928ca4008a105a98001e2074bc00142564a4004c080fe05000234800608002dd08004c100b6d100f254ad5c0106080169300f54081460ba0a40064090d83300003c82c472909c002a0800a7b5c55308026080028d010ae48006080098500213880640800e5904daf0820c2f4628018608004b100d24c800c08591c000c0c6d640096058010002e02a98400a408024cb0fa6348046af3440000862b01000300240d000820812c71000f6c800208016e500f5c8802a0804ad501dbcc801c19e54c00a84e948c0048,
  0x4734f00008080001d16bac0807208004a94e232480fa7e37c8005001de780006027b8c00340801381000c0c801e08001d306487880ce084f1d50002a480d632c31000f808076f100032080be08079b1009dbc80c6074f880018080055d00c4088042060e34006808079ab00859c819c24c77404140800fa3012834806008001d315f1a4800e080158311e118800c36470000c0082aab500008080120803d7301516c803019124c00060802b4f00da90805a5f7cd4006c0800bf5267cd4801e0802807025cb880661a13c40078080017f00d67c801208001cd007e58803a17550c002a083c52f00018080140800f43002d98801e080033508b8ac801c08009fd0363e480020cb1a0004217b6ac009a6e4288005a080321504821c800208007274f3b5080300a4ad00010c260d0003e08054df00805c800a0803853020ee080a80805b3d0231f0801a0800067088a14807208008f945b968800a,
  0x803533000fe48006080002f415800801e08e0a4008643c0480042056d1c006608050350008488336b2763c00a636cff000eac1fe9c007405623c02320802861003ed0803c08000c7196158803608005175e33d4802c08017a500db1c804048c2ac00140801147000d54802e36fcf00050099998b00001080520802c8703681c80ea08030ef014e0880620804be9000b44803401b1bc00920801ecb019528802a1c9d0c000a08077e100198080b60834da100089c809acf47a0014612254c0090080387100cd7c826806636c00860802ab900279880eaca576c02a613b208001608a0bad00006c807e083084d00063080ba080079d08682c8012080c81d007a8880240207900090025230000808000c701e500801202905c0004300000383724c800608000bf06aa8880240808e9100cd8080300808c7b010ce0807808007eb028cb080481427a0006e08093ef000274803a,
  0x1b4800004a01deb400ba04b7280042080ce7d00085c803402dad4007e04071000c20800d8703a774822204aea8023a110f14002a16b9800046081ec430007bc80440800d21010064802207ccc800620c7984004e08019ed00bfa8800a04d16c000208004b115b3f0805e16f614006208332fb0001308084026158001c1a8530002608001f70154b4800a6fe190002a5f6424005c08029d50005a48334047ed4001ed9746000123e44d4004208003fd00bc588018470c280050080049d01a6c880d80800409006a48808e080010d08002ab083c3501da0801c8b00298884520805293004fc480361805c800121bd61c00060800b6502d0e8800a16ffd4000c080021d1b9d7480500800935035354800a084552100007880121e75540014080922f00020c806008433bd0005248022080025f0d6d28802408002f505661080060820af1000564800c,
  0x802351013888803619824400340800dab01fcd480840849f4900006c80b6054c700010080020b1001d0800808006ad00d820801e0810ae9002a148052034800055a080371b00134c804e08024df0008f0801808ac800028080d83700387080421e1104000608006d90028e080380805213002d50804e09201400460818b1d001008800e07a17c007e1b3ad000040abe58005a08010a3003aec8014063764001c08000df1123bc808403ce64015e0804efb013430804208080410098248046080051b003f00800c1bcc18005a080007108001bb0617c500a208a2e8900003080740803055001208836c067f30000408005cf05f9b8801e0427bc0122203158035e0555b4000e08161e70020508012530b04013c0802a1d03dd0480020febf000160800eed055be480120800551005820802a08000a708001d313bb9500269626c000340803ea104351881d408001f3160e9080080800a97083ba08010,
  0x801b25017e98833c039c60000e11543c007c080032b008784800203608800c051f3e8004c080359b0062d0803e08007c30085348076063018001e080038f39c7ec808c0e5ebc005a3ecc00003c080007106c9888070080001108000a7228af900c60808405000ef48356081b9b90008308012080a9df003b24800a93a1e8002602d91c0066c12e60000a08013271b22a481ac080018d08001cf00fc750034209784001808006bb2bfca4801a0800cfb0016588004080004f080017f7ef9610014082f3710008a880420895a9500006480180be26b7000004803608007130034d8801808787570000b8828c0800607ada270800608066cd001374812e0e4e18000a080042d004d04801e23ce0800f6059694036c9472740006037488001404eb60006608017bf012c44801e9f455800341c26f001bc01d3b8007a08006830bd3bc800408002331e41c48024c9b094000803544c0006,
  0x222498000c08461a500006080320801fbb0e12a48036043330000a08003f100429c803e08001eb007d008022080075500aecc802c34f39c0010aeb01c0062080887b007b80800c8d8b4800760809a750038ac805a0800d030d33c880301083a8005a0800359004e84802c0f8c9c004c0804b43002a6c8036080127d180dc8806c080038f058680800c08d85800140800f4d1b7f4080420459d400221dfe3800620802c59005e8480be2e4e9800020803c35006f748064080004f0726fc8294027bc40434a0ccc401ae6bc880013808002d7025ef08008041500000a4f78ec0012080017f01162880aab387e4005a08041bd04fac0800c360b78003608000c127893c8018080062f0045dc80720802c8701d1988010dd3c5800380801af3005278802208082c70002dc800c31ca7c0068057f340082083c8b70000a880180813b89000468800e02c6e40082,
  0xbdf2400e60804289019be0803a0a06b3900000c803c6bdc2400320800119017ab0807008000c508001611a6671000cacf8a800125d0cb4003208003fd030890802a080033707f12c806602725000360812907003b0c805414edcc00240f014c009c08003b30800607004545008292f32800320828f61000184801c04dbbc000808034f100080c803608002f500b8c080a8080e257006e9080d001b7b004280807b77008f8082340f3d780054678fd00028080457d000c6080320374b4001e0fff800010080316d01f5608068080241902117080280806571004bc0800c08016cf06f138801236e3ac00080df5d4003a8ce680005c0eb34800760bd564001a0847e8002808628df000288800608000c70221648048082022b0000e4808a3ce44800c60804c550014f4814c21d2d4013e080efad0002c885e6080092b1b4bcc80c80807a9b0005cc80520800ae70362b88048,
  0x978181000028803c18376000583c5310004203db540164082f1f100044c8084080268100cc5c81de08003730f05a080c8080051100dd908028a7df0000963698f4008a080009d075b4083f8049f100040081c5bf0001b0801a8b831c0030c784e4001c08036af001914801e074298003201bf44010886e504000408388870000fc800c0aebdc00140519dc00340419040056080004f035bb8800a08025970cad3480060801f0d000918822a69c2a40118263fac002c0802e25027964801c08092d50001a48014086fd8700010480a8080690b00455c84482e4d240182110fa8001e09d3eaf0000148012080002b2800a8c04c247ec0009e3455fc001c0802851015dec803266d348000a01e1a4001883bd4c00243811d4005006499c0030084617b00029c80160800ce30039308012080017f012b94806874df8c0148,
  0x803029005384803a05e848001e024ef4003c080ba5500018c81640825a2d00011c819e08002410257808078080486d03a67080400379500396080022d06dd1c800209b2257000020801638d2dc0032080093502da708010080013708003c7010b31005a0804e79001cd4804a01dc08009608090af005a4c801c0800067080013d0a6d350006027618002c08000c1181c60803c01b658001e0803d7502906c802a2ecf7800b84d79d8045c0244b0006c08013eb000b588074604f900066280b2c000c080035f00b2e4801c084561f00003c8002a12df00006373e5c0054088ab40078080006708002ab0b893d015402814c02042563ec000c080050b0032dc802c0801529000e848012ddf22800060dcaec0006618bf0009c080b263006b08805a08276fb0009ec801e01d9980004082b9070004e0808c0558580030086a28001c08072430037508018113d000074,
  0x8000e3011aa881a6080067f78af1c802e4c28d0001e1661dc0002048df0001e082dabb000064801c078e04002a08004198fca78800208008bf1cda4c8046089fceb00001880260802f05000604801e42adb0003a02241c005ac8fd180042080405d00084c80540800b2d0062f4801a395078009c0800239009d30805e080160700b10c80c20808da7000310804615120c000e0800a3941ba7880123c3dcc00220801675004e00802408000f155c1e8805408018df00585080d80aa82003c2774c5c004608012d10052508078080042daaa2a080aa7a62e401fc08eda3d00003c81220803df3029d10801e08004c14f487c801ed08568001c020820003e080008320b034804e026f08000c08001011427b0804006339000780840a2300018080180802cad00aad080aa080bbcf00528480247c72c4005408004cf0cde64806408001f3a70d848048031d9400a801c62c005c,
  0x804e6700a99c807c60b1b40008712acc0076137fb8000c080023b006930801a08405c0010a602cc0018080014b0800185065de500ec147674001e0800f291954788004080b2d3004b908066080123102772c800c2a090c004818e10c001a4125580022032f94001408006790ee84480429a2388045408010870909f0807201bccc0012080f4af000168806c202a7000240800137080014b0369d9005a02ff6400320a2236d00001081ae08056170061d482d611ef68000c01aeb00002383bcc0030dc88fc004618558000481ee610004e962754000608018130b9a4880200801d5d009a88802a08007cf64a6148042048970006608011050021d4800a0801e3d00de30808c080152b20fbe8802a18a714005a031210001608011151c8a8c811c021134004866b3a4001647c0d001460844fd1000034828e080a2bb00b0488148,
  0x80151f00cfa480160823c590002b8801808017cb000c788048080823f004128800808008bfcba938800a1d6754008c12899c000a0803a31001cf8819a0809c230027a4802213d82001a6b40b9c0588084883b000154806608426430000888076080051701b774800c080023314564480140b6d1c006c080013d9a8db48054d02b9c00060801181006b80804002dc0000c8080260f0012108004258ee800060800655014394805a0836e80060082308d00007880180806fe90002b8801a0842cdd00049c805e02fb6800060818c07000564801e02418000200808cab000440801c12c61800320801aab0bc26480400800905014cdc804e080016700c978816a33d53400220800b65086850800c0c8208004a28ce9400d01e2cdc007801eabc03b656a848013808aa027000038803a080317300b5bc806c1a64cc0030039f54000e08006a15dc83082221ba7540048,
  0x212f28000c092295d000030812028df70032408215cb000378838c036b90001c0613c8006607476c004201a538003801dd28001230291400d8076cf400041c3d64001e1bcb40001a080783d005aec803c080057708d0bc807e080014b0407d880e2d6491c006633787800500800883bd3628800a082cc510001ec8038274474001e080033b0384988060080e449005948803a0804d9b0047dc801208013d50121b0802a0807f4b015da4800c0800c2500528c8086080a44d008cf8800408034c90235b08060080031d015d5080780808acd0033608042080076d003294806c219024036208017d506098085b008005cb0038a080124ee9ac0014080e7e9003c5c804e0c6db8000a338f4c0032d8be4000305e17200022099882100000c80120800511009498802008002a101b218802460f350002a1ef014001e0218e0002a080044300aa54803c,
  0x80607900844482aa03e6a00044087fec1000028800a082e5fb0001a48012080013d0287a0801e063d7400240800373098b8c809e1aba60001c0731b8003e080080f0090bc808208057050004988002080016108001c901078d00120b3f80001684fb4c003808000b31e21ac80043e942400540814155002994803220a6d0003601d9a400660821fbf0010d88004a25e5000960830c8b00039c80fc080024b0463d483fe03f850001008057e5000570848808000b50d4840802a08096a700b3ec800416a49c001e0852541000048804408009850219e080885a7ef00018372ba00006080071f75a77c800e080018d0106e880166c570c00064e1380005008003a96ba9e0803c022bc8005e06927c00080cbc0d9000004802a0800a57015bc88040047538001408008330072e0800c0cc4e80072080036d004a8c818c0800e17001b94800a0812f9b000bb8806e081bb4000a,
  0xc1f8c003208000650ad82880420f19cc0064080169f054c848032080a9a30001e88018051598000c0800db72d8fc0801c08000431c4868802a080055705049c804a0800371b19aa0816c08008f910a59880ae0625bc07a00ad0a40004080bd40068086306b0000ec80162dc708005408016f9021d80800c0803551019ed880260803341003314809a0800a6308908880262969a4003a098fb8000e08006a37d68dc80160a8420001208002dd1eeba4802023f3cc00100803bd7002cc480080803f9100103480460800b8d0018c0803e080062f00850c80581d7eac002a080070908007730030c10008080006b8705908004080023303a00880080806d99000398802203213c00422980b00002205ec40052386cb800720800d8b001d04806e137de80028706f38003c7ee6a0007a08006d353a05c802a08010910463288078113fa80016080015105adec80620ce0c802e2,
  0xd58320024608000ad08001eb0342d503e83fc0240036080009502e9f88002080a1290071d4803a0800c5f0466208072030e7c003c080049d019224802a084515d0000908008080185507df20800604654c00060239c800220801c2d0384248092080013d080016108d46101304b840000920801a05012e848024080220f013114800a082e303000780804a080244d006afc802e0800b0300eb50803c0800883022a8880720800a93b35fd4801809d8cc0032037a20000a0801a6b004c44805c09967ff0000148066409018040e0808c9f00669483660805219008de0804608018e502b6748018ab30b4006e161378000408000250800047094381000c082b9a5000348800c0816bcd000450800207739c00040802ac5059e14802c5bb074001c080003d08000e503a855002a0816d33002be080308124000048080011565265080500e32f0000a08003d12224a4803c080068500222c807808013df00968480020800cf702ef708082080003b272a6c8018,
  0xc52147000004803a04f92000ea0800f2901d9dc806c059544014a03dda00084022ed8009003226802a8083247f0003288144090220012a080ddfb00693c807a083cb3f0003688264829030001c0cb4d8001e0804513044f1c800c058ac400a40b419400060801ecb0dcc908060080022303809080b2080025f0654848014ced0f4002a08145bd000190802208006ad04529480d2080c6b3007fc8802c0586d000700802e0d011df0804e0334bc05045bdf1c030c08004fd05a08480240804045000dbc80600bafb40006080003b08000e515072100320800aa900242c80181363c4002e08002ef08005b3005911002c0236f80006080944f0001f48040080d15d0002ac8092080bfd5003bd8800c1428b0004808001c90f1840802462ee68005e0800a85003c5480860801db307e19080700971d0000e080009d080034703186500180800a970057ac80400ae21c0056294d1801bc,
  0x123a600012087488500003480780838a890006648052080035b2c9bf880300806a2b00bb38802608000890232e480160800a39282150800608004a3105774801e0912780018028968005c08040310027208006080f56300259481c60674b8031e0803e57002c94819872f45c01ce54e880001e080060716475480084e774400223005d00044178c58006c0243b0001808011f501592080583cf6f000144f671800780802a9d00065880a601aafc0002080006528d72880b4080033d0604a0804003bd60000e0b968c004275a9c000a601d04c00501f264c00340800b890066cc80624e360803d808037f3008c4881440802c9f05d770802a08041f3003aac826a0800bb700dcb8807c0761d0000601bb64000c035afc000868dca4000a08018b30f27a88006025e84005602d41000180b7be000be080015b080038f00fe7d0008,
  0x7cc2400d23ae09800600474c800dc085f4f50000f0800217830c005aa816480024084866d0000d0801606561c0054055764001471bebc003a08001610103e0803004c680000c52e4f800920805ea5002804801008036610008f4805a25941000181c86c0009606bebc024004ac4c02240809cd9001b0480a0080038f08e80c804e08008510048308036080e0f9001e2480720cb46001a601e794026a080035b13b1008006b6a76c000405fb5c001894e66c016808047cb00d224803018b424000201cdc800100814dc7003588800236c9140018080df2b000134805a0860da900008080a80800e7d20b270800c080011b080039701625900f40800fad03d05080a40b255803dc038310002a08001e708001f700d105001208000e50a507880a80804223000828802a0e8d64006c2520cc01880d780c00b495090c0072,
  0x8001153041a080200800d01049c60802208007550044648036080b3030006f0804e2c8ecc000e081adef0015e88024080032b1238b0803608012bf055f2480301d8054003a080091d0044708152080368f00a81c8018020ad4004c08001610faddc801a01c3f00018897aa00022080b34500183c84d07aa6a400181e5c8c001608029f307aee08014080c6cb005e88816008003a9007ab8839e08cb861000034805e080066500990080080800ed118c77080580800a2115cb4080242c713800140801777007510803c06d5580006080f60b000104803c08000670800115026f0d0004029fac004208059800020835cad00013c807e080b1110005d8801e1621f4006615a54000960899b3f00008c801e080386f026db880040806073000510805408046e501774880140800067434c00807c0805fcf0169c880080800af1018a8883b8080f193001008800202ee44002208002a1011040807e0630fc010a0810ca9000cd08162,
  0x2fd5000660816f9f0002748052203400006e035dbc0060080da1d006f048004080d8cd0014c48032153c88001019ac580048b60988001a08017e101d74c80420800dc90040d0806a080066545b67c801e080001708001b73a458100ae533304005608000478a5ae8800c0800c610f32e080be080443b00042c80300804d0f0003fc800c03aaf40012080003b08000c10ccdf900ea1ba02c00380805d3d012bec81c208002d750938085a00801609006a40803c08022bd0d13f8803001a6980006080dd8700078480040b56d400f61b70680008081662b001f28800a0800fe901efcc8096040698003c0804c3300b5208014080d69d0010788076080102500666c80a847a6b4000c0a0d34000808092c500477480280801c550848948066243d0801160800709003b1481063000005406a40803603cef4001a08f3e000160806d0f00284480ce08003c7017a3880a0812f5804b044fd7800cc,
  0x80655f0003bc81420801279000c3080080d60a00016080201b01935c80120800cbb118b3080e0080d1770028d080be093cf7300000c806e504b08010c080100f003a20800c08020c3000ee880747e37a0004c0800e9b00bc8880327f1c84000a080029505e2f0800808001cd2e724081749ff2c8001c03bee0023631d12c009c084760f00005c803008006bb23a3dc806a08001910423a8832c0808e7f000730803a0ed21c001e0834ab90000c0810808025ab01a550804208210eb0000cc8066045ba00002582f7c001c6b853c00360800283036438805a0232a4004a08070c300a7f08024241b68003a0a3554007a04c9c0018c08096fb000398801207645c020208054fd01968080843652f80054080169300afb080200802da10005f08040038a3000aa0800449402e0c8006076bb0003011801000665d58cc0106084f2790001088380675f680084,
  0x80ca250001fc800406a974002008052c301136c804605b548000803b3d8007608006a1003f84808608003370dd1a08012075a640076388470002a15f0e400027ddec800540a323c100001080b8080f4ed0002a0801a2fc00c00cc01f4e407b4080089f0070a48038082a1e5000064800ab04708002a08031430043ec8044323f5c00a20801cc9000c38800c080258d00dab0800a080006d053db480060379b00014080650b01f888800c48d510004214999c005a08545bd000218800c080f941000dc080040800c070706c8803007cc3800600801c73090d6880420800061511434803008100730002ac80120b31f000bc083560500059880100801d41002c5880180809e47000f188038080d99f008068805a080ac39001d3c8078080d4e3001ebc81140908895000014801608020a100dda081ac0801e89004858814808019a3088e18823609bf2400040e89440084080163300648c8044,
  0x839ac000208002510088d0800a08049e10008dc803c080392f041bd480300a69d4007461b2e4000aad9d1800564a0c44021608002a5007bd0837001a6100002080a43b00a03c8028506cac006608007c9325290800c0800fb5058398813a01f64c010808000970183c48168078d6c0178080ac0900033c801a1521e0006a0802b2709b604803e080684b016db080060800e3502e8dc8004080752500129c803c0808eaf00276c802a08004d5097fb0803217bf5400223a89a8002408006790789c0800608451c002008006c50251cc800c080152500140c8058080009501a8bc80b60e1ac0063a080a3c70006e4800c08008dd2b8414802a080435703afe08056080dc85006e24805a81428000e823181000540803637026988809603210c004259f9e8001408006ad0055f0805a080a5dd00debc8018bfed5400220808c6f00ea78806e18bd64006469c8ac0014,
  0x1d850003c080416500bb38801e02a57c00bc129b7401720800d8100cd20810208e8c9900003c85a2080417b00060880e8080ecf3004ea8800e0abe9c000408003370062c4808c03dd140010a19574000e080a729000b308078080041904b760801608691c00500800c11002d2c80040cfa5c005004cf3c0060b2295c001e0800e5d0c6b5080460800577003234800e1a4ce800520a959c00082710f40022ac85100060cdaa900042c09f840078080061704368c8036084eb0f0000308098d4314000580800b5d02b3b0811005951001867492e400ca0d7c700080143ed0008219a24400fe1439b0006008031f700faf0805203f4ec00d20800065026ec881561b19d4007401fc84011808006cd00387c813808001cf023de48056080013924e5888018045c28000682c57c00180479ec0064,
  0x9dc8df00000c809c080518f037224800e0800bf5004fc080280802d9d0aac10800c0809c67000348802a0800a6705459480300804a2301bf6c80ae502ea8025808f215b000018807855a8f8002cb2ab70004008034af02c370801404b688000a08008cb002b7480740f9004005a08001b194faf8805a8868f400340800083080009703af5d002c085bebf00007482108c9dc4003a0803ebf00069082309f0bf0002814c1c0002a0347f4002408068390081cc8036080d24700148880325d8c3c001032460c00020949300028080092b01b120801810b750004a0837ad100016c805208015f706826880c208024b50b47ac81a40cab6400941af48402d60805cd10003d881c2080914f003f9c806e59ac38001808003a905357880d2084761d00014c80067b0a5800960969dc00460800985014d60802a0802f4d000834804a078a58002401ab30001e2631940022,
  0x3a5de000180800223717ed08006080015b08005db01dcf50096080031301cdb8804802dbe8005c080078b0d759080d00d49d0001e08007cd00f24c802a90f480002c0e50b800c408078ad0051608018820ef0004a0800af100ed7480525200980030080153d001c08809c289e60015e593984010811abb400a80805b4b0010cc81746477040016090b1000cc066168002a080007110b51c80120db4e0005a08011810058bc801e08073df0002708056080016f34c1bc83ac02025c00b0080187709950c805858aff4000633bcd00050080a0db000470800a0801e4915698480380800713be634c803a081bf2f0001f88068080f01f000d1880282af018001a105a4c00100a35fe700000c8042570e40004418987800100e980801520e2a3c00523b5ad000f8ad70e00064199a58023008009d957ec78808a77590c0148,
  0x402fc03020808a35002b4080220ca5fc001419aee40042080017f035c9080840b97080030a9f418002e80f5440008080017b3a3d4480060e34d00052d2f12c0048814d34001e08000ef3d0380802408013070041888020080f2ff00075880cc080da290003e080068a08cc001e2fbe58005e08029a703bf1c80c208014d50065c881243b4390007a32743c047a05fdb802640800683004a6080d046af40006008012d10d6680804e08016d3000bac805a0bc0d0001e1171ec0030081fff7000c6c803e0800dcd0b08a8800a08071db013be480141075cc0010080c3e30083948002023758001e085eacf00010480dc0800481006414802a06e2b0001a081c2890000a4801601cc50005a343d3400360d33500042080337f000924802a01e73800380803367040eb8805e0809f53001a648012238728003272ffec0082,
  0xdd3b80018025ea8000c08002a10b7c0080200805a5b000440815a04d2bc01b8640a540082080025108002f500cca90174080017f00b6d0803e0804ce700e9e4805a08004eb815c808016087f3670000cc802c087e4610000ec80223fb8c8001e0823f1d000114801408003fd00908c80280812a6300014481a0ad3b54011e08017b92907d8801a0800a7b071e1c805e080011508001670970990122081d351000304801208006d3042d708028080013908005770214210014051898006408010c90034b080d813674002de08004b100d2f481900800e3b2c5df48002762f2000060844161000104803c080092300733c8046275f10000208061090007f4802a080af5d000148808808006fb019a288012100002b080011908abdd002a080704f000a5080140800b1b0232a8804608001610198fc803e5939c000520801e950857c4800e080018506bd80805208186e5001734801e0800065052da080aa08009598fb75480700930d8100000c80240814e9d00287481920800d0189c100831e,
  0x123c28003605a5cc000a0aaad8000c33492000a8080025700ab30803e02855c005e080314b002ec8803808031db0029788024080052900cda080d20658c40030085375b00002c8154262b24003208007f701b130808834aa00015c0800d8700cbb88410119a3800580800517286c9880c20800de700159480404d7e94000e0a85a8001c214260003c52ff08005002d028000432c10001e60820c1b00030c80020800ad91a2a90802a080193313fedc802e0800095080034703a98101a40815247001ab88068082ea150001d8803001f948000a59a1ec00080801279001b94800408004810a18bc802c151e94000618e49800241116b0001e5bedac000408000ef0109d4805608002f5d3fcc0811811f2b0005057edb003600804cf3000e3080d008019450656708024080129700ae78805c0803db5000eb08162080029500f30480400c95940042,
  0x80d1b10003c08086068264007c27015c00b60806b750109f081f208243190004f480540807f19003c1c80100800cb500147c80360801181011d488024080b0fb001230803813f00002a419bf1800720c422400a4080f77900016c803402d834003c080044f03816c8012083aed100013880180e2c68004808006fd54442880787898b80096080002b080004333c1d50062194b480006080027700c794804c0800a7f0038ac80503b2c540088080017508a354806c080cc2300339c80f29d6e58001202848c00ca08129070001e0803608025ab00233480626f4f90001e471b44006a0801e070031e0806808ae50005208032ad00980480540801877003dec8042d2444002c008002e7007dc08232080079d00369c803c26d57c002a2697f0010209ff9c000e0800cbb019e70802401f298005e08020a100296480320847d4f00003880ae0838c4b00061480182405740042,
  0x8399230002d0802c0802b3d002c4880060805d55022de4804e09526ef000010803627b14c0012100001171c00080d6786024003001e174000808007bb0075bc809a1a3130001a7e03ec00580800407070bcc802012dfcc000403cb94001a084b81500037080820802e19008c64802a9d5df8007808092210042d8801409c2e000160802881000f54803008002ab0fd70480da080058f01ca2080f0080221b04a9c0845a0211bc03380867c8d00014c802401c4240046080042d004a5880440802615000ac0802e126c2400960800c83007998800e080120d120fc48024082d4d500022c802a18ce000028080042500fc30800c080038f01d148803e0801d5d003e2480300b537c006a039348003c03c5100018121d40006c08040450004388020080069d27098880e4128ea0001c087e91f000048803c79df70002a0805ddd00396c8026b0551000b80c22200030,
  0x8125150018288078411bc80004080002b06b8b0804a5cc654000c0802135001ce4801c08003d100ca2c80420babb802360d1d2c0018080010d068e24801e08067190065b08004080067902b608800608003ad16d55c800259aa88007008000350800115338dd9007e080060d00ab9c834a080032905390880480801d990010a880a20809d9f0070f483c0075f6400940800557003b64800c082e0d90005ac801a0801607055a00808e3387b400124437c0006608020e7004f4480c03b241c002c067ce4001e452e60005408b7a87000058801c080017501d100809608c582100003c8072080943f000f30800821dd20005808004cd008bb0802008047a5000a90802a08148d3000554805808005f305ff048066080010d08004c7022f21000e0803aa501a76487e00509a4004c08026cb00864c801237324800200800a670042b8801c08000b308000c517c0d100600800fa7558030800e63772c0022544ef000080885bb30000a08028,
  0x801a35002f4c8506088c545000038824086f768000a0804c4b000564801e0800a21252858801e02441400a4080019904c04c8028914a6c003c08000e35749a4801e080007f09db0080241142e80008080063d008c4880e80ba5b8013414bf70005202844c00aa08008cb004768800c0295a000100802dd300234080380800d5500b1b08004080008b08000ef08d2590002080043f0727f4802a0800aa91db5b0808e0800281080047f008ba50078080099b00270c8170021814019c0906cdb000024809e086d5a3000070801c08348c70003488012082a7f3000084807809366c010416076c01d80803f670003fc802a0800aab07c15882820800c950040a480141c796c00420803857056b588004080064905790080441e069800781858e80030906a2800300802267000f98801e08008dd011f2480061ac380002869561000a46443d8010005128801e60800095064dac801e08000431b53a0802c,
  0x4299c000608001cd030c30807e080091d06cbac801e165888003806ecf80028310f38002c121ca0001808056890015b080240816a1b000c9880a88d804800280803f5f01012880a20bab640072080397d0047a080200802011046be0806402f8c800fc0800f670068a0805c0801a4d001d68800601dfec01060806d0d00f030818c0804db1026208807aa5e5c4003c08026ad00bb6c8070087b4c037208017cb00901880e016fb88004c3854d000320800337017bac80100e4cb4004e0800061080042706819102120805c4d00f0d4807e080d6ed000f708226024bf4000e08000a713b448801e145b5c006402a36c00660834687000078804a09cedab00001c802208ebfb7000060800c069d980048080003d1cdad88032080059500365c800a08013430327008074081ad3100026880ae05fe840030189ee400940802a8900d4ac800c08013490158c480fe08008590ac6a0805e,
  0x808eeb00bd00800608105f5002a6c8014082f64002808009711ba044802c16f8ec00a008046e501a72480140db8d40010261eac002c3a936c001e1bc02800044a8e000020080010f0283c0808208013d500120c80de0800943005d0080380802a13000e5080283c324000741b4aa801680804c610009e880720528bc006a1e88b0000e080119b262a54854c0f1f94014a080022308004bd00ee19001008000e92442a8806608000ef01488c80083ae8b4006404c2fc00307117440042080406d006d208038084d78f00005080160800c25021744804235acc000540808735000228804282c17c00480801e6d001af4806e09e9a800120800b9b57a6c48040085a4fd0002f480d802b3740042080041b00b790815817c7e00070080beb5009240801e08000c503447c8110b0c884008e2e41480230080034708008dd0043e903420bf4a400900801b3109a3dc8064,
  0x233e08000808002e738d548802e08057c501959c8072080062f808998801a82ca24007c266154003808024410011fc80cc080653f000bd4803c67fa44018a0328f800080803139049e0880400a1fe80108080001f407e6880fc08001191af6d083980832c83000640819c082906500037880b00a22c77000008803c0816e9b0000d0807e0e3fa400108ee054005c080059f006014806a08037450196c88006080020b0126cc801a08002652da7a8802a08178a30000d480663a269800301da18800240432800022486a8c00126c0f4800540800e7d018c30802408024dd026e0880480805701010a28806c08068b10012c08002080224f00452c801008005a7025254807eabc1e001700817ed900074086780802273006c108046ab816c00020800515006f408090083626500016080b408000a71e86f880280802e7f0a993880122be21c0006080094f001818802a337df4000eb756f80064,
  0x8004cd0853f083009c30b0030623de8c00463c5b08006008001515c9b0880361842cc010a080060d5c69a8802a12829c00ac0800b1ba1c2d4800851163c001002febc002a2dfca800800845b7500003880643d0e60006035b320008c0800755010648803a0277ec001e0800d13283f388002102a4c004e01ce3800fa20ba6400b6116ff80022080020907f37480ea0801b050093008006080025908004eb01260d0042094350004a08006a10de9ec808486ff24007cabac8c00f610743002d0080cabb0004b0802008000f1080015b0f7c31001e080b11900771480c6080166f006bf88198d54f1801a42ae6b00024081d4290002d881a80800cf788ed388056c9b2b4002e080363b001ef080180801d99066900802408008adb53308806c1c53600104248788000a08024b500063c801a0801f5100509080c40801b31009fd8802c080059324ca10804c,
  0x80326b0004ac802a08002cf01f5e0807608013af129e948032226b700048080003d070d00806c91b238002a0cf0bc009404adb400a408013d502239c80c40d85c4007408007bb007964816e0800dc7079888805a6f980c010607615802d0080077335b0c883800348e8002808000df2109488036163134003298efe8003420a870005005ce100072086c8cf00020c800c0800d0f072d6c801c0b5bfc000c0f1af4001804080c008008001b700c554802408004c115ffbc804608003a91f9d40803c6dfff800723f324c018e080015d34c3a88018080031d00830880300b218b7000008805803112800e40800359062c4080b4080574d028b4880023dde0c001e08be837000028800c0808747007000801e08146a5001fe48016021558005a03dc44001805dc9c003e08002e3a09cb8809408000c708004a9016291000c080095f002148810e080009d2ba64c80b6,
  0x80ca090035ac80504ec08c009a080031308f100800e080eadf000134803c107bf4004608005270e5aa08018080024b5f40f0801e1d7ad400262e67d8001e1ce6ac026e0804e8500075082c408017bf025f088068113ee8043e080006bd9ced4801208173f30019b8801e4767a4000a0800503002ce8801e08000a316f9bc8024080cdbb003e7c8012080179b000de0803c03e29800500801c1312ea98800a128c94000208002dd398950807c080c317004b488032080075779c4fc8024080ef9300334c806006bf440028023e74000202568805b28bd06c000a08007d30765c080ae06b0c4006c08052c70196748006080c1db001080804808001150d2ff080b4195ac800360800a6f001a34822e08000290b4cc08062080018d08003a100a1550004080ab5b00105c8018d37904000e0806253005c18802e037bfc000e098a3c9000010801001dbb00006080166f00857480068b67580062,
  0x805ced02cb30800a0c80c4000e0800337013dc0802e08034d3007b3c809c0803001001ecc801a080020b127b68800a2806a4004404ff6400340259a40104080364d023b7c802a0800bc3b1ee18802e08002390634a4801a080002f08006c509bd29015098a87801e01bd6b8042cd465f000c423767800740211600030080008b964700800a09b790300000c8038080078d1894f4800a01f308000e0800b47002a5c80161310a0003014b740000cc364c8002608053e90004cc804c9a84d400da01aed000b4084214b0001d88088749ec80090a5bcb800c60fd764002608103c30020e0808e094764001849920c00300a18c8f00000c801a5a10c00172080076d3243b485b4082475d0000c48022080099b03a8f080080fb4a0002ad1a2440114080065b07e944807eb6fa38001c022cb00014764fd8001c01fd10001e,
  0x40308c00140801da70ace748006054cd0002808000491c8c0080a808006c5227d30800cacf4e8006e0802e5702a484809408001eb5dfb34808c080ac630001b481a205a528000e0273a4002408005ad077d44801e67374800521ecfb40038081d7a30000ac81ea082e459000390805a080152b2cb02c8002080003d083a68803a087bd01000024802a081b8330000f0806e8fb5c4028e081e031000ea8809c0802ff500aa0080e404a9f8005e01c0ec002a66c4380026197cb4001e083a200066277ba4004c0336e4006c3ef304000c01f824001808015290030e48068101f140028080080f08423480de080051702b5c080a40a4f40700000883f60e5ef40096080074f6d69a0802202f76c004e0800fa3196e00805408001a3031ab8806003487800680b31f6d00000880be1c8abc0144080e4310000fc8054080042731cb54802a0cd9c8002c,
  0x802fcf0007bc803e08065c50043e8800c09028b7000040805e0812e9f00027c800608010790c2ef8801808001331db158800608043eb0283448060080b71300111c812247105801a408090af002990824c2297a802f86ef17801be08e1540010080092300495c8002031cd8003c080177b00f2b080065b738c008808079af0002ac8006083fb8001e09234c003e080040903e95080160801c7300a23c8036089b59f000018800e1ea69c001e12bc80002408024a1008df88070080883700034880125ff694000c09b9c4001e1b62a0002a0805579000f9c800c8ba514004208010bb019f508002260c9c00060803a79027820802e082644000808002f5277a8480bec0a90800300800d8707b228804402bc90016039909003a208002e702cb1480a41cb2b40126080139d036e388018080d45f0002488010aa5bd8005a8c6184004a44bee0002e,
  0x653fc006408003fb022b6c80360801bbf0ab3c0804e080000d08004a31819ed000208265c70007a08012c06c1400de08014cb001dc080b20bb5e400140803a3106b51c8072080189d004570807e0800c8300869c84d80dcf1400e405549400204759b40004086d06900009c802c08010c10b3ffc805202faa80014082cf930000508070080468d01071080500801c090418f080f008009353cfdf0801001b150000c0800e21783d68801208001fd014e8c80320800ce5005b10803c0801931001aa8800c16ef400012080084102662c800a4024080002080a55300418c806608020fb0019188282080070906927485dc8124c400220800a21005f58802a04176c00320aeb00005201c29c0006058a10004861134000120522fc002408760c00540812f31001c2c8020d6b17c00220826f8d00013880ccc48810007407b7a8003608048cd00559c8018085244001c,
  0x80042d012e1080901fe150004808021fb0118208014088ac8001c0758400006bf9bd400240adc04002c05195c00222a7d70009c0800a970fd7e883aea981d4000e1cd2a0003add0bd40008238c3c006623a2f0004e0618dc001608035dd01b4c8801a08013433f1d8c8016080360701678880440abda00054080245f004d68808808062dd000858803208068b100877c80a00ee80c00ae026a7800480368b8001a08016eb24f5a480300802c0f02f8e48142080ce2f00384080680224f0022c083cf2f00007883ae0800b4710ac64803808407150002ec80280803a1f00584482400a9ee4004a09e1783000008805a598f24001008017d501a304802c0c9b4e70000048016080207d022fb080201a8130000cdd1ed8002ec55ddc0020034e6400240803ba70035ec80660800f1701416880540d52e0001808098dd000310801e,
  0xc6e4d4006a0816a8028a072c74004eb4f9f80030080016f0ff20880b2082893f00015c823c03596c0034080029300791480560338480070080006b0255a8800c0803a67006510801a84d41400ac080415905823c8062247d2000340800b1b04d148805a0de24c00784a0c7c00de0800c73013a2881e00289080002084510100007c806c080a283004724800c3e6f740064081a45900234c809208007d35073c8803a0815f230000e480ba3d1c7000501e3fb00024789718001c04a67000721f8dec00080397240072244108003c080fd0f0013a0850407bd880066080574d00175c804002052c005a080028308003df005e6900260801345000c2c801c0de8dc000c08f1d87000024809e080024b047180800a080042702cb8c800e436c10028808001f700b44080a80800af100181080343e2278004e0d184400180b0a240036,
  0x8062270011b08028080152b000c00800e0be55c000608005ab0033388040b6d1f800a208002cfbae2bc802a088b9db0000c080060800dff027cfc801e0806d610069d8802a080043f00b52c800c080160f0030548120251f3401560b976002d00804ab1002280801e0d6eb400260800c310014c8801828da88006a08000e309584480687b071c02021481a000840801fb50ac2d880440801d99002090807208089510011b480d0089444b00003c80d408023b100218c800c0800eef13e98c804e080296f0008b08016863bbc00560a1f18003002e28800460800eb900b934801a030808000625e82400480803857016e7480ba35361801ba08d420d00003c8020080030100b49482da080042700b1c08012080004305265c800e01fc00005a1c4f3c001e16c9300018b75ce00040080329f0096608008080078d004e70801601af4c001a080317f009e508042080b58700016c8018,
  0xe2b6c0014bde14c00041eb8a400300805fe7021d448078041094006c08a469500003c800c28a55c0050080721100349c80580902e7500003c801486ab3c001c4fa76c026c4c8cd4002e176d000042029874008c0802c5900698c801c325134017c03516402bc0800c31001e6c806e0802e6f0009a080061ab72c008808001eb49569c805c4cccc400300354440130080076d01a5748062081c427000a88802809ce45b0000188008224f4800360a327c00a62bdc7000f008034a501bd50803c08002e371356882a00800fa1129b28810e0803191073d1c80320488d8007016abf8001408051a10097f080461a81ac00260287c800fc08004c735578081720800b150923948092036808008aaf690c025807499c00520800b4707e9f08044080562f001dc88006033d94007c08038e1008f648002b0f1800018,
  0x8bf63b00008480cc080189b04ef9c806009192c00240802b3d00ec648026081810d0000b0801c080098f04cf6880120981a8300000c800c25abd400329a1bb8008201b15c006c08041150007a4801a0a986800101858f80002081ee1700104c803a080052f058c508018080002510b6008060080c1bd0030c0805408acf1300001881b8979b0800d248c16c002e0806f8f01c908801408004a90bbd00801c026bf8001e0814a1d001ddc800c1000013080004f45ee4500d408000a7080026917bf65003a080010d08002f904558900660802c81004974803e0800067080007f08635100c615a2a402404d60e4017e7f3848023004aa3800a81c3498002e076e9c00cc0800db7682764800208bb7030000a080161cb06c002a0803f67001260801256c1fc002608000532155708058085008f0000c080c0cdcbc0001e0a22c40032080013d080019102b661019e99904c001e0ecb48001c171570004e,
  0x2456c0010316c8c000e172130001614d3e400060802867001e78806c0802303017f40802c0905f8005808002d70b1a088032819944003c0804c9300885480300802ecd000ca480420807e050002788030075118001c01ad60005a05cd3c002608001bb1d52a080902a8d4000782211b001560801931116a6484ae0803ec9011118802408009a3006780804208024d70007ec804a094918003c8fddf0001e08014e717f404802e0fcf48001e08004630116dc811408009e300b2d4802a1334a0002608341510002448070080a4cb0039848006080076d138a38802c0811eed0013d080420802ce100274480040811c7100015c803808002c5475f4cc01e86a778000c0800443022c40802a08024190023e4824c0802149002abc80cc08b20cd00009480240e2c0c0016083b8450000a88012476274004408001b7080033500faad001836b68402d60807bf1000ac082d0080009504ab608082,
  0x80909b00bcd0800208b514003a080002f08000710554590002080060d00b42c807c080082901d784828202947802663c155c04b6080510d002620801e0736cc0034080673f000a7480202115ac000408006550a2f848014080004f03d2ec800a07b61800860ddd1c000aced468001e08017a5002754802a125bf8002c0801d4b087d1080280800119057ea080780800b23008910800c0801ecb07ac8880021d77e4002e0ac84800381314f8001cd6f59000060802ea3000624802c02cdf4009c4fa8c400183efbb4001c033234006c043e24000608090310024488030026028003c0806dc3016e30800c03e658003c0809ac300090080b008057010060e080ee2d447c066e852658006488a3a00008080394d000850801e082602d000c3480460804327038688801208000ad090894802008038b700167c804c080059316f9ec807e1f73100062,
  0x800773011d40801e086148d00011c80280841ef700005480d2c2fe500072080093501c56c800e082715b000fd08012081c9ab0005b4803019b54400660806c770062c0822e0800293013c6c802809c78c00020800fa708dc70809640c8ec00c6080293f029d088060024e4800cc06f70000700805f3500096081a608010e70c2cb4816608093dd00c19880300800815232ae88006295adc00f00800aed0276fc806e74c4e0001e08003a102332c8004a8d65c000608024cd0059d080542cb4e8001407ff40013c02a04803a206bd6c00b001a644006408063eb000ce4804446505c00540db6ec0048080416503d31c808a01b9f8001008013ff0021d8800e0804f870017cc802a526b58000408001c101f9b0805606983c0060080048b0038cc806408018df04d184801e0800bdd2ac600803e080051700898480580800e1d0c8064802ab95380000208002b3018b448076,
  0x3149700012281ff4009e01bbf00264080016f01b8c881800805fd5000ef880220936777000024800660883800240847d670000f0800c04e58800bc080004908a34080a801d9f0024602245c034c0801ad7051a44801a08022730006b88004080013d099450803c425b3800083327080030081af8d00048880280800b57008a48806c4c3f80001e07fdf4003207aea0005e462a2c005c0804f3f03a0b480d608014b102f64081fa0a723c00400d407c009808018a70ca634800c1d0c8c000602b478004605ee9c00240df9a4006c091aa9f000024803008001eb36f984804869e94c0140041bc400f00ebb5c01ae04e5a002ee0957d2100000c801408020ab0ab2e480060800e5d00af90805247a48c025808039bb0010a4800c0809749007dc4804808000a711f154801a0801393000e6080160a3464005a08005bf0094808020,
  0x191a7c00480803509001b748046b091d8015008001a50580f880060fd284004e0800373026640808c087e09b000038855c0800da3196cb0831415992800067e010c000608013f905ab508028080085f0f44a080300802b970108008008272950000a058ee4002c08c8a5b00004c802e0809a4f002508801211d45c003614f74800480802443012d08803811eec800162535240002946e08002e08015c1026994802a08020e301a8c88006080139300f48c80022a050800040748e000060812347003444805a080314b006720803c07fb48000e0814e8b003044804c7fd6f400020800107080011b194c510012081b1010017fc8064080025900de6c80e0d073e400ae668c9802620800a5701959c82fc08005e752db6c800c10549c00a80501ac001608020c3015b888050405698001c080b92f000180801e222d8c001e0800ab50133388030028a28000c,
  0x83efc5000278806455638000bc0801da5000fc881560b662400a697d310001a0834adb00050c800603caf00184020ef8032c0eed9000180908c0001c3d4da8002a08034450608f4807802de94002408003010052bc805a080ddbf000258801e080002f0d1394800808008710c145c801e08021e9003a40800408107d1000138801acfb164002208092ad005f408008a1ce3000160ea9cc000c0804fcf01068c804a02dc2801240800fe9009e70841c0800e2f028828805202cf64000e408f98007c08010732ea1608056080035b039034800c01d25400120803cf100d628800613a7d400b208012d13c29e881460800a6701efd48082080002f0800095097819015e08000e50800277016ce50004027a44001a080024b006c40801e9ee4e4007e089ee0700003880300800f2911714880164d74ec00306ee944004408bed400403ae024003602f6580002,
  0x800dff0d5f5c8102080169f00f07081e408002e3137148813208052eb038a0c801837a1b400261729d800280800059080024102d5290014080193101e190808a05b36c00642a2694001a56a3e0001c0807a9f0095e8802608004eb00350c800acd1ce8016235303402340ceab4005009b1d401301f203c00960816af90023d08044c71758004e08d68c0078081a5010002248084080036d079f0480661b3b980052a14aec00383a05ac001e63918800189f5738001088984800140802d1d0364c080360334c4005a0801a9300eaa081b4080fb7d00124881da01bf84028eb08ea8000e3a9fb400880807d75001224804208170710005b88032080f827002b0480ae0803f5f058528800408001f302d390806208018c7030e6c800c0804e9b00ea2c802e08027b30b0418802a087dabb00012c804e1b0a380014da71a000242cf0c80288,
  0xe5cb0003808004270044c0802a080958100bb3c804805c77c003c077e240004080069d4a1084805a3657a800c808121b70005f8837e0ced9402880a7ddc005408007c90681d4804008010c90032ac804808004e122374c80660800af300fa98802a0e0ff4001810164c001809a6a4001e13342800120251ac003c080d42f00551480500803b1b00841c802804743c00a820e94401b008000352f4144800e08199e5000340801e139684003608178250015e88016081ae990004748050084ec5900006480903e48d4009a0b485800060801fbb00de9c801e080051700bbb0801a080658f000d3480be08000ef08002c5027d810018b9dc30004407527802fa0427f4017802862c005a02e3b000e6080da7d0030d4800c2b07ec002a08179ed0002d880100801357000d98806c9db3000006080006d03471c801a0807cf700104080720808e73000b848024,
  0x56cf400260aa2d800120808153000dac802a08000e3043e508048502b4000fa0800a9f1292dc853008317750005848030080065505431c803008ebec006608017d5001ea0803008000a708003ad09cb010034d52d48006c503040002008534e3000280803628a59c003a080487900bee080c07cdd6000080803c4301c6f080dc08009d90029e880f808c8345000028801c9f92d0002a24dc2c0012080206500e2c8801a08a3ac00d208006c50ab02080040255180048096e88000c0815145000390809c08091f300385880ec08001b107be20801c780c78006205a08c007809b67b50000148066037588000c083fb570004d0804c0800043080060d046759061a08002e3111dac81000822711000f8480540964ccb00000c8008080050347638c804e08008db0476908004043bd80012080dca9006dec800e46b0880064026ee000181ee550004a0c04f9f0000048012080a897000de88004,
  0x800f6b02c5c880384b13880186053c8c0118080b0e90033cc814c08009f7138ff4801008001b70c5b14805c080673700fd0c8004080015d02c70c8018080219506495c807208008050a25108008ace4a0005a0801b7302272c836a08164f5000798808c08003471145c0805e2a3f54001808000c708001cf01599d00200801843227f0c806408027c10055bc81da080014b1e4ae8806808029650009588006081a07d001934804808072d7004e34809a080120d007ab8801e082fe550006fc803208000e9044948801808021b5000b78815a0804d1b0020f480a8080d9a50075fc8044077984000a0426a8001208003551b9b7c807a081770d00037081420a16dc035008005950076348018085e58500016c801e0246e000180800bcb020e1080820d05b400360800a7f73074080aa049a2c015408018b302c49c82041895dc0036154890004802f7c000140803cdf00260880183374480042084b6cb00007c800405f3f40024,
  0x2be038002e02fd240060960ccc00186a302c003e0801e950a41a080ae01a774002208004fd01aac080021552340022025c98003076bbb80014083057d000430802a0ecee400ee0800949001d408372d97f7c00120801a9317f0b88026178cfc003060005c000a0393d8001487d03000b46942f8000a080089f062d9c809c36f8f400184753bc00aa020488009c080004f3743e08364080bfb9000b288050080014b0fce4880700802c8106a0c880144331f0001c097f989000018800868463800180722f80006081a7a90000dc8012080597b001a488072261d84008e0800d1f0112c8838a0805b250059c480de08089b300b1d8800220b244001215fc100088080011500d8c0801e08003ad0122ac80143371e4005eb17e600032083a351000284802e0801ad71370a0800e6312f400100e9b8c007e,
  0x46f4400008172b7000c408001b7080056500baa9001a088458100005c809671159800f00801d990acb2880280806053001ed8800e01b2fc001808000d308000ef1d1405003a0360d800ae0800ab502a1ec801a08001a30696b8800c039e30002a4a869c001e0800d1300c4a080400814ae90008a080c008003473fdfe0830e080d55f00048481063249a80026080919d0001b480660309e0007c18e088005a085686100017483e4080176305f04c8008624344002a0245a800182c44d8005e082b2b3000324800c087ea67000024804208007453def00806e89777c00fca67d7400120800b8903d10880047548000032080855d000284801c01e5f400065423e8000c080032917ebc080548500f8006833ff08000408018ad02e44080bc37bce8000a0800e9b6c107480b608b13800a2080346300239c81140804efb0002e4812c089add70000dc83043eb04400aa,
  0x54141c000e0e9c38007653fcdc0152080018d0adfa8838802aa98005a08313690002ac80240801b9d005124802a080403f0046c88140030868003401f6e002360802f400b808012cd00e9f48014080156b04dc54802436ccc4000a11b6800006080e70d00042c804408005b300476c8048080a11100059c801008003e50073148036080033d016ef0806298294c001e134470001008007eb0045f080380802f83001c408022080836f00123c801e0801d71002f40806e080628d00174480220f4320007e08004550800511003aa5006008001d3009834815e080edf10008088580d9495801f208f655f00003c806e04b7a8000408001a301fb60800e1477cc008804169400422ef1d00086080283f0572cc800a7bb4300038ad5520002841db10000208042b500808c801208018df02d5c880120802a01004c6480241e613400720840cbb0000e880160435e40036,
  0x806c59000348803c020ee0034aaf1a14004617838000300800f0d00492085c639956c005a2016e0007008023270d4d008012082136b00042c80180804e1700b904802408016f700249c8024080a4ff000444804408008dd14b594801e29f3f800063c591400660800239049e80801e79660c001c0800bb9025674801a052ee80012080688700040c80760800c9d009fd880a40801f6700538080540800047043df88036081f90700016c80f005854c01360806427001f208198082616b0000f0804e0835135000054801a18cf2000301357c0000c4f0bf8004208000c116c934844a048a1001c808024bb006700807c08f268000208086d100ddcc80163d2b5800062465640054080263b000eac800c080181d06fa74804e080039703b1308038082faf7000400805402822801b003ce480018080004f03975880ae08006d904532c8034085cc17000054800603ee680012,
  0xd1c3c013c1d28e4005608005bf01286880700800065070428802a162ce4001805a1ec0002080042d013970805aa114cc000a080010d08007370131290048af1d48000808012df00f488801e0805a9d00161c803a8d6ca8005408039790003f080381e72800028c806d0002c093ce8002e080022dd9b9cc80140252440016080cde5000bb8808a02cfac004a878180004e0805ae5001784803a081415b000f3082fc11787803940b277001a40800b470802f880aa0801ab90319dc80340800ce506faa4802a7bbc88001a0fdde400245eb99400301a21cc002802625c007a1f97c80012471d6c0042080128f17a3d080060c01f1d000004804c080c4cf00012c804408005292384fc80040806467006264801408001df2ec9cc8012081423d002b7080701c13100008083af3d0001408054072a78001808006a300e978802e0800c95124b3c80ba,
  0x821770010e88b404000a01f0e0009008009050c480080080da9b0004e7d1c340252059b30014409b46801782a43f800e0997fd80004080049d01cf5080a80800f5b016260803c08002ef086178800c080006508003d104863100260b5d9c00123f48e0003c080006d02d7b88054b8e8000016080094302e7dc8006080de97001ba8800c0818d3d001530805a05affc009c4459d40072042c60039804a5f0013e08177a700035c81740800599003cec813208004a9342ec8811a08013af02c20480180802a5f000f4c800408231b50006e4802a15d3f8005429b68000145b91d80030083010f000058803a53c49c003008301e10008f48014080092b001db4802e715e60002c06b528007c0800e7d0084f0804e409fd4008439512402780d894402680a20e4006c0802b9707d3dc805a3851a00036360b4c01dc,
  0x11c768003608018e5001e0480040ce67c010808007bb02b80c80c60800a61018498805c74114000d812be3001da0817c150000a48046138090002a0800175080055d0236950024143d5400d40800a1f7c933c810c080010f080028704d2750032da2690003a0808da700333c800c0936840012080013925f86080480800107383b508020081230d001af0808852fe00017408001b7119bf882be91796400320b5f8800520800b51001ee4800e181568004008000e316ba3880bc17a980000a080006719170c8014065414007617a468024e01ef5c0036040cd000660404bc01b60803b8103eae880ac0801b83002ac08150032820004e080013d1f298482b84fc38c001a0802acd000820804608042230034bc811c1d024c005401b8ec00160800089039558801208000830df1ac8048da94540008044e540042080775f000d00807808027d104f0d08060,
  0x5760000c613941c0126081bc370011b88108268ed804aa080b8270089f480080674e4001c098651700002480020806e9f003ea88022080118d0397d4806e08061b50128988024080006d05401080300801039049b70803608004d50039a48010080229f00186c8066080002908004450e28d9002008226df0012f880a208e7840024047dc4003c311d5c002a080235303cbc0804818ab1000240800089024a188028080033b007a5880ae080221b082ecc81c237f998008037d99801003315d8026c091a200018080a9390002908058080002508000fb17ca01000c063e2800e60803c01002dec80a209930800a80b51d8002a2ab2ac0028082963b0002648008080109d019994807e0857f65000298800c108ec000403d14c000a888af70004e642abc002c080ba7d0002a4835a08a52f9000068802408009fd18d600801808009a92efb50801005f7f0000e10ed9400c6,
  0x111944002208065ff00100880420807b400503157f4003408283df0008948038146b9c00361baf9000240800241d618888066080e8db0058fc80543a9eac004e4002e8001c08000830800257063ba1000e0802443006fd480540802a890027bc8042233c4800300818abb00021880520b451c000e058298002204d784009808010c10011d4803c0822a890001b4808a01d968087008839a70000b880f6081514f000c5c8028080095f1c6cbc800621ad70001a080017f08002410acf95001e080d4ab001ae080340805a2901216880560800ae700443c800a08cdc27000018800608013af00f15c801e08017f50029d0801a080161b0040c4800a08000ef08001671c84c9002008002f5088378801c14a6900050108d30002208004191369d4801a0800fa1000ed880700800c2f00c9d8801e3bd8940024090aea3000054801419fc6400668df7c000040802a830ac398805a24e214004a09b12f100001080b8,
  0xd7fdb4000c4cabbc00480800a3d6978248006080155f000d5080140edf38001e12630400340800013213dec805408003e5155d84801a057aa80048417638000c08019ab115cc080060800503003f5c8028028c440032081240900028080a205c914004203db38010e4c64ec02220b2c8e500000883fa060534011608004fd005938801202840c000c04e9440004080169f00354c805608001b792b8c88082dcf17c000e086dc99000088806a790eb400140e27d4005e0801d1b028d10806e08565550000348010026b740012080434f00117080140fecc800a6203964003057bb5c000c080305900b844804e0800c5f0086b88008080058109a9e8807608015bb016c14812601ff8003c69d8c3c01ce9ca518000808004cd97cf88803408001f3020b2080080802af10149508096080204d1371048018110df400340829f2f00096c8038,
  0x2ca34400369953800042102e44005408c48c007e0809dc3001a688036080215f070c64804e028cf0001608000e903489c807e085fa8f000258803c33a3b0006cd62b88002a131e74002a3f37500044088233100002880160800af300221480080826f2100076c8040400d6400060800277db83a0803e0800cbb227044808a55dc50004e1f8b54001601a568003c083a2f10000f0804a080392f0038e4808871da2c01a61503200268080ddfb0001b0841603679c001c080268100318c806e08111e500161080100800b8d0245708006080061f5239bc803808019990149ec8058080485b00072c808478b4b4005c0802027009c8c801617e488000647facc002c344524003017cc2400341b9ccc005aa24b18004a080fae7000394801607e5b800440807c69000290800c400808009610f16c00580d56cc003c,
  0x30a440036c78e5800480e9208004a05923400480800c11010324816c080357d0018e4809c080755f006c0c802608003a90135088054110ef000fc05b048027403249001a008001010952f08022092aec500000c8078080787900926480024c8b4800045719b00054082abe9000828804808008ad006b2880063b9304001296ff18002c2b87f001c20f028400e8139af4003008011a106456c80081162dc003a08365f90005e8802c03bd20004e5f62ac00cc1663e40022354b280020085e4d700011880180d98b80040091d845000018805a3dcb6c001e08b29cd000018805a1e08c4008c0a3dfc005e0814059000a80802a49b6cc001e0868f4d000030801e1965840008080015d08002bd043d9d021a0806b230022b080720800c830597e480081391b402e608002bd06771082ea080181d08aa0c802808002a1016fbc8050,
  0x6000002751202c01008000831063208048103470006c7a25a800060801acf000edc80540800d2b0070a480b4080020904c35c802a1b28080176080033b02d69482ec7c8a7400840875ccd00002482847d82bc002e0802a9d019e78804e08186430000e4806229b508001c0817d2b000840803211ec6c000c18efd4000c080047f00499c8058080127102c0c48008084b7130000ac80b81b51540030080435700486c803c176f4c0008082eebb00052c801808001852136ec804c983f4c00320806bff01986881320bd8b400401501740264080023313aa2483900825fc0056080cf37000830802a01ff040070197e7402060800b291d38f0809a234174004a02fca8003c080933d00bf30802801e8a000540805ae50010c8801403085000060802afb00097c8048080011510780480aea18c48000a0d8fe400a408009d904ecd48042972ce80022,
  0x80576d00033080b00803ea101e4d0805e1baac400840d14240006340bc0005a0aee340066080cf55002f4080c68865e400480800061080020b139885000201bca000040801a2f00208880382da2e8001873a9180016080021dc1f8cc80440813f9900070c802802ca3c03e42146bc0306021120006608002ab1033bc8008559d8c0028034c8c002a0802089003de0804a0807eb9000224812608044db00034080b408001a50542d8807008000430416b8c02a08007cf00303c80740800c250fceb4801803c5e4000c08010870153948012080457f01ea1080480cdfc001a20802c690038dc805c08017bf022e2c802402b17400341bf4bc0146035ed8010831d6a8007e080094d41260480882eb6540014080031d03a054813ed9e188004c4ab8f0001a484484000a08001e70334f88014b1164001082896900010089d83b0000308008,
  0x80285d01ad0082280801127272c70808008008c30c54d0802a2af92c003001beb4002a080ac270004d88030080152902f5e880840800577003ac0800408000ad08001df1e2ad900260809a610002ec8028082b2710000548030080001f533c34800e03e0600024081f90100057880ee08000832b2b9480c80829ce100068c84140300a401248c36dc005a080804b001de880360801aad017f948050094744003c080020908005bf010bdd002a0802e390036b0804808001cd00a66082ce2fdfb4006e08191d70000c8801808000530800509072959001c01ce000066aad7a4000e0800685050cc88034024810000c09b1d80044080448f00145080940609d8001808860ad0000a880120923c40036679de80362080062f02d26c82761819d8010808f708009a080908b0001d4804808004a90098948002789aa000660805585001e5c803608000c508001011b0ce9002a0800d1f0683e480400aa7acb00000c800e0380480004,
  0x80cc6100154885a004c2d80024932e20004e080337304d31c80600b6d5400260edbc80012080675b00f94c803c0332fc005e080455500036080441cdfc800280800047080007f365f59002008009890023f880040809a7f000480802008000530800065d1f2410034cdac2800120800d01007a94802c08003df01b41c80120a85de7000008800c08590c30000e08060080b839000320805254d6bc002608112a500109080120c167c005e0800bb703c390820008003134e42708108080189b0102808190c48ae000540267a8000601bcb40054080c98900768c8024093c54014a327b8800680800a81be2a88800c080013d14714080180801223001d50804801dd80003c0bc8b8007c053f10060e080015d00aabc80100234240078042aa4004808008411207748078080031d0f8724800603f708002008017090104788054068170001c08009a9003e2880320bbd9c006a,
  0x2794e40004080364d00125480321e8de8001002cad8013a08111bf000aac806c08000ad08001c928313d000a02044808300bdc8800220a0a94006208000e908002570503c1005219fd4c002a08025ab002c288006080013d0239c4802a08245dd000228801208008e1002b5c80187073c4001a080072711dbe08048065830006ac140f40042557118004e1116e40012029ce8000804cc88002e450414004a080069d7e27388016741e7c00021bb738003408022910011a0800623cd3c00540808837003c6c805008007c309f454800404d6940084025b8400085ef57c0036080065b00afc0808e0809505000414801a0203500040180030001208006bb00df74800c0815edb000114804a0828ecb0007a0800c197a0800fa07586400800801fff01cc24802a1214c0001c1232b8001a9872fc00c40801093010af48252,
  0x8018350105d4806a02e72800480816853002c88800e08203d1000b5c80ae4adc2005b63c7bfc007808019cf064f14801e598788002a080003d080028128980d003c0800bdd00168c8044080023b1f007c802a0800a133d99a0800a2a4f5c003c0838f0f00066c800c04e324003c080305500441c808c0b17ac013c0661d400441b3fa40018046a6c00120800b033a99b8801212aab4000c05916400d608000e5114510808c446668002e080629b000f3c800c022554002a0583b000360806217012fcc8038089b18300005c8012080d033000a9084d808021e900ca20803c3983b8006c01c4d0003c06619803500959a8001608f5ae300003c80847dd56400081a04dc002a080e2d3000260800664a72c007c22062c0012100006b11e158808c080035b5bc160800a087618700012c80300804bbb00e094801a08c659b00003880d208053810017bc8060,
  0x8004270913f4805827a344003e08004a9065be88016080f0bf002e448072081c621000138806008175850000a88018082a2350000d880421daa440006080062b08008bd002b9900780801e4d00f9d880b6080146b011e3480dc0804b43014544817006c304000410cdac00180226d4000e081dc0b000160802808008e10211508038080444b000e20800c4cdf38000ab2a73c001e0e57b800260800b3f008ce480103126fc005602c9200076d92c2400ba08029a7001380828404f7c8004c03d7a000380351b000b420000073f5db881ae0822e1300012c809ecb49100034080316d029478801209585c01a00825e9b000274806c082e7c9000314800c07ef44003a0802351001bc08030080f80b0005a0803015f78001d0080214f01906080c415b448006808010f10029d8806408062650135c080440812fd7002af880300b35fff000008807c80aae00012085340700021c8020,
  0x7f78400104b58ec005c080042d511454805a083aabf0003208046080fd190003fc800c11ad2c006e0800eef00c2208010080008931f500803e60424400782356f400b409fe97300001481fe08000b508001cd0ffaf1040e28f214004208e3f47000010800408032ed04f81880540833643000060802608000611f4fb4805840f3d40006211938004e8c5e6c00240805ced000594800c0fa88400a804113c011c14a0c4001c0801ad70dc44c802a08006f1007c98804408006f7283ac08030026da0004c1308480012099df9900000c805c0805c87003adc80880808e7f000dd48018080b567006084809ccbc33400860802d4d001a4880103d61e800843de24001c4080013702855881ea080045503bd9c803290da0001d431d128001208130c1000604804608008e9117ee88014189e80001208095ad00466c804008019310019d4809c2eceb4028402d8a4003c,
  0x3776000d21c68a4008e08000ef3389a08030cd95c0001e14ced400660b45b8000608004cf2bb18c800ccbdd44002002a9ec005e080786d000f18800e080518900fd6c80280e8dc40006038820001808036110033308074295a48000a080023baa4cfc802a080181d000d20802a08391ff00039c801a080c6b3007c488046c25af4005a085ae8f0000d8801e080074fd8b6948020080013d5dd7848012080315d07034880e208000b537527c803c0a4983500000c804a32cf3800040800f47255ae0801e0800b3f00162c801208029690a5780802ab22dec000605a7e000660801bd1008a0c80c0a1711400560bc85800360c7baa100000480d04eb8bc042208064c1000b7882441000097028cb08032ba8c0c003408028df0387fc8054080049300db8480ea5ac5b800fe18995c0094080d283000294803e0800209080032b011b790006c85c04000c01eadc000c,
  0x8005f31a2b24801202ec5000a408111a30008388046087157b00009c8044ad780c008a08015491a8ea0800c08001e7008458801c080191504fa70802c080330700164880281d8218005003a2680030080016f080044f0113c9001e11f74c00640ef7cc004e9aeb2800060e616c018e035620031805cf500492080055714836c806c080085300815c80062d8f0800340800ed50030c08012080af57004f8c8036080092305c1f0800608006fb6fba3c806608001bb0354a8801e02441400303286a4001808015910010bc801e0659d000083bfec0000408002a50247688054080048101dc70805a0803565046d4c800c080052f05b7ac8050301d4400121f8e8000340800b2905935880140237d00162080970d00641c801208010f3001228802e081572d0000cc800608013ff0641a080a809b6d000a20800949009ec480c25aada8004608053950007d4814008a1d3700001c828e,
  0x8eeb00216081a0290000f480ca01fad0001e0808ca700042c803c33d89c00080800abd05c8c4802a08033a10008d8800a08007c3256c748030b76b1c00b46c234c00120509880018080bc23000df8809c08002772908b0802c05871800365c1404012408e8cdf00003c80841cb2ac03260cbef00006080629500025480b8becb3c001e4a02f801d60800515714c2c80720a06f7100000880420cefec001608047e1000618801208002dd080071f00689500b002f104009a300420002a0ef5ec0002d925c8002a0801d21002f8c802408007cf190b04801c08016bd031674805623406800280811ca70019988060196f680032080cd93003e44800a080006b079e00808a6385ec00d808f07c00ba7d8db8032c08190070000d081de08006070912e480ae02335800860db9a400b80800a130a3e0c80aa0c255800fa080368f0006e48030,
  0x8001a30800265052ca5005401b9fc03d401ea1c02ac08082250049e480460800fb33b86388002088b2c10000c4800a08001fd0145b080240cc85800022c1c14002e080460301bc78801e080035500d71c803602e80000384319f000780802a8b002960804208458ff0004b4804602c370000608022db006324802a75969000322a66440058080069d0212dc80b6380290002a0800251013444802215e568005408196390006308006080a27d000c9c80240801d7d001ca4803c08002c52565b4803002cab4006c08132f70013ec817c0800d812d42f4803008009f529e2d480045fb2cc007e30f27000183fc12000240800b3f010968802c0800b930172c0802a0c6c0f9000004833a08009a300976880200a87d80016058af4002408000fb0148d480d40b07bc007608049d30004b0803208006834c92bc80a8080207700197c80520800049031f388044095e65300001080c03933700210,
  0x81d3f5001950801e0307140050042d24003a08019a301c1a080860801a7b004f3480160dd538001a0236a4007002226c00660805f0900139880440801253002d40800c07c688002473a6e0005a0802719028d5c800c625f7c00061db44800660826fdb000c44803008024f50312ac805e0805a3b02862082060807e9100062c84540801b4f041cf483720801139008d1880301daf78000c080006505ae10802a0e37fc001a0806037022738802e08000ef02633480140d7824000608005cf0687b880184d3218001c0210f00002080c433001e948024081e74300067c808e08a10800020800029080049d0f7515001208008bf00fb8080280802b5500acb0801a1a643400660800481138fd0807c0892497000048806e080004f060cdc8022106ab800c82c8ec800060b23940018080009d08000bf1448ed00040b2a7c00440801d53008fd480e4309adc01c80800b2d0033448064,
  0x59a3900006081d89100015c80c208003fb0a3cc080ba2fff1401ea080039748eda880f208334f900067c80940809d9700b7e4812e09055e100005081200837f67000070801808191ff001de0803408f34d3000018807808681470000a88012080013308001c1039655001a4a2b5000400800c950ff3f0803297f624007e16f630019e082f1b5000964806008782c006a0ae0c00054080010108001070118f9000604dd540018080f1af0006fc807e08003cb081ae080b40299e80032095c440010209004006e08009590130d88030080c9e3000148813608026ad0009e480980800125075a6c802822e264004808000df271ee4800c08000e505e64480441672ac002a08001370ab988807c0808a4f0007b0802c0817c5d000508805a157a4400b245a1a0019211fbbc04b261d3f8006c08000c529c50080ca080024b08003c701efe5004a080f8cb000338800c04aec0001c032fb8012c0801999003ab080c0,
  0x17d084050a06c6a8029a2850cc00360800aed5f203880244d4d200008084c1870003b0801e08095f900086c80660802b310020c8800a166ddc006e08098bf008888801e87ac24002208002f5008718827208006ad03e4ac805803be2c0020080ece9000bfc801208012af114e20803402e3f80018080215b014538803608125e700036c80446b1b9c0004080051b00465c802608002f90d9e8080342f3f88005608cdd4700008c801c0a266c009608016af02617880861cf2f4006408058c100720c806208005d101487080300299b000520800bb92d920480aa138d2800d20208dc05a4738594003c0803bb7013ddc801e10663800060800e1d008a0c800c0b86bc0020097198f00001c801208601ff0001f08028080044300ff60806008194690002a0803e02461c006c09679e100002c801e0800a31012f1081ea28898400fe08c1a6300008080940806d2b0009d88084,
  0x8248b900008880ae0c3f1e90000048076080010d079a40800808017ff009410800c08026dd0065688030080062f0152c880281a7a6800b4080021d9d1880807e08022ed01e62480060800f6718b4d8802a08069010011f4800808089cf000244802202f910000608ac9b700003c8014080cdfd00017c800a8af31800b4104820006601e2ac001e321078001a080022d006b148036cdfd7800c407485000680805ba300a4e0839605c9cc004e080227500b6688040617c8800960856ad300015c80300800a85001d4c82e808008db7ced8c80182c60ac00c2080c85700299880c4080052900abc08002048904000a080476f03e058801208082df008784800e08002a5d6fb88804808005bf0a0d08801c08013df013aa0803808025430030d08066080110b3aaf5c805208015250084c08014080dd8900216880305c4d88000401ef9000180a42800002081104100035c8040080412100849c80060814f53000a50808a,
  0x802ddf0a0e4c8016094068002a080dff300024c80129d18b001500801bd701413085100800dbd11e470806803e00002aa080003508000e3088af5002608004810054a0805a16050400461367a0000208009a9165044807c90fbac001aaa90b0002a100006d0216f48030ac8d84000408048010031d480061d66b8000e080741b00070c800408096e50001bc801a0661d0001882b16000600800823035ba0801e08033a302f95c80a8081f72d0001dc803008003d100b8c4800a08004c701c7a0804a0a26bc00221e091800562b1cb400120825753000068800c10d8a000120811cc000c080f8a10003448054035f240022080010d06bda88026026d2c0004080564d0005c480120b7180006e6ea614002a08007d300b4d080a808280ab0002008012ab16fc00b408a1d8500008c820297d7f00104080f82d0010e885ce080b6d70029f4804a08006830027b88018,
  0x24a838001624c204002608000437d1b30801e0800943002b848064629cc4031e02613000487a0940003208015c1003dcc801e136fa0005805b2f0001a080a141002c3c80100800347008dcc8008098f2d700001c807008008a50060cc80540804787006d44800e08037c900096880360800fd3003d64800c1b8f2c0004080cd31002ba48074187294005a05ccc0002208006df008694802c23faf4004c04f3d400200e293c003c09c644012618b3f8029808017b301dd4880aac33db403ae0801e1301448881c2080b9ef0060048022080048b0563a08014080101f001ee880360800097093b4480f40801a110020dc801201c5c000180ec9d0004408052ab01c2e8800a080115f07e4ec80303a677c0050434734001c08001b70a482c80240cd8e400420801d7b00e010800e0808f9900b9cc803604adb800883d4b98005a082694d0003248038,
  0x51884003a076ae803560800f53004bc4802e080025f0bc34081b8100001d080008b11e631003ac8fafc0038080416b00055c80720afe68000a2236bc001e08055c900e65880021bf29c002808006cd016404803e4569c8000a080092b006c5480420228f00036080ede50001d4800608006472ef5a880740800199013a50804c080049d36445880c6080035b10a94c814608abdf700004080460ab9fc016408001510604dc805a080006703a0e8804608000bf03d3ec8044080387d05398c8006080027700c808801208701d7000044803a081180d001680807229c88c00260804751018890810c0802ce10520f88246080e5750021b480e40800061591384805408009250025d480383d83940018080032b5b054c805e0809b63004320801a241c0c0036084dba9000040802e0800c310026dc8198051f3c02d20802141000e3080a83ee640001002c220001a5e267400ba08005c9008548806c028ee0000c,
  0x818b2900167c80a6080041b1f04d0800c080062f0f0f7880024e2b3c0028083e0a70000fc800208003d7007dc0802e053f3400264e5068003408016e500267080de0820e0d0008948026098be800e4080359b00322080c44bbaa8002c080007108000d31f82010160032dc0002a08001252ab76c80420215b8002a080002f080016f90edcd002662396800cc8694b002140817ad3000dc8811408000e91bc420804a0e794c012a0800cf10cb92883a8533088000e080045505c254800a080802301291880020800f6b3592dc80180800f4d022f7c804829fbe4001c0859807000084805604ca5000280802ab905508080080800ef9002230805a2de58400060353500034046c08008a0818dcd000114802444fb14008cc3fc4c00cc090928900001c805208391f100025882ee08000e502e5cc80bc08023d503fb6c809c691b040028080074b019c8c801e08004450ee380801a155edc0048,
  0x795374004e059cc000c4181ab80014060410002e0800e1701011c805a39b700001208138430003b4814c080019108003c702ee65002a091d94d0000108010081365b0014d080ae08006bb003144805a080014b083dc084342696f8008808017e9010b7881fe0801567182cdc802c0805fbd0005bc802808111e5000144800212e1200016082cb0100008480440800679035da48012241bb8000a0ef34c003c0800d130145d4800c08003fdb651348012bf460000f2032104017208066950002588030080545f0006a880421a1edc0060080a1fb00a71c800e1ace88003c0801faf12df008004b4e3e8001808028db05086880240802f4506df80803e06f37400941372bc02301a13d400c008cf9d300001480fc06be1c002a0661f002e01f32900030080391d03f270804208007731993a480243c8f34003c08021e509324c801208006f70117788254099f800102,
  0x1193dc004808024a1000654808406a584001208001bb045510801208019790015b4800608099e5009d20803c709488003623c00402000802b2704b58c815c0800e21238e0480220800eed08ed40803c02197800ba5350ec005a0804b07014ca08078081d12b000cf081c8083f1a5000060802c080ac0900042880047ea8c000de05831400ba0822a6b0000f08062436b64006a0800829009f7880c60800851006c2480320aa748d000008804ea67174006c0615d4009627bc98002e03c7a40044080286700a7fc802e0806ebd00f318800e0802cb700da8c801c0811cf50017ac8002080a74d000e30806c11af080036087f4b900007c82a4080263f04932c8020084392b0000a4825843fdfc002a0698800040082aca3000c00801e2f352c00420806f1f0081c080540800871530f88802a080004f080008b05df0d00d424f3ac000c08005b36a518480d63378d8001e0aacdaf00000c8020,
  0x801b550050b88002372ea4001e083876d0005c8801c08020ed13e630801808000e90ec6a08002ddca4c0054080018d00fa34804808045d904d83c801608002d776c698802a053ae400f6d117f8002a662c64000c0226bc044a188448002008010f1285d8883d8080111500362880640800397974ac0800e08002770a489c80160801fff01366880502807480004063ff0008c01e41800908ccf38004206e41c005a4afea00070ca2600005a8f4c24003608000c51d1f60801430a348000a14b7940014283f6c0006080011984323080a0080024b0800515006db100e40804159000cd880b608002a508003050068ed02d4080a561002dfc8086a9e0b8007208001155dfadc800c08033070031dc816e085f4c700005081fe391b4c010292e9f0000408089ff009cd88020080281f0011988036080247d0234d480900b02cc00120802897000c58800a0800047b5dd6c806c,
  0x828b550001b880cc545a800270801fa000223c141c001208000ad24d6c880980859b250002d88010080058f062358800208005cb005ce4806c08003970d5934800c080043f00e1648066071018042c0bbc10000c0800c95007628800a09eea400120802d890340808048080026b080040900a4d100c006f5d0001808000612610c081260314dc01d608016eb009428808a08b6ec1000064808e08000b50731e88014100004f5f989080e8087a04500012080900800427077400816e099bfd300000c800e0807faf00b5d880161488cc000e2da9400018165550001e0a58b400840a427c006408129fb00102c8030d132bc02de049ce801420843565000114800e3a737800ba080035f023fa4800a0800f4f0b58c0806808021c70918b0821c08070bb00959880340773d0000e6d4e04005a08001a501660080d00800335063360803c028a58006c02427000780808e01001c20806c,
  0xf7cd4000844cf74006408372eb00005480060807f150020e8800c9f3b70007201c104030c094dcd900000c80e48c7fcc007a1a424800b43e843000300800c73003490806a0800b3f0430a4820408002c507850481320808b130051908086235444004291cb2000280807895000c30802a408024001e02e9800006080195b02499c80920278900024080083305d908802a2ccf8c00060e7988001612b9ac00c8082dbfb00017c802208302650009a882ca0e3514016ebb6788001a12898c00529c1320001a7bd474007008047a500614480863df2400018080f01d0002b0800c0802a6d004da880b408009856c6dd0803c08020c300a438801815d7d803a0080047fb451d880607ed938002c5bda70005808002ab828660809608024df001cd4804804a8ec00aa08000df3067f0809408001fd080035b034b49003658af640092,
  0x801ca305f5f880240801f750276c080140a7662500000880060dc514003408008bd5d9edc802a080106901a91080060d1f4c0012080089b510ba08188080618b0052d081da43ad1c001207ccd8001c080048bbaa680802c04e718006a20ff94003e0374a8001c081854d001fe0805a0374c400de080035b0315308062061e7c0058082fa3b000054803e08002831958c0805205cb440042080004708000c503f1f90212080325d063ea4829a0800c890083c0800a0800373004cec808a077118002a0800ad902244c802604bbf8002e0800be9565ac48036056fd0005a52f8e4001e3a68c0008c14e92801ce05917400b42f0ccc001c080010f2cb58480380d754c00223f2d180014054a70003c081aa4d000088804e08023ad003a8480fc39c7c400340800097088fec80542e2f24000698419800121770e40006731d480006,
  0x803cc702132c828e8af058000421906000249a2528000e080095fc5e37c8040a9b5f4001a5b965800780800977011bd880220802359002c94810e49e1c80066080032900ca2c80180333fc00208adb1c01f247d15803060c8b34000c0784e40010958c740018080d4930006b480060806607000258800c3e2f8000020811ccf003d3480100800eb10010a4805a0802275056838813a08000ef080010f01209501ea08027a703126080f6080708d00056480bc0810a410002ec802a0800ad9058b88807689ff6400141a1644002801e00c0006062c88005485ab5000d2177d4400c82c5dfc01ec475fcc01ec130e74011a080065b9cb9d880240800df30028f080120ee94c000a1bed180078,
]

theorem S0 : RSFrame.seg 52999663000000 52999663997414 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500111451004005555414550455554550555551554551555555555055514554555451555555455555554515515554515511555555555555455555555555554555555455515515554555555550555455555555515555455555555555451455555555555555555455555555515555515555455555555555551555555555555514555555455555555555555555555555555555555555555554515555515555555515455555555555555555551555555555555555555555555555555555554555555555551555554555555551555555455555555551551555555555551555555555555555555555554555554515555554555555555455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999662991808 0x0 D0 7637 = true := by decide +kernel

theorem F : RSFrame.finOK 52999663000000 52999664000000 52999663997414 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500111451004005555414550455554550555551554551555555555055514554555451555555455555554515515554515511555555555555455555555555554555555455515515554555555550555455555555515555455555555555451455555555555555555455555555515555515555455555555555551555555555555514555555455555555555555555555555555555555555555554515555515555555515455555555555555555551555555555555555555555555555555555554555555555551555554555555551555555455555555551551555555555551555555555555555555555554555554515555554555555555455455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999663 * 1000000 ≤ n → n < 52999664 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999663000000 52999662991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999663 <= b) (hhi : b < 52999664) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999663 52999664 RSData.cov b hb hlo hhi
