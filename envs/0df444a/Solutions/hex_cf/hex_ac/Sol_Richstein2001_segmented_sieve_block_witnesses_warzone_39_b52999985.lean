-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999985
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:23:16.339459+00:00
-- url     : https://prove2.me/submissions/6bd402b1-19b6-4e30-9480-9afe13b19a2f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999985. Every even n in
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
  0x801ea1048a508078080001f08000530afb61007401b59800180802c39002098801e080e9830047fc81981dbb7c00482660fc00340452940114a46e74003208001b70184e8812a08039410008c480183d91ac000833895c001201a7a0003605a56c00580894ca300003c8044080383500506c8072372c58002a5c8b1c002e080181d04f99880125a9b7c001e08019fd000e58809caf2390022a349c0400be080052f0ae18080c20482b404262aabd00010080014b080019902fc11000c080d085000eb8803808075910004788004036300000c0800337986e38802608014710194cc8010080148d0038dc80c801fb7c00ca0801c4f0345a880a80865e0d000048802408000b306834080300512a0000233f22400060c20b000180800ae51d7f2080600800161080034703cfa1006403aea8000c080079d178080801a01e7f400280803a270074c48006081a029000090963c,
  0x800e1d4f4694804a0422c8000a19265400540b436c005a0805363003f7883d40802c69008e90814208fd3c001808006fb24afec800c08cfac700003c80020800b47010300801c0805a7f002418802a0e47a4000c080abb9005f4c80120803d3703a66880b0080025700a408816e0801d7119cd6c8010099174006208000ad080022d03b609005a042ea40018082470300025c802410fd440006338b600064cce3280018080015b0cfe8881b00800f59605748811c07ebb0005808008ad03b4608024080095f0170288402080050b0cd7f481ac1f885c01740809ac30044ec800435fb8c00480cc81c003c249bf400028cd100000a082e62d000054806608000df1061a0802608045a3000364803a08013bb001860800c082bf690000a8802601deac0018081bb690000bc802408003a9157bec806c08006fd0214dc8096080199900bd80811e0af94400e441c1e401be0800ad90031008298,
  0xe55f000140765280024022be0000a0f19d4004208016090063488012080a3c7002c94801a140c50002a080569b0002bc803635ff500046080d6a5001a648068080046301eb84808e080042d0bbb48800c94b96000260827b5900008c8028080134f045aec805a08000e5080010d04281100140803a6d003ef8817206032403e0724b04000c08002b309934c843e31cdb00040146670006e14b2a400100800e9b2d7b8480180800dd50015848042048e40000e05d5ec004008024f502fed4805408e4faf0000548042080565f0013c880142545d00036080a0fd00016c804c080eb6300015c801a2c91e80060080032901c228802a7fe2a400120846e410000a080b409657800fa080493700164480264e8ee80022db6aa4009608000c74815188002026c5c005822c83c004408000fb0c90a480a008001af24f7d481f401b56c00be0800a933341b88036,
  0x80002fa7c79080441acc080016080015133e8d480185c94fc003c6e9bd4005462bddc00140802ecd00531480040815ac30013d4800c080015b21c324803cbb8f6c000808009f7083354800c6a2284001008000e301d6648048080009d18e9c4808a32b860003002e800002408019b5000be88024080035b03615081c4080309500927881020a3fac0016828168007809dab800781eb058024c0f6cc002947b3018001201fecc003202d590004007ba500008108b0000542050780030062558002e0801529128034803c1d31b4000248b660004e96487c001e06848801362fdc8400fe08007376545e0808e080015107970480360cc4680078bd93d801800802849011a1880208e7d980024551fe0001808ced0004201b38c034204068800ba08086ef0005b48232,
  0x2231e80002103fcc008408002930064ac80040bb0d4005002cc5c0070249b04001e080004908000e503a9f900300817c030001c88042083a69f000594802c4fe194000a08003a900466880028f4cec007c081f5b5000d2c80560800101076cf080580803cb500318080182c067000c6080044920f454810802ef14027c035fac015c02c16c030e080031d0e706880480b09bdd000008801c0800283011b208048081744f000270803c080305b014f8880080800b23657868800a0801183043fbc801426b5c4009008154b70001b48024309724005e08493510000a8809009148870000188006080a8a90005f48014081147100106c8018080021d50cbdc805a080006b080009d026b710006080316d045244801008012b90c132c808003124c009c0802e3705ebec81b60825e850003a08516081f9db000d9480d61bb0880020080005908000976eb889013e082287f0000ec810e0811d530005b0800408499130001c8801e080b69b0011dc804e,
  0x80a5e90001b0803c1b5ce8005608005fb00ab4c823e0802ce1000750801815d4a00014080017b02bb98801c08003b303570080e00801f850118c08090086822d0002208048bd1550001208049690018ac803c08055ed00eabc80a601bb88000e1ef854002a60bfa8038e08003cb080074f0059c5006e080925700064080b408031c3099548808215ed0c000e0782d8000a08005ad03f054804462e0ac00168889900012081237100036c80920801eef00621880240cbc20003008003e53a7c0080dc0c5da800025f12e4003a05d03000da02671401f2098a28008808002bd21dc68807edb94bc005a1446780036080092500afa480f04b56c400c886f4a402560825d39000ed082820c318c0030080015101cf14802076f8ac001208013c3030128800c1584d000180800397059120802e0b181c00a45b1ec4018c08098e3006b8c8196,
  0x800959614b40805a03853c001608005bf0382e080a808008dd01965080420801c4f042ffc80720800425229998801a080062398e96c8010081e67d00027c8008080024bc3d294806408000e323ac3c802008018fd000a5480040803aa905a084802403036c000e080194502ca70800608015c5000ddc804c08016c3004164803086e7c4003208d268001608001cd01a784801255e288004808b998000e0b324c009a0800eb700aea880660800dbd0048e480209b377c006a0807ded000c7880de085017f00003c8036080071300afb080f60aaab4007208e6e000b0ca8c8002c8034fb002580801aad001bc08030080014b08002dd00ae6100080800d4f10fd508072080082139d36c801608018d1117fc0801ab857cc00782caa4c00d60800eb905c130803208048ef00100c80067ca3800036081ab33000b0c80127c9370005a080a1e3000224802430a20400480800a93003cdc80d60802fdd00ed188144,
  0x6a8900030044df00002084e0f5000364801e08be1000240800d0f0109288084198ee0001c57d2a8003c08063c50002d0808a2e8e4c009c080051b002d54809008017e1000e04800608078d300238880320800eb700459480061861b8001c0806ef30007b080aa080009508005e703242d0064041574006e1ab35801606fec58035608021f500136c81483e66340080080020b02ce0c836a029f280050086258001008001c100c5588036080019103e664802608013bb000d10801e082d3cb00016c80060805077007618805e0225b4000208004a3438368802408003730260c080460800c0b75141c8008901da40052080006108000670cbe81004e08093b300066c801e08003590164588006158d5400500800e4b1df99c802ed7d2a0008c0800a8100def88028940f98002a0c38dc008c26c96c04a4080017b026da4823e08d6435000018810a0800b57957e1480be08026cb01d628805c,
  0x81925900009c803208047290004b8805a08005b347a58c80180abc8c005a080230b001240800681d6c40010080c24d008d54808608003731385c88018197ee80088252c780012089ba4008c0803ee104ed9c82c4080abc10004248220080195b000e6480f807dc3c00a008001f7167814802a080015b00aa4081d40801183012618800803c6b8005402ed20006a1830e4004813f734003c08053b900033c80029ee280002e31f9d4006201f420003c080c8f9002098809008012530806988034080025f08002e703c3610060080944f0001e0803c0802ff50047b8800e4104a4003c0b8b04000402c814003e080028303a25080be25676400ae079cc800240802221005cd0800e0800f67654f4c826a0803d7b00610080a008003f506dd4081b80a327001fc0800ceb1b9f18819809142800fc08549010000f08026a948340006085db2f0000b880247197100040,
  0x8eb0c001e083c23900052880260800955012f14802a080058100de0880040dad30006008001d308002a100a2310020080042508004d5004ed101f602e5b400d8783d2c049208001df009330839608386570007148002080000d6b3000800a0800f4702798480020856cab00012880120d5d04003c026354002a2a0958004c08001cf11a720801e080049d00839480180801a2f002dfc80140329e4002e0800f670bead0802008072cd007490800a0814d7100021c80440b21d4002a0800dab008840802a0801afb006c7480060938ce90000208024084a8ff0000f8801c0c5fa000560801c9903d5148028617ebc00d8042264002c52ffcc0006080d709000fd0811808010b10148e0805604405c01ae080332501402885760f372c012c080102b3653dc8018041a0c004e4db9f800140218e0001808021b501fc1080769d6e0c00024f2140001c08db280008080d21f005ac8805e,
  0x22fc801220800ffd00257c805e08b6a19000048838a04e03c042c08002c518483c8014080038b00bfec803a0800acf01ffe080483ce130000202111c000608001cf086ec0801209cea9f00001c8006080016f050150802e24e6f4004e080042d00637880328a3c8c008286aa50000208000bf015dc4809408002e3005874800e11b898001208335f500026c803a5c3f70002c33f39800300800bc30ad458803c08001511d1460800c0f8bb8002a04da64003609c6b11000008800c0800617005f50801806c58000be080022308eeb4807208003c70d1ee0803c0821c950009a88810082218f0001c8800201dbac0036080058f031aa8802a0805aa1000b54802a09c050000638489c002a29b670008a080bf0b0075f480420ad7343000008802408007bb3c1bd080040800e8700d878800e15e114011a08099cd000758801e080319103ae44801ca7dedc003608044290003a88012,
  0x122b5800300800b8d0ea3f8812a081bc350004bc81a008053e901739c80f6094138003419c1100012447c6c001e080005926e530802a15f77400b6080018504eef081c8080031d013d80801608001373a5e7c806c08007eb671484814c6bd5d4008a08010a5016210805a08005fb01336c801c080013908001cf09fded0024080015d0800281014ea5002608014a1012670800a031ee4000608002b31558508042091f47d000024800608000a70479a08062081779d001b6480780c4b4c07de9e6eb000142675180058786c4800184c0c08000e080232900400480040bb97400f8100010f0bb88c804008013670024fc80540a200c002a080002f135498801e412314001e08001a5145aa080200800a3d0647208010080033b0fd8c080960fc8ac006677e098000c08062ad008b5080080814543002c6080121ae5d4004602aff0007a08007b50077ec80301941ac009c08007510357c480be,
  0x8003d1a8a308810e0395dc003c0562ec002a040b600092082a74900080c806601f93000700800a13002430827e075df400de08002f90e7148821c0805e2b01dd20830c081f2d700152880280800c890087d88056080307d033d24802808005db010eb480120c025800020803d4300049c800a69f000000e096491b00002c80ba08009850950b080462b668c0018080014b1059fc801a088b800034080009552f42880f05938f80150080123101681881d602d8a40006b0dfa0001c0802a9d01b6d88080182b58003c6765b000f0080091d1f6670802208000df0242f480900803acd0116dc806055a84400380ce8c4000a08072d700151880960807183016c74817005278c00f01c7344021c31e9c40034080321504bce4802c080222b005c54807c080319900051c80025a6068001e886594003c080467b0086248040080aa590064d48036080403f0179288158,
  0x800b9901d570802825380000d2a927bc00060808411015db08450081d0f9000090814a57ac44000e139d00005e08000830a335c803208004a303862080129855bc0022080051b003498800608de96700003c806e080064975b930803c043238001c08366dd000660803e202cf4004e47f468001e0800e7514ab848108084f9030001e4801619a0d0000808036530005c0805808172030002d080800c281000460e052c01d6080db1d000638800608005d100c524810208262c90006f880420802c4100e134803608012291a1908801c080004308000d304db21003007c14000c208000b501581481380bc774049608005291538a080145c7748005a01ed1c00240800ce53ccca4809a08003731fee288018080011b0492d8802608042b50009c4800a2441b8000c080160901422080260801cc90135ec8046080446f006d38803c0801147005eb0803e0806fbb012164801e08005ad013fa88016086c19d00006c8012,
  0x48d6400220d9cf800060801e010bac0c805c0ccbd01000004804c080b07d0009e48048c21ce400140800c251b448c801c048c6c0006080aefd0004e0806229a3bc004c0800161023b74801e08090170010988156c4fcd4038408147410000b480023071f0000c0801b8305d00880360804a5d00739c8046081b37f001500803603659400c8088945300011c802a080483d015970804e0c6ff4001c144ccc00ea037f38000801a588009c039640013c50b1e801040946400108080082932d910803c09acd8001802216800c43c8400001e0800c95001a4c803e2835e800ee01cd340038080037101535c800a259878004e080394d000444801205b3380048099e8800c808054d10024e88184080247d0af500809801bf1000281471800056082d74b0000a4801608001b1008e088012080e7c5006ef4800c0591b4000e,
  0x237300012d17fe4000c2cdabc00480800d87279e4c818868950400dc080085f087534800e05bc60005408a695100009880820805e07004584804208007ed004ef080b02f0bd0007c094968005c0803bb90028a08078500d70002808033ad0010e0802a031e6c006e063130000a0800851af16f4801a02d638005e081ff390011ac81680807f430037a4835a08008e1027ee8800808048b90464988046080118131c41c80b608062270053208048081489f0003d0804208031a900095c80520849f49000168805c1d9f9003460800089046e9c8018437d9c0008080097701a9448052080043f006c00814086108001f8bd4010002808001336cb640800c6140b800020815b40046061fc8003e05a47c00180800a7b001cdc80a202ded800780800d21212e888022865374021808006f10306ec80b845d1040012204210003c7a4588009e,
  0x1bea00020cbc320000c84ad68001679340400300807f330008648060080a129000a5c8014080c6a900056c8036055d18017a11c45c0084080436900063480e80800d1f00752482c01e53bc01240806ebf0006cc81da08006650f25208036080008b01dab48020080a6d5005adc80ac1bb4b4000808005a7006bbc80ac0212040042081a995001e30801e080035f0800463009e4d002054455c00040806b9300171c809c08002235d375c80f04548cc0048081c2890001ec8038080008908001a504bb3d000a08001615bc8c0802c08006ad669218801e08552c001e0800e5d04cb1080102f7bd000500801ebb05a310802438879801aa0800edb40732480b408021af028d8483f60811c71003ec080a808003d129a2f081aa0802ba3002764807c08000a783219480c00800dc91e630c801a086117700019080220803e1d02d414805407cc440050081adef0005d4808808001f7080064d0110c500120825d35000db08014154af8001c,
  0x82652b0003ac80900809539001b5c800a022c0800e4b2e9300092087bf9b00009481123a5078024e0c373c00120800d13283f4880120801229022034801608055b700ceb880143bbeb0002a0800959845914807e080972b0004a0804008003e501d0a0800c080f13d00091880d208013ed009fb4800825a77c0006062c1800f008002a5031e38800608026150047fc80fa0811e9300010880a4083a1d70000e0813002d540004203ea0c000e0804f6d0036e0816608000250eb53c8072080092f0637b080183eed400020243100008e30cd7400080800e1d005b7c80300801675004174804c0800a6700b99481280800607a0030c81c20801ead013c1881c60803d2d000abc80cc086174500005480aa029ad0000c08046010305488046080015b08002cf06e3ad0002042a48000a061a04003e26264801842d2730021e085c525000034803a1240e0001426cfa800240339100028,
  0x80048103e46c818808003fd71cbf480cc0b846c04387bc274003a1db788001e0dcc2c00a8100000b3f67a48062080206301df68800c08009fd00e9c0802a0801b550028ac800c084655900029c8090094934006a08001fd9929a08012875d3c003808081df004b448088114a140012b77038000655494c00241efccc00300800125044b2c80662add2801fa06becc001608305470003d8806c05da2000b60269ec0376096588010a0808b5d0027a480a801cd5c001c080a9bb0013ec8048080112d25a99480380a1ffc00645d7c74000608002bd363798800e080e2d90008548018080025f008c84800a7b6618001a080949700038c802401c5ec000a080044f02a4988038394a1800fa080049d0829ec8278083bbf10001dc802a081dc6f00134080dc08003ad01e5b8800610674c001e08006b9abc840805a18c57c0008082465f00007c8048,
  0xeff3400360807dad00024080240801b3b016188801e1e20f4003c8cf1fc0432116fa0002c08000670389d8804637c854007a04b878004202c7f4008a02d350015601f07c0046080009721d7e880624d90d4032208003d7046230800e080099b058d8c80120800c0b01c970800a08030d1048204805a08001eb03ceb8802a2d2514003208070ed0004d080280d91a0002c08010a5537b388004034140001e0804c7f006d8c800608089d1003708801a028aec000472546c006660ced005f00568100052081a3bd000aa480b60821c8500040080040800d2b291708801a0856f110000348046921b58001428be900028057240001208041b700260480080805d1300071c8046080001108000df113a0100140802c350403a8803c080042d0460a0801806ba1000960801999000cc48078080188f018afc806cbd7394004c0f5fac007408065fb007eac8004,
  0x80048b006494800402c4e4005608019fd0067d0800609ee640072cbb160002208025bd024b4c805c080a10f00019c802e6faba800ae15906c004e06a3500006080358d009714802a714b70000c10a508000608052db000c9c81084f32cc002603b330003a0800823002574806e0800071080019901fc6100a60800905c8a7ec82d608011fb0b0568821c08002cf0bb17080e6082604b0002e481664a9928000c08005510936c08054080df850032b8804a08008e1001ce4801609c108008c08000130d28c080c608042cb009244803638b948000608000df00ff4480a008038570009cc802069d62400041b50f40038080b40b00049c800a080004f062610802c05e658001808030df000ab880d60a137c00b0080235100abbc80060625d001cc5fe368001e08381a7000084800864c294023802cc04004e0800eb92b0e6080025b7714006c0841a170000bc804c,
  0x8001bb99c678801a1104ec0046080443b003e88802408003a10042908032080060d407fcc80d2080048b064258802a081f51100040c8088088b74b000024809c235e54000606bee0004408610b500006880ea0216d405aa08f3edd0000308024add25800560a134400640977c400381314740186127c58004608a367500003c800c080006d08000950c6e7d00120801df90008708078080017f0b5e00806e0229ac0016081a1650003a8803e0bc99c00120d2b9800300800af302bef8809a080036d1c47e4809e349318004c08000fb0290d080180800359028a40800208052c302d854800a0800335a56d68808c08010730022308022080f11500075c802c27274c007003bd3c001e6e83f8006008003371ff6f8808670fc6c00280231e400621038680094374d30028a76640c04aa0689a800d8a7e928003009a59801180805bd50065888032,
  0x8036e303f3a8802ada8f5c010a0969b0003408001750148c8802008058c1000cc8801c08492e5000330800808002e70258a0802808005ad0402908008c86c0000cc0671480094080390100bf4081dad00a94033c08306e90003248336080011b022668805408001070800727010801003c0800c73001488805008406390000b8803401ba80005c0e0ae800583a10880012446d9c002002e6e4000c18d5ac000c0800e0908173c8012061ae0008403350800400802273002a48802c080008b0800241021581002a08005030719cc8004082b1710000cc80020b752000c61e298c00480e9ffc0288a8993402c8080002f080003da2b8a50014082792b00035c80300800139080018508f525009608189ef0001f0803c032fa800d648bd0c01ca550988000408002e73ebf5080747a1e0800040800025080020b077701001808186790022508020084c1000044d5cc8000808022390108988010,
  0x80002f08002d7060d0904ca0e6e9400d0165654001e080062b00ea48800c0818b350007b0801e08012c10315cc801a0803daf001540811208002b3395e748038082f179000064802a02d4e8002a0800de708786c800403fdec008608003f115fad08006081f7db00031c80100805e210130148014267194004208003976d5628803608004696c6044802e080049d00a5f080480827f310006c080328f31a4006609f370001808057d1001de08004080055d40fcc8800c0802861029ac080380808893000af0809066ad30001e93712c02d00218e4065849e48c002c23659c006cc1acb40030080004f080038f04a6ed0004cfefc400320812d2d0038a88030739808009a0291fc00060868080030080017b01300880140812e0b000580803c0468f8000a08b9ebb000024801808322810001bc806008092bf000a5c803e4d37f80034080d11700012080120739ec006608001330f8790803c,
  0x810751003ef8804e0926a4002e0803eff0151208056b1065c001201f690028e0801b47032bdc8046080048b006918800231e7fc00820839e6900006080f60800a993669248014048224004803743c002808126ef0018cc80420803229001ae8806608022390012fc800c41c154001a03f3100096080015d08002cf01109d007064c1ac004e1d0388002a0b03c4005c049564009c6274b40046180c480042080b6570020f4803080b47c00785caeac00380874d6d00005c873c079824004a0800a9f0022b88072080ada500475c80061662b8003a2fbefc00141a008c00e4080097700dbec802208016f70068d0801a5f72ec005a04931800040800133c4c140801e080522700a0bc807e08002ef098d78800c07be1000505a9cd0001211ff440022080002908000530e2cf900ea121c44003c01bfb400420803d190003a88270,
  0x80161500282880ea0808819001114802408002cfa5b0548066221980025e2d29b40688080eab30003fc808c0801e4f112894801808329ed00046c803c0800b473ca04c804c07fecc003c1b231c0018365bbc001437c7fc00182783fc00460536d0002044eb7000360802bf902773c804608008e93300a88018126108003c08002ef01b930800c080315d0009d8801e08002e3053d54800c04ad54001a09c16bd00001080220804b250072fc803e080102b077e30803a08832c700009c80300802ff901728c812e01bca0009c0ae238017e0800f7f0014dc80fe0803cf101891080401efb70002a3667440026080007f0800167300131002e080004f06294c81f8067bfc0162080001d1a4c008050054ee002640b9e48003a0800b110cbd0c803c6c6dd400083eb304001205592800ae0b9aa4000a08007b5003168800c08005d105af90806e080831b000394807e,
  0xa21080006026c94000608002770277e080481b399000205a853000e4082fc9b000268802e081653d000d4481260803f3d02a960809808061f1000a30801801e880006608009a900b14480640800f170010a482820509e8004208051a3000774803808036af0050ec806a08098dd00ae6081da081e6fd00027c816408079a3005dd4810638c1780024080017b09537080d40809373004bc8801208125d1000434800c0626ec001e08011ab0416908030047a1000240744380004541980000e0926e6f00004480ba0801393170050800a080332b017bbc80180800be1001b848012080634100c738808001e42803ac83b4d00392083333500010c811409acef900001c80100247740012080139d000ea08030080092f226140803605d0e400120cecd0003c03b0b8003028d868001e0800083041fdc8032080464300183880660c6737b00000480c608005770047e0801c080046900f6488020,
  0x87152d00010c80220802a7305911880203e66c800429dbcdc00a80467b4004c080c437000264806ca145ac008408003a901cfbc814a080d069007578810a08052ff00166c842c24ffec002208014a11a53f88074080550d0075b08070080017505d1b0802c0853fbd00008880f6037a3c00a8080402b00fac4803419e36c003c08000b5aaa30c801e0e010000bc08173d500068880460805a11024c3c80180810bb3000444801a08000e30b9128800c0811f51001b80801617589c005c8df31c002406c8a400a20695b0003a79aff4002a024fa8003cb3d8d0015c080eb07005b68804e08021b50092dc808c070f24032e85615800d297950c006c080026906a914805a555bb80020104188003c08034190018a080940800be905c508802662506400061f86e0004e08009f7008e8482d00e51cc0156081178b001bb88036043d5c000a,
  0x800b47072a44802405eb5400d80801b47019974800808010bb00382480f60802e970a65b0850e04785c017c08086a50045d4808810749c003208030fb000ad8802e01e3fc001807ac1c008c980d7400460801b9101d0b88012080115f00e01c80060802cb303466880060dc95c003803bbb40022436f080078194238002c0802275063f808048080580d00127080f008005d103c5f0805a55ec2c001c0802f51000abc801e1826280066d70c1c0018bdc15c0006080a1ed0001e080da0800295008eac816c080800f008ea480da08524510000a0818608fdf402700800e7122870c802e082c933000078801e0c8c1c001e0800043320820802a0808ad700075c8008058f84003c01efdc003a08003550aba5080b40806493025ed8800c080280d0645f080620820f8900013c806641398000280800409058a70801e08007c90462e4803e081af69000d1880ac080122300c720804a,
  0xd81e00001a088a15d00008c802a898e980012080204701a2ac802807829400660959e41000018801a081a05f0000a480340800a31001f2c80120548e8006851d16800109b2458004a7aaff4006c04ebec0064083eb6d0004ec801808006d900f93c800675a0f800a2597a5c0026aea358005214bf14001a2a6830017e080050bb3919c804a1c4f60006aa5344403380803ab701db248522080033700788880042fa3900002083ad0300013c802e02c3d0001808009f502ac00803c08017f300b268801226dbc4006e080f977002858801e046054004606954000560d678c007808f4b6500004c800a080009d048630819e0801541000ad48012117ab000080802ff9004ca0804808001a519b1d0807601af4c000e080025900f838800a08026d504bfcc801a08002570108408160b74800002608006170fe53c80060275180022,
  0x8005290d8c70808408037f700522880fc075d90010808023c901e940816e0cde9400760a5b280050075478003008012b30787588016272124001a0833f6b00059880340800b65047c70806c0767880006080f6eb00669c80ce1fe9b000120800d8700500c800a08001cd07240880020800a85003ee4800440ae7401320dd928006eb9daac016c1ff3d4031e080f3af000888801e0822d6900008480e4081b94700102c800e25f2b800061877d4002208018d70e8db88024080121d16422080e61feb5400460818595000e8880a2080b7d30079d4801e03d3c800122d5ba40062084e60000c0800727009b78800c080085d4d89d080100800d0f0169b08138271aa001b25140340054080250101e2ec80360af1b4b0000088024080009d0174e08082080585500090c806e080263b001dc0800a080118d08c09480320371380010080009702287883b05d85d802a4,
  0x4e4368001e080f3c100270c804a32e468075410605001bc08017ff03fb28800e400d2c000a0954a800028c7d340010b3f9ac000e0801fe70013e880065e642400341c164c00120800287251430800e0d30fc00180807e050082fc80341159a4000e07ab40001c0806b75002d188024080c2e3003240801808b5a330000308008080023b185d80803c288cc801a8080066500592880da0926cc0030083f38500006480fc08d219900007c80a2079078024c2940100214080023b01b43880121299fc000208003df140a80805a025804000a0804289004ea88030026e38003c0800ed50091e080380de8300028021f6000360800c732cb5e4800601d1d8008c05ec7000420e1be4008808107ef0002948134021d3c0040080f4750040d4800604a1a8006608001cf0198848002086a35d000098825e080d1bd000c048156,
  0x23b68002633f6f400060841543000080809a7dc664003ecd7cb0005204434c004e058110029c0800745002488825e0f805400ae080052f0043c080100805f570132608008080aba70001f0809608000d30352e4815c2201b40064080107b01b33c802008f414002a1fc370005808067370058e080d8080ac2700213081d0083a46f0004308030080048b0118f080160803f91013af480020800083080013d04b1c100280800c5f021030803608008f50122ac806608006cd09b1188062027db400e8080007f9ff114803608000c1a4c8f8804e080202d009e64804e04b780020c0f116801a240037401a40802bbd001c1480240818b570005ac801ea203a80002080fccd00017c807812b7a4001208000f10b4940803602c644001608051c102590880b008026d5068ee880040800dc905a2408008082c09300095080660a6d2c005e78ff18010ac99344004008005b33978fc8006,
  0x26fdc0001e234474001a08055b103187083d01ee1f00126080020b080024b05bb9d00324a8d800064080042508004e1003ee900540800443d7d3f080180801c7300bca0801a06227c00060816add000e20803a01bcfc000808025d900600480769f50d00014bf43580022080009702baf480020839c000c491da480050080ca69008ae880a00813b890001688032084d41700008c80120245b000220803d0300755480e61b26c000dc0800a3900cf188200083d93f00060881ea14694c003c055d64000821b17400a0109af400080800185080028103640d00480f019c03b2080006b080017f3012a90050021fb8003408016c300d3e0800c08001c95dac3880500808fb900e578800a02ce2c002023200c002e082b2b3000078806e6fc76400120831edf0005688066095db6b00001480e40cba2c030405d96c018803cbd4000a08117ef0032e8800602f52c002a,
  0x80233500106c80243d0624001008000c1016d7c80360804879003f00809c0800455004668801e0805c0902150480241a4ce40032064be0001608001e70b7b0480840803afd01e68480783541ec02e208005658052a881d4080013919fd70804a0818569000194809a6134b800420803e77002e1480440838b1900016c80647dc8bc00a20868cd700009080180809bcb0009c08020080007103f20080900802a73001b2080548ed218002a0802851025b348028085ecb500012c8014081e14300026c808e080092b0104108062080033d02a40481d84bc87c0122084dced0000b880d8040b380088080460300088880a408019c7002930807808032cf04cfa081800800ce50039e0805a0802a83002ca481c2080013d00ba888190084bbd5000048801a593d34002e080a6f70001f8804208076f1000744801eb23518005a0801fe717b59c801802ff7c00964137d800141b6740001e0803bd700407c800608084af000a78801c,
  0x26626800020807dfb00d60c802a1482e000d608000e305988c8432080156701d9d0804866ff000218080001f08003010789b1400a080132700594c802008187c9001c6c804e0343a000460800049080008b54621d0002601010004298fa740060080042708b034810c0295ec00b606f6e8004c08014b70039308032080f67900026c803c08008cb04f18c80480826ffb000c7c8006299f68000a09b11db00000c800e08001a30ba4a880fa08c369700002480440818b93000ab4817a10a27800160ba05400d224b14800ea03efc400420807d63000ff080980ec78000a62e6dc40236708f88000a081b163001a9480e008382db0002848048080065b3f31e4800a080011908001fd013dd100cc180001361ce7880ec08016eb0132e0809608002650154b4824c182c8c005a0817a4f00068880040873a7b0000608024081ad71000408801409b4253000010802e15af8c006e08018a700356880a808021a1086f68814a,
  0x22d3d8000440a6d0002602240c000c0800139023b34800a080125309c7f88060c1b4f8009804b1b80004081d07b0006c0803c1bd368003c0800b035e0b3080180800a9701b5a0801808009550794d08032058574000a057b580014080144d0015b08016300000374472480300316ec002424addc004a0800623004018809c0e1430009a080eed500033c81f45928f4001c08002830a50b4801e0800df300762080721758e4002409827400020817581000530801608016d3000d44833004e174031a073d3000fa154134001408006d315d5048006082cd1d0002f8800a08084ef0015cc809808018b918055c805a080015159a0d0807e5a0b3c0046036468001a08169b10000c48046080741b002fe8802c080033b065dd08018bbedc000160838bc7000324802408005ab011f1c801808032b3016704803c04035c00621a4ee001b4080230b01282880c0,
  0x2711b8000208005d104810480e8080146b0f54e48014084b11900003480d0096b4c01040800b5d0415e48034857f9400249901ec002a080000d1ce00080440803aa50595d8812408e5f6d00003084a608067cd0029bc80a20b6ae000760ac3740084080021d08003cb00d1950018083f96d00045c800e0800acf06fda0804e13c1bc0022793c800006080402b00317480aa2fd460003008000df01c6c0800c080fe75001f18801603ad1c002629509000461d09ac00442d88c40022080023b7207c8803808013d9000c6880460800be10f924c80d4082a65300053c8012080b8c7000c108006080a4ed0001c4803c1d93d4007cd00c5c003e03c2f8001608006df0a1a3c80560802113059bc081720800cb900bebc838008002f900574c834e08044a500514081f8081ec43000130801c08011e7001188800808019991a3fd8800c08058550073708046080914500081c8014124ccc003a08050fb0015188008,
  0x80007105c40080300800e6b005820804801a01000481fea800012027d5c003e08026270156a080720805f27000bb48046080c5770001508020120c5000f0071a7005c208002570c531c80181d3ff40042d91da80044080058f019130813810000c599c9e080a808000a7035950803a080148d001464801808007db03498c8038117d1c00660800683011110804629e704001204b3c00068080385f028030803a080052918fe4c802401e4bc003808469a90004cc80240292ac008a08007131071c8800a0844ccf00005480742a8a04001e0812083003fd081cc08018711759688054a081500014493b2801aa0806d2b000ac484ea0801e8f0229e08048035970000888bc80001019cc200002080025f1eac9480220800137018e2880080801faf0c9f988046075b1c003815c95c00fc08003f507f2ec805e08000c5064458804e453eac00621ed1d80028,
  0x18a218000e08a99690000348036080016f080075100c591003408001c108002cf01b46900360ce5d4001208015f72ae9b8802603d39c0082080188f000bb8808c0800199032d70800c08002590213588034082be190001b0804208005db3b865c80b40a3d7c02a05886b400980805539000e0c850a08066f50090208036100007f2cc9cc805e120e2800740274d0001008c673100003080361d3e1400180809ef50005c48102244050000c0812f5b000ee880500800d210843b88030033298000a0263f40014080052700bb1c8036a6e7f0001e0bb69c000a08003e500d140801a0801b6504c1e48058082249b000234800203a138020a0800eb9004b2c8118080340101052480d295901000bc08c5e9300002880460ecd240302080026b008bd880480802429003088810c0b874000120296dc003261aa2801c6081ad050000cc80500802a25015074801c080006b04d81480080bed6c0022,
  0x1dcd400be0390480024080045d0096f080a472e3a8000608010e700544c803c5f369c000c0802273004004806a0815db100028880b00b3753d000008812c068e60025c0d4fe800181947a800965a34a40060378eac006001b8f4001a03d0b8003401d4300008080025f033c20803a0801b9d0112d480320807019001e68802208017b900b9348044080116901232c844e08005030056a0804808000a33f7fb080da0ba58c00660801feb004210809ab05efc002c0800551007d84800a0672900024080c8dd001038805c0280f00018dd5e8000540a5058009a0760bc001208010b137fc80800c02b2a80012a87f8c00de0800b3f0115988042080037100b13c803808004c70cd9cc80248ac42401740803e1100077c8166144b2800bc099ae6d00002083ac01d688012258444c00dc4600bc000601cec00024,
  0x800e9b393668802a0800c7700127c803a084ebdb0000f080d2082012300012c804a0803b7b00ca28804e1262bc001c71181c023c0800337af44c4812023628402ac05cb5401440802635005eb4802e9f987000f60fbb44001408639310001cc80700936cc01040800c950cb314812c5f48cc00702392bc000e080571f0024a0803c2615780010080008308000c57085590012080d873000c84802a05c790000802db800010046560003608002e700621c800c081ee1b000d8c803c1ada14004e08078a10003188380504f98005e2d3114002021038c00040800065108fb4800612208800323c6bb40036036ff8008e0484a4005a0afde8001208002930800373010b9d003c080046900a704802a080222b06d4e8800c0801ddb0f26d0802483ee18005a0804111001aac80f208016e10bf95080fc0a3f8800fa0800377005c34801e0b5ff8007a,
  0x306234004a08008332971b881de08000bf04b0b48186081e1210005a08054a307e80452080417b01b454800c080252702f7648046080006b1c75b0806208020ff0817048036041fc0006a08001330323ac808a08211570003788002080003b080006104444500160800191080059900c2e9006213cacc0102ce2120001608000b3080031307e6e5000208010a50961d0802808000250e09a0801e0c69b4002a125a30003206670400180800af10c2ad480220ce208002008002e3012aa88018599ab8002808a9c3300001880380b672800300819afb0001e880fc1111f006d0094710000e081b5290000ec80240802fd100449c805405eeec00a00817789000a5c8006314ad8002a06f1440078395184003008168d10001bc8132080074b04c35080360acfd400740b0e6c00040801ecb0b09f4800e0d15e8000c0d4ce0008801aa90000c0804c2d002208807e3dca7c0002,
  0x801a2f0018108154080096b00a578800c0e1f9000260800185067c3c80460f868800020800c83722b84803a08131c50023a080900800fa3001740808a083bfb10000cc823c2637f400783bfabc00188d3a6c007008000ad080011b355ee50200081ad190009f481840801349000ce480a4026fec0042080004f041aa0804ea63a5c001e0802b3d00135880221be8bc00480800de5064a94801208157d300129080140c53180016281f34003c088c86700005480540800c953316bc81800803fbf00093c80b0080529d000b0c802a080153d2b99b880540800d4f57ee40801e080011b08006fd0161e5018c08001c100dcdc83847d747c0058080cabb0006e480540800d0300564c80661b48c000500c71e00028080328d0066f0814a63c924000e09c160000c080020b01f798808a0804c7f0048d4804002337c000208008ef0108d0801e57fa9c00180802965000ed4803420628c0026080614b015250800a,
  0x827f400060080049d04dd008014982ee80066083931f00028480962e3ea00016320de40186080888500b4a880a8080276d0643f8817a08040f702cf4c808a080b66f001110805a099d8c00ae0800a81635f40801a0806a3d004904800408000970bf664801e0857b800aa8c248c000a080051b00fea0803e3dd9a400542f5d240006080026501447080241a303801ea0808245000294805c60233c000a0800f95010938800808008150049e880b4136a50013e080356f00061c8054087284d000074824a09548a900001880920802a5f000c7c803a099180000623c75400020291d000160800eb105d63c805a09070ad000030806005ae7000180801ef70188a0803808082f900dcd081b008003b93e873081260805e2d0170a4801c08070bb00fabc80023c89d8005814df78007a0348bc00d2589600002208022e1062f64805466cb9400a80861b400aa,
  0x8003fd530ed4805a0800a3d1fbe1080ea081c8f5000114861e02124001020abf7bf00000c81f205ef38002c08000c505af80802e0800755068a9c8020080f80b00022c800a0800dc70775508066080c3e90089dc8032080080f05a7a080360803b1b00568c800c02443c002a063ae8000c09c8500054080050901a2d8803c08099f10004f080ba0c31929000004800a080042d4865b8801808133630000d8802018a718000a08005bf3a7eec802a0268b000982dd300001806b77000a21305ec0168095a907000014804e08026b30140e085f20802b970291e480620800e3b0311f8800c0802ccf000aa08090080025f01cb40801e080289f00415c80be21b89800300800377004cf8800c0c4470001808001b70800209062221002008034d30154a0800408090af004d28806c0345c000120801b7f01872c80540800d7980f0c482600dbfdc006001b5140018080651101582c80a603b748000208010af00148c809a,
  0x3851e800a20801fbb02772c80024aa2000048080083301c5b080640ce8f80116386564013608002b300b79081a00e0d500072290bfc002a0800e210010d8804208000b508000e9027435000a276f00000e2d1ffc00240bbe2c0004109bb400360898fb1000018801e1260b4002a3b83c8000e080786d000fac80640c8e8c00da08003cb027d0081de2e3b3c049a06a6f0000a6bf1b4001440d2e40016080bbf9001d88802aa168740038090cac0018081b66d00020c80c651e0780156032b9c0006080042d1486f08016080028701575c801408001a50441c4801601e810001e0800119079134801a080c800040080119b013500803c0a4478002a190e540026198928013c8363100024081ad230000a88014081e977000100804086a78000360822bd90008f480200820fb10000ec80041621d40024,
  0x1e9ebc00100801efd017e4480983a331c06827dd63000680ccc20000c080263b000d18802808000c708000e3068b69000615084c00262aa960001008010a51efc00809c080017b073938803c080008b14cdf0802c029c3800ba08539c50001cc804008007c3019af4802408026810ecacc8008080085d0a88e4800408009a9002484809c02ea4c011008d03fd000014801699c12000304455c000080835f5d000110804801bda0016608000b5080010d08345502040667d4011c0c51dc005208000df46b9f0809608070c700a35c803e767ea8000a03381c03143f43dc00365655a000040800943528eb8803208017630029bc804808015c50bef6480042a6a740150080232713dcc480140f427c00040b4e6400620800b29002798801c022dd0006808001f7a96d80805a08047830116448252080037102378881ba080e1e5000924810408007b505ec5480ac10866c0006,
  0x18b71400421a0f98003a080035506e844809e089202300002880d008011a1100368800e06eb340010af81140050dbfae4002e164fd000c2092045500002c81000a27a401220825e9b0001788132b057fc021a3edf9000ba08002b340371c8008080274d0c0d54804227045800100800f47019f3880243e1fc0000205df74002408013bb00616480220503d000d2ab8db4005608000e905d22080340800bdd08ed2884b00624a8012001bd98001408010bb089f90801614efec003e179108002804b3a800324946e4005a080009d08002a10670a10046080035b0a014c801a0800665ddfba0800c0848c8000a0d0c8c005008004b10043e4822608000fb95cb0880c801d99800906b18f8005406b390001008018e5005a30803808002f500d8e080401c79a00030167280000c08e7e8001e1a7b340014,
  0x8001a382b0e080e4080074b0ce7c88052043cec00360283380026032684004c080cb99002d54839001a25c00b4080b23f0007bc805c040edc0354042b240216d7afb0000a396f3c00360597f00042080095916d5d4802422956c002c08006230048ec8024080049d0f9bcc803608000e51c679880160673a4003e04b4d0002e1f3e5400b605a578000a08003d1011db4806e080a88f00cf58801e0808e790069648004080169701256480780805bb10018fc82b808005ab01ece48584082008300074c802a02cd880094081d25d0001b0800c080275f0522a880082f7a78004c08002a1022530800e0cccf090000048012080b989000230801c080002b59a468805015c938001008190a3000d38805608025f902c20480120361880006562754001208057c50002d8800a0831e1f0000e4800819841c000a150540011c08023dd006ad880104daeb80026,
  0xbe5a800e60801ab90bc4ec80580802345013d04805a08259df000198800c080009d6a2f30805a05d48c001a6cedc8007208003ad047fec8024082395f0003d4802a05cf48002a06f44c00060800655305f9880160800493035ea480120806fd70007f8802cc3fbc00096bb60cc005e2f39b800200801159001798824c082df8f00008080400802c0900840081a69b294c042c032eb4006008002b3032864802a080038f0114b880761df18400b00803b5900437c80183677bc000a08002e7010ae8800c3c10e0004808c8b0003008000470728d0802c080037100c898807e08180e500094c803c080058f01b10c805208010e7159e4080420800a3904c3d4800c5406b4001e080010f00d3688048200688000c0815d490000c08008080c0050016108016080030503f4ec803c4058c40018082a5ab00039c805427701400441a539c0118041d840048080149f135ef48026,
  0x124570003a42e0dc00546fccfc00c681de48007e08009c76eab4c801e98cf70000208001bb080022d0426bd004e03d870004808011a500c940804808007d301b7d0802a0cb43bd00000481a20800a990b332880140802fed000fd0800601c54c00045178fc004e0800035080006506edc10048090030004407af0805a4080085901a8e081266e112c011c08002dd0800335026c6d002a254e4800282af228000637305c00441a501c002402089c002480479c0028080094d0426e480720800e1d03f5a0801a0ce374001e080057701b5308054080634f000e188012b2d884002ac4c97000221ad3b400960236a0005408002a500db18815e1af3a4004c25c6bc009c0801d750115a485a009764ad00000c8080082cf2f00037480602d57ec002a080178d27d23880160801ae31b036c805c0285c4008a21d3a0000608009430674b4802e,
  0x801bd70cea14805208cda8005a080010f194fdc800e089fbdd0000e880060807415000a1c801c08030fd000b34803c080085dac0be4801403247c000a0801ab9009ff080a208001cf02652c801808017e9021564800c58fb9c00d2080d6a50001e080e09045e002e0107ca0017c083f9bf000118814801c248007a2c4cdc00188a5984003a2172c000e4080307900d458802c2097e0003c080098500299880e20807277007bfc8072080827b00540080a8081b13d000bd08042083332b0003e4807a080c7c10015b8800c022ee0000a01e5f4000248f6080010035a48009858cfa8003ad268c400b60c6c38006008044290075b8809601d884022601a520003608009250779f480fc0f41ac020c4cad6401e408008ad115bcc800c14a81c00381d06b4002a0803a13001e80803008001a52f36e0805228db8c01a61f98500030,
  0x80017b13f530800608000350926c480540808249000534812e22498000ea0801ab1000cdc80064f7ae0000c08029c3003f6880100463c8000c08053db01d7908048306840004803a290024001dd3000620851c8f0000d485ca08003470107988066080236306ea4c8010035f1c00360800301080065b00720100427eb6c4001408222190001ac80280801da7004ddc80aa05f95000820a99f8d00000c80180801d39048d74800613bf300032080f40300014c803446df340012413580003e080002f0754f4802a082be05000170803a02259c006e0800a990037a08004025518000808053ff006d18803c080b2c3001490801e08009e30088dc800a0800175080035f03768100120800b7b01604480980a5a0c003408040bd009e4c80540808acb0081cc802c1728a4002e232ba8012808003c7022688804240a09c023a080013d00b86080660804ac5002e0c815c91f85c021c08071d10023b48174,
  0x800329008304804e0a55e8002a3435b4018e984088014e080c8110001bc8398082410f0001b480460a8990003224ac1c0030091c75b0000148082081799b0029b8800c0800167171e10803008006ad0f0690809e080a9b10013b480062997b80082089aa2100002480060ff61800300a6f08007ad940a4003c0800d5502e9b481200e64a4008405f44c00f4100005337848c80da1f389800640e80e0002004606000043ad598000c08003fd05d0c080b40800151398e38811c080006508000b3031ee1044a0858613000034801c7eb79c0044155d5c000a050598001e1a904c00420811087000768801e080e143003e04807e08001150189c0802a0806e030038c48014a7ff14002808273f100027c814c134f6c015c0800133080041b010e1d008a0801a7b06f130805e080007f08000970569c5004e0375480006ccd0740086051fa0003011d6400058,
  0x8005ad4b5c94801e080033d006f9080020dbe6c001e0802b27004ed0803a02e20c003608f0d67000030804295ca54000e0ddad0000a21fdd400060800509dc90b080a8033660007e08004cf3221dc83d801ce2402220800ab5001a7080260804bcb000a04806a08000c508001c10f67b10002080112d00b5f4801e08005cf0050f08064162678002011808800fc3b1ad001720804e8b000cb480ec0800551bae30c801c0800d0332fff4802a080224f00223880080471e8000c0687e00016080621d000b64803c0ae5640020080062304b964802222c1e80014053530000a080012501941c8002080146b2951a8802a0f1fc400840888dc048604feb0000c08091f3000268803a08010f308f61c80480800ae50026dc80301e4674001e080004940ac58801208121430034bc80180800b5117ccac80540755c400020bb828001201ddec000c0803dc10022248064,
  0x2af7b4004c2aad0403ce16e3f80052080048108004c70033cd00020bd1600016086265d0000fc802cd2034c0016080150501fb30801408026270006688040082bb1d000858804208007cf0d544480205fcce4003c08000c5d26b148058081c1ad00021c81ec0d650c02c404464c003c080004f08000670499bd000e0a1d9800060800841139da480a20803d1f00da38808e14778c001a3824a80022288984000e0803865002f68801e06f14c003c09449c003408004270068c4804808000530800359120f9d00568313b0000c080718300359880b4038db0001e6bd5b4003c061b5c001808250090000c4803a108e28002602b30404ae098cd0002008137c90009b080540808a490144c8801880477801300724c8017c0800bfb4c70e0808ad0370c01c008025bd00825c801a08032b3045778801029b3c80044080009505c6508046082c0090000fc800c,
  0xc9f0c700000480100802ce303c8ac801408002bd01f50480543e613402565613c000e602a77c003a13470000b40806e17014c58800808000b50f1268800c0ed53000a008024df00cf3080c60800d790020f4801e0800313042918802c080017b141df080600f4270008e61326c01763dce380190088ed80206266134001c6a06bc00840800f6b02a8f480120232f80008678a480022c578c4001e0903e5500001880302a82f8004a1b0a3c007e080025f05afc880821688ac0230082a33100010480c608004d52fb558807c14643000140b2ee8001c025cb00048080003d0800125140d6100201f6fa0001202dea40070083425f000144801808006f700264c80fc01c3a401ca080295d00e6e0824008003fd07df208022080128f234dec8020aae04c012c08000a7080022d04bc95001c21222c00363b32200030080159b0078008062,
  0x8007610ddfa48004080254f00429c805408027b3000f6c80203c19dc008a0806f1700ed10801e0912b1300002c800608087a900ee5880400800655151668803e0800859190d848046085ca3b0001e080483a0770003808000a73f392080844b0a7800a255de9c00060802ae3001258802208056b100f2ac810e6d34e80030080035b0047b8803208002f50055dc805e89b8a800242392e0005005780000340813c930010c880208007f800763b1b4c00080800871008a5c80ca0783d8000c3bcfd001940fbc78036601a884005e046e00012838fb7000400800577547830800808001d30800805009ce1004808003b93cd450800a0801a3500b46c804e23e9200018080007f0800409058d11403c080035f1ced08800e08044ad000a6c800a08176ad000fa880783a29a8007e6edc84001e080acf100162080c2054fdc00700f0a8c018071f5a400426e9e98000e,
  0x2739e000e4080010f070ce88004103b30003e44860401440896b2100004c80f407ae140096021438001408000e909d930800c22197800301a1688003c4a91e0007e0803a51047404800a92e650000208056890073b480280800125095a24803e08a76a500008080dc0800581043758801208001190a4b8c801802bcbc003216a3b0012a080243d051354870401c4b4004209cdf6b000010806a0dc53c001408078ad000244803c0811603002d64802812b484001e0800a850089d0806e0817e31000514807008001a30e37fc809c08080d700b22c80680801c2b000c3480280806d9900026480085a24a400220822fb70001c88024440e8000540804c57034308809e5edd74003c0800a8b001d3c8012080062ba2ee00801607c944001a080002f06dca0805e9a9f8c00f20805fcf00110080e230c564067a080aa8d0003c8800a2ac564001a0df4000006,
  0x23f9b4009003269c001e04ba400016080001108001fd25e84d002acef1c000140805f63001858803c046720001e080010100f70c800c0513bc002408235970001f4800a080b11d003b10800204d97400120ba38800363fecb4007208001d3013318802808059e901b8e8800c0801b47001770804a0808f1d005c3c803c88291400c627bf080048076cb804240802b4b041b20813e84548400422efb6000020802e5b007bd48048090acc00ac0824d07000084819a08009e300968080580801181001fb08008a49fc0001203061c00f60805b9701cd5081aa07e6bc000a025a58004a0335740064c25bfc000e03c310003402a738004809ebf80042198684017c08019311531fc831c02105400060802d3b03fa9880aa08099c700553c80580800b0338940c802a2a9540006608002090b43e4809c08035b70078fc812e,
  0x8017cb00696480160802f83014cb8801e080c3010022d48012080013708002f9010d8900320240f4000c47c2fc00784afcfc002812d8b400440710d4005808002a501a19c805008024af003bcc852008067df00443481101d2c6c009c081c6690005ec80403390cc003c0e3964001a05f8900010080821f001170810808001eb08002a101f9e101f8086a96f000030800c0359b8008c082a8d10007008022080f779000144801a2af12800285bc5d8000823568800340398400026080a80b00169c800a0800053080016707c0e100082ea95000542ee4e8004e08009593f6334807008009a900e214809e5c8df001ba08009eb01308c8330081619f0000b4800e080008305e400800a080f27700507c807e0800acf001d108002d2a4d400660802ea50051a08006527a7400640800b110e44bc8044080063d0c75648004d4e7dc006003402c01a47bd3a4027c080386504938c8050,
  0x8001d3080061100d6e1008a0802ccf0255e480021d77880012b1612400820800f2500276080620747dc00b4cdae7c000469893400c608000a30800649034da10032097b44001e08000e52e360080fc34ac6800060b45fc002e0800239080026906336100320801c730013ac805e080001f29f58080420853563000084803c04adfc012608077ef019638804a60f28c001e0801543000d888046254cdc00088c3854005e0806f6500d8f0804e080094facc02c815c46152c058e086a42f00006080e6080f847000314801e08051a100030880300803dbb020ff8802208058b50035f4801a01cfc00066080050300bc8c80420800029087a70801e080b875004fac80184af42c002a08008bf7fecb0807c080080f00a1e8804a029804002e17e1880168080b495002d48801a08199610023ec801e080029308003a1006cb9001e124964001808742f1000194807208153490028e8801c080004f080006b813301006802def0007e,
  0x798398002808e761d000048800808001cf170eb8800a080024b1b675c808a08000df0199b0806284d8dc001e08170ab001fd08024083afff000188801204d96c00640801a7d0bf13c803c49ae8c01c40800a7fd7d434802208000951bb3e88014057eb0000c050668005808006fd1393c881b2076a6c019c1902fc014a0817a5300049880140802da905c230804e0dbafc00ac3d7a3c015c0802275001a4c80a208001a5080026501a70100b0082250d0000a081120805bc901c89c800e081fa6b0006a0802408005030800515003309006c0223400028354390007adc464400f00c541400b80808bff0029ac810adc33a800060755bc00047c341c003c080098f9855fc808a01da18003204177400760813f69002b98801408317ed000280805a0803e81005104807608003770275a0846e080cde5000354803808fcb4500003480820800751345bd0807a0801115000eec80a20a8924900000880dc,
  0x80137b00a2d08040061770000601d22c001803723c00300779c4002408006d9010b0c804a08014e714f21880580530e8000e08008510a3a5480040d7b14001e08cb029000018800e1c0744000608003f53194e08054080933d00be488094026610004a080e9a1000c74806401f134002408051a30039e480ae080049359d93081581c59200006080374f00043487600e0a6c0056083098001008000712e59a88044592480001e08026530abbd48028080170f008dfc800208003470051d080280809e270071a080060b3d6c002a05d5400006080007f08000bf79e63d00186177fc001423239400300809ef5000b548034054b7c000201e11000180d87a000ae08013f300e05c81b41ebb2c019a0c20c800e2113f0402180807faf0024f481a20800065080006704749101440cbe6801c86cc1c8003e1ae12c006c3989140006,
  0x801b37099b048006106b90006c5e7f28005c080010d4254e080580822f5d00009080080801093002da080d00800dcd00e7c080a40830fa10000e884bca758800078499ab0000a0800347cf0bdc80a80800e17002bbc80300371f4006220e2f8002808079b700088881b2080090504807c803a098b2000180f95d0000608001990e15dc8008bc47dc002408019ed000a6c80a6721500005408000ef45a8d880444fd9b0009c080000d207368801610c9bc00aa59b118003a0800ae53a2f6c801e08438bf0002b8806e0803f5f0373cc80400800773006b648048071c7c001245d4280024080050901e81080180802ae308ca60801a0cd00400160801ec1140280804429e5080006080072700f7ac807225bab8063c066e3002b00810993000210802a31d754005a080560f00349880362c1d7400140800c6d0393748016082c875000078801e080105111baac806e,
  0x15794400360801ec701cb788078080392f00d8d880240802659002490803682fc7400ec08009ad011d8c8138082b1a500020c80e4080002908587c803408003fd00582c800603042000b427b7d800200800191041b18814408148af000a70800408015050371e880362d642c000c08025e10b07e480120808837000480803c0800b9b6b9c88804208003fb2a7b84802408005b3911f4c807e0800065080010d02c4c1003003b5200006082877500072c80a8c231cc00021080800004062cb8006e08227c0096063610012608212330002cc822e0878b470000c8817208301e100092480ea3adf10013a1f01cc000605ee50002e01d6dc01621a547000ea07e2f4012209327801120987ea700000c80442ad7bc003c08002870070e480160227e800206507b80040080022d008a188014bc5820005e029724009807ca6c003c080273500185c8040,
  0x801a7d019b9480420806971001a60810008003131f6da081d4080206900286881ce08731b90000b4821e0229a000c401a628003c0803f7900dc2081c86037b0008a020bbc003008015bb0c10d4803e8473a0004204cf640006036410004c080006d080031d028a290054080733d000210800e0800c83003d848048080179b006004801236e540000a0805d670091a4803e080026b080075100bd1100940805b790002e8804208001af080039700c6b50056087b2210000c882e2080079f00605c80ea0872c4300004085160800e950612f48030080d289000ae48016168dc8003c5bdc100030150c30006c0314e80044080031db5aab0800408032a700e5c8802a0800dd5076d94806e08002ef539c18807e01cdcc00040801d210ee4dc801a0825b7d0008208034080018d02b308800601a1fc000608002c5041d6080247ec7c8001432fff0001608003ad34b51c8008080063d73ddf4802a08229a30009a080466dc2540030,
  0x81b1b8001603e49c002608000830cfd0080280665d000200801b7f08a13080be080f2bd00062482f60800d3d002b48809a08014bd00978c80240889d1100003c8020067d5c00240802fa5001f1c80281d1fe4002cc2fda4001c08003fd760944802c080f6df004cdc804201da380082080e287003b4c80260dc558003c57068000543e9e8800a20800b1501627c820208007370105f0828e08010fd00741c806e080da09005c48801c08211270014a08018082c4370001508014082ab8f0009f880300800337024ad8803033c188014a11946401c00949b8d00000c8164027f94001004644c00361c1160001a0806da500170c800a32f5c800200b1e48008e08007c9074b2c806008029e305f3ac8036080658f0137108072052a64001a02c8780018080c83f000638801e116f24006608001f301dec0808e0804121003b04805008001eb494384800604c4f8014a,
  0x7878200064080013708cf58802637e48401984e8df401ce080022d006f4080280abf90008a08030c70596f48006035df0001a6e549c001c080443b0160ec800c081d7ad0003fc803c09bba400181ac4840038092e64007c08000e30825e4804a1e44780108080019100a55881ba068034004a08009f5015070807e0b4764002808031a9005c4c801201afa0006c29a6a800440804a39004f408334028c3800b0077de801a2082098f000144801207ebd0001e080385f003714806608cb5ff000018800808005d1090b78801801b9e8002e81d8b4013a08011c3096718804208051230008d4803c2908c400403bc574000608092d7005190803203beac0034026acc001411431c01920470980022107a54005617ece8008808007451431d880660800b290d161c80f639e760023a2f84dc025a,
  0x800713002cc4801e0846bfd0000f0803202a724000c080283f00076480ee86f35801ac080145901eb80819c08004a30e47c880180814c650000d8855a080098f00db1c807c08165f7001a4c8060080611b0019ec803806cdcc000c080a97f0006ec80100800aa900ef3480980811d5300152c800c080d81100041c800a109368005c8fb5d0005a080a2d70023a48036081b97d00017080160800a630023dc809ed3f1d800720929bc010c0802b7b005eec80120d64b8002008003f501b0088064cee8c00048b4b550004e080037700a794804a32558000a601c9bc013808029c30080c48030127884005c0b362c0034080025108005990110ad00740f99ac0028b0bcec002618fdc0000405e578004e0915b400141ba3dc00160801c2b01219881220801f4b0122448436082ce6300007880c24f4dec006008010a50615448004080170900467480740804d6b010cac80a2,
  0xba4b4001c2df11400240ab062d00000c8102085154b00036080080803095002030801c080e23d004578809c08002870d76a080802bca60008e222fe4006808095270008ec801808002e30d0dd4802a0800be102ac708096081374b002914806a4148d0007a0645ec0082d2a6380066080fd97001a9480c208177890000f880100800101470aa880cea2d67c0016080061fa1f64080449e5fe800fa08001610800517025d65028e082ef03000108800e08018d9000cac803c0513440006059158001c892ad0003255c78c008808002510a0464805608066cd01549081621fdf3c016c080178d00addc8032310cd0001c08b128005c0913aad00004080a8089fa070000508142080a30900060c809609dd4000140838e0300017880b4249ef0001c05d6d80008c61c78001001ac88003808001d3142508800415c690003208033a10028c480940965f8b00000c806c,
  0x8043b4002a0395e8013208000ad1919c482cc7ec1040030313a8c00a8080236b02d104801e080121f3e8ff08064233598000208005ad006c748096080b6a50015e8801c22056000aa48650c005a21419800de08008cb002b2480c41207d4003e08030ef000b188076c434c4006e0801ac90713b0817e21ab2400e6163d98000a0b3c7c00203993dc0012087370000a15de0c008408186d100042c80a8d69aac030608093730003a88044080071f00f6d08088162b40000202ed24003408029f3016a3480201f84dc0012396410002865c22000300803c89000b40801e0820add00012c80f202e8e0015c08002230e11b880e42e382003180901c3900005080580f8c40002a0800f4d00873c802c34732c00060801d690043a8800471fb800014088bcd90000e882b604907401b0047f040014,
  0x800c5f0987a4804e080052f01d3f8807612d254000217a1880072082296d000c14833408001b700a3ec80f07347b4001424d2d400063a3a6800180803e87008498803c08133910001f0803c08376ed00018880120806bbd0027dc80600800bb7005254802a0807af50002808016a3560c0002084d10004c128928001414f23000d660bf3400304f4904001408027c502428c80281ed08c01040818b65000274802409a6f400281acc04000e093a70002e0801d9505ae948056082418d0002988216081d8e500007c81b00802b31020f4481f63db1500060080060d00e0d080060ef76c0044203e1c008e4a856001da080102500e6f4810808296bd000a2c801208009fd004c68805c080069d0022c0804e2d69640012025000007e02f1f4004604d44800424cc8cc004408996c700004c8024084d1830001b48028080014b07c2fc8024,
  0x80094f1d7d1080520df53c0066080158300480080245461680018081f7ad0018a880eac79adc000c08002f500f12c804463c1f40046351bb8005c171fb000be08001f71e902480aa080089b8935008744080f8650054388036059bcc004e05ed50006a0483fc000c0806b5901836c802a080149f02d27080140801d1b08d028804cbb7e5000320318740018080d20d000134800a05230800780708d8009664ea44003008090c5000384802608000e94bec00801e0b023c003601df9800be08080ab002c6480120800a135994a8800c02d12000060bc0dc000e676e38001c083eb1f0003c0803e0806a69010c048024080635f006b7480340800c89093f6c8084080008b0800101185455000608006111c35008066aff08c00e4099e7c01a40802e7f00e33482700800851009e7c80a80817821001be4803e082f29d000958800c05cde000220812815000114802c,
  0x553e9c0062acb3c80058080051b5d9dc8803e08016d300217c802a080253106b40880460806983000414803c0804bb300039c804a4f23a001080809cf10001f080a80800e87001b8085b2080017b0207d480889325140050060e5c003a09f67f900001880b00801039066c6880cc0800097021b0080ba79e6ac0024081da67001abc80101c83240014080041b00607c80045fe974001e08003370058088072080033b00660c802a080017578ca80806c3e1108002a1a645400120800107ce3df0808408001df01597880261651cc003408015c1138e7c803c0ac9a40050b8207c00040800949005814801e08013f302abb88018082b4150000a8809604023c00c0080531d02126483ae0800e9502dba082f008032a7098500804c024978002a08000ef08003c7011b1500080800e8f00562c80180800b6f0354ec8010080009d080018512ee2d00a447341c000416590c001e0673980032080aa6b009f5c802a,
  0x84cb6b000094805803294c004a6d6ef8021008215d100044881a2080050bb1e2d482e808032b7001ecc8362080000b6acfc0802a04bbfc000a2930580002d5b02c00220805273007590800208015830093bc801c0803daf04dd24800c08dd31b00003c80b602f150001008003050070508006037944001a274b10003ac6b0dc0006080151700243080240c1ea8003c08008f502a5d08104020d2800346729c0004e080035f03258c8098916c040012387c500012080035900898480360205c00204083b0b700041882da0800f170487a481e667c5a8000e03ac84002a4a6c08008a1638c4014e08000f10800713012349002608000b3056b1c812a7eaed8001e060d8c001e08000c70eaf0080500830eab0002608022080025704ee64805c080a187000404804603c588006204c51c00346e300400249ee0bc003e0503080016,
  0x89d0c900001883d86971880290108788001004a1d8001a08006a1038af480123e23a0002e080120d06ca2c80080896f6100001c8012080017500a550804e08058f1001e5c804c081906300042c802c31b8a40022052740000605a96c000e08063170124b8804608002f50287f48030bfbcec009608001c9088e00802a08011ef007be4808c476824011e092cc8300001882cc0818f550016c08574080266f0185888008189398002408033d3001e80803c0240c80004080c5c300630080500df460000401e2b8005c0800101011720800a0800e09002b448012c047580020080082300d6588030082738001e04990400d2035c080016080050300309c80185ba8bc0036080015b01abe08056083ba4f000094802a1225a0000c330e18004c0801bd719fe308090a7895000500a30bcd00001080123eec0c001889bf540012080138b0049d8801e,
  0x8052a50038d0813a08125c9000e44800a023aa800062d3a44005a094f7b500001880180b9838005a0327fc01860807dad013cc8800608035bd00669c808cd60bf4004c18ce94000e0800e3b44816081000800b8d0013e0801a08005031c8c5c802a083357b0004e8802a0800f4700302c815002e0cc007806fa540072090130005808111eb00042080022b618400a013d28c0006080582d02da50800e08040eb002084802208005112015d0807a0801391000f8c80fc3b6dec02d608139510001488294080862100e09080046f8c58000808009ad35ecd8800a0800b23039ef480145c993c0094843864007408000f1010cc4801c0705fc002601d0d8003608043ed01939c803a08067cd003d0880120837a09000654800c08068590005f4803c49cfec005c0800ce31c4e3480280bad2c00ae086ab950001b0800e89f2b400523bdcf0025474f24801c0,
  0x80954b001cf4802208001c908002a102cec900b027ae28003c0801e4914b2d081000800053d6dc1080900800371b009d080140201c8025c0cf3300194080305b00a19880ee2cdf6c00480793d4000806a874004e0a12900006ba60340334080439300699c803608008e9006ff08018080010f080013d035fa1000608005293cc90c8032473c50002a1dfb6400480800679018d6480341c4d84001a080cd3100113080b20802abb005a24808608044fb00070081f003756002e41ae47800ae088d4810000ac806405475c003e37b9b8000a0801af301992c804a09c110000a0c02340018080caed00827480120830ddf000348815e08004cf00eefc812a282bb8000c080c29f004380806c080033b00904880d40804ab1015e0080c0aedd800046080183b0d611c803801fe7c00641d68140074247c6c008808f214009008009d901d8ec80a40800c3102aed48316,
  0x5cdbc0010186474000c080161b00105c800608184670020e880a2080630500459c8096080f8ff00061881f21dcbec00668e4ec8001858ada8040e89f33401ec3c7d7c000808024fb001c7c8030083d9150005148030084efb30002fc804208009f737b35080120e5b7c00c402a0b4007a0804945023a508040080033bafb4b0803c41d1f8001808050e3000888801408032b70008e0800c02ffa800c0080008302732880060226fc003c08008bf04c3548034081970f001c5c80140838f5100024480520802635042c30817c02b4980084080408700ff70803011c2d0008208001fd0093fc81103562b40148325a4c0014080029500abbc805204437000b00a9970005860af2001a6080ae7100175c808a0dfe4002942dfb4800be08129d30006b4800614a090001808006fd008ee0803603c2dc007408001d385a03c8010080028d080048100ba3d0050,
  0x8003350092c4801a080078d0b70b0807204c84400a00e009402b4080007f03131c801c08367550005ac81ce0478b00032080201d0e3fe4802a0804465005d5880124fc70c002a08007cf0425608006bed95400282801dc00321431e000220b8014008a05e128010807c668001e0800b510053dc80320801b7f0009e880f001dea80004a586d00138080008308001f7029401005408a5aa300004880b40800abd0941d0802402f8c8002c07f730005408019fd005eb880101a6598001abd48f4005a0809c9d008b60800c080249b0b20a8814a06370c040e080b25b001b5881800879b91000068803c088563f000020804e08407c90000ac805208002dd00a1a0804a0808af500199c800408000c70eeb848056041b2800403b1768004410d6f0003001d750003402b36800c206f95c004e01b4e8001e0845d6d000214801c080016f02711480a4,
  0x5af280034082bc2b000150801a03400c00100813f99001ddc81401e1bec00a80802f0b000f94803c08064270234bc816806533c017423b714001c14868c065c727e8c003a08002dd0086288020038f6800348d9d50003008006d93c89d08072081cbfd0000848036042780000c080274d05e6c8801e080806500cf6c80320803d3f0169b880460801d5d0310ec800c72707400027ca2a000640cc6180092080139f15d81c80540bb2873000004801201d6480042082dbfb00077c809a080085d3fcf908038910fc000060d588400d20838e6f00067080460803215000f54801e080098509feb8800608013d905cdb4800c080085f017f1c80483794c400088bbac40006080279b011978805e080f31900086481e60859dd300003080860805e2100112480761cfdb8012ecc8b1c00063d601000e2080024b20aaec81f40805d6700d10c802e0479280012,
  0x9981fc03d20800b650212a0814a0b8f740078083db59000474807a080368f025fe88034450f0003960a011c00020800f0d00263080600800aab037c3080780c4ea00036998b9c0022aca6d0000c0808a4f0009d88020080010f019ce8806012dc58001808001331d420880fc08003771f9330801c082726f000a688006180c840056076240001224b45c002a080052f00753880300806fd3002a6880f665b22c002e477ae00062b444ec017838e2cc01d61835c0006a08aaa610000548036dcc68000b4b25b2800540805db9004110801e08005d108e37480a8083efa100003c8438080122302e0a48138080048b216c24801a814690002a081a55b0000dc80180800b6512038c80240808617000f64803c081bf3d0007e4803a4b5bf800020af834000c08ccdaf000044804c06d83c005008008e90044248004080021d01497c802a1d61d80038,
  0x160c64001008021c70036b480020224c0003c530b8800542f9420006c081b2c5000388801601d24400ae024b40006eb739bc004013eb040002159920006c080392f04d318802a7c03fc012008036590334048102080033b01a450873e14b264001c05d42c00241db0a4002a43c560002a080716901ce9c8008b2e90400160cb010000608082df005c7c804208058df000a80809c080006119543880200b8138000a0b8f8c008c0810dc0066b63770001c3fe478004408aeabd0000508034080042516e8e8801408000478234c08024080269b000ff88046081baaf0000fc801e080028dc26010800c874308000c4075800012080296f0d274480120829f8001808053f3000b5880323e9cb4001052794c00020800071080010f0e0381006408014b7066fa8800c082ddd50002a080500801529008300801e027a9400a0,
  0x1465680002085c89f000254804802ca6402e2071a100300080008308000df04b9b101da0c11a4003a080021d007d5880840801e95009a80802604cb04003a080079d04b3c080626075940018759aac0006c6a940000a049f4400a2080060700331880140813297004240805e1c6c5c000e6ab9c800160a9efc00141bd6cc001c7a8ecc0002059128007608024a1001e54800c0800119080016710692d00180800e21001404805608017a51408488040041268001208000d3016c8c813e0273a8014408026690061b08678080e7550001e08026083f433000074802a080d7db0080c080a008003b9029b808008080204d00757080820a058400020ca5f8003a08003f50065c480540302ac0006080877f003540801a08008530a7cfc80040800f0d0722ac801a080180702c8f0801c08013d5008ec8809e0800e592a9ff4801c45ec7c0048080065b00d5fc803e465568005a,
  0x84164000c0801915001e64804832c974011a025ac000b408215470001488132080013d00bfa480160bb9f8005605b45400100800bc30014ac80123f95e80014080105100fef0808e08005db005afc800808968350000ec801c0838de900021c80320803ba50021e8800a0800373506bbc804e081222f0014b88014080fb2d002f9080d608003f19fad7c8006080615700079880de149934005c0da23400e208000ad2530e087460802e2d015e8c80341a5344006c08001a5080035b01c0d5005a08006ad0c22e0800c089802f00004880320fe41c001001ff1400680801a8903b00c801608f947300001880367872cc002a08006bb03cbb8800c2d99f000b6059f54000a080092b7f2c308012080a33100489c803202c0180048060418000602510c005a08278b90004d881200a7f780054080135d001930803018b69000480800cb9001700802808000c504c2f081680801993000ea0806c,
  0x803bff034f50800808002a120fc6080ee0804eb50022d4813208025f907d6a080a808c670000608002f927cbdc809808001df01becc80220233d00026080c8290001ac8052080052f33a6208036080018d040bfc801a080247f04af8080641d12b800060800ac102709c80020800f6b01472880243d4b600064080224f004f9880326de04400e808007cd035b74819e083f233000108840a0d40a4002409313c001e2a3830008829fb80009ea7278400ae08001af021b78819c080371b029a30800608affc008c08275b10002448054080018d05989c80e20801997139f20804e05061c00185f853c002a0801247022e00801216a1540026c110b0001ec2414c00c667a108002a0829e610003ac802818045c007208004c70090c0807e0297fc0050080011b03b0ec80040800b4700195c803008010030074dc80440805ad3002e048082254c70007a841fc40510,
  0x8016e5022068800e0b026c00220e7d6800128eb87c00da096324100001085822afa0400160803a13000d20800e0800d1f0014e4800a0802f75012e10801e080574d000a5c80681d00d400b84ee5ec006002bb540060080330700108c801aacbe8000b408000b308002cf06b78900160824ecb000a44800606b2e00014080097700ebb8800a48f48c005418a974002a08326830001f88006080303b0a8da480140800c6d04315c803a080085f0ed90080600805ca7004a40806057af80000276f09c001001ab8c0072211908004e02e2fc00960800b891945b0800c760c0800bc08002a52f3960802a2f71ac0372056738006a07c4ac003608020650012a880606179e8002c04219000600800373192170800abbb4bc00a808005adc81a148032080d033001aa8804c083c2a700057080240800065080020b0304f90018080064100742880ae118b3c0036,
  0x80155f0010ac801e232388007c08004cd1052a080542cc8980084072d5000120800a9f0142d48060080e54b00561c80c2080769f002bd8810c0803bb7032eb08054726fd800360c24cc009ccdea2c0026080194525d7c880c0081be350016b8801808016db008fa88028084228005c1185a000127042dc0322080228703cf78819203d494016822bb4c0006080095f070a288006080051500333c800808011a5030be4804e08001eb008840817e08038410068dc81ec080009d4ce714801408023f9004a3c80120cfc20002a08eea9f00001c805e0801e7101a490801e082e93f0006fc803c08005d50551c480b00926ac300002c806c08544af0000d4803c0803ed70008cc80428044a80018330ae800160213b40006534e4000980fcd90001e08008531517e48070080507700066c800e349c78010e0f3884016248c988012c5685e0004212e884006a,
  0x106d2c002808746f900009c808a08002dd135258809808036af0659f8806c089955f000020803008011fb0323c08016080018d181b24803c0d5774000c080018500dcbc8102080146b000c0080a2081a7710001ec801e6766800062080385700040c800c0824f5f0000ec80043233c400660801fb500c03080680800f53012800809c082a2350001188022080022306954c81140800bdd00632484260800905007230818e01be2c002208006f100225080127437e400380ce6eef000004800a08021590c3fd8803e08002bd3fc104800a082528b00034880bc080078ba3d200800609dbf4006a027f60006808001071654f08082033ce4008c08007cd002c2c80186d6b640046082e5fd000a0880560d96e400ee104c700042080158301ddfc82360807969000200824a080521f03537c8296091063f000040801e08004c705e1a4800a080044308008dd0039f1000808584690000a080160800e4b00269480321c4450002e96044400b0,
  0x2256400a6080015d01185080ae0800d6900930c804ebd2c58005c01ae6000b405f588002808076b700031880425a15540014081962b000104801c0803b2101e1bc803e9bd27800940800277a91220821e1000065501e8c811a08041ef00083085080800ed10050a08002087bb9500004480420801d7102a7a8800c05bcc00028da16f0004808003f101d9a080120818cfb0000b48078c6b13c000e080008908000a70e5f31007e08ff9af000014806c080121d001afc803c0a74dc00180800b5d002d7c800a08ce20003818595000460803db5001e6c8042070aa0008a1f4b8c005a01d0e8003c2d072000261518dc001e5994f800221b0a8c001e08006a3002a18801a022a9c00120800d2b007700842408007bb010308821e08b693f000064803cacca240046923da8001e03e184006e4bcee000a8080082902e4908024053198001e,
  0x8004b1003ee8801e9a54440050080a0f300d394801608000c7020df0803c0805c33004b7880e408013190049b081140800ceb00a21880d80803119022c6880cc082d121000a8080c60978540116084e58f0001188018080010707170880727a326400240d3b4c009608015432b42c081501cf520026414db48000c080309101b4c0803c081219f002098800604ab3c005a080022302db68810e0801727000a3c8142beb43800240800059423660802a080002910b33c807a0ab03800340800137066f908018080008b03e7c0800c0801a510a255881c2067674002a0864dc9000030801408000ef511d6880760800e21013e84808c02374400040800029080028d05a025046a081ec3d0001d8801c299970006608000df67590c80260dc6880012081d51b00008c801c1faba400b61b85f000fa53d0cc004e08003cb082fe0803e1c7884004e08049690004588018081ec3100032880c4080118d001710801a,
  0x100000d0800049a6965100681683e001381da59001cc0349c8000e082766b0002cc811a0811de50034a881081df8b800ae88cd7402c208c1cfd0000488018086776f00013880980f5cf800340bd81000060811cff000f0c801a0820a550001708058080062f0604e080060a509c00ec080bacb004294803a080188501def88014080170900fee0801205e48400040d29fc00240801b41011544801423e09c01ea01c890021e08001af01fb14803c08185e90011ec82f408014d50131bc800a085f4c7000180800e0817a530000ec801e080fb470002488048546218016c0818a43002340800eaf813c00160801fa502962880d208008230245c48042080312101635080320801e2b000bcc801e335090000a08000ad0715d4800c048fcc00f046cb3c008a08000bf080016f04a3d10062068adc00d601cfe0003208001f728affc80fc0804e8500a75c809a08000e903609080fe0299fc002e,
  0x80e4c7000eac8048080157f0016bc806e9177b000162c0b7400060982401000018801a080819d00dbac800408008f9007d94801a0e3278004c080050b1e3b1080480800ffd126180807808009f505c190800c4fa148001e19740c0018080114500126c800c826fa4002a080006108001750532e1009687cb1c002a03cea000262275c4006c080002f080004379f96500660850491000250812a08020ff03807c84a0518a6400b208002ab010728800c08000c1084ea0801e080002508002a50b0a2500800800d0300142c8042080079f0927e08048053cf000ac10723800a208069b500036c805a0800469278e808056080653900035c800a022ec0002a081e0b300069c811407359c0014080263f00361c804886a5ec000a047ce8000808043a9003c088018081c0910005488034080fb1b00027080c601eeac000806877c003c21a3f400181602dc0004cfd1ac00320289a00118,
  0x80013300f5c480560807f3d001f908040080024bd164f0802c01a7c8000caaa140004602691c0048075f24001e19792800300828097000ca8805a080512501566c801e5c0aa800660c85bc0026080283101ea00805a2246ec0018081f607000fd48024032974001e080abb9009da88012080a8fd0005bc802880dabc00560800b990019b883345e3e3005040807207008cb8806e0803e09009724811a084bb5f0003e8803402e4d000447d1a18001e023e9c002808201bf001554800c0828bc1000114807e5910d8006808296b9000c38801e4b932c000a63fe2800200804fdb00af588004080090723d00080020802969009d1c803608167000105007300044080045d206eb880161112dc00140452cc001621670800060fc02400e60829b5b00047080cc08076550088e8863c0801de1004480807e05f90c017a0a096a7000010806a,
  0x89376d000100806408000b30394c8802c1e392000ac08125a1000258830201fa5400ac080097700aa04803e081d3110001f08348263020001802af700046080051104bb6480720806745000a80801a08004bd06ab8c802808003ad00678c801e2f73c000547e74e8001a082a47f0004dc80040f65c4009cd5addc00864e8c0801060841cf90001d4806e0ea3b0005e080222105e85480500263fc00245bceac00100617c4000e50f810002808000530800371040981000616fb0c0066082f12b0000a8806608008270025a4839c380724035c04549c00040804a5d0130d480aa0c9e90008a6ea44c00f048119c0036048290000a0801ac900129c8056080a135001130801e084991300008c800a080b4350001e0803208172f100184c806c0756140060051df400240800107086a7480120844d47000278800a30bc34001a23a590000a,
  0x80188f02c790805408058ff02317880080e3428004e47da240022020598011c08074b90067a080720886f050000348010020a0c003c39c92400362d0a98004eda2014004e328a40001e8e2d8c010807a78400844697dc00741f0aa4006c01e54400f40804ac3002ff4808a0801085026f7080360806917000354808a08005ad00d470814a080011523210483d20800239284ad8802c08009c7008ba08036080c7f9006df480360800c6d005ba8801eccd29400a80cf8b400281aa75c001413f9340018915af4009a0a26600056080116f00b6ec80f40800cb90173ac830608000c508001fd012b41004801dfd00036112f2c000274d4c000660215e40016083c880044d30e40003c390a18001c08018c7121bf080021a3cb400460820177000300807a3ee5340072080254b005a98806a17ae4c00aa,
  0xfaa1c002a080011903d1e88038089391100002880220803eff001dac8012080011b08005d5013d4100020e844400f6060e500004596e0800cc3ec3100192735834007a1c6be80024081b6a30011908006080af7500aa24804ec08b48003a08cfc4900003c80da2f9200015a080006708004070683050432080bf8900316880740801021002e00801008078a10079e0811a372504003e0800eb900caf0800408001a310c038807e08390a900006c800e080005304e970807809b54710000208016a139ac002a0b92200026037bf4000c1b1de4003a8077f8001462e3a0000a08019ed05436c80080241ac0006053ef000364be46400880213fc00140834b7700046c814a0809da9000c388072080446502e86481aa0800047046100804202cac4037e08003c712f88080f00883deb0000e08010080006741208080080824e81000790802a49ffac00160809a7f002c708120,
  0x8001b108001e7024ee900120c1ee40002080b5ff0042a0801e081447700028480120800d0f016e408040192b400056027344003608009550098d88198c1ab7800c6080110b02194480fc47fb8401e6c800f800ca08000a308001bb0a82dd0080080028703e764819e080042d008b58801002d0d800780801997011f88801e10017c002a0808621000618800c08024af0008a0801208001b108002a1020185002c080084100a6dc80d2462280013605255400300aacf6100000c8002161290009a08000b50256a48002156f58003c0cee0000347814b800060807d8f008f7c8036080008901c4a082b4cd9e38044a656f74001608c6b17000018803c08928000500800a9f001f6080880800ceb061cb0801408032a704f858804eda89c40004080010705b35c80240800f0b0028d4801808000ad0313d4800608006ad0028808084905178001208013272d0f6c814a0820ee70000c08020080006b042b8080ca,
  0x30b85c00140ec594000638c37800120813e6d00203c80168e93c8002c08002f900b780807e080f2ff0005d4810808003a900bfec800474d39c003c0bec74000c0a33ec003608001e7179eb0804808248ff0001e0805c0806c7d0093b880a20806b9300d57c8568d9a61c03d80800a2100197480127c7f4000080808cb1010cd080100bad500014c46fb8001eb1c1cc00462e8ae0002c034bc8000c08000f108002770273d1006408ceb51000078804e090d375000024800ebfef90007e08000c7080025901c81500243ade6c001c943b2400142e7224000a08006f14b3df8804e080007103744c80e60c7b5000400837f00194c88d0804b4080007f3ff300801a0827a99000d548006394840000a0800e5734a5748060080003d0fa35c804a01b628000404fb30000e04b83c001c46d82c0030080215f14928c807a0978380070,
  0x85967700003880340802e970b30a080b039c4c000be42b3dc001e0802a25004b7880260806fcb005084808e06126005cc088ad93000088819608000d308001150bc55d00c203eac8002e08013930328d4801802f22c002c080163d00ad74801008015170027b4801404d64400280800481015954801808001512eea5c80a408097370003dc800a24f510000ccb6ce80014046fd000060800b2d16646c80540f9d0400100802e03000ce480360801d2108d990807413ebd8005a1e03d40076740c58010a2f446c000a080a5a70002a08062139fb40012080125f011828801e08003b900af6480dc2140bc006c080436900354c8072080789700e7a8806e0818c350002cc8058080007f05904c872008007eb8b92e4806224e0d8002a08176a7000a0c8006084be050001b880400801c81005aa880420800aa9012f0c8020d3c9b4002848423c009c080010101b66c80502710ac0028,
  0x3f8ae0003c01e578002a1971ec00300469c4005e49426800b0065798012008f94a300003880ba91e4e402100800b5770207c801008000130d467c809c01b27c004e080036d0041d080920c12c4002a080065b3c6dd8800a08032750784748044b7107c00160e9430015610d1cc00a215756000e0080038f00c020807020ee000084347328001a0801073009c7480060800f6b087188804008004cf00550880020abbbc01b00805bf101127c8438080048103298c81d208065b90015c080021218bc002a4e8cf8004e01b7c4001c080d2a3000204802a092f40000e5bbd4c001027c0cc010219fb00000c0407b8003208009f7117c04800413c1f4003c080023b4a13b4806c0803b810230ac806c9dd0dc00d24b7530003c08000bf02c088800c153c60000c062ad80072080023301e4a4800e,
  0x8dde0d000038804203aa840016080004709f4f8803e080827b006d848030078ff4001e08008dd020b00800615f40c0042031e50000470dad800180800115939708800609e99d300000c80b00800f43014bdc809a201828004209b885d00000c82300800bdd04e1348202b0e6b000f00c087001a001d45000ee5975c4002608e76fb000028803008001a302e8e88054087fa6500002080280801021050c708198026ca0003e0801a0503ddd4801608023f904b378805628279c00180800a8106f6dc802e2f2b00000e080134301ee4480a605abb802460801d6301a88c804e08002ab01b7b080bc080322907445880ae0808f8300154482e0080042500c44481f403c20c000c0802b99002e7c805208010f1017a18801a0838a910001648016080041b06e7a8806c08000134b4e0080020809da5000244804854c94400300804337006be4800408024a1000ad4803c0800cfb16fb6c800609fd800050,
  0x66a0800543c1c5000181403a0001a0800f4f0014ec8072081212b0010788040080006b08041880260df8a4001e0394400048034870001005f7900032a9abf40010059f94009006252c01222e2e68010e080097116c65481cc081752b00101480a408006850f1aec83728eef9800882956f80014ab6e9000400801cf9000cf080060811b550006cc809e3ebe880016080b1d300030c81d489c73c002c0a3bf4001e01dfe0000a9ce7fc000c26403c000631e4f8000c1a09d0002a98f49c0006080031d080033701a6d100500808ad70005f0801203e17c00664f7c20006c080013337b1b8810008001b76fd8d882340802bbd02b1a0808608127b7001cf480c405564402d6615ba000fe10000adbef64c805a0800371015d3080f451cfa8000208e76c00060880c1100002880160801f49061eb48002,
  0x8c50cf000050800a2a35dc000e08080bd002c008028081808b000ed080180804429001f80801408094b500c488805e02193c003854aa5c006008864f1000134811e080007137df7080300543900072037f74008a02b90802a009fe10700001881e8080009502181882dc0996d0004208037c9000db4801e0828f030000b080be049e9c005c0bc80400460ef1f0002a0802501000f6c80200809715002494801807e7c400dc30885c000608000ad08000e9097bd9003c038cd000360800359013a64805408001f768b284800208003d705a44880603ced58003a0912a9500002480200800a930e0f248066080169f1046f880760801ebb001fa4802608004692def00807e08004ff01eb8c802e08db6c1000078807808011590037c8809008aec01000018801a080149f00490c80480800dc70a31d480a20905c0500001085e057117002ca01bccc00800800ae553749c803406da9400442e322c000a,
  0x800ceb0c113080102b701000e4084a147000138801452b5e0010c063df8008408007db039f0080063bf81400de0803f0b00133880c012c8b8018e08012b900fba4801227be5800700802f83000528802c0802485003f40806a0803ec903b04c81100899751000044808a026ea800360881e2100001c8028151794014402340c02722dbe1000120804d6b002c148030080f667004bdc803c0800067027bb4800408027af056eec806c08028bb00cd7480060807f3300706880480bc4a80096080026b50b46484aa77f32800cc080029506048080740800209040fa8802e1ebf04005a08181670007f8800e080159100313480720800e71004c58800c080cfb5000190801e0823f1d00094c805a08164fb00028080463226d4003c08007cd01efb4802c918004009a0838e6d00009082180811813000740802426e5f8000a04446c007a0808e7f001870806a080017504f83c803e08dc200078,
  0x1fa1cc000208018d71614c880a80b5e6800587986780084080025901d700800c0803e77001ea8802c0802b7b000bf080900e7bf000100806695008cd0828a48019c016208001fd0073b883463247a4022404bcdc006404e81c001e080008b080040901f62100540444180048022818001256de4c005a08085d5006150802a080102b0236c480380495340018069f04000608003df1f2a7080340802f6f01af28801e12fc9c008c080cd3f000ea4801e083f5450000e8808a0bacd4000a0800233ccc810800c039fd8004e2af95400840801c33000e048276369078017c08074fb001c90800c5666d800b808056890174d8812e0472840054080125301c88c84200800bc3a15cac8004080021d02313c80120d39f8000c0800071020ac08050080037123c860800a01e36c009e080815f0147b0803a6ebcd4000c59ab4c0044080013907c9ac80c6,
  0x1f20480012031f8c00720803481003b70802a13503c0006080629b0004b080200809bc5001570801c0800e21192288802a281a0c001217e800001e01bc24000cc2396400e608004ff080051b00572100ac55ff380038360ad8000c068c00002e13ad9c0024bf62bc00066425d0000c08001c93c0228804808b068003c020d3000323ac9e4005808193970004a48050090097500001c805208193fd001a28803c08032f3014b2080e40269e80060080011b080031d08bc09000c75a440028436a978058619731c01400800329077d7480364ebd40001e080044305cb3c800c081f2f50001b48036162700000a080e1fd00026480680ca03c003c237a7c005808008f50301ec800e080052f0035388004080075700441080425f2494007802be84001430cb8c000a2174a0002c0266680034743a60002a,
  0x80181d014890804c05fec8001a1a9fa40040b585ac012614da0806d4080045d00d7f080304324300004080cdd3000468801a090423900004480100830bd5000114801a08000e303d900803a0364bc000c06804c0068024844005a08002774981f08010325050005a0c7efc003c0801da711bee480180821e4d000aa48006080524b00e358808a083f965000054806e08003df0066b8802aa049d4000c0926fc0030054d6c000c0800581c5e2748058080eac50013ec80304632fc003e1af518005ea5a2840044023f9c004208040bd00814080ea01ca8c01f2080067f00de588612115d0c003c15e78c002e0528f000a803c8400042047634000e3b2420000a0800871002dcc80060802033000d80801a0809247000c948022080ac630016988014056d200012080135d03304c802e080d1ff00012080384a0990004c,
  0x8008cb03267080c60800199167cf4802c04003400580f86f40050138e1400640810c5b004224806e0800fa7042398830401c9b0003008095e90007b0801437da380094080096b0fa8c0802c11be38002e08056ad001a7c80120828de1000108805c1883f001840803f410020b880cc093267f000030804e081ffc100119480b60571b8004608002930ffbc4800204880800180db6f800040800209034d4080560801e2f0016b4800a051480000e0800ad904a8548012080e323000140801618cf0c009c0350940098081f0d50004c48462080017b01fda8802e080968f001f1480500801bf700d234807e0e61d000820847d5300015c804e03dd7000202774900006425dec0022080013d21a2c0801408017bf03da48800a080352d004f14801a08014cb17b33080780800047061b20802208001675876c481ac0bf3a0100000481000808c5300999c80180217a400240278f4000e,
  0x46c7ac0054080045d4ba65c81b80801a2f03d27c81de3598500332080229104078c80644f8dec025a0cf170013608006831741d4802a08001df00a6b080482721c0001e0802e5b007e0c805608048a1007288801c080006d49ad60803208005bf219ca480340802831002634801e31c068000205f3b4001e715da8000c039340001e02396c0012080835d00076080ca08011ef1219ec804a0b7e48009010307804ce07a984004808011154467c4830008003fb005a9480d8080071f019abc808808000c70a253480126bed28000208003a90490cc80280bf6340042085c50000c08001c1030618801a08894df00010c80160800b65017b388054085463b00009080680803d850485c08004a2ee380006359d0c005422a364006e0834f2d0000f8801008003e54a683880200802bbd001a68815c080b2d3000770802e08113b700015c80360853acd0002e880fe089280700003480be,
  0x820a2500057880de08005e705244480481ddb740012b28fc8051605ccd401860802593029500804008011e71aad80809008005930263a080120800dd50b787c800209f3e1d000008803c6b3cc0004e0814999002594805e081c8fd0000a8801e08230d1000084809c7c923c00c0080020b00804c8006090639f000048803204c36c00107df8140008080210d001924800a05ebc0004e080079d0304bc80120803923022500809608072ef005cdc806008011631216bc808c1452f4007c07cc5c00fe3bfdb8039a08031670059f4826a2ecb000002579b3c00722637680060080205f002728801c0800a2144fa60807e08044ad004884818608441850003a8803e19a21c00be55c26000140800a3d04c2e880220e7954000802408c001602ca4800380809e6f0002a8803a080319f0012b4802c5d76b4000c249574005e080223100b14880388d9308009a,
  0x10d308003a0812157000a4480ae67972801700800abd07e9c8809a03cc84004e0801273001bd88012080006b0800209042235009003d9ec002c03cd6c003c080150b0f0aac802460d6e4003a08040df0220c88020025228001e023f84007e08fcdbb0000508004080cb090018a8800e1ed06c00040808cab006ffc80f80802fa5001004808e70363800061e69cc0018082523b00018c8486454c50032a1227e40102080011901cb188050184828000c2e4780003c080628d0003e8800c0204700078080037719f7008016c91f8c00260805fc500ba98803002bb880012082ddeb000194802e080007f10a268809668c484001e0a7340000808f7d290000108088081003f00036080720338dc00a20800649003108803c083d985000180800807c090001204bd84006c21a5dc00240d1d14001e0803899079a50800a1ef8f4001a,
  0x80015d00e9d0807811eec0007e058f2c002a0800871024270802c085909b000068801c0805c4d001aa0812e28ab4c002e08002a1005e38810804bfa800723459fc00500800611002d2c807c086e8bd000204824608024f701197083600894f0001a71e46c005882e6cc00020800ab5116dc8801201a11401680805b2b001d8480120800233370c30808e1b4fbc008c4dbb8c004e3dd3800018082a76d000290806008003b90eabf08058080c3b50004e0802c06d0b8001c53589001620801069075ce4801418c44c005ea0f1e800a2080ebc002601fef8001080a828000e080485b00095c80240805b3d000ac4802280ae100038678f20006c09c2c801601f38d805cc0f89f00048080082900eba08048080118d0021d0805208003a9253e3c8026080116300ac60801c1a77c8001205b95c003203afa00084,
  0x80001f080021d53a50103900800d0333716080c0080023908002c500e321008e0501fc0018053cac0072060c900110056e10002808013810090c08090092160000609bf1af00000c80060806f850155b880480712f8007a0800c9101cab4800a08009fd07971080082c69e000160cfc3c003008060e90076a4800c0809ea100603c801eb96a0000aeb1c594003c08b7aa3000024800208068b10010b881200800e590f0718809a08007f717c88c808008003cb01c8a4803a080b9a7008040807e09496f3000024802c03b0b400405a47dc00080802ec100213480f41a3364003008008ef127bfc82ae0959f8001e081a9ab0007dc81ce08005110056e0823a085e4e700015480481b046400341033d4003c0800a67022014800e08806000101f4f4000300803bf50266a080302247000018080023928f83080ea080157f001b9c8018080f5030005ac8014080081501687480f608018350261f88004,
  0x7501e0001e3a03d400329baa4000120800e1d0024a480ac095a1ff00000c806208000ad02fa80804680c24400262dcda8004808003df06b698807c3838e000180808ddf000630800e0801fbb01bb2c8064b96ebc0024118ee400140c49ac03e408bf040006080353b017638806c080102b2dc6508010082b3eb0000908054080065b01516880980812f01001e28843803086800180800d8d00d238801c021f60000208011d700511c80f61312300016080048126079c8042dcb480000298fc9c004606e730010e0801d7d001284801408008e1040b64801c08103e1002994801a6c01c00030080151f021e208028080042709609080387c07200022080079d010e84802a923238003c08000ef08001d308b171001e045324001e01bc480060085ae8004aa680440028420b4c00d20800049080010717abd100381451e000ae11dd640342,
  0x6431000780900a00004878c880026080005907f01c80480449140030059e340018078a2400222104380024093d200054080836f0001f8802c1baca000700be2c0004408021fb0032f88328080017b050b68811a080003b0b2c2c801239837000320ca6ac0040d7aeac00360ec34000248fae88010e094014035c1a5b140042080062b0092e08028080044f25e9f0800e08004cd153b2c8054102a6c00180806a670003dc8006082270b0010f0800c50ce18000c0949027000020805261e2f400081a73ac004692256000b013af80010052d58001bc0800ce58aec588218989578009055ac9800220634bc0032080115f000fd0800a0800e6b2734d4804e613e600020080007f1f6a208030081b4d50001408054c55178000a0b7e04010808001f3068d0c80982d652c0232,
  0x59b72800600806a37000e28801810b4c8003808d314700003880820e1894007e17a04800a87c3a280002080aa59004e5c80300803ed70254bc800604dd38002408092a1001400800c08648970000888010080e3690031c8801408043370064608088080041902457080269fa4e4000a080037707e21080e40800c890025f880680800a6f02292880286526f80042541c4400d4110074053a90cce800040802af103bd6080560702c40030cd3a3c00420800097080009db9e6d10010080076d00c7b0801e08033cb005fdc805a080005314280080803f3500005a027634005e8fcbb0000c08180670004f88060064a2801020e74a4002c769bf400786ed8d400be0b9f10006627398401b26280c0036a06594c01c4080cc41001e4480060dd9c8001c469320000e7cf724002e08034af0055988002665d64008a,
  0x79338004a05de54002208004ff828510801808319cd0000c0802036130000240800e71353798800c0806a3d008f608052037c2c00d20801fd300256880060ba23400180800acf01f7c480180800db763590480ae069510004208001010261fc802a0805e31001068826c0236e002982e797002d0ca3ad0001e0bff4c0032080b0e1006010800601bddc001c064d4c00988f51ec004e113da0008e42309c009808d3bbb00002c8102053e30001c080051b0142c8801a080010d00e1348030027e9c001c5386bc00360800335b198a080bc08019c7000d7880240801849003220809c081baaf001268801c08004bd7668f08060080014bb492d0803630e76c00c6080b119000ca8860e04e4e4002806ee74005c616634002e08000a3018f18805c174580009a08077b3000cfc8018cb040c000c08015bb0013ec800c0a8840900000c8042,
  0x316d300016080259f01b2c48020080c7bd000d1c804c080b61b002bec8024080413b025014802c0c350c0018080003511b924802a0812c0100087880120806c2b0061c48012080177b0143208034080051700ea7880202dd378004606d584065c0803a130359d480060b39f800342a6480005c08024f70081e88070b5b1680008415d08000c0834f0900044080b227efdc0002080019901fbb880305fbb980028080c77f00031880020d1674006c080428500c6dc803a080042d008fe8810209bcac00140db5b400a2095e68d000028804608007571e3084800e080049d064fc0804c080227504ae98803608048ef001d34804a081ded30011388064094aa0001a076004001c0803e63001c7481c208039ef014850818e080360707790c837222f610001c1d7018004a0800e2f0014cc824c08199cf0000ec806c0801c4b01336c800c08090c50010e4806a066078005408014e30ca6e0806c,
  0x9797890000248024080016f0d89b4805a08394e70005a08032059e0c0034080098f218de480740855d0f0000748010083403300006c80080227fc0030080e24300399480400800c0703d59c80b00ec48c001c0800a7b0569048002ab16c0005808261eb000090806808001851f60c080b408001bb020278804e04400c00c6081427f000d3080189b6d80007808043c7032b10820a08027730087f482c205674800f208001cd1b300480ac02913c001a080906d002198803a0800d7901929c809808008236c0a8480160803139001e488044101530001e10ee2400120800115015e908070080080500c3f0802008038c90251b080060cfc1c002e4925e8004e60c5940006030ea0005c060d88005e08002ef04281c808002a82c002a081297d00222880ba0806109028f3c81c608002bd05e69880bc08010a5006aa081ae080035f04d604824c5530d40102080050b559548801408676250000408078,
  0x2b53e00036083e05f000124816c047994001a0800b11007c2880100898ea5000078803e0812b6b0003f4804c01b114002a18ff600080089a18d0000208042039e8400a63ced3000bc0800283006a4880dc2898600038080075107f9d080a00500100006080cb35002b5c802003301400160b9478032041ece80108081c05d0001e88040082a4a300040881f4080524b01f64080e2080649f0004d4801808010210049448006087994f0000c081580803bcb00047080120800f7f0053fc803c080181301c03480220c05100104036a28003c086090004601c16400ba0800abd0519f0801e085374300012c801e23f6b8004e08456b50001bc800c0624e400260809e8f00dda88016080032900d05c802c02f6b40328080519700c4ec824e08002a53dfc5881ea080063d597624807a0801475015a00801813eeb000700809c35001950803208483e500008c8048061a840070,
  0x8002cf00cda4809e9e1998022e05b0c4000a086e0f90000488042739e24005a0806b11002f708032040eec00120800c73003628803a090c540086cb76f8012a023d2404580c5f54005808062d700087c803074a0cc000e021928000408000650ff2108020073a50007604220400320802d1d001fa0803c0800fb34a051880d608001c9482f0481020a75f80062193474009a08001c1656100808c08014990ea96880347f3380004408053f50003b88142081e4250014ac8038087ae7f00008c800c026954004c0800ac100f3b4800e02ae48004e74307400160802fcf001bf08008080013d08003fb0125210028080045d4fe1b08086071adc001809046ad000034807201ac9001c815632002520800a8101402c808806a5fc021808008ad001a148076436d10002a86558400300801dd7000e64801e0809557001e60802a0d851c0056,
  0xabe910000899a8a0005208023330a431c80120801381000f48805c0800233413b60801e08004930078648028080711500468c80304c722c0024080080f0027b480500800dff13082c80f40809ebd00360c822a082a3c1000290810e0824415000524800608001b7c8bfd88006080074f0a4eb48076080010f0219f0801e0800e7500d08c806644611800900800e1d0276a8803e0806bbd00634c80280801ef702bdf4800e081a7e50002e0808806063000aa1d2e14046c08030590080f4805008fcccd00005c80d208e1e0001608001f300f414804e080055d003078803c044220003c09c818d00001880200801a2d00290880106e21e8001208002a511ff04802c0800089080009d308bcd400a08021dd02c2c88030080002b18ce28c0964c28f400480d5e64018207125801329b70c400940ca974004830ad940008080d8f5002c84808a080c541002dc8804009f70a5000018805408004270ee9b0800e0802db50010b480a0,
  0x80213500076880c02d0ca80054cd2bd0006008004812cfd30823c04188800e408003a90421d081ec0809af7002578804c0261c0007808002e701ef308018080004308001390b2aa1005008307f700010080160982e3d00000c80180804d05018cb4806608050c9002d78800c0800293007d4080120800f53001374807810ab440020bcd664001cd73ebc01f408009f700b73480760800065127b60801830fbd0000c0806785000b28801802bc08000e083c34f000094806405370c0008b76ca4005408013ff1ac2cc808836531c000c08004c1004a7c8002202520007e0477ac00fa10a3100444080079d024a0880200a02d6500000880180800db7089d38802208026c3034584803c081b52f0018fc8008080345708564c801808a44c700001c8018080025f006f8c8006074500007808144e90000d0802e08003fd03a8cc84be089b675000058804208005990547cc805e080007f03f528801a0800dbd018934800a,
  0x4ca400072029db4001808007f7003fe4809008007510030e48012029b08000c08001156073b0803c09e1a800081268f8001e11eb44005899fa8c0050080134f00ab4c802a08008e101029880be08015c131a7cc803008002a1023b748002080079f17d9c880360bd6e41000004804608000c7080010f0207f1004e081a64b00045c805608009fd004b6880100800f6b0e1228801202cf1c00602d600c01088e0884003809944c00d60975d0b00001881520800abd23afdc80ae49ec5802c4329f9000c08b09100010352f5000362ddbcc02eea5e0b800380be6b8001c0833a33000300800e08215210001b4803a0800a930395d0802c100000b0800065bf882900180e57d8003476368000500800b5d00a46081180abbd000e40c8aa8003204495c01500f5d7400601a0aa400ae080049300ace880880c7218000c04ad600024,
  0x8009d90069c0800c9906d80014080004924d100803c0801025004df8802ac8e44400300800f6b13f81c80280800061050154802c08012cd19400c8094080bd1d0005c4800625daa800321591c4005a18302000360b28c4000a3d09e0003c080092513b5e88048080033d1fbd98803867ba880048530d08001e164eac004e08004199d288080040b743800380800af1018c68805a080cde50020e480d2029bd003820800c89002784814a0282480158a8c12802a60801999006acc8018083dac900022480040800287028fa4803c080009702190c800e0349d0002a01dd7400d208014b113aa68800408008f50023708060889bf000240800b5151d3f8803208009c70061e4800a085610b0000f0801808168d1000360807e03f96c00662a0a68008003f548002a080038b41955480d8080037701dffc845c08001a308002f503255501720800871032838826c4326e00010,
  0x8052bb00040c80123f2d980040080076d014b08803608008bf0dca1c80249d64040014080283d00a1bc804c080015d97361486020804b1f01e3e0816804b130001008003371a1ff08068080028da5e9e0801008174190000c08030081f295001560800208123cb003d9480c608013ed36361080660261bc0004082c5a30004a48020080da8d0003d4802201c4b800a408091ed000250800a01dafc00cc0b6c64007e050568001a080050300c34c803002c53c002a063aa0004c08001df00bbf8800c0ca0b0003c080154900172880022dec6c00287604f4002408120d700030c8036081a1d10008108006080290300e5ec8012080017fb3ba4080060804b0d01569c8012404d300098068120000a399bdc005614c620009a522d2c00aa08001eb5b3a6880760bf94c00a8297f840126197cd0004e4904f4062a3463e0002c1782880004,
  0x9ee32c00327b02080036058fb4002a02ef1800544106f000300805d790029f0805808009350120c0802c08006470085b8801e08073bd00226c800a080013708002ab062f89000e080e07b00047c8022081f2e5000318804419f1900028920d60002a30b58c006c0ff7bc001401e4c400160800eed003360800868e93000583bcbe0018c01c6c800680802b690031b88004021db00002039c2c004036923401140800a636a074c808a080a17d000930807e7a828403382f462c0262081c46f0000c081341f9ac80004172e30009e080009703a93c803c898a84000c072c1c0012317ba0002a08001cd03fbbc803002242c001c080274d003e9480140800e9507b1c4805404084c000a080011b011cd0801a080be7f0047cc80be08001010785a0806616e2dc00120800853a07fd0803c0912a8021628575c0008,
  0x3f738001a080007f03efb4804002c7e400f608002d761402880ae180000b080003d1bb4fd00da0801ad5000e38805e183f3c000e0d6f70000612c9a4004008001cf009c3c803e0802fdb0a33b880044ccbc00006080235908343c8086088097d0001588006080704f01912c801c08019b5000aec804a21c010008207347c00300803611053d54817c76415c00841a10ec000614a9e0006a080184304286482c6241d80010c1bb11802ee0c70bc000208040b7009b1880c4080004708001bb4ec0010014081580500345880360ce1a5d00000480460a722000428cbdc400720819b7900031880080b9f9800942475c0005c08027e3043798805a08030fd00073c806a112e0000020240f4003a4be868000c08027ef0096f08026080a939000f44805401a4ec024c8aaa8404f0024e4c003c0803a13008bd48006080068537a28080682be6b0000a,
  0x90559b00005480069458100060049f50000e4ac2f4004002262c001208001610800377018e71000e2174540036080020b171518802a077bb4004617d3d80020831818012c22d47000160cbf4c002631fa780048ad34880004b464e0012e090c04003404d424003e08023f90108e0807e07673c04a80836847000804801e0806ddb005868804e080010712663c809608639a30000f0804a0800493d5844480461ca4f000c2104bb4005204a3580008080b6db008ba8813203fa7c013e173cf8004c1c5600002a0b9c94003e08007f7062f90806687d2340022094c200032102adc009a189378006c080011b12b7908050086583700019080b208102df00041480188343cc001e3a434000141e3358009496dc5000968471dc02d80832ca500061c816808016a900d0f482b6,
  0xd49e0000c7c4c98001e07d2f4000c08058ff000d4c80720e6a700004088490b0000488020084101500003881140f1220005a080bc330070e4801c5978ac001a08002a16d168080582c895000322130d400281e4b54003002fcc4009e073a8004083b15f000cc0814033001af8835208000f100f354803c08ae7c005408021dd000eac803209805a700001080aec62134002a080a355001700801c13867800aa11ad34002401ae24002208012310391c880121661c4003208000590800125770ce1002a06649c0010096d6510000248072080010f059208802008005957681d8802808035c3004878800e05c7d40004084a243000114803008009fd004164802cbac67c002818e3ac00120bc178003c0803afd0030f080200855d09000110803081859000101acc1001b00339f004f41e558800ca0276b4000c,
  0xaa0cd00030019e900018491a00003236328c004212f7b800340803991037230803603a26c0054080009d08004bd05aa750048080004708001511a11d5003c0a57bc003e08000a308000ad1885b9010c100000bd50c0083720801aa700813c823c08016af008a2c82162182a800340800b93633b7080d208018551b5bd4800c08735950000cc808c159e3c00100923340014084aebd0000748006081fd21001088801e0800a7b00a6948006146ea0004e083835f000754802a80cc30005222d694010e141b7000120804c0f00d0d4800808005513b55ac800a4f1148002a08f82c000e2216d8003c0802b6d02a8c08046081fbb300116480500765dc009a083ca003720834967000294838408001a50101948084080177700f96c808a08047a5014118807808003a1080096b004219000801b4e800240e04d000463b7fe4001a0808baf00037080280801cf300e100803e08070bb00022c8012,
  0x80016f00e5bc8108080580301b384804a173ff800100801091005bf88002066404001e049e08000a08b0df500003c802c1fde4c002808009f500845480240832e4900021c80f825126c00607c889c0252bd521000820803e230030e4806e08e0233000010802e041814003808020e7003d7c801c069da400428101f8001401e2e0004233d934005a08003a900926880820590c400ae08053fb0176588012065ed4006608026c30025388008041048011a16b68c01660803517001458805a080236b0e463c8062028a5000660270d400060f7b680034acdeb0008a0970bc02e80846cc006e256730001608001cf136d4c801a083a1c3000370804807232002b8080011b062230809c284cf8002408006b9015950801602b5cc000c14031c001a31c2e800ae080acab0004ac806a080092b049368803c,
  0x801ab101d858871a20674c0144080017f0b021c80100802e190016a4802c06c6dc002a080102524b000801c34027800de0803a6d0064bc8006221a00002a02fb4400120859f800cc0804eaf009b70800e03aa440096081f553000188806630104c001c04e63c001a08e22e5000010803c02e3e8001c020dc000144b84b8002e3a941c002a08086d700025880480a3c9800500ff1a8003a44e8b4000c080efc3004c74805a06730800ec202b2001da5143f4004609b5200026080028d073ba4802208314a10000908032b45b4c024408080ab000894824c080052718a65c800608002c508005ad005c41003c0807f8700130880c00806aa300043880020804229001f4c801e0800a97003ad8808401e2000090080011908cde080180800107047c908028380ca0000608000e98ad68c803c0802e97001ddc801e08010b1054de080ec0800cb3094a78829e,
  0x9efe0002e08057af006edc80780801445000b7c809e13f0a802b60804067002f0480b4080011b01734c8020be36f4000608023f301b32880280369480032080009508000a3222b6d0012547e20009606f614002208137a100099080240802a970a993880f00fd30801860225b4003c080163d12225c80026000002b05d60c03a1d8fa4001a6f972800280801499019bd8806c13647000de8327940260080072704715c82c8080018d06addc81f8080ad81000ad4804a0800185020fe0800c0a9933500000880c60800e7502c17480060801f1b09ca10805a8012bc00464e29d0006e13c2ec014216fe90001e0d839c000c080db230019448006075690005a08002e7080045500b40d00020569c8000c0959e00028080027703df5080800806c9b002d50804e0497fc000407f05c0008165a6c008e100001d234f008024080067f6511f880029ba2bc0096,
  0x800cf76be308808c0801a51032680805a06f4e40070042ce4005008067370022cc8042080499701533880ac7dab70006c08027950192a8815808003f50107a880828ad0ec004a892a50022008011f51600b080020811e5d000d54811407194401ae091de80018080083f192588801225eb34002608041770572d8833408d180001e0d64ac002608002930141988036080253101f844800a080107900136880380835a80016080031d009bdc807208029e3003738817614d754005a0959d8004208006ad01501c8072080048116d21080d2b6ec640060080073797885c800a08023c5014568807805b45800620e45a400160d9ba800120802e3f00bdcc802405f934002414ccac01d40a8098b00000c8020080247d013f0c8058081f37b00033c8014022b5c0184080003d08001b70c330d02c6080e70d00037081660556bc004a0823dfd00007080465c3c340002,
  0x8005f300884c809c0bf95c00840778e4005e08000671c4ac080740800b030d6628805a080026b31315c82820824a19000620802e08831230000848018080044f426f0c80120801607009510804803a260010404722800dc080030100c1e080120411cc0030082135b001314808c0bcb07d000004800c08003779aad44808a080150b009c8880160800295008fac8048408aec001a0f7da8008e0800c250301ec803c080016701a16cc2480800cb509c154801e08c81c500003880a05137080060084916300007880da08005db247dbc800c77554c005ed5e10000b00257600160080038f00cde080660803661076cec831ea996980050242008003c01a6c0004c04dd1800b4080010d08fdc0801408030d10005f8803c0810217001c6080060800bfb031db480765037d8004e843ce4005c0814281000d9480061bcb18009a08000e35591ac806201d150000c0811d530001488190,
  0x3646c4003a131d78001a023024008808b434000c1d5fbc00320808edb005c78809c08001cf183e0080040800071042588808c081164100116080160817d4d00075c806208e570008408024af001078803a080e40b002e5c805a0800af101e9c08056140b6c00be1c6fc800d807fb78004208027770021fc826405298c001e03f7e000ba07e87c00fe0804d95000970800c850478005e0800d21033b3481460800287048250800603f0ac003c0801319035c3c80b80811a950006fc802408b61403c21f283000b208000e332efec80501359d4001608416a5000060800c1ee6b8009210cad4001e130c1800160804fdb022b5480120800bb7b0e2a8804acdcf24009a080009701afd08036080037709858c803e0808861000518803a02676c006c080154100792c814c0b879dd000004829a0802231005bd0802234f4340056089f0070000e08072,
  0x34386c0072080006d0cee38807407042000b80800527007950803809b6000132081b63500045485c202f4a803a20807d9f000774800e080591b002e58805808a5a63000078801e056784000208004c7038ea8801ea079d4000c11cd8c00100922e7f00003c8002765ad0002814c700002a0805ae50003b480a410a0bc000c080082302c4ac800408057b50034d48030080001d146c4c805c092d96700001c8022080082700d608806e2cd62c00de097630000a14337c0020083f55300004c80460800e4b001ad08020080020b008870800a0800d79060abc809c0d5804001e0805e2d00403880780800017ba4cf8802c0801367006be0819601cc8c00fc080010d1bc504805008000c516ef1c84fe0f622002080fc7b0002a08001cf00e154802419002c0060080017f053d2480320803b9f0004f080101292100026083edd900022c8034080034708f28c802c0803e630009f4809c,
  0x80023b0514288004080013900e1c0800e0805f4701364c800a08087dd006c30806626ba4c000e0260c80004080037108004e10069610068080142f2977708016518f6400721e6e400006080541300045c8006080295d001c988054080dfa3000480801e08294dd0001ec80087bd2140084054a9400ea1f7d8800288ea1180036058bfc0008080aec500017c805ec4ab50001a08005c9003ee4801e1d7d6000400c79e0002635cc5c03b407d17c049208001a500ae3880180802543001858800a0c492c001a08025810311508030024850005a05fef4000408044c902f73c80c680f3b800260800d850151348028080016102b86c801e3000003563850c0569def1c00280a3194008a0800061068d008012080152b011094801808005d174903480241dd06c002a08007cd1d90108006080027708003f5006bc500025800002a416d6c09a2d3c8400183698340078,
  0x80020b00ea1480180cd584f000004802831a70c005408029a103ba6c80b0c5ff24006601a59000049af7e800140802777007240801e043aec002e08117d1001248801402b48000040826ef1000f18806c08000ad08002d703d7a1014c03df4800780800f0b007888800608126190000dc809a080e4cd00010881c8b9dd68024c0805da9005fd0808c1d27f80042d59c0400900808ec7000de4800a08005172596e081680800f472dcdb0801a080011901d05c80280802443001074803864f42400360800059038cb08028081fbfb000420804406be58003c0803577000620800a08011e704f0148008080026502ffbc80226627a8005608002e700e27c80f00585ac0052086276d0000488024048480003608a77cb0000248030080320900b70c80c60800dfd001188800e08000fb0e4934807802549c00240800871078be4804232a6d0000608000717bed8c890601d1c80072792fdc0006,
  0x51100003c062cd8003c08029e3000e308028177e4000060802273000d448054080bb610020c4810a0a14b801560800821003c64869c1b58c4000a39cf0000144d4728008259fafc000c0ecc1c0006088731f0000f0803c080032b307cf8803602a5ac00386c76cc001e082663b000460805e189294001208051f5000fc08038080e61100103081680800445003e00802a0804bd90321f480047d2524004208016cf1ec120801e08004c101782c802008006650ffc04801c02010c00120af24800840693c0000c08017f5001a5880082817e800160806c7d00d9d4803208002e322bf38800a0800c916e92bc801e0800a1f003378800208f005300004481120800b513748b08002080102b00995c80340808065003d8c83183d18a404d409d1ac00a20843195000048802a0503dc0092080139d33b710801610f9d400440888a210000dc8028080092503c30c80a4,
  0x8192a70015c0802408000ef030858806008024df04f8a8802a21138c0002080061fdc99608006080024139856481b00463f400160810edd004e788024080b39b001680805a1a6e2c009801fc4c02d0080820700874481b402d7ec003e081e9730000c8800a044bec0008080119b0041bc8034028794003015f4d4003603b64000480800959cae990804a11d7fc000426a7a40026030728001618b004002a93589800a408098fb00338080640804df90041588002080016f01db3c80c606db8800520814ef70004ec8140037154018004d7ac018a1713f002b40ba9c801fc0801723000d50800e4b1dbc003408110c9000c54805408001990136ec801a08032770083f0801c080020b18c8288020030d280006080017f00d084800c0c64f4005207c2f000267ef10c000c22d3d4004615de000042023514003e,
  0x815d63000158801002f898000e080154100f404802a08c5fa100003880100c640800020804cfd026c84806a0801a7b020be0800e080016f0788b4803a08057c5000690800e0800a63032864801804d554000a08007bb172cb0802408010bb0b24b880e0080501d002a38806424a9e00018080051505dbd0810a02ebd4013608020630067b085ba03b1ec0006080005308001990cbe31009617b024000408002ab52b93c801a080095f007dc880040883ed90000c0802c1dd4d8000a0801d230014348048080312700774c800835dcdc004c03d8840068080042719507c80bea12950002a01abbc00020840ceb0000b88016038c9400121c6578001a3de84400be08067450003a8808cd19ce002a476f7e800360a392d900000c804a031a7800a80806d3f0004d8803a0da1e40002116ed0019013d0d00090055c50024808063eb00310080600800aed0138408040,
  0x2385000ea036e040084080083350ae04804206a9500014080010f0f98f8801e49e314000408003d10c31d4802c0805d95014ddc8090080004908000c7078645000c2be4dc00e21de890011c078748025208b6f0b0000a483ae08070190002f881ec3550a0000a080020b07eb7c802a08009f5019e18802c080664100b1208054080385300ace8800a1b58d4000808d25330000148004150bc400180802fc3016e3c804a448a38008e019f740012080033b7964e880480800d8700706880363d60140024051abc0018081cd2300023480180800827001f5c80c806ca640028081d07b0003b4802abf4db001049e7e9800760499d40152080151f04823881120803481032ebc817cc32564002e080127d006ea0806802f93000460800b6500eeec817c08991bb00001c816c08023b100078c811408000c515590480680815d2b0000ec8042379bf800760800cb30209ac8032,
  0x80083f2d8b58803acb2d34003c0819b7300074480142aeb1c029408001cd017944831856656401600807a57000ad4806c42b99400b60e2fa80010ca5a080002080055d02ed8c800a08814d300003080660800af1010e0c802c1c4df40046080009d080013d05c0410050080161901ca60802206b96400c60800025b61930801408f27c1000028800c02f77001540800fe90094f8807e080e74700078c805a089a06d000018803ecc743c001e0800013278300809647318c0054245df400100802e2504a844800e029170001202f7140120080019904342c873008be8eb00003c8018080a2bb00018c800608005cf8f70f08050080005908007b50360110004080072722e948801e2257d40006080131900870080204d48c00024080011b0432c8806a0820ec002c0809ff5000bfc8022100013d0c8b98802a0896407000114801208001df011c708012080002f07ac4c803208000ef08000f104d739001209ab5c000a,
  0x80086911b7808036706aa4000408004cfd185cc8014080029325f4d4806a085c4d7000030803e031aec000a507a80012e070fdc022608ae991000048857e06b89c00a00c5a3c0158080368f001cb4801e0800d8784331080160800fb523a9cc80080800bdd0500e480c4d9f5fc001a393428001c16248000080800bb7811e108036080a49300052c80460906e25000018800e065f74008e0bacc0005a346ee4003c080055701665c803c08003cb044f34801418accc000c1876dc008808009e3081e6480cc159bdc0186082c9db000a08837808012b300142880140b239000642a037800140802159031ba0801c080077347a40880065cb3140008256d84000608002dd0057408100080011902ba4081400496c00024080063d0093f880540800b93002110801c08065210003788038c94a180006080110b1e7a9c809c0800655b8cfcc803008001a50152ec8036,
  0x8002e713a4c8807001fa88001809263a7000018801e084868b0000fc801899ab0c0020080eb63006adc800a0801433004ed88024086d1c90000f08078060720005a082512700012c80863affa0015c232408038a48caac00d808ca18f000034801016380c0036309c48005408003d7028650800208000ad08005bf0231a5001c30c96c002a3e99a0001e06d3bc003c0844bcd00021c806632d1e0001e0dbb94001e08001f708002d701159900480809b8d002a78801e04cb9c00920804739000de880220bbadc007e08007bb232ff880020ba7e400480805c4700a68480060e3468005209de15d00000c809610c4b8017a091c4401f208081a7000e7085060801a2f00092c8072022900007c01d6e800620e4ee4003634e358005e5709e40050035134000c080364f001784800a01fef000180800db70019e0803c020d480014,
  0x80bb4b007464802a039288001e1efce400362e9ec000ba1b939c0014080160f000c1c81ae0f69780098080489b000428801202716400be080062300ca0880cc0800061080017b10f7a1006808005170ecb1080460897e2b0000cc801e08004690cf018801e08043cf0022bc800203e378007c33a7d000180be920001e45477c000c08047fb028884800c1750bc002606501800220803a6700090c800607c998000e0818ec0072080cfd1000e48802808078350051488048081254b001518803208000b308001370b8665005a08000c10800251020da1001610000e927abcc82ba08122e7001cc0802a08001a507ddc48010080005902fcdc80020897e6100002880545f49e0000a090a2c00560800b470015e08136be29cc00260803f37002248820a082293300026c83960808b13012178802e082f3650000fc801a080078d0b7db88016080c8ed006b648008080c39d00143c8018080248501d56c8100080002b0800095056d9d0002,
  0x24c000018081ac29001dd0802ac714240030080bfdd004284803608008051184d080260800a9f0027c4813689b188000e0b8acc00cc17e39400184e2324002e080badd0002e88084080052f0037508048405d2000060822cdf00006c807808002834d67cc801e08b5f1b0000188024080100306d620801441a7d8037e0331cc046008000b3080025701689d001a08001fd014428801e08000b50a6b8c805408bfe0300001c80524f0b00009008302990000608012570624007a0db8480018083b97700029880600800e1701067880240830439000190804808001f70e890080460800c6d0b05148038cd7bf4000a0855e1d0000308048080032bb488e080260800a990b0864804291b670000a088f959000024801a34d848001c4dd330001e0a08b4003608002f50de408800c0b64f0006e065a4c001e0801aff164a9880782af15803ba08f68401aa0803afd0012808022,
  0x8006fb00c384800808008270142f48006078590006a080201d0d90d4804a08de68004c07ad3000da4586b4038e0800977007b6081a00738a000340802f6f0049988054080092301a670805038eb7000100dc7d000a40812d25002f78803a080e7fb002f7c830e080076d064cd8802e0b609400c6084a1e9000030808408199cf0004388002c393d40012081a60000a08016eb16452c8002402598005804576800120800db718fdec800e080042700ab08803a080003d5bc1c4805402d444005a0805f33004158800e08035e7000ff4805208007c30713b8800c0835119000150806c080040f5a75a8801e08000bf442104800e0caf40007e30120401da08a69cf0000d08064080594b002088803209aa0c012008030cb03159486721efbc0009c0855051000188800408002dd080085f005581000c080630d0005b8806e1cd024001008002770800551006145002a0802a6d0318488008168fc80004,
  0x826033000e1c82f0080010f080025102abfd005a08065930004d8804e08663290000a48084080010d08002830126ed00640800bb7002454800c08000a301adb4803847446c00180808b570003148028041934004e080205f00a3988140a7960801840800a8b0291f08036020de40012080063d42db00802620f3740018080020901109c804208010a318be00802825f9b0001a080119b001d84807e080017f080024b07be810040080008906c00080080800a9317bd50801c28a4d8009608072710017ac802008017f50b5db480480806085000464804e978c2000ca,
]

theorem S0 : RSFrame.seg 52999985000000 52999985998306 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004504504511105011140005555100104144144155515155040401115515145115541541005154554145155145145154541155554555545154555555155154155145515555555555555555155154555155555555555555555555155555554555555455555555115545545154555555555555555155555555555555555555545555555555545555555555155555555555555545555555555555155555555555155545505555555555155555555555555555555555555555555555555555555555555555555555555515555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999984991808 0x0 D0 7526 = true := by decide +kernel

theorem F : RSFrame.finOK 52999985000000 52999986000000 52999985998306 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004504504511105011140005555100104144144155515155040401115515145115541541005154554145155145145154541155554555545154555555155154155145515555555555555555155154555155555555555555555555155555554555555455555555115545545154555555555555555155555555555555555555545555555555545555555555155555555555555545555555555555155555555555155545505555555555155555555555555555555555555555555555555555555555555555555555555515555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999985 * 1000000 ≤ n → n < 52999986 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999985000000 52999984991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999985 <= b) (hhi : b < 52999986) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999985 52999986 RSData.cov b hb hlo hhi
