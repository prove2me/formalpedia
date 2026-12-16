-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999975
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:21:42.690898+00:00
-- url     : https://prove2.me/submissions/5558e520-e4ec-4c87-a4d7-cde4d6c9fae8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999975. Every even n in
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
  0x8012d141d9ec804c10cadc00ba080015108001d300f619050c080074f04dcc081420803e29004cd480060807d03003570802c08047ed0092088046080127311f4848036080079f02b6e0805401a11800086d8d280030705e3800340800509999120800808009c7041450806003e150005408018c7000e6880664afca400a2077438007e086f01700014c803c080082700293c8010080bb610003248012080788501b060806608008db012fe480966e4ac8015c08de70023c0800449888848811805f778007e1287fc049a080dccf0014188034080001f08001850ca351003e086b79d00007c800a0800f1701eea0802a0804db3020214800803e17c001c03f2dc00029e530000480eae9000120800d8d0032248046080276d000840801acb3654000a1ce048002008098dd002a588034080f551006870800c6d29d8003c054540000e0801b590165c4800601e7d800301a52c81620,
  0x80254f0fa2a8804809100ab000018803e080251300099480300804ac5005f2481844272b4011c08027170030a484d2162978023c05a46000900800755070fc0803c080065b0295e8803a08008510072fc80da08007cd06c020800c058d9800166cd0bc001217d9d8003e5855e4001008000a701f554801e019e600018aed6b0000807e2e0001c1867f80002080076d01beb48016080058103886880e008394f70001588154095215300003081ee8e2874005808112eb000d5c80cc102bac011608001c915088080701c7220047402eb1800262cec6c000c0807f6d0023448024239704001661356000622344ac000c080ab0700202c80340dccd400060d4670002c7e62a80022080dfc002a09f7e000140f0118003603691c006a08001c902140880f8080011900f6888042d9cdfc012a6bc3700146,
  0x8000892b4cbc80e4080295d026da4802a9c1f88006080e088008408004070041f080661946a40012085fc00028080023984e3108030d4d45000320804289025a5c8006080283f003ce085140a14d8006c120060002477449800184c9d28000c080160f0e34f0801a080bdcd000b54800c08013271074a4803c080007f06010c800c04d80c0010080028d10c23c802c0800e6b00fb8c8058121764002608005fb034e40802808001615d2190800c2abe68006e080038f080047f0049250006c4525000280800bcf0118e080980235f000300807669001330886a06757c008a05fe88002a080080f07621c802e4bac68009233ea04000462cb8c00060800bfb002dc080300801fa5003060802408026830066188054a14f9000240f1b48000c08000430800095154f510008083fd93000100802e4eb6c4002608026f50a45e8800a08052e500045c801a0256100034,
  0xe9304001809f65400120805071033c18805c2dcbe0006a0803b89004ac482dc0801d5300159c803c0801639001b5481e00764040350113b540048026b0c000a08059e30030a880080a6a18003c0800abd0a0a5080180801613003fa0806c0a6c2e5000008809608000a308000d30f8e85007e080259f002fe0807202b6940034080611b00024c800e0800313a43108800c8ecf6000581dc1f0001a18a90400100801d6304ca048008080111534f784801608005a7014be08044acc688000a1f329c00205a5f1400fc08023ad083d94801208003e505f488807c080c80300051080e00803637034070829e31e234001e0216480042080395b01e54c80e408011d1006384806e083e25d0000b0803a0800f4303483c802c11e85c0030572f5c0082080159b000ba080a808004c1028050814402b2d800080801af30d44c8801e89ffcc0046080017f080044f01a2b1002008001c910fd50804e,
  0x52ab0001e6a8554027c0a18940138034904000a1beb08003c5000a0001e08909d100012c806c3e40b400140823a1d00007482260800e59114a38802402e11000060813f3f0033cc80140800095080028d0339dd008a083e813000188800a4805c4007e08004e109dba880247217d0018803d5a00172080163d000e048048a3293c006e08004fd006250803a08005950a7a9c804808007271d4f3c80145d838c008a0558500106317214030832102c001808017cb002264805819d394000840c054004685d38800680807393000ad88114080006718c6808016083ab4008068700400460800b93017a48801207c9ec00605f34cc005608155fb0005c8809a9b4d7400120512a0002652a0440090137f5c00280800c11009b1c803208001eb04bbc080040838bab00004880aa080d60f00030480480804fa503ac3c8154,
  0x803fbf0015ac800a08001bb080021d02f371000e32cb4c0016080457f02ed8880360891bc50000248108267e7c001a228e7800600800083080022302703900224797540006048468004a0800139130b2c8022080015b0800371013771002a082062700021c804e081ddfb001260801e0805ced0033e48042080183710f3e0801a08005a7003ebcc11a072d180006036734005428ed340016080062b04708880ae0800b6f0049ec80ea333f180278321cb8001808005fb7be528817408034af014aa0836a07a91c0030039d74005a0829acd000678808005eda8005401c330001c080169f001a88801437021000340846bfd0000a8803605b434000c080280d004434804a08241ed00007080220807f61000774800c08663fb00003c8002086f95300013080060fa6ac0024020c1400880802c17002bd4803603abc0008008007c3003ec080602f470000a008002e7024b40828e2286cc00aa,
  0xe1300000ea2a5c40060148f9400360801625001208801e0a4f3c001e08030b9000ec080360819fd500025c803003c154004008012470020c4803201a6f0009a0802b3101d214806e66b680047404145800c002730800460800a492cdc9c801e080047f003b10805047ae5000a27593a40046080036d04fb60800208004090095b4800a2a46c8001247d56400149cf28c000c080235100703480180803ea101595c80a6083688002c20b0d0001619835400020804061000560805808011ab4274d0803e0205c40012a41b9000545a4528004208006d900832c811a2693b000101e2f7000d2080035b06d584804a2cfaf80058080011b014d48805408044c90147008030102c6001040752180058080003b1164a8807a0804b65000304841a02e6c004200801b830008808010bf976000540800139035f28801a,
  0x5ee5d8006c03a25000780801aa70092e080700800a8b10dd008080357a0001549e30b8003c080021d006ea0807811409000c219280c01ea0829ec1000108801408032ad001070807608b0efd000024803c08000894b225c805008343d5000874804c08079010035dc80ea080008b08004c103600100c80808dcb004810814208003a113e27c8122080187f05ea1880102c90e8005095e688002a0801091001034801e080055d060988803c080f755001fa0800a0b2224001e080dd9b000bd0804405e9e8010c0800259023850801e08002e30250a48078080432500057c80f008028c100104480749c2cfc0054080120d0169e4808e080336703220882be928f8c030036c0cc00800abe2c002408eaf7100001c801208013df0054d080423bcce40028080082905052c803c0803dab04ba2c8050cb7764000c9f581c008e084deb7000030801a01c334004c0800fbb02f22c801208014e701224082a0,
  0x5a908c004c3c27b4000e04d4c8003c084086d0001a0800616967c000a10000351cb900800e04bc04001208069e3000640801e080001d08002a10debd5003008000b31bd42c82da0800b470dfbf080020811c7100071c8030081651f0000ec8022080b263008da88012080c29f000294819e2c5bd800f801ffe800305a5cf80012080023b2510ec80a60813ba3002d4880440803cf1002f608052080d34300696c806c208ee40150087bfeb0000248084c97fd40012082b17b00040880200205a80028080143b0059888062b90b9c002a0800bdd1074d08018037900003a03264c007a080755f002c188136080013308001f701250500e00805a2f00fb3c817e0800ae7074a90805c086878010e08000b565f5c480120809b3500705880ac37746000b00299c0023e08003770eff948080080006d0256fc808a135c1000c46c63180054080472300c60080180d2930000608091f9003c24800e,
  0x8001070d2d18801c0800059080017f0bd78100a208018b307df7c81ac08073df000994818404e084010208004a90043c880ea080230b01b72c81f42d5c54000c088e8c100002c801c585e34003e081d699000110801815b2a00004082100d0005588044084c807000230800408004cf014ef88050205b680022080d3c90011ac80142cf1bc0010100004333a47c800ed8fac0002e41945400920808fb900334086d0218160002c080010d4506f88018082af01000068800a0771540048080864d0086dc801a080077900f8c080760801b3100197480a408005b308005d5003d2500fc08004696eb444800a0803c8902b3808056308cfc004e081db1f000338800a0802da9028fd4800c080011545c57c800c0803b5900195c817a0800067080099b02940100e60800955005adc801c9a49c4001e1c0440000e5d2f2c0084080065b006ea480580dd7cc0390081db25000f24807e080017b1770f081fe0800b5709269481b60800071068388800e,
  0x805d65015be080420585ac005246fe48001a0800a751f1c44809a0730b000300258f0033eafc95401728e4e5000cc1db21800a414e190002a0802947037ec4801e080025f013ba0803a0800f07041bd4837a08048ef02b538800c2504e0007008050ef00048080020803aa5000e54800a27757800780802db30997f8801e0801dc500411c80360800c9111013080321278bc00480800e9b030fac801c0804d2f00039c80ea05a390025e99d9d400ea72a2c000202fa200003008000e5040720802806567001320569c4000c06c2dc00020d2250004e080007f024004802a0808fad0085a0801e01db6c01420803481048de0804e080c51b00069c80e608058d300245880f6084c3610002fc820207705800080805cd7002e188012252b84002805211c005608aa8a300003880640800617019c508038240c20004e18e1940006,
  0x6c80d0001a080821f000364803a19b5e80042080cf07000174810a0ae6b00058082d77f00036080021ea2a40006086b573000050800a03267c000c0800e9500233480420cb9a0001808be58f0000308078080457d02d18081820ebd24006608023dd001270800a080015b08001a30e775d001408002510076848036080302308073880f6080c5db0036c4805808003557b70bc803c497754004208044bd007f5080a40800059076588801e080006703739c819e327a9002dc0800a1f30c5f88252080025f162bfc8004080232f002a8480260abe00007c0800293ad8a28802c3f7030001603d20c0020928dec00100809cbb00cbf4800c0800d7903af5c802c18cc4400d008012cd017ba4800c8a03e4001e1f1c400042076fd401740801127016aac81640800bdd005c148040049524000c080f743002e8c8050589114000408023c5004c44802a080013d0106f880200b1e38000c,
  0x9dc3780016080020900eb14800c08014b7000c84804e0800fa109e59880200823153000188802e0801139197124802408033b90145ec807e6880f800322cca2c005e0836b71000138803c0800727016f50800e080833f00d27c80ca04b3c000301adde000480800b8d053f70800e2acff400360807a9b004c78801608006472f09f4813a03dd080298576d0802ea080149938d05c80120832a3100008080a008007db12dbc08146bf96ec013808011c5207344800c08007b506da3c80480800581134b3c801c08000ef17ca0c801a1160b000243f9da8000408024f50298208048080009708003df043cb100c208000890263bc80100aad84004807a25c001a082ae5d000298801608005ad1d8e548018903ad400361a14200002096b26f000014804008007450051b48006080d513001590802a080470f006bc480300803901000b0480aa08012bf05ead8802205a2dc001a080024b006950867c5fa34800e4,
  0x5e504c001645619800380dc3a8001808010f141feb881980801543001ec8807870f508055001d2680276507b34004408055b10129c48006081c6750005f88010288228002a15464400240800af31e6f9c80240b15ac006808307450007ac800612822800240328c0008e081672f0002f4807408003e500955c800a228d980096080016708001c1028ecd00140804f4900185c80280800035080068309e965003c08015d700a2b48032080036d23a008806623cb3400040801675002c7c8062080236b00191080244e72c8002a020a440004082635f0008c48018080052706201c801e0803ca7001380802413f908007419b1d0005a0ed2ec0036080ce9900607080cc04bf6800a6081de850012cc8176084d1310001a08174080033b08af9882a60c0cae1000004802a0800281020a088084080763d002ef080520800f590275dc80ce08072d70005f080947ec588000c080080f0026708044,
  0x8213af00015480c6080020b00df9080280ac200000e080178d000d24804e080c8ef004178822e08013ed00d49c82ac0cbdec002a0800223011b40801c0800751036ca880500800c891f60d8801c080201d006db0804e134004012202033002ca14309c00de437c0000042d07c8001a4a692c004e08002b32f7fc880585659c8001e08004cd0e24648036080003d080004f065a314012080006510000a70385d50030080028708e314802608003fb033d0080041bf10800121a8d1c01260c70c80012082f6d700048c847a08006470114308020080113900d070807c0800d2b25756880380800f4d00c508801e8acfdc02200804855006b64816432fadc01067cba98000808000490439b88022080095f003dec8026082a33b0001d880580801cf9027678800c08013813867f0800c07e468003208c366500002c8082450630002c080025701011880040834349000270801408029c300585880460808a7900ae548044,
  0x800ae7554f94801a080fb93000728805e0801df500359482d6cbd2d001740802ba90c1728802c08006f70083b0803008016c3004af0804204fff400160800043080007103de0100860830a1900010c802208703000060803be100159c802c7bd9fc00520803a630081d8806214ca2c005401c22c002e080046339cc6080c20803a15001f6c807847f2c4002408016970032448036080244d008eb8804852d5e8002e01de5c00202a0284008278b68800ec080045d0035b0862801d76000080955700016080727100a9d4803208001f3080032b010dc1007c08000b50367f8800c51a950000e05be440004062964000608012bf03f1808078c53070003042e4f0016e0812e0b0008dc80c00d4ae40008081a5af0016ac80160807877001f68800c0800107035b808008cc1ff000a208a7c7700002c801e0b677000280805c6f0028e080385209d0001e0d4354000c,
  0x3a41d800141c4e30008408009ad0078c8800c09c95e3000010802e08130eb001e248020033f7c004e0801247157988801e0800c9d040b5c80a60803ee7000b70806c080021d00a218807a1cb6d4001008000e30bc73c801208023bf00d1a0801a13ec4400b20a4ce80014080121d0090e0801c081fce700007880f202653c01320230200070080001f080008989a30101160809e470006dc8282523eb0005801fb600002028834009a080d4f900037881be080142f0035d481da0ab047500000880400800409080049d003df900426a2eac001a068d80000a10f02c000c080015b05aa7480240819b7900036c800608000df06ff00805a083712100018c803008051a7001a348032080033b172dd8806a080103f02327480860259780076080018509a95c80f0084820f0001a481e808039950013348046081410d0010808128081f553000cb080281000059122b2080a81d19900080100130004608001d3161dccc00c,
  0x82bde70005b8800c08001c1042f008060082a8390003c0800c0ce35801ca0804483005884816608002cf00e1188002080136d002ecc801c080009d019644800cc4683c00020800a7f00c370800a081c4630004d4808c08bf9c500004c804e0801163122cf8805408048f7001f0080a0080003b0800049094141006008034c9059100812cca2d0800500db21801f6d64a9c003e274fa000cc0801efd01b6388004c21600001a080058100a5f4802e0800bcb014f108036081f53700078c8284080d55f000284810e0800bcf013660808885785001880800043076ac0801e080018501048c80041889340068304cdc003c030d3400400e7b0400961eb2080014080792b000c20817408005ad04a758804c08001bbb0b2608008081aa9b001510804008003558087108002437e04002e021930000c0671e800060800ed50760bc8068197a2c003448a7ac03d8081bdf1000624839c0800b990910ec80ba,
  0x153d10050a08001fd02a8a4818c0809deb0023d480460800f6b0218e8800602ba4c000608006bb1bb70080c6080041b0065948002a48c100018429ac0002e0801c3d03e10c805a080be79005eb0800e059104018c080095900d96c8012080048b03636880160801fb501746c801239d968001808130af003d08810208003b9008f34804e080005908000f10290e90072ae147c018c0801d71029a2480500d169c002a0fa168005e0807b3b000dec8036080065b055020819ac3b4a403ac0892af700006c808c0806737002c5c804608003350046b080664ae05c00140800c0b114f7c8048084484002a080e9ef0003b8801c08057ef01b6608012080083f0ae09c8086080007102b3708030085aa390001d0802808001a30b7780805608afba30000bc80b408174c013c14b4040092080138b00fd70800a04fa4c00c80801c8b064b2c801643140000b6089203f00010c80300800151080065b01186d01860801f0f1235c88208,
  0x800fad010704802ccb9384007c0805d9501e6fc8042080001d0800065570f010020080003508002dd09de4100c0019f40003408036bb000678800816a6c800820800a5717d96c800213264000103b466000080920c2500001080060800f430062bc804603c0a802a8080020908002230166a900f408003b30672c080240807591001a88803808007612172088030081d47300015880480800dc7075f08808408022210006d08316186fcc00140b2c0401422f152800fe0805b4b0003148046080889100279080060c59640036080015d0176e880563c5464001e04d4b0002e08071cb0061bc801208000a32c2890809c08000e301f5d8801a239bdc003c089cff50000dc8106080014b0fb82081a0080cf3b000da0804c0803347001db8801a9dbdcc0090080014b018f44805e0fc9d8004a33eb8400340809e33004bcc801e046ec0000e4008ec0010083154d0003b4800e466ad800a046c428002c,
  0x3e0680048080019902c338800a0e27f400300800fd300d08c8026207cb8004e0818b590003bc819608003f13203a08012080429d010f8c800881ac7c001e08001390f1310802208016db0209dc8032080296f0d341880cc08d273900007086120802b4b004a0c80fc08002770192d48118080316100d59c800e0800cf101446880347670a0002620fb54000c192ea4001c0800d5500f44480181d83bc005a0200a0001a2414bc001608000250800059a5528100a80ee3b000240801f91012348801819c0680002081eeef000104800a080043f0b05e080180800fd1052a10801208000a301fb9c803075ffe4004408073e70002b4800c070634000a4e13f8000e08047b1008d8c81000241bc00d4196d1400280a9c1ef00000c82e20802683008520815e24b24c03dc39ed8400c02851a40020080017f1800d48016080145900540080380801ec506667080181554200046,
  0x372a6c003a12c31800b4080f265000ed080b091a3b002a408002ab0214088050080434f00cb48806608000ef34c9c4802a4c6568003c03a37000ae170a94003602b7a800e2337fec000e08017f5006208802e02da4400500387bc0024101c6c004c0805d55000b048032080091d00a2f8800a2371d400723f3f30020c08004cd2667e880f4080128f087bd0805a08008530bf034818208038c5005968802e0a6ca4001801beac001808021b31537448008080016137247c800c02246c003a09b0a00230080007f1d1640800a58d43c00a81bec1c034a0804eb50069c8800c0850953000290803a03e97c002c03b6cc001e129ed800b408000ef033bc0801e0800287008aec800a080503f0134d0804e1241c4004e082475500034881b2216c14001808001672a3cac80b8044934007e0800683135e888054080006b02adb0808c,
  0x800427112bf88010080658f02620880a20d398c000208006bb03b02080120802a6d04aca480700800ef901758c801ec8676000620800eb7046eec8346060030007a08003d708823480d07b858c00de08001190a66808260080075100b240824a235374001202dee8000c0802f11035370800e6b193400480807fcd00f76c8078b045b4000c29441c000a08003970049088020080410900195880541bc5c00022084aa6100009c801205da9800840825991000510802003c47000361000011a855dc815a080394d004890804a08007c90052cc80840e11cc01740814ea50008a4803a0800043074568c3ec0801dc500952080580498300026080928d0001f4801608018e50016988044089170004008039eb0004508242080019908001b70950cd00a80c88340034080055d009534800c0803cf705d33c801208003370b0688803e01ce7c004c022074000808087dd0004dc803cb2e7340048,
  0x80220f00263c803c08553b50002148006080021d014878802ebf4dd40084080253d09c21c8008080040f0a7d6480040800a6301491c8026081294700058080e401d76800220b0ab4004a08010a5531da0806408002591bd00880060804e1900840c80f00356640008051a0c002a08933df00003880100800a6f027a388026189ea400e866993c02e208030ef01279882460806c8f0006cc80300808893001224800e0800269007840804608168110001ec80660800ae700154882c01552b8003c0249d00006106fcc00300800e2f03d9ac80120800aa903ce608046086267700003c816808000c101629c802c3b1754004608019b50017a0802c08006791e19a8800c080061f002530805408000432ab398801e0277c4005402ad4c00040800ed104d9c4827e08015bb00b36080ae2724f40036392078001825ea28003a08168490000b48048095a6c001a3e2550005205bfa40002,
  0x81928900024480ac080119b000f2480a80767dc006c0804e5f000324800c0872d7500012c8012080004708002ef0b2801000e029794001208001150206c0800c0802db301b2188016086fdc005603af70001c082ff930001388020084b48002a22d4ac0078085896f000044802402107c004c02e8fc04320802bcd00add083b04bc890003009128d100005080300802e37003770801855498000120b1e54000a870078009808009551e91e880d218782c00163ffcd80038080009503d108803a080f1550066b4802a08278cf00069080141f911800120801c451ad554800408007b50100ec802a080028334ddd880420800d8b0028148096085344300007880440801b9d0008f08048080069d01eaa080280800a7f331cb0804e0802e33002694808454e91c013a05fd880042023bcc0306080022d0800287026769009c0801e4f07b430814808114c1000120812e067a8401241b89640038,
  0x800f17086e48801e7c973c0022080019901e5b8800608192590003fc80141f7ee400660812cf7000658806008034c90017a8802a0802afb0107fc8102080116300925080180b8840001e02aa34026a5fda70001e01c19c0070055524006c0578dc00320800223021688805808014a10040f8801e03479400fe1af7d001660868b9d00012c816a081823300025081ec100004947c518801c0801e490048c0801208005770dc17c804e080003b0402008078080038b00f630805609784dd00002c805e04cc6800a2080043f009c54803208260b9000a00802258aba40042080076d018b2880620800f531beb848018073b4400160801391001bd8800e080becf0024c480c06df5c4001c0801db7008f4c8024080033dac7e14804a06968800100800e7100163882720800b6f00148c800a08029ed0022b08066080029313dd6c80fc0802ccb00072c80aa0806e9500503883c408033b90015f0806e080360700476c800c,
  0x8b829d0000248006037608001408045ef004c10805e0801fd30021248138086c3910000b4800818e2940048046ec4000c03c764004e212d70006c080080f01799880040bb950001a8e823c005a87e9680042080881b000ff48018b5e524001e0800ad9005b488114080118326dfd083580803ee10201c081260823b2d00033c8012083c24d000510800c08001370134b8802c055360004604ff440014606a84003c11428c00781cb00400ac080585b00155480ae080283104ef90802408193970016f8806e0805e85003afc801e081ab0100023080040800257080068500e5f900440809d9f0002608166080042d011b5c81440803c2900138c80140803577000a2481840809401000c24830e174b800024080c27b0004d880460803235011e2c80082bcf6c00d208491810000388006036f8c001c080076105a9b4802a0827deb000660807433b82800160959dc00480585b4001a,
  0x25c998016a1097a401ba1c31a000088716f000e80812ca3000240801ad82804001c15312c0002080349100217080a837d68004d408016ed027ce8812c08008a5042380801c08004090090788008060b08002203146400600800017a11864808a026460002408016f9006288803c0800b5703d1a08024080035b01c368808a2809440098886e2c00120207d000220cbe140030a1697c006629ed4000082c19b0001e758c6c003a01b180002c26bd98001c618ff0000808018fd018aa0807e08017f50061ac811408001f702946481305b757400600802383000e4c80840f7e9c002404872c06c6080230309e64080120800a3103701480300801edd02b134806808056b100b42c8006083488b0002e0800628555c004208010fd142b7080a026dbd00008065080001e08633e50001dc805408002952306e4804c,
  0x7db67400a4080a0f1001b648022080005902845880240805beb0273c0800c06e5c8001e08049ab00936c80140549d4001e33272800e4080009747024080ba0802911000de4802208002a10184f8804a08180a90001ac804eb37748003a084b6bf00020480741748ec0024080fe630001cc80be08001c1080073700ba1900a21d65ec0006132318005408009d906bac08032080250700385c804c08007c9005544803c2f337c0018107c7c002a0803ffd002d188080297898002e0804681001884809c080040900813c801408ad41100004480300800bc300154c81ea080014b0731e880f804bf2800b40800b1500280081120834efd00006c847a08017e1007f0880180c6798000e559264000a0807e6b00dcf880560a4284002e08000e301c9808018a51ad0006e08ab6e300002c804c08073df0061448020080b6e3001b7c808a08043ed00831880b208010c9007674802c31f84c001202a05800a0,
  0x434a0002c198398004208018a704c844802e04fa88000c089288b000030803008004eb1c2e10804e201aec00325c56300024421258006c0803bb9005d50801208000e317f714815c05518c0136c25b48013a359194005a080f563000760840c0800071537f1880b6080c7f9006004800c0800493005624805885eabc0078821a54001805981400560801051159f2880584f354800368f625c0030080064100738c80182cc094001e4735200078080d0810046b0801a080059f8abf7480a2a5f748000c43a060005408670df0001a8800408032770148b08030080025f424d708030083c8e100039083080401e000067a0d140016039d38002008003d70046a88198080058105c128809408004490add908030040c5000484f7d60004849f290050c6aa8a800400817ae5002448805c08013ed011e408078080010702ef90805e,
  0x8079570006ac801003800400320800f070fbd3880460977ac00128a9ac800060481a4003c08004ff01d7248012be7b50001e0802e0d01305c813442287c03c408028bd0c95dc802c0812f77000304805e0804531002070802406fa08000e08031d5003a6480e4080048b005bcc80ac029db4001e0800bf500273080020b35940024312a04001e14b108000408045610047a08024083058f0007f880080b04b8000422860000129d84ec00260800257049c70801609b7e4000e0804db3000568802826a918000e1893ac00a2019f2800d24994a40246038af802d6048e240202119f88008a08002930071ac800e3a6b58002202a0b4000c080215f0053ac808a08004073a9668802a080010d0b25fc801e081234d0016f8810e2c3184003eb7adb000dc779d78000602c5a40002081667b000e388004,
  0x8000a36ab67080040802e37000eb8800815c12800280800989a271b88032371494002e0805413006fd880a202961c00181ddda4003c31aacc001808061e100063c8810080013702550c80b008003ad745db480220a2708003024dc68000804a198004208307ab00023c801805676400700802d0700111c803008005a7332d9c80d4080011501cbc48012080a7650009e8800608016a91dd7b4802e080436900fc30803c08007610233e8800230919c005878e13c000291a62000280893583000030805602fb6400360838cb900015880c00802a5f0048888054037e500234994c28004613134c00080800955019d5c800a0800d811d4a9880260801ae31f9d448016080062fc7998080c809a5b00066080062304d644801c1397dc003e295c30000a10326c001a080146b009818801608001cf08004c1009b6501700801343080f54817402f92c01e4080013308005d1017c1d0050,
  0x821ca7000744800292200000c01f7a800006080696b01d18c806c06a2bc00cc35d65c002e080bb970002e8802c13627000301844300016080006d0800133257f7d01e8080091d001edc801e0802077000988805409e10ff000010812a0800191013b2480242cc82c001ecc9ee8003242b654002e10eaf8000e0a6dd400460815a5100021080060894dd7000024800e1bfe38000c080096b003f70800408cacff000018800eb43f4c005a081f9f900014880f00800f0b1222b88022080001f1dbcec86ec082f1eb00013c804008040670049a4800e0813c5d0002608034204318001208030670a50fc80264d663800280786180002042d64001c08000e92a8c9480b6080254b00521080524c99bc00304f70ac007e0800455b408d0802a08012b502e194805c08001d374441c805208a7a89000060801408012d102330881200800923082bc8802a01b9bc008a0436d00030,
  0x1dbacc00f0080481d008864803c080800f00038c805a165b00001c01cf0800060ef514002a080281f001608807a074e0c013c06c51c014c08007c9003494819e8ded5803e801c8a8006ca879800020080015106b2c080120802e19001834805233f7f80008062a580016300c84001a09c29800520804025001794803cc1adb4001208001f30800295008869010e423bdc002008024d70063148042080051100c3588054045ac0001e0802c77000fbc807e080043f25d978800c09c8b0005a030e44000c0a2fdc004c08009fd11984480f61325a00120486ae00044089f3b900002880dc0286e00090080001f1cb000806c0800cb50027a8800804a948001e1d0704016002fba4017a0804d27008fe8825208026b301ab2c80680800b11002254801e080037708005e700a499008405b6d000ae05b87c005405e9040034,
  0x35bce000d43cb438034e04b0ac00700800a570041dc80361d01300008080074b0065c081cc06d338000208000b50163f48004080926b004a1c802a180000573633880480f46f80078080008b08000b3029a4900120808fb300021c80080949d9d00002c805e0804b6d0011e8801a02d394003408005570eab64806210683800220800175080041b0144e500da08007c3094c00800a080004716dd8480660800a7f23dba0819a01e1fc0016080015d00f24080d80c8af000080800161070600801602b85400300801acf000894807429c39c02ce039bd00492080566b003774803808047fb0025f48036082a07300089080600a36fb9000010804c080036d072fa880080803fd300df88803c0800097053f9080606f3d9000520803a1500a1f480180615b400420800dd50019c880540801bd90ebfb0801e0800239acfaf4802c0809929009a048054080dc99000c34802a082993b0007c0802e08011d70017348014141f2c0018,
  0x285f30001e091ffcf000024808c08303830000948024080169f042b9c801008021850037a4801a0800b11af9d80800a0452f4000e1338b0001801a6600006080b2ff008834808a080023b10cd008070080178d009ea0800e08035e700385c80100802303000684801a08047a50013108046340fbc0018342a8c00060800c1156a5b8802c08001f73583708054080038f026f38805e0f02dc006203c02800164280940032080010702a2c8801208cda6f000014800408d5e9f00008480ec0800e35028c1c81ae6c44b8004a2579a4006008048010100f480fa0800b510926d081b20f62b4011406a1e403280801fe70007ec807e0801f9d082d28801899dc08001808008e10cd308804e08002a5006f54802a02af7800320b48b4001e1d9068003c0806a3700337080240801387001e68809a1000017080005338efa500140cc3a6b0000048012080109100b3388016b0841c00145e384c003a,
  0x3900000aa08d648300002c822001b204023642e600034c080229d001ed880f008003d120f538804e080006d2ecd0480a813e72c002c08012d100187c801c0811d5300012c800e08f90910000108006021674001c080103900dd1c801e0800611058e908014025e580006080ac4500059c80400800c95002d6c80020800e270221c8805203d77c009e24bc38004e0800d3f04d59c80100800b290bd2dc811608019fd00dab080fc080550700ada884ba08015c500aeb48062080024b16d54081f2276b2c0090080100f0228ac80460804a5d01a2b0801408001c10abea88022080023908453480664d6fe8000c3c77a000621fcd5400300804723000584807c080315d0011c4800608002f9005d18801801fe180026b8d29c0012080006708001c90571d900040802ccb084e70800617439c000208003d100d7008054090ba800880800305004b7881ce0801517021e64800208010b10148b88774070b400028,
  0x5949fc00bc080154101921c803c084dad10001f480be46eb280062080063d137c4480281adaa4000c39f8dc00180cf2940182080332b001b5880300805efd001e088096ab16cc003404ebc400443da86400220800595003948803808e2e17000058801e0801f9d0a795c807808035a10087d4810e1564c005100804465009b6080067ec82c0018139db4009408000b50800313040dc500121fe4380018dd3d48003005e90800660700ec000e09c62000461edac4000208b282f000050800a081348d0032dc806c108fcc00060800b9b0029e8801e098674b00000c808a181e180060080125f00cc188014454360007e057794005408216910001ac800427ac44002a03a4a0006c0800cf104e97880e406234000203226000028080bc7700621080060803cb50079ec802a594cf0000208010a3001444800a080042502a8e8809c,
  0x800577040d94806e080a5fb00cc38801c8933100006080d4e30008f4802609f7cd500000880280802683002da8803001de980030935e98000e0803c6500191c806c08007f73b1adc80666c08d800103af878002462bbc0019408124b1004468816e080aae9000cec8298d5bba400022a8d98003408000710257a0809808002d707849080640802f09004338801809f7df5000018801e02967c00180801d69003b04806c081141f0008ac8020080ea71000e14803c169e34007008003b908004cf010e0d001208001390204d88008080136700ce18804e080276b008d64807c080690b0002c480fc04a12401b2080348b0177b8805408067df0107f080e8a9c9800140055100055608000a308000e303933d005a0401a000ae0805abb0006b4801208087a90053a080121b2b1400024c2128000c621ca0001e24964400242d9b8c001602a150003845d0c00004ddc358005a,
  0x84dd7900024080240800185009678805a08003c7003d2c804808000ad03df448012080007f0de5d0805c08030fb033cb880480dbb180442080008301d094808017917400d20802831060be0801c0800a6713a62880660815d9d0015e4800808005ab01acfc801608005d5935fa0804e0800f433d118480020d76c0003c9f47f8010ec28cb4004c075474002401c56c003c045c9c00060800d1f0bd948802a080122b004a04803046413c000802eebc0028084a4eb0000cc8032081bfd3000130802e0c429c0024080103d09888c800208064c1002038801e0800049073fc4804608016450292e080980259f0006a0802fa50007bc801408004452ae11c8586082bd6b0001388014056600001c080295d003c488096080040f0ea0e4805a0ca03800140802f41000a4080660804d41004244804e0859999000088816808106c90001e880c01a409801980801e4f019cd8801e0802d0700ab94800cb6eed40010,
  0x8029d700a0f0803abdf7bc003e08001371339408054691e88008208003590046ec804e0800067080006d0510d9002608003770c2fec80640397ec000c078da40030a427ac003208003e50db8088018080281307746880b808072e3006c7880ae01ea5c006e0fdfd0008a08086a5000c94800c0800b8900271480580800f31290b4480080ae32c018c0800a39008b04800608006470128e0806c08001850d03a8835408000df080017502f4e10034080205f17524881dc0800bcf01898080482a7ab0003a08026530190a4804208015250e3748807eaf9d94003c27c75c003642076800360f0954004a0800137080025101932900582699b801920a96a4002608000e51fdd58801c08003fb080060d004a41001e080c8930005f48002039f80002a08152d700182c806c08053fb01435c8034635004000608003e50d82a0802a080010f01cc148048148e24008a0800259024c48801e419e5c0002255b380034,
  0xa34f400032080101f0668a4802e20f4000038080030100d7f080221387bc00e0063d3c003401c7dc00d412448c01cc081a8e100033c800c0ab774d00000c800e0810da50001308004080092f0022c88002081ee1d000fc4801c08002590800337013015005008e1a2500004c817e0535b001ee02372c049e0801e7105fca88036185774000ac1b4c80036081c41500017480b4081a9030000e4800e080169f003b78801c0800a39329d30803c08001cd00ddb8805a0800907d29e34804404435c004c080c1730009e480960800b150032b880920800b5d0074cc801608173c9000e58801a3c6574001041af0c001408006bb20963c808804d364000c0822391000954803006f9b4000e0800e57001c28804e085549900002c81740807bc700082c805a083eeb10000b0856234779c0006080341b026be0802a75ba840086078440006408001e700e868801a0802e5701bb0c80fcd8fa1c004e,
  0x8f32d4000e08211a50001108060109910001e42d04c00700810583000264803e06072800300809ce9000328802e0ec994000e080003508004ff047961015a0801aab00294c816e049b9001aacef78404280aa39c01840bf514006204d620000a08002bddde10480260800dc9009a408022228f8400304419fc0002080eea30003f88046029fc4002a04eee80012080e8e100104480260801db7005ca88078080002b420a18801803ad08002408001df035b608030087208b000080802a080ca9300026c8046080378d00ee208248080bbcf000590804c08003a90260e88054083b299000390800608008412fd21c8008080246b11fadc801e062dc80004029250004e131f64000c0e2404003e0800e9b00b7408012423bfc00120804b7700039883060945c403a0801b7c00061ef0600020080005908000a7bf40a100b4053a98000459a3900018,
  0x801d2300f6708064851fe800363614ac00020886c5d000088801c659a60000c0339a800060800685021ffc802c8a54f400b2080492b005e80800c01c0c80060080cdf1002e6880260d96dc028c2a545403aa43fed001c6080065502e52480b6084ef2b0003288088080fd0d005d48801808223cd0003788044095f1ab000010801008026c30c6210803e08053f30166ac80460afa280084080048122080080ba08023d510dbd480480800b0302bc14802604e7d000060800f7f001a6c804e0809c2b000418801e9841dc002e08002f915f390800e28efa4004e100dd80090725f68001002401800a803e29800560800c61019f1c80ae0800fbb60b660817eb6bc14036e64748800d808015410ffe48822008018b902be7880c008015f7075af88012085e54d00018c807205a6f000f08d5bb0003215820c00521fe58800680f81080016,
  0x2c9240004080417b001d348222c7930800c201d494000604a668004c0ae6f000200806aa30007708010184830005c08017f501ac4880ca08005810090e4824c08003df05cf1c837402788c00300807a1b0027f4802e0802fe70055f88002080067f2d6f04802a0800517003f50800a080286700195c803e329c60006c0800065171278804c0801181087ab080249137e800726f9d44003c0804c55025f8c803e02981000fcdd6158002e0a139a900000c81bc5fc43c003e01d7280030080099b004bb8803c0728b00006080127100b924800a080258d0023d0802408005f30167e8802c0231b0009a19760400b4aa070c002a080159b0084c080567c6e7406360800599003278809609022c500001481b008b975500001c807008087dd000c2480060803347062430803008000a309f2d080c20537ec005808019310ec25c800e025a00000a0800935047124800e,
  0x1a71ec001202a5a0002c062698001c089c10003cc8e0380048041b38003e080092500c3d4804c03dc5c011608005511b0748802e03f5dc005608007730035c08028101670000e080385f0185cc805a081e60b0016a08010080011b080015b05e3810032080472f046e74805e0800d2b0304e081760800fd9341f1480cc072a94002a080ea5f000a5882380805ad3002958800c0800623071d0080720380c4004a080010d023518835e0919071000024801e2a0bd0001865166000144acd6800240e305000300800c7373945080100805c750009f08002af4dbc00405a438c01da0806cc70074e88246081afe9000924809e084c1c30000b080180803b9f008540806012ba800048034210000c3ac3b8000c08630d7000040802e1d478c003008b47c001e080ed6b000c7880f202ef54001608122d5002268800830923800404641d80122,
  0x804aef015e40801ed369ec0054083ab5f000054801e0803ab7012ba08008080229f033c70806c4be24800520802ccb001a7c82fa0319e0000211a0c4001e0807295002060801e080287503ebc480580808a6d0001d4800c08089b300309c801808260ef0000fc807a085e6ab0000c880302cb018006608062270163dc80f4080561500501c831206f90000ae08b0c27000024801421456400723da00800280808909011268800e0800b5d10343c802a01bc08003a0800251014db480020657e0004208001f70081c480362656f00088080260f0736e0800e0800a570757b480361ba3d8000a086fc470000548036056c5800240801e8f03b490804a0d8f4c013e080037304790080b40de96802acdcfac00370080013d074fa0801e0800511003aa4809e01c768008808ba4bb000018807e122f3400560b7c500094cbc808004a122fe400428aa6300016,
  0x168e880168080010701add880b4080157d03d3b0813a0809a7500cd34801e0800115044920801c08a832b0000188026092c2ab000014800c080509303496c804608003c70b3c58805a0310d4006006030c011008001010460b4819c0811a13001efc82be01c1d0000608d4140026039fe800a00579a8002c080429d000700800608000bf02ba8c805232cfd000027cabe4002a0801d751bcb38834208001a501f81c816808003f50ac87480246f64fc001038a2ac001803d9a4002401cc8c00305721e400740802cdb0075dc802e08021dd04c0e080a808000b50800191071a9100fe18378400a808002c50187cc8036080170f0013b8801212601c003c038c6c000a08005fb0cf408803c08003ad080051100d47100561c5554006a081963d001110806c02440801220461b402c84b050400b0bb7e34003a4569f001da080bd6b000cb4800c0800119032b8c8072,
  0x8002ef071da8801e0801279000e1c807e0800a6f9e65b080500816cbb000190801e080062307ad8c800408000478ba8a4802408004cd0546b4801446733c0012a642180024080099b002290801e080b8850001e4802408033a100d2dc8102029368021c0802d1f000970801865050001a260066c004886c034002a1058b8009e0801529001fac82aa1346e802720804229004a74800a19c8f0005a895224002a08006230433f8805034682800063e081c0016080003b2559908014126ad8004e08011d10107b4800408003fb00717c806c0800f9500675c8062084bd80028085382d0001088098038e78005801a35801b8871d9800c018fda800be12cdd402ee08019b50031b0802611ca7c00060b6fbfb000008801c02e800000882bef000120802065009e148022080023b3c8118804e08001b15a837c800801dd7c0022080059f101c5880a8,
  0x8005a708b900822c080544102b278800208002b302f9448102022f6000301080400088993150003609777c007208120df0001208012080028103c3fc80180804ea100cfcc804a0803541003e68806a08004cf031b54800e0a83aa1000008802a03f5fc000a04272000c00a41600002d6779400be61aa60006208001a5023a9482c808035dd0011f4837a39aa980030132ad8003408011470a7430800e08004d520b2948018203434009c08399230000bc80a60800ad9001740804240095c003208000ef010108803c0801085352be0800a8cdb4c000c1a0b1400060804fd9000c48809607866c0018031a94040210a508000c0800b1b0f6f90805c09da70f0000088012080035f2a53b480120821d970004d0801805b880002a0e1c4c006c22f7d4000c3459ec04a2080037304ada8806608003a10f3ec48044080008308000ad131e4d00340801607000e04802a,
  0x806e3b003e74803408030bf013e848030861a74007e0800923001fb0801a08030d100071c805e0415800072613b2400cc04bc5405701baee4007808010732aa014806e080370300b038806a050334001e0808fc9002418803e1642e4000608003d101c940807e12d5bc00367b71c800400f784800260800f7f000fdc803608001af01cbe080cc08019c70063e8800c08001f302ca1080480807fc9012be080340802033061c08804a64e82c000c15a25c001c02ffc40086080201d029c688060080014b3e26a88022080002905ce8c809e08020b1091e8881860800cb511312c801e0808ce90005008022083a4f9000144801408004a336f5bc808808007b501b95480e003b8c40172080f1fd0004e0801801b75000f20802f4100fbcc8012027ff8000a080052700327c8014080556300483480641da9cc008c080402b007ec480460800065080045d04440101c4100017b0abbf88034432db00188,
  0x134d000038080006b022330801c08002e3080062f009bb9000e0988fc02440803ec3000ef482f0080254300b014809c0800e7d02371c803a21e028004208182e100053480c208008cb02f560807823dc70000c01c228002a0807bb3000434804e13896800be08901c001408025cd0008fc801e3c2dc800301518380010080df87005bc8800607ad3c00f05a9984032410000432c2674809e0575380030224f98008a207a94007c0803f3700c4748074080fa1300012480100800a6f008bbc800e0a1abb900000880522aef7c00b602252802f4080001f08000717a81b100b8081d70100012081523b6dac0030485bc400600d18f40012035e88002808285c1000558802008075bb007c488058045b5800080328480004080009d0469e0801e08017c9000e7c800830da44000a0800071080085102d241006602cc4c006e08729fd0000f880581fcf38001a,
  0x8017a500199880140801505004ee0813cd5b44801521afe54016013f43402be0802f5700cf48805a08012971d136c803e51008800300d8b4800663078ec01f0086b65f00012c8008080033755f96c800421f42c005a26b080006208014cb06b594805808001cd08005810126fd003e0398500036161f9c00720800f070ad740800a08004b10142d4800e080017512ecf0806a09d1df900000c802a08008ef0034f8803e53f344000a080f763001278804402fe9000181179a0005808b8b7f00003080268f72bc009001c2ac00d80802eeb005adc85d0042e0c00161a77c8002a30fdec0042080044f009f9080061341e4006008004e1bb37948014575cec00580801af3006354827c207774003c089943d00006c8008a11a2400100801afb012564802c171904002a3c91c000461eb8bc000608025130234d880324cf7840022,
  0x6da5080024141db0002602030c00064d6798004202d8d4000a6c11a0007845d8f000267d315c00600ddaec00640a09cbf00000c803866574c000a0b0bf800200aab41f00000880100821c01000138805608c01c900002c802405ba2c0052a2a7a0003e0800071087164801c02b0ec00260800107080017b04876100640800089061b48812e0800305502c04849873f204001608002e371eda08044081b6770005d882ca080125303ec54819208051df02962080220803af30095ac801e2da2600066080092301782c801208001c100d0b0800e080119b00bf1480460a0a88002001abe8000a02bbe400181045d400320cc9a0005a0a9edc00221761d8000c080ba29003870805a08024fb00104480240805461006414800e06c4480006080201b0e6b0480580808c5d0008c4800608022ed0200708012080028700bb74807e0801b3b1697108024,
  0x83f20300004480280800dff3697748036080071f002370800633fa8c0012a321800030080009508dae0806c08067df00a0088068be1188051608046df0036d4828e08010930011f0802e2701a400140802fa501d8c480820800d033da4d880364c859400540801f67009dec800c08133c300159c8006080045d050af080086e1f20005e08037c9000d8c8026aca4b800460801ef700279c803c080001f08005cb0d247500860801a0300f538807201b08c001008079ff00669c801a0808dd90009108004089ab8b000018806cc012900024080d0cd0001c8802a161994002a0808a5f004140803008010fd04c860802a0802e85001854800c08000c565255480123e5650001401b988019808004e116ad28802808020e70667388738500b3800060807af5007704803203c2d800067b7eec00122874e8002208008ad00233480120820c710000f0801233e5bc005a080095901a32880320577b4002e,
  0x13217c002218b508003647247c005008046c70017bc800a0336180012080021d070e548090342b94008a083250006208009e30058ac8048080b1bf008bdc80065e4b30007808179b9000b8080840800bf511d57880180860a8002e14ad5c0008516cdc01b441421c04f20800b29055050802a0801aff006a44806e1783a0001608016f907b294802c0878c19000034803c0812d25000164800a143970003e53cfb4001c04659c000e08001eb00d88080120995c11000014800ac561d800200800b51011d98806a07be04001408001fd0192ec800c0801885002e7c80362d4ce800cc0800241018e308370095a799000030809808000610d41208066ac60e400763330d8002008002950155f880880ae7c80002cbfda40076080acab007f688014044bc00072099b10700001c8064080bc4500018c802008002bd00b85480a00827fa90001748014,
  0x801499000d1080480ac820005a0800d5501997c841837433400a808049e1006e6480f208015cd0df388800a0ede4c001208000830beb90804a087f6a90000d4800a08003f500c43880682ffd68000408298ff0008d0804208024f5008f7c845208020ab14f5e880180801d5d003d8880041fa190000c088add3000048805608f80400300806fcb0049dc802e02a4b0000829c62000940aa7a800260801145519bd480480803e6500157c800a08000670800089047bf9003e080348100482c80527513380144087496300006083ea032eec004a044698000408a5ac1000030802054f5b0000a3822b4006208a441f000088800c078280004e545c240090dab84c000c08093f7000f34804c08335410000b4802a02fdc000263334fc000c03aba400060800e9b020d1080340824e81000078806ec814dc01fc0800e2708018482c6080044f0fb9a880540807577017060802a,
  0xea36c001208007db038fa08018080bf8d001890805a08007c3cfb52c80140cea9400a0080163d02102480aa0800dcd17260080b208001e700b61c805008056710196f480040800257080038f009b35004207ef9000120804e79002afc801a1998e8001c306660000c08008bd003a38800e080501b000d24808294e8e800200800eb1394978801808760f9000188805a251c0c000408bb00100009c803c89eb3c0018080aa6b0004a480021dd9100030096ef0010608000b508006530171cd010a0803a1500ee7080820b753402640801733037b84806c087f39f00003c801802d15c02d06f50c400ae0800053962e808158080082900d150801e0801e8901495480fa416760001e08007e10113f480020875e000121dd37c0024080015b0800283017c850004080265901125c803e01e0b0000a080017f063f54801401a3bc00400837fe70001ec8032cd3e70006608030a90139fc800c036bbc001e,
  0x7837800540801a0504980080600800287429cc08014080555b019fa8800aa9058400540807c8b000f6c81629aeb5800ec080221b0e9ec0803c596b28000a08003cb0fafd480020800515764170803408000b5015c788096247bcc00240324fc00726c12f001e001c0b0049217453400380801505054a3c8016081ab0001ed5dd4c0018080012500d014800827edd4000603a948000402052000bc0800b1b0025a8802885bc1800a4041fb00096145dbc02520816763001580800c080048b31c0b880288ad518001209f77400380c41840010060414002608000e3016f48801e833c0c007008f49fd00003c80180845f4008c0cbabc001c080539f0004bc80140811f7500401c80fa19c020008a080083f2b15ec801e059970006c019ea802fc08014cb005fc083a20330ac001608013df073c508006,
  0x800df30739b0800c080099b0040f8804208003b3012984800e0baa78003a080c92f0018248008111b84000aac55a00032080154300802c8082075d6800e645799c020a08000c70385b88040a2d7b8000e42399404c808485f500003480100815bbd000aec804808021f501da2480545fbe9c001a1bc2e0001c024138000227a45c005e08000470d3e48819a08096c100683c801c0802a130241d480025177180060080018571b1c880480802ed3000998802808001c1065ad8803024e7a8005408c94d30000908024162fd8002a082faef00078c8102080bd95000a50801205a39c000208001910d9058809a0801145001a3480c6080094d00ece880e4168b4001105f3ba000961ac92c04ce08010af00111880c408a87db0000308014142598001808010e70013a8804e080063d01e2e4801e0424a0001608000a302193c8026051ec800285306880018,
  0x1a16a0009681ea1400fc080078d00239c805e08127df000240805a022374002c07c1d4002418cc74000c08c6f4f000014804e08273f10005d8808208003d70cb3dc827208100610018d08244080010d0271088074080002b08000e91325e1002808010c10696908002375c64002e080273700f15080240800623003d08801a080529d009a9c806656e14800a6080006502a2f4828401f154006c01e9ec001c1103ac001e621e580006080993d00dfec80680802a010005bc802e0805449031770801a0466f4000411cebc0054081982b000c9c804aa59ab800160b3814001406679400ea0801391000d10807009489002840800a1f009de8804008001b100aa588084676380000e08006d306f6c480e4080ac93000b3c80a665f73000180214e00030080024b072240806e080044503da2c805a08bce87000050802208028df029ae4801e0282f00030048db00030,
  0x494e28000a03e034003201fba0001208246410000dc8016184230008a080465d001a048018082880d00009c8008027cec00340800c11019b6c803804f04c00480807beb004304807e02b74800248d25d0004c02bdb8007a5180b4005208004d5005ee0831e02f94c02d2080023b0ea5c0804008000ad7c4c40823c0800d851e3ef8805a038a04002208bad00068080038f00530080165bd4fc00080c70fdd0000048052080007f08000c50718e1002c0407080030080245f0a1fa8803c14e0f000700800f530cda70805443792800ae0801a21001974805c080a5970005cc80220800aa9002250804a080074b044434801e10c640007e087e09d00003480fa99687003e4080010702a58882a60804d6b00413480840800af302325c8006096f78001e0a40c400bc081196f00091c8024099af4007e0d2eb0000a38c64c000c08099bf0017048032,
  0x802c390b1378800228c654002808004cd01fe0c800c0ff4d4000e033e600018025a50004219faa4009a0801b83003be8802a0de27c002408006fb00b964806e2f15c000900800bcf00a9a0807e081816d0001048208045e34049a4dc0200040786420008c080023b00cba8804602109c00e60da09000661e6c74002e080025903ce8880501bd898000a024b1c003c82619400329ae36800b808012d1000c4880301b0948007808004c70122e8802408000a30800199092191004a3dc40c00a60404d000020801253013f4c801c08020a10047ac803660e268005c080025700a1b082700800cf701805081302c3af0003808462d90001c0844e0486fc002a04df10001e08001f7014fc4800c080129700e2ec800e080030108004ff005fe100102460c000aa080033d25a4ec813008042050049a4810a0803121015f98800a2ce65c0026,
  0x80155f0026a4805ec6bee0003819b8300166080c09100483c80c8080aa9500041c80240f3d6400722b1b18034e08745ab00005c807c39a5540066080fb3f000b288006080d15700297c806e0800449003f208052027f3c00440803923000604804608ad680066102b9403364be4f0003c08004a3006a98809c080002f08000f1250f8100082525f0000a0a59c8d00000c8002080b755006248801e080004705026c803c08644d10000dc815c08037c9019f0c81f608008f9176100804a0806661000814806c08001610f604c803c04e54401020805527000f28802a08012b307307c8046063a6800924cb214004627c34801ec08001dfdb64b0808409f7dbf000018801e08053630009cc8030087c0a90000b4805c5b161400762540b8000808188950011388046080051501439481260802335014e80817c080817d001ca88076042edc004a08291c70002c880242d08c000b808004e112d1108114,
  0x80025902ac40802a080319f002c848018080f787001544802e0800b9302f1608006081462900012c805c7c9ed4000a031cf800120800199074cac802a15ce10008016ae900354083301f0008f8829408001e708004d500c6410012080051503cd84808208001a300cbe88032080173300364c801cc7d9ac001e9246c0001808b93b7000030802401e0480048030a9800121a3544004208002691a6e508086080e90f001d2c800c0dc47400a8080051b0313fc804017169c00320800b2d4238d880ca08043e70105b481440800053080078b039475006e08007c30095c080100815eb30007e080680804229019b70800603b00c0072057e200004080085900721880b01058a8008e0804025000834844412d08c01e608065110051d8802a083938f00030c8002175e50001201ad74004e080329f02749080043b7858006c09e610005c08025130019a8804608003cb2de3ac807e33fd50001a,
  0x80130d003d1c801c17358c003208004c704f9d08016080b327005004812c080671f003bdc80fe080040f020a7080f60800a9320a34483640800acf0015fc800c0bb674005a1f73d000060800035105d748008a302a4001e0854f410000b8800608f294003a08229cd00049881340800eed0473b08208080ffef003fc08026080085d001ec48016080003b08003730bdd09003e08000b508092480e2084ee8003c08009a300a290801a08011d101d92c808207270800440800f4d005f90802a01a12c00b421562c001208001df0484108016104ebc00186a7454000e0802351008d28803413a67000cc080008b186978801a0802501008b6c8004074cc400a4080018508003d701ba8500d80805945026f6c80c4188d840072161c880138080024b00c28880c808009491cfd18803a080694700045c82000eea0c001601e28801a408004b101deb0801a359f14031c083db9d0000548050080266506b27c8012,
  0x100000b964cb4801e0805e73001208800a080e1590001748024080268f006b1c80da035248001e059c9c0232114b58000cc3f1b0008008050ed002f3080160800a6701008c800208011fb063500803605b3cc01ba256f2001b0513fc0017a080ac270022ec826a0801acf0511c88018073db8004e0800d8505cbd4802c01c42c005a080ebb1000220803001a9c0001601d52c001a08206ff0000a0806c080661d01ea588004080015b0800347010c81006e0800709004ea481060801a2305074881aa047bbc00aa08d4f000c003d55000608a3a3000400820a4100039080ec3119c8000608003d1bef7fc800a02338800081581b802e208138cd000b54812c08032090009c480160801147260460801208023a7000ec4800e080002f0800295145c61005808001cd0484b080d2080010d080017501c17d00441f976c000408389630001bc80121cab9800480ab4980068d665b80006,
  0x8001df080028102ce7900041b19e0000c0800517015ee88024734c4000080800fb3525110804608000614f8fb4804a0a4bd0008408007c304bfe8801808068390006f880340801e1306da10806c809958007212158403da0831a3b000080802408d797500003880060800115153ca4800a0800a49044e08800c08001d377ee00807e0800b9b90851485880685a400560942363000028804e9fbddc002408002a50b66cc801c08032ed003dd48008080954b0062fc800c0800137080024109186500120623e0000a0804dc9000b0480540804f7b00057c801219c50000f80802c0f002030806408132cb0003488002031684004e01af18003408001eb080026b00bc4101b008014b701b42080060800f0b2c865c81a60316b8002407dcc0000c08002bd00c5a880540800de5001e80815c1ee078007008012230ab7688078086cc7f00004882a8081c267000128817a0809017000314805263d47000180800ab502e3e0800c0800709055938804a,
  0x80015b00a6b4803c044a7c0106a734780086080b8af000f0484200813b2b001c3c81800802f4b00187c803408013ed04257c805408002f500aee480121a3508005a65c1e4003008003f503f69c80020467b0002a11c774004e080dae7000800804c080319f0004c88024080024107d3a0804a33884c007c08012411501a480d40865f4008a282748010c0815d370003c080e418ce5800360830ae700053480321db4c80010709728000608002a100b4fc805451120c017613ef0804560cfed4002408149c0010080327505f0048012244e30008a0800f17068a9c805a0805d05000d98808608021130b681c806467911c004a089a6090001008016b0555400a808017ff023cf48042023700007201a2bc001a080068544d2c880280484380024080008b0800355042f91022a08032ad001634805e08001850165c0802a080206900549c80022489380060,
  0x807115000f98800a63ea54067a080016f01699080ae82501c007c07e42c00142440f40042080bf390065308012130a5c001e040310005ab132240082081c7330001f880920807aa100056c808408000c134f88c80280807957002a6c802c08009e30c914c803a08003f5439410801a02a2cc00403c7cbc005a2ac4f8000201b2fc002808009ef05e224801a020f80000a11aa44003c081a07b00210c804a1ab9a001360812707001e2480180800dc90034ec811a01aa9000a8080006d08006490270c1054c080509f00cf488008080628d0004b8800a0800653009a448008341f5c000a100000d5973608026151dd4002a165bc000828beda4007808002ef080038f009f250162080259f0086b880c60800aed01365c801472d54c0084080b051002644801e084b1ab0000b080360805a1702528c8006105688005808007d303f0a88044080335b048260800c08047ed0005f8801e,
  0x80023909633c815e08022670036a083d0080000708001af3a23c100140806b890006b880460802581033a2c80de080011544d9308042080022d0800755007915001a08011ab0343e8807c08002f507b060800203111400820800727004f38800854bbd8001e080158300110c8040080f2ff00225c807a08001e70bdfb880b82a1878006e0e851401380a092401b6083b32f00011080660800c95006644800a0800d1f01f5908084086dd8004e3f6a74002a08007b50676c8804e85d5a404dc8e0bc400720e53a0005a080c1bd004afc809c08000e901cf4c80100c45cc00f22d3bf000106c7590000608055070004d4801208007610037e0803c0800eef00c2b88032055da4001c0249b400c6080020b00f0c08050035fe0005a4175840054080434f0008ec800a080006708000b50588310030422d90005008006473b3ad08070082c915000090804808014210107408096581ba4001a0206200084,
  0x845c550000b4800208002dd007f90801008009f50eef50801408475570003f8802808002812652a880020800d0305684c800a0800a617a68e08050b516c0003a0801ec70544ec805031cc3c00c016b82c01bc080044513142c825808005152e3b5c800a08001bb088650800e08023d500301c801e95ae0804f214acf400ae08a428004ccb79c0001208006410540cc80060c9ab00048080003b168f00802a0847017000444803c0889a7d00002480300800eed01ed5c801ea152480032080858700349480164494a8002a080010d00ff9c803c0800a7b0f96cc803002775c00bc1bbf0c004e288a88000608566f500004c801c09a142500000c80080aa53c002208000f11ec870801e0801e2f01d0ac805404740c002a61f3c800080801b8303c5188022080274d002e148078080432500929480141fa60c014808009e3012714819a054d58003a084c07b000114801e080010d08004c701b889007e,
  0x15cfbc0252083b09f0004a080f008001af00b380815683386c000a0800011080002525044100180801393000d5080420800b9303843c802601e340000a019efc00060801241039360806e816484001008ea63100003c802a08003b9015030801e02a234006c08001bb080022d00d8550002080ef4d00014880160805323003e7c8060c64044017c0803bb904a7f481380dd98403ea0414d001d208107f900189c80aa36f7b80004080539500399080060446c4005a0800b5d493ef080020a84f400e4080079f2fceac809008004a310f79c803c1032ac007e08c05ab000050800a3ce6dc002a080e8370040f8803c08005cf09ec70800608000710bb86c802008015d7003a84805e08193db00013880305224f8003c5fffd001e80226a000dc08016750044e880eab72a2403c80801dc5002ccc80240804a570046e480181455740016089ec33000060830c49db68004e858e4c006c,
  0x9f8b0007008000bf02ba70812e08070bb00721c85080800d2b012534801408011270d34b4804608560650002d0800c08190a300073880140801e4901bc70803408009fd00c6a8804a16ff34007c081a4c50000e48002198e48004c0ab9000008081ed81000c7080a06881d00036022c44001e05aa68005a3a4f7c00440835c7700006480780800e213cfb2c81685bd89400a807a144002e080028d4b6d208018214bf000180803dcf020a00800c0808159012e8880500a0725d000008801e080468103d77480a828ed9c01c00800c415e9f5c80787bba9c000c0800bf50a2054800808005770a0a3c801c0803d0301989c801e0800101080045500e0710002080222504e23c805808002650526ec803e08011592a1e80825808004695ede908264568318008808011f50279788038a0dba80010362bf8002a0801d7500204c801a2289a0001008093550018c0806e06f7e4005e158ec80092,
  0x182cd0008c080801d000ec8802a0834d0900010480040e8eb400c808186b3002764806a100000b5cdca880120830d5d000414802c080042d296d44803008002650086ec80a005be3c001408002a573058c805e476b6800b40804f8100a470802c08006410e8f888060080c401000478801007bd6800f267373c00e4080217d0083cc81180812701000b7c8096080696b00a05081a60c1569900000480ac0800eb70018e4800e0800e6b3e6e90800a08116fb0018fc80020843115000118802a080015103709483cc0364f400d008008ad17c3f48048080ea89003ef480c20818293000338807806c7a8005a0801069123a94804c080050b016e0c8008080be2100943c8030080160f001aa4800a0808c81001c98800c0ac380002a0f569400260809cd900a72080b4080cce5001528804c080010f038520800e0b5204008e08002815536f8805408012fd30bd008042080ede30001d48044087f4330000c482f808023e3000b64800801ed840012,
  0x731bd8006c14aaf0008401a368007008c6157000048808623877400f60802033001910808a0817a7d0004dc82a608001a506bad08012089da1d00001c807c0a8171d00000c8006636a38002a0800abd08f64c803208000c143bf70801c5ec5a8000606c15c0006022ce0008c0de1e80084370c4003180802f0901409080d808004a900b4a080f00805a77000a0080340d3ed8006c929dc0005408042b50008b8801408003e5019e7080540b12b6b000008800a14ff34000c08000c108000e98bf3bd002a084ac8002a8e47e4003c080ea71002e44801e0826cbd0000c0809c05e5d8008a080f56b000c84830603ccd80032c5c44400a81bcfc400120ced50002a08016c30842ec805e0800151080031d01ae81041608004bd004ed4800408007cd014fac802c07b2e4001e0567c800161463c4005a08001f7292728800e28930c001c0800d8d024354829a,
  0x152660004e080877f004d0c8072080010708001c100f0e1000c0ccfe80040080312101f128802c080036d1f6e108060080009501b7708070bd08d000620800727003524813808003d10611848078052a6c00dc02f2740200211b9401d408e82a3000014800c0fa0cc00065116a80022c9a3d400601eb97c003c089ec93000024800c08012b5098634803608002e3009108801e5a4dac004a080178d0704088022080302300dd94801a2a1f60004008002ab00bee0800604bd44001808ccac0024080021d33ce7c814009d6b402e00b072400b4080020b08002b303e1b500681d6c0c0078850a44001008086d10027cc801a08113e30006e0800a0800f31017124804801b45c0074080922f0004fc8124020ae40002080dfab0050d8800a0809ef50001bc804e08022e501e348802c08021f100518082bc080046300abd880360a334400540801843027da480266d89b800c0,
  0x842e57000044800a01b408009c080013300f420804a20e1fc00e8080006103b48480aa0803c8500fa7881ea080022d1458fc813804b15c005a080b713000510804e0800101696e6480320800a97044cf080040807589004ae880a8080023915b298800203c944000a08003290251408060080020b00a5008068080495501127080f00800a7f029cb0800408166990000d8802a110f94005c0220340030080161500f8fc805a08000c7500758810e0801b83009d6c80d20b9168017a081873700124c80780801ecb0c0fc481ec0b4bcc0066080289f024160805805a0f001f2085c8c100006c8050200944002a0803be10014c8801c08053ef006ba080840803cbf000e888008211e88007e08009ef0084ac803a063888008c0743800052228bf401bc08161fb00291c807e07009800140de34000d0081d8390007e080ba666eac00fe0819bad0000d082501299f0001e08010790168fc801a,
  0x800e2103ae3080980801fe103cec0800c04781800540804be3020d8080e202d234010e0b8aa0000806ed1000a2283bdc005a081c9af000088808208000b308000f101b38500540801e0102525480185fe08c001e0801229071880801ecd2b1c0032756fa00084111928006c3a310000f00c772000dc0801b6b001b4880da081489f0000dc82e8081794d00289c811495b924013611f670005008012410029908022080287500156c805408000fb034014800608003e511f9e88068080036d01bde880168b068c008a06a0380018048a980096ad49e400245b57bc00a20666c0012e080099b122504805208001910096c0804208008058ba9ac804e08000c50181e0803808018d9011b108096089c83500002c803c7470bc00220857d1500022880960806c73006cb4809c0812db70017948030038b1401460801d4b003ec880c452ddf000bc08016d3002b2881e6,
  0x249ea00050080004307888080120811cb90007ac8006080023b2cb7508004084e73d0001f8802a08477c700039c806c3dc734005c080321d0009d4806008b8cb70000148052545400007496c6880052080014b13be4c802c08158c500011c81de2ab6a0013451b96800760803145070ca481100806e3300088480c60948bbb00002080240848aff0000388022087e8b7000024844c08018e50e2bdc805a082dbf30001d8800604f814002e080010701d2e0800205c894001c086f28d00003c8030607efc002008000a7176a4c80280bf52c00140207ec004687fb4000540800455013878803649253400a4047794008e3dc6f8017604b32c02b8080030500653c801c22dacc005aba468000141ca6f8011e37a13c002008006410457cc8036080013d00b870803c0a33e800180801a7b02f078802e0800f2912eab4806003b934001208012b33d5ac8800c,
  0x80013d08001e70aa88100185512b0000285aee4004819257400122f3ca802340806ccb002b9080ea6d6f0c028e08078d300934080e408001cd080035b011ff901720800acf00f5dc80120800329059cd08018798fc0008001e1400028c0df50004e3a0cbc0018080ee63003114801e2b4da80038080683b002618808415ea500082051504001250aa98003808fc1801960800209014f64801840785c005408020fb09435c801e080186700e1a88060185b0800600827ae1000bb8804a1257a4000439273c008608000df01657080ba0c4006f000004807008034c90014dc819410229c024c08041e700555481e0a9019c018c1f80040010d6fb54002c080280703f2bc80c41d4d440042080033d5799008054080024b04d1d880320813b2f001184806408003591b64148036123fc0002c1eab38007608038c502f184804e1ae9200060,
  0x3cc4b80270080020b1bf808804c08005ab006ae08078080733d000ff080080a3ea0001008005991d58c0800e01ffc4001008008c308d4ec80360801f0d01cd5880540235b0002a0802f0501b0cc800e08001bb08001f3009a0101864554ec000608011a5060a88800a081490f00285c80301cc1c4006008181f900141c801a1116800010080350903c5a0805408cb44f00004880a80f9f48002a08001bb0094bc80085a04ac012a0800059623c7080c00818a7b000330801e16563c001a29fec00064080010f4c0cf880d4080061f2f0030834608019ed053874800c080281f020a6c8002080134325a578810608001b7017a9c836e08001b72350c0802808006f15a4e9080320472c400f60800a8b03e56080ba0800c914b46f4805a02dbd8003a0218ac0006d27908001808014450f457880420807d8d0011048002081e0b30015408016084018d0000e4800c08002330800277007eb5003c08000bf021dbc815c0800a7b00309c8066,
  0x2ac4f0001c0800053034a888044048ad0005a0800eed00706c8016080083f008370803010001c1010b308062080352d00043480b408005811b34e4802a0819b25000230800a1ba83c005a0804c330083b8815e8386dc00d20bd3f800040800d1f01e12080320801d3900bb24800a080036d00f3d8802408000a708003770178e10026232bdc007c0802d4900153c82540b4a4c05a605f5d800120801d87002744802a05e0900006746d14000a080536302427080481e828000060803929006eac802008020a102a9f4803c0ba194002852074c003608000df0800223022201001a0247fc00160409e00042080bd170001bc804208331c30004f880900802a7302d5888042080300100057c80308cabc4001e08002413281b8800c080030102d6c080180504f0003608012af04466480200801d750007cc819604ee580086080d939003c0480a03ceb2c009c08069010008ac815e023e8802d0,
  0x810edd002694809601c9e000120803bcb001224800c2d8a9c006204c120008808014bd00f99080a2080033d03fbc480320801d5d0013d88046081150100012c80441c6ae40042080037702f6b0818c080079d00b1f8802208009770230348038081d34b0000dc8012080392f008f6080900ddd40003a0800a572f19e480681458140178b3a0240078d746b40152081eabb0015588142080634301cc8c81520800e2701d03080902fa290006a08013d9052254801e0800a99004c20802c0ad888003406f8a00212219c44005404f6840022088665900003080660f93cc0008028ed400520800b65008a908056080986b0045748018082ab1d00014c806432fe5c00ae0812cbf000b70805a080546d01923c8398906694002a050668000a080013d00bf0480180806fe30032c4801a0235a0009a0823c5900006c81d408015670011dc800207b8c0003a080ca01001704803e,
  0x802897001614808a08013bb09108080020508e400366dde7000289fb4c0000205547400122811380028080002f0d3fc8807e870444049a080041b003d28817234e1ec017a08055a90003c0805c1122380034155be00014d02e6800301e9c08002a080017b080044301186d00220800f25002700805a4e102c001408031b106fac4802417dbec01127ec1680168305ad8000c080055d012930800ec9857c001e13824800100800d8d0145c8800e37f6c400900800175023a0480360816dbd0001708106200000d3c2e74807208013430159c0800c0804bcb003138808c2a4e50001cc216a802be086c8e100003c80320800281a916688058080025703f1f8803e080120d2c086c800a08061cd00f34880089f402800ea08007d3128b8480fcbb516c03e247c8c8001a083145f00030480242f0a44014e2a1380003202624c0028,
  0x1d1bc00e40800709004a24819c01b99c008a082e7350009d8802a08006410caa34801a080db3100026080821292640020080065300da5c800c812a8c0030080f8a100053c806c597a1c00bea21e90028e0801ec1001974807a14d0400058080110b22005080320801ec504b01c806c237b0c013608126d7000618804e0f00e4002008000670740a4801203dcb8000a0802dc5000f6c80c006c69c00f208018b9034f7080ee48b4e400c6091632f000018800e1d73f40042034b08002e080f19300249c80744bcd64002a0b107003480803f410064c0825e0a72cc000a080265301e39080920806d4f000a7c803cd6346c000408170710013d4801a0800ab5ce4098802809354f3000018804e080025f0d4e1480501ea4a400be11a450008c22ee48006408025d90013508024080059500784880380805a1f00056880e20801169004164804e6ccdf80042,
  0x800d1f0c557080640522a8015e3e79ec00c0035bb4000408004fd002de4801818ae2400147c387c00160815bef002100808608023ef000934802a080041b024860807c9910980018080796700ece8801e0836da500006c800e115060000a080cab50061d48006080224f001800800607b0540030066ec40074034e5c007015b9f4006208044fb00eca8800a0800ed100b124803c0801645237eac8036aa9310002a080051b10866c80240816c390000b4805ab25fc000aa08013bb02240c8276080286107af80827a26eefc026a08a81310000d8801a08003011da85c8004694a7c001a08004e1003d5880360802467010714802e0f0d8001080803263035c7080140c79280034080026505aba0809008010fd03bac080381db5700010353c7000200801d7106c7108010080fe9f0001b080060806c670002348018080045d0fe3c48020089224014207fa1000aa,
  0x67a61c001403881c000a08009a39893e8803608000c5080019924b2d5001408023ad0012bc8042080c15b003b20803601ef7c001608097870002b8800823b918000c16b0a00024080033501862880701b283801be0810a6f001e2c82c2461e380266088b5eb00001c80f408006830036e48020080018d00a4a4800422113c00b6080010708006cd00dcf1005a01c7b40016080050321b31080f2029ad4006405d1a4000e34ca08001804f168008803a6c80068580b280084118f10000408001af02f208808c027910004608004430069fc80420869b9b000060807802fc70001e080be09006f9c803c039504008c08715490001848058083fe9b00024c800208e8d6300001081a89b886001b00804e2b000f0084be6104fc004c0801cb704cf2c800c0801df5007aac801a0806e93001460801e08025430d000480360430e80024080753b0007f08082d0fdc4000e,
  0x181f48004213450c002808013eb0241bc802aa6c710001417a938001c09849000660880bb10000fc8014080025f01673c80120803653000b18803a037c5c00aa08000bf0d6750800608017270f0fa4804601db08006c080003508000650fc48100960a452af00000c816e03d7b8034871e48800203181e8000c06967002ce08008a501541480f80e46d4005408059bd01382c80a608007cfb84490802a01f464002c08020e30021a4803607a758004c8cc460003c432618001208309ef00005480300800871bda0ec800808041ef04877c80040800de70220a4801408421610004ac8198080096b07f68481ce8917e800c4080085d6320d080360808d910080c48038044bac001e4286a8009c080033b080033d0096810022617afc008405bcd40530080319f01528c806a816300001e6ec3ac00600801a2f0129e480020817d73000200800a080413b054384809c,
  0xb1900000e01d6e4002e087c0b70000a88036080120d0c3ffc801e080026bab1b6080420841ba300018c8042080008901e7c880240c2d3000680800125080017b0c554101624d419c066c119f74006403f5c4001e786d200008080eed5002530802203ccfc00240e7a2c001222a460002a8bb99c000e01be3000402067900006083440f00045c803631de38000c0800427367fe080020814ad9001db4808e039b400018080094d1d7c308006080a6e70003b4800e356a98002e0388bc005a080cc8b0002b8802c080002b0934008018047e3000580203a00086080220904b6ac802e0803ffd00aed8804810e8580032080062304416480821131c00078080103f014250803e06a1240196259428069808a1cf30000888070276f780002080bfdd00059c804c02bf74000208000f104a128800408c1f000680801c2d00b5608024,
  0x81f26d00010880f208125c9000b2c802a08000530c0ce0800a04a9c4003e3bf750000a0800e0902b014802608014590015d0802e545cdc007e04a478010a0807f4300373c814208004eb07fa40815e03847c0084080b609005e0c802e0800ef90050a08012080187f00804c8020026714002208121210031f8807e0837fc00260804045003af080cc050fa8008a05290400640803e09005d84801e09b28000120f85740036080205104a550800c47d048011c2a19a0013c080097106bbf880060800d2100648c8030080335f001d9480140800f4d0017b480060800b570a19a8815408046e50007e080ea223e6c003e9dd870001e08000b301aaa48018080a3f100ced48022a5be20023008001fd10078083cc4dc67800040800283092160803c08044ab03133880140803ca700acc080900e61a000a6481f44001e0803d850040688038081313b0004d8802a08cfbf500004c806a,
  0x1671a4011401b63401120802531000b2880ea080207d004a048090082e8cb00024c80060409c8000c2934c000860807027001b4c80040fd02c029059da540018080041901b6bc8006093919300001080ba5a6b6c00700ed72c00980ed52400100802f7d0595748090088adc002c0804dcf007edc800637a648006c08002bd02b8108034065b3800d8d8b5080002aa07f4008e0804be901f398801808027170013f880f2080e0450014b48496ce5f08003805c828000c08010b10016f0800a08b7a3d00006c80120eb48800022a274c002a08ff5510000408088279b10002c0a3e631000008806a08002810086c4805a4d5e9000180800eef4dbaa08044097cd8000608020b9005cb4807c08042b5000c248014080475100e89c80a0bf3e14006e080038f00667082ce082d80b0001a4800e080047f100e88801002eba800f00804be3000e888120,
  0x802c8702ffd0801275423c002a0824709000078807a080021d079a8c801c09ed5400020d8c38003408006550076e08030080022d6fe580802a08000c708001b1026cc500300bfa24001e7fcef000625a05b4002ac4610800580803be300f708804440f6400052080013710200c83180800185022494815c05337c0072079cb000aeb1b3dc005408001330bb05c80ba0800607b6968880480809bdd0002588282080438d00060c808a046f50000225c03400120800f4f00aca880520537fc000205b520001878ad90007808014b102a7c08042081d95300095c802402c54c005a198ac0001203ac6c00040801faf08c7fc80380930be500001c8018185b1c002a0ee5a000780800bcb002d708018080397d003100805402c878005a2c0e54023a7acb30013e08008ad005d34806408013f331ca048018080642702465480420d3428004a,
  0x820d2b0001a48026080326f0959808048080031d03a57080644867c8005008006553f428880b2080035b0362c480e6080bc23005218807e068b0c052208ce18017408099cb00bbd0801616a8a4000c0800115080025101ce9d002608045ef018f20801608000ad0bee84800e080d3c900050880220800f530c8454800c088af1d000114800601b210005a08051d3026214809801b67c007008021a1000e1c8030042b7c0012080403f00778880543a230000089dc6300064032238006c080141b003cf0803642503401280812adb0001f482202cb20c006e07ca68001c080c289000240802016b500002e39759c001202e380002a08000b30e453480e60800a1f00352080c00c6b2002a6031e5c01e410000435642ac805403048c000608c4061000018800608000b50662c480021ad0b80006080096b04781c80602abe9c006403486c002c0801d9f001c948016,
  0x810ab70006b480a8223d04023008000ad018974808a0bc3680012081e34f0007848066171a88001c080003d0f2af0804808002a5099a20800c0fe778001208001a50128f480260712b8007821e2a8004808000b32686a8800406abf0006805024000040341b8001a08017cb0080e480f03b68c40016080003d183cd8802a9f4dac00840800095635034804e080116f018f00802a0804eaf0002f480143f7a240018080026b04510c806419962c000206ee88014a0801ea1023a64830409b5ec044ccea8b40058080011b011f1c80d2080001d513600801409d0a8003c080d7b1000e60803c0a6748003608008e90064048006683530004003267000140800f0d012d48804c0800943d7ac30815208053db011fa480228da4e80026080036d47e1cc800408000b50194048050036f4400040662040018080166f075b1c809e183b20000a,
  0x8003fb36fc5880a66b09040044021acc006a0825367000450806c08002e30d3308803c080e3e1001da0804808021c10e71b080140802e070181588006228904006c0801837000e8c8010baf4bc003290acc0006c0af1c8001608007ed072fcc80145470e400e4298b34026e082a1db000b1082702075d003ae08002c535b95c800e0800a9904d6c8803c2e86e000240800fbb622d98800c08173210005c0803c087df110000388006080042703b19480400ce7e400600800f0d00159c8068187c7c000652d4a0004c080009508004fd019279003808010a510e4d88064080008308000bf6d0291000c02d4080032218c1400240230cc0048080016708006d300f5b50028082157d00030c8018080009701a10c800e0800287005da0800c0801de10027888004193a40009608029ed003e64801e080097700c43880c8080017f016a988198041e48003001c1d800583a7f5800b0082c96f0000b88406,
  0x38e000064080017b059e98817625c94c00a0080a715004404804203c168001408001b10402e080180b6b30005839f780000c0803c4f00316880380e3828002a02cee402da080187f0ef7f084b80808e63000280806c08004bd05ca288034080010d024cc0800212c7c4006474802c00080312f400282122bc001419a08c000a220e48001496fd7000340835635000198804402e7c0000c08002d7006278807012c0a800ba0cdd340020a87634017851cfb40014080a1fb001ccc809008013ff00f164800c01c7cc0028087ca57000024809e086371500003880120800ed13f0d7c80360800c9100951882f82d0d38001a0800329070544802a03d150000a080137b0123b48062080002509b848800c1bba40002e02460c0038080c3bf00013c805808005a724b03481d40802513004f74824e08000ef85c78080460aa85c000e,
  0x80010d10cf94802a0800b5104355880f4080c4c9002d60811c080a2f700384883de27db8c002a0896955000028805e080421f00302480540822cc10000e4803208002d71158b080f61f90940064094b6c300000c80060881d000020803b0304ec1c803c01b30400164b7a88007e01e654003c080035900693c80b408000a702952c805a08007ed1245a8800c0800c0b1989c080142e35f8014a0aec34004808003f101433c8022080006702bf50809803200000dc08000955cb188814a0802ee706e3ac80a40433fc005e08001f351ea9081bc0802429053478802a081154f004674802c080180728f3c4804cb682240072080043f0243f0803602fff400140a3aec000c0801147001c1c80180466240340085814b00003c802c0803f8b00064c808a08647510001a8801c08012792dab90803620eb3c006e08023d5000cc881081f1638012c080229d0299608130080038f009f00803c0520680044,
  0x803aa50004388018100002bce2a588074d2f82000300f610000045c58d8017093b728001c80dd2000500805d67004940801808217c10000d0800c0621b80064091735b0000308038cfcec001fc26089800020800b57001edc80e8080c7d50060e48038080230b004534806408005ad2a1b3c823402240403fe24f5f8000a08041b703561c800608004a301dda880200800dc70268e8802e080016f080082300fcfd000e0845d2d0003808084080808f00b19880ae0804ce7005504800609c890000601ebcc001208003710072a080666b98c4000a0803bcb034800800c0849477000198800203f7fc00608ace9c00402e93440006082e73f0000788062149ce401f6251e08024c0802921013590800208001af04009c801c793f8c004a080de83000680806607ad7c000a0801795000f60804217640c00202544bc001e154660001e080c8a10009dc8024,
  0x51588003e04ea6400e265371800cc02fbe00050115f40004c0802ccb0910c88018082da4f00055880080801a170068688318092c15d000038827408b27ed000030807830ea6000143ec4680012080029300c3148066084415f0000f8806a08016eb02b6a4801a0808687000ec0802233fe940326209fb0001e08b3e1300001c803a08003ad98ef808044040df800a008507cd00007880500802ec30087288040056718001e0c34d400382c5fc4001e0800059058bb08036080821500029c803691a0f80004080164f1f93b0802608019490124e4800a0800377009330803603a1dc00600803605003354800e0809e3b00074881200806809000d78804e1b326c00be08008db008610814408000ad059208817a080065301c86c812202947003820899f4003e08114350003b0802a080161b1ef9dc801e080006710280080280850581000030802c74bf48004615b1cc002a,
  0x221c4004a096bf1700002080100812fb3000240803201fcdc0034080049301a4b4802c01f6f4001c01dbd4000604b138000e0800233080029501708d0046c3531000140211780060080238f0023a881b00de4b8007008060530006a8804e19206c00144230c400a20807597000400800a26a60c001e080092b0f9db080060299f40006082204f0001c8809c08007eb05a960802a0800151080025704a67d001e08001b10a4190808408074e700307880922cdd640130080302903f39c833c24cd5c004217fc5801381ee178001e7a079c000802dc040066080be8b0026c0800c081f9fd000ab8803c08000c79b03508096080f47f000bec800c1d18bc002815f83400260803d0d00f85080b4488018009608058a90198bc80d01e65f4002c059e9c007e03261800ac29571000de0236dc00ecb8e37c001c080017f0d9c5c8036,
  0x81b5bd0000e881b60805707002edc80600808da7000284800a08002ef38b09880748542f00022080e903003c5480c87fa78c00a00b522400780c87fc0006080b819009120801e08015410037a4801a086150001621203400081fe6a40016080632f001bd880a20800cf1006e1c80083e2f3400b2080035902ba7080cc09fa6590000188300264e28008c9b65a000109ecd0000aa0c61fc01eaa988e800c206d864002a18a00000368a6554001e08032590049a880340805e31004830805a08002ab063d44801808011a12fbdc4803209c9853000008803c08005651e4d50800a0800eb900a94481020dd7a8017008d62010000288084187910001e05416c0010801b94001a0851cd10000e0801e0805b7900b6cc802e084766b000258824808096a90005a8848c08095cf00056080189f167000b201e8ac003c6bbc8c002a080002f06ba008006,
  0x260e0004802915000be37e744023608023b10020f881de080059f0e07fc8018080c8d50004bc8020147cdc005a02b5c800300680c8000608285f7000afc8108089384000c0821233000364801e064ec8000a032934001e0805c2f0007388062299f6c000a0f66f000080805c09009b0080941097b8000e3a3dcc0028288414002608016af008020805a0800a6f20dcbc8340286fec00560800d2d003440804008007f701b3c080028ed00c000a131268000812a20800885694a800de0800647087dd48186080019101284080020a7dec00ba1efe08004c0800b11043d10804a70db84000409bdcc00500800a610016dc801c08017ff0842c4801808000df080046301673500e4080009d0334a480ec080010700fc14829a080008908001910b0e49014808008290409f8800c0300900014083851b000518801e07d704004208001d38031f88108,
  0x80c81d009648800ea6646c000c083a0b500004c804c080022d08c8d48002080dca900710880b21d748c003c03ca1400966ec940001e080c3e9009a7480500800599019ce480220800623841ce082a801a470031208001c907f1fc8028100a7c0048080489700105c802011d8240006080e9b9006400807608000b5080016704d49d000c08006b901836c804808009a906414c80d408000c703086c804c08016f70f94d480440800f4f002aac819657ae78007808025d9003a388038086a5df000028802a5287c400060800b891f517880460803e11005f1c8006394ce0001e080259700291c80620800511003620804c0687d8005004eda800360800ab500d30c80a68d807002e80801ca512b82080f6133e3c01380849f81000294805408011f51a1084800e080017f011cc08040080042d02964080060807f1900129c80505147ec0036080ff2f00090880c001d158006c2c0f5000603771d00018,
  0x325578002a1a22240138080007f01c6bc801a080035b0126b0803c0800c61005e88814808004fd004d28804a029704006c0ef024000c11979400c00637dc00f604d2d8032e0803c35027a5c804a0335380006081b9c100082480be0800083414000807408062a5017818800408000470321f0808a0588e400020866aa9000188803a080575f00108c807808107fb0001ec805c073e5c009a0800ec31749a881bc080cc9b00015080e60800e9501ec348028080384b04faac801a080391d024e60805e06dd04001e080732b00742880120803edb02781c80263b8ce8003408000e53faa7080680cf5c000583a299000080800049080004f318f81003a02d48c03c208017e1007be880540803923052a60816c08199450017b880140801e4d0aeca0807009ab000062036554006a0802fcf0ac578806e08001512ecd1480420935df900002880360a575401480a82ac007a08030370074488040,
  0xd1088027e05ab0c005a08003050082b8815601f16c031847463400a2080013309a4c8804e8d811c000a0962c05000018802006cec80058080006b0847688002080007f080015b02690d0088080009708003ad061ddd000c0887757000054801a10dd6800040800eef01f290802408faf01000018803c08002930074d0803c0808e75007b7880540349b000020801271002a5c800a080056502c3288026080016108003f501b08d00a60266a000d40388d8027408000fb024c90819208010730014dc800e0317f0006a0800907364d048080080715d0184cc84d2080028108d19880145c04d000100800ef91168b080563fb7dc003c0c8bc47000004800608002ef1ea960800a100001d6581648008096d94001045aa040012069b58000801b238003c08028bd02d370800a096d5c00c608004a3007a70814a9f40bc011c08136130001dc800c0402dc00a056abdc002431cfa4001e,
  0xadfe60003a0a8d8c003e08299350002b0801e080035f2e0d6c801c2a34d4002a081d6bf0001f88062b088c400640a1454001a08007130489c8803608003b901fba4804608045af001ad081160802f51000d848004082a8fb0006e480382e843400c601b500009c0e58c800ea185ce400540805b97010eec8156080017520132082d00800751004900803a56b5fc000208000a73cef98801c13e270002a0808c470055d4806008001250800233040e850036087868900009080060800481113dfc806c03a38c0428b7d394000608446b90000d08004033fa800c608025010260348020080103d1968ac8012080040f004bc88040080018505d798800655233c006608000b3080016139c841003c084fd570000a880424ead3400023befc00016993e1c004e26428800200feed800603860d8001604b12c002641ab000052147b34005a5eb25800f0,
  0x802e03000cd880c211ee74009a08017ff215310806c260e0801a40800fbb2e10d080620800e9b04d83480960801517000e20802408028490005a880dc080009502ad208074080167500561880b80801e9500076880420802a1d0410dc8032080609d0037a0802a080667300177480dcd3088401dc05e64c000ac74bc8008c04183000a6080006b025eb480260805cc900ca1880c65a41b4003c0801367000d0c80400800e3500249c80ea080759d000300821816bd10016808006ad004400802e08414950000b4805c080d5b900079c801608069010081c08036029d6c0014080014b00c0ac80421c6c280024080641500faa0800a08164c30006cc80fe30f950004c080013301d718805c080d43b0002008046024c3c030073125c007a080085d41e18082140348180060081e1bb0000788102080a91b002c34800c031bb4002a0b5698004408180170000a080ca0800d0304047c80600804261002a9c8056,
  0x88bcb500005c800608051350002f0810027f5d0001a080019908004bd01e85d004608030bf0220b0807208075b9000894803c078dec003c0800cfb002f34800e0800f4d08a3a08022080330704dd54802a0855a7b00019880f615014401ee0818ebd0001c080c6080025100739480345c7384003208000e5021e98816c0e343000c20801039000fac8028bc9a3c0024080891b00023480381963fc006c17dc64000a02149800b6080997d000ac480720d24e8018038d87801ec157fd000280801d230481e0803c179a18000608006a1bd25a4802608002c5007010810e0bbfac00400805a2f0002f480063655f800921b7b44012a08003b9441bd0808a08000670256d4802c1fe0040204080055d0030ac81a80805c39010b3c80060802ba300ee20802008001d301bf208066080d21f00091c804c0800ed101055480120800097181968801e1d951400180810e8900363c80481c3d94005a,
  0x8040eb0040808024080802300034880de01f1dc000202fe480010080894d001f6880320809a91000a3c80b8080195b0008f4801a25b7f000dc080009d08000fb031f390026080de6d000734803408097d90016bc804a1fa690003c08873805f40803c35005270800c08010bb01b2d881e0413408001608001b700e55c8014080161503ca6c802415406c0034088c87b0000b48030080181d008cf480ba0800265756e40801244eb3c003c082d35f000054800271dca0001008001d309858080301354e0007e0800eef002c948072081d60b001bc0802a086946300003c806e08001b7046870803a08be6cd00002480020497c8001c08009897873e0800c135678003009acf80050088d43100003880283d4538004808019b50ed468803c023550003e1d029c0076033c48001e082974002608004ff1c3f0080a00800abd2ab1c0801a08004b11830ac815a08021b5007968803608163d90020048008,
  0x1f43c02141e78fc0084080059f084a7480324dde8000240800b1b0d18a881120800dbd1f6fd4800808148d3001c1c800c82519c00222d0288000e0ab7dc000a08005cb86f6e8804208004d500a22480aa3dc1200064080ddbf0054a883e0c1b268000409b4f0003208006a105775481002f6124003e7af8d000a205726c00f019d2c40028068f04001808009eb0f8c34807408000a3022a6c800401a8a4007208004690382f8803208009a300970c802e0802527004338801808038990022c8801acfd5a4004008859c006e0800e7d4d165880060803dc902a4fc80221b6ac8002408002a138052082f0080026b359e40800a080018500d94480960804e05000780800808005bf00407080160801ee304499480c80816f7f00085c811808002839f996c839c081039f000fe4829c029c9c004602b308000244301400181987f4003601ec280034,
  0x800dfd00bebc801a067cc0000a6a09a40006176a60008a96bb2c00d80972bb900000c80e0062f8c037e08001bb023660800c0ad4b800100698e8007a08674c00c6080d4dd000f2880040804601003ba080600c8460004e407cc4001e08004bd0da92880020800b5122abdc801c08017b3003fb4801e08025e100e430801408003013d5368808211e83c0018080102b00b91c801e080018d08002a107ff39002a08008ad03704480a886f85c004e082211b00016882e2145e84006608001c91e92b881580807e010003b880dc080404500048080541b60d80050acb8d80070316758028a2ea144000c08000e3186cc4802e0e44b0002c02895800120803a510008d480040be3bc007208b11e7000018805a08030c7009d7480aa3aa5a00036080b33f002b9c800c080002f13a06c80040291fc001a0887589000020811808002e3078f90804208027350e2824826c,
  0x81fd41000324800e243e7800d810f9a800640801cf302b59080180801ebb0564c0802608048070019dc801c08117370002ac803ec57c400040080049343af4081620b96940146081db7f000bb080283f9ea0008008002dd080060d006921000c08002d702478881300804681046728811c0801a210629908078287c00001026a8a0004808022730013b080545c908801dc27fb5000b4080e1830001b8805808003c7038448802a085e20100003c80020828fcf000580801c08002f91216c88018080065b008e68808c08016a91c5b008022030dbc007e080063d1dae408146080016f00d69c80fc0800e6b0176bc843e0a1ec0001615f48c00320800d1f02a350801808030cb002c008088029310000eca027c00227aa6300048080002f080089f05fa010062080e93b001ae48040a3a60401be20e640011a08359830002bc8052097e48002401e72000660fa10400182a828c0018,
  0x806409011c988018080059f8885f8801e4a5294004014d72c007e04ec9000c00c85500098c22a2001b608000a702392481fe6deea80004080134f002370801807dc4000680a1a3b5000010800c0802bfd02d448801c0808189005160801235037c014c1bb824011a167170002408005ab00458880340809fc10010808042080b50d00018c801a08001cd0b50e88036080949f00068c80d608016db022cb080420c4ddc0108080844f01470c815009c6c1f00000c80180800b510128c4800609924000020812ea500178480220800a6f1f2e28803891188801124fa8a400e40e1f0c001e080819d001aa081b003bd00031a7e580c000c08f67810000148090040d0c0144084197500005c80403de3cc002a0ba5e8002c080016714e1608006087327d00002c80181f5a2400a2081178b000820803408003f10231d8801a354d54008404b5b4001c,
  0x22f734008a1c9f0801700813ed300015881440800bcb161e10820a1036c401c285101800ccdc486000f608027af00b654802e0ecce800c0063a08002a13677c001208011d7000f60808423f2c8002c083c751000080800c0800b114f37d8809405cc40000c40fa8800720804d810032f48128089a57d00006480fa08002ef0d7a008026080184d012f4c805a0a6d00000a05f7b4000c817cd400301c305c002a08098050005a080c251385400d0061af4039008001eb00b9348018080b39b00024c802c081a9950002fc8010080038b137d548002080e2bb00037080040802e3f03b0b8805002310800040806c97001080801408008a553370880488621a8003a08000c512705c807a0393a0003a087414005410218c01141e5f9400d402289400ac080062300faec807a1542c801e4080006d2780a0802008000f1018e208054,
  0x841015000114804e0782d000300800b47001470807a0800047080014b622dfd046c0455640042080075101b0c08014a06618000a09f0a3900000c805c6205fc0012032fa800240845d790003a0802804437000f64772dc000e02ca68000411ad80001a08057af01027c8036081fcd30001a08046080b92f00075c80920ac0700120081a8d900089082ec09922800360800b1100e9f480129c9798000c08002cf0fed90800e251c54001e08003f100bc0880460811a55001aac80500f0124019208004450841e8803420e6e000120f1a7c0018080218500432c80742e499c03cc046c5400120ee59800160e9ba4006608015cd026af0800e080551b00f524804c0800125011cdc80542e2ce40018080305b00170480300802c3903b0c480720557a0000608009eb01101c8026270db8001824d0a80070088dc9700013880b00c78080106,
  0x752580032080181d03103c800408003c76fdfbc810e2009a0000e082961d000844800a08000e91bf51080260800277005a8c802a08105e90008b080e20800d6907afac802c10455400120edcb0023205f19c009e0763900072082a4a30002b4805a08020690740a880a6080055d062c648072080059300e89883b01cafc80070080373f0408a88012080032b3c4d4c802c08174a90001e4805208003055a8388801808010a511a9a8800e5fa73c004e08000250bbc608126089414000a0f324000180c2eb000144a372800dc08992b7000030804a424054004e08005fb0a690080dc08002d700c558800c0801319032df08008080214f01bb2080fa08000950e35bc80620934e800900802ecd071d88803c0c03b0000c0800c250027f880d008002a5141ee880420801afb018cfc80202187340058166c4400386086ec005e08004a30248b8826653fe8400ca07873800c6,
  0x800dff003078800886e3180012055f54006611d0280058080bacb0002b880b006f688003651983c000c0a625c00220800755002be0807e08000fb07263c820a08001cf01bbd0806208006bb92edd4800408031d5028df4806e0812667000ae880120804f7b00e48c80340803a1f00fccc8060080009d066f6c801e08064f10169e0802c208fe8006008070ed01cd18808e08f7a57000054801a08039ef0636b88060080153d054a28801c05934003bc08028f7017a38813808003050383d880ee0814cd10023ac8036089499300003080420803f8b045684800208003a90ca468804808034f1004af8801008000f106a8a880065ce08c0014080162500379c80242c9f840004080c3d100039c8030080071f00264c80068b153801be13fc84015a08000d30254b880620800239008a6480540729ec00fa0801073073c38808a02001c03560801e490e258880ba0803865007c4c800a08000e302dff080121c1f7c0042,
  0x12be8001ee117e3c01e40e80a4000c081e62b00066c807408002dd035e6c801265e74800220800c3100126c80120802a5f012750803c03f4f800ae02cebc00083e335400060204a0001633c53400320ccb5000acc08ec8038c18b1e001da02bfcc001c080293f000954800254df900046080029307ae74808c05c9ec003c6fe1ac002228be10001e080015d03ed6c801402300c0034080267b097dc480300800557191bd48084083f05300003c806609fff0002412eec800665c8c4402160801b2f0016b0810a7b5264000c0b0fd4001024b0f4000e08118c7001918801004a0b800320463e4007809526c00343a0d7c03502f221c036014683c0028080008b036804801a0806439007708801e0802b99003ba480163cbf40002001be000016080380b001a64804e,
  0x2d8bc003a080109d02fc88803e5a9acc004c366f8400026f6d00001e08bd6c00780800943004a9c800408016d30019ec810e08000c108005c901a251000ea2e614001e04769800420804285000b9c807c080455500174c808408008ad0099fc82d00806f170031ec82fc0802a73008504804205f0780034196a700044468728001e0802eb1022204801608001b7215460802009ad2c900002080061ab9cc00ee0800047080028103b1d901b2115804002808682c0056230a880072092b705000034801c080d1590012fc8080084e6910002a4800a0800bdd0032b880b00805003000a58802e100003b5575bc80900d9a0400e00800f0d35028483e264fab8007a080008b080045502014d005401aa74000a055e18003e0803c4304ab64801c080143b006c3c806022b204001e0757f800121fab140008080188f22397c80040da57400320826d8900006880060e4e44005e,
  0x8001391a48e880540803a0300162080240a5078000e080387d0013b480400e18dc002c080fdf300013480c608015c5017f488054aa5fd00036d7dba401da080ca0700899080700801cb50b57d0810e083232300009c803808008cb00512c800c080050b1d834c84d408009fd172394804208180a900062080460803833049f8c80421c6a10002008002f905d0d0803008002f5104c308022080010708001f701eded001a0c6688003403a1d0002601df74001c080083f3ebefc800c08002ab00f474802a0803e65011e20808408001a305ab88806c023b80003c094116f0000188060080150b00a8d8805a02e86c00140805077005264800a02707800380963b800c4080105153cbe0822a8af08c01780802ccf0026ac80c008004490254dc802608062ad015a9080666dcd0c005a0801a23169190802808008690feb80808c44b918009608011ef16f3f480820e1dc80192080416b0034d4802604a368001e,
  0x42f08c00460e7a8000200800b3f4bfdc0808e08101bd002fac8032080835700a9c0800c08003e501b6388196080060d0100a483324dbeb800d20803277003d0c80a2082d6fb0000508004122a18004a08042c500925c800402a41401e20d2778004e1a63cc001c086e5c0180035f64001e084b880050085a72d00003880061745e4001695f16000440801f0d006b08801c08003c7235c2080060e949c0008080c4010019c48048112ebc00460800cf7068a18803008007f700283880c8080018d022208805a17b37c013208903b30000e08234080026902f7f885ac3608e00010065400000808008597ca0f0804001c170000c08108cd00076880180b683800063a4d24001808027e300063c802a0800191067f98802c080ed1f005740805e0ae2dc009c0845ea100039c80120811d35000138801a080116f31957c800408002a1032c64800c0811593000a748006,
  0x8001a508002ab01cf2d0050026adc003602e2f80070080062b002a48814405ecb001100800a9f0fee7080fa0800607080076d003f0d0020b1f3bc00123b6d9801482077f800a441de00002a37cfcc002e0800f4702da5080960804faf0006cc80781289dc002601ca68000c080036d1c2370801202805401f8cebff400de080061f10670081860800ad901181c805408005990484348046d7cdc0003c0800eb144bb48800c2e2ed0006608028d50120e480c006384c001801d64c001a097e80001808009497ce05082dc147698018074112800100801d75005e38803202f38c000412d704001208003fd0051d8807e0800ed10055ec80b40d20cc011a0800c8324b0d0819e118e540060080154101c41c80202cf26400240800ffd20816c8016080022dd9ba20805c0800d8701d738803c0806b8900e41080dc48c738001e0800a7f0019ec8038,
  0xc5713400722e98d0002a0801cc90009c48094454e0c005a080ae6700876080b608031030099d4801608006fd00c2e880ce0801675001444802a115148035a078ddc00220293a000240803653053b6880ba48ea8400260531c801aa5a656c01b0244c94000a0800d7950faf0803e13f094025e08043e701ae588006080076175910480a6083400006c1b0f48001808002e32ce158800c08b3da7000060802408515e3000078800c08001a5017b8080aa5e4ce40016025b00003204d39c0004080107b0f1e6c800c08001014dd7bc802c046f5400640800bcf709ddc802636fdf00010023250004208036e9004b24806001c8cc001e02cb50031e24e9ac0108096f6c001e0800617002568805602dc5c010e027b20009608011f5144c94801e031c88006a04956c003808004d515fa0480041011240054,
  0x801d4103c6c0801a0489f400120642c800b8157b7800da22bc4402e6080044519201882a00800c2f0af458804a08006230084ac802a08002510e5d30802218327c00360807fcf000ba0812e080636d01246c804805d194000608018370035f8804012c9a80048080589700553880540800aab0016b08056080134500c91c800a0307b0007410263800c607e4c400544ab7fc00240801d75167fcc80700ec5a400c60803c890514208018080ecf30008d0800808ab60000c0801d3517a398806c1cc0f000a009d71000de092c9404b20802aeb000a908060084c483000230801266788c0036128b00008a08001c10b0554809a7e69a80230092f97700003880360800bdd338a8c80104aed3400180800e591f87448006443b50008608068d100629c80ae6a8ef8001608010bb0025a480060802627109d70807808028f706ea00801e2493840068,
  0x3a9010001e1d3fa40022dd1150001e23637c002004f9340016080020957fe288006080671900113480480801c2b0033cc806e08001190c2fb08048036f20001602949c0024252aec00180800a8b53b56c806c0803c530205ec801208000df1647c080183e59b0004a0373240010c7fa94017c080bfb900037480a008025b1005b74804a080042d0869f0800408001397f54f8800608020b10032c4802c0952deb00001c801c0b7a5c003c080483d01fd4c807208022670008d0803608006fdb13d4483b601b8d8005448c8f0025e037844019608091330003d88024080178d00aaa0802ad5450c000601c680003299dd54000483abac003e7c02080094811ef0000805e6a000280807973006bd081101ed910011a08045a3002c8c8042080486b049598802a08007c3c524cc800a0651f0001208013490025bc801420b19c0022,
  0x803a63000948803624f714000c08002bdc019bc804401a11400064954f000282bb1e000720a2354007a080179f08fe588004080c691001980801e08008db0022bc803009a78fb00000c8044cf6b9c000a08050770052f88036081961b000a44804e0800e4b1cb3c0800c080800b001ea88024be4e2000180800853036b70800692d81c00320805c8902a1c08036080481300e5fc84ae09697803e00800883219218802808069e301831880080800dfd00b25880100800a490425e8800c084a7df0001e08054563958004203447c009804aeb4003a08244e70004b08008081a8ff0001c08004920e38004427b05000360800511004ff480109babf4012e08050350031188042080398b0021c48016080080503fc78801e08084f10014648048080a35100abb480e608d8787000080801608004ffdc33148108c190a40020080524b005794808a080a511001930866008058c70012708076080136900a32c801a,
  0x800b2d108668800405673000de15360c001a080510b01dce0809a08011c501023c806c068424003e081abff000e08801277a01400880813f07000114807a389410010c0809a610005e8800c0800175017700818e08006fb021e54800a0800061080006b039ab1002c0a4f6802680abf780018080037300c94883e09e2c1800947f917000480801ec500b10080068ad0a4000e080079d3130888036413644007208275d1000728800c080062f00eff080060803f8b016904806408007bb02d83480501a7ee402020dc878000e06d7d4004002325c00265e65500090aaec70001e085e81100023c8024080020b031ccc80d6b829c000a45d4618000408038d7000630806c0804d950009d88020063b98002808297a3000af88078080334100772880500c75c803360800419020df4837e08026c900229081c208010e7021e2480160868e150001e0808c0815bed0009888040,
  0xcfd09c0046080289f001b60804e080065b4c6df481fa08015cd051d70803c06fe480048080028d017f9880a80806b57009e788150832e2802b80805d13000a28801c080831b002a90802a0984cc000e08000ad022c0080100800de54853a0800c080092f082e78802a080012508001e700ed5500803b45cc0052080b3930041d080fe05860400400a0100100000c80061bd0680068060848003408da92d00003080e4080acaf00523881220802ea3000cd480fa082836300027080261075ac0096080f96d00539880300801381000f6880885c4828004e221acc004201ce18000c04f290004407c9d8003608086210073fc801e1135c000a0175380002a07233c00a410991c0208080084100471c8212080102b001490800c0800eb9038d3880360807a0f00634481e404143c002402aaa4003208057130025e880a60800101080068301ffa5016a56f008001c08000295017208044,
  0x80358d004998808408549ef000120800816e6d00036051b0c00ae085db2f000068804008024cd016ab8807e4bb91c0024080354101725c81400801ddb0f9d4c81006849e4002059538401aa080107b4ca0b08126448e44001608007e1052db8809608103910002f4806803ab8c00d2068db8002a0825d7b000ab48058080756b000354800e99ffb80046080cd9700036c801e1ee9d000c608000ef08003d701e74500140815cb900042480160800bb902d5d080b42656980060020e08041618803c004259319800040800943056d30805008036050436f0800a083b53700036c801209e29801880803d0d0009e88004060480001408044db003d8880520801ac9027a7480bc57b20c003427d224005a0ba72000a808003d104e5d080de1648ec0104046924002208ddcff00001880c2080109d0043b4801870a12c0016087af8001808092830061c88146,
  0x80b747000138800209b52cf000014801803f5cc00360800607005f68806a0804f8703a17c800608009f7025e18803c124440010e0317f4013a0804d41023590815008af26500005080160800a6f0038dc80324a2f00003c080eec9000608822e080619300042484fe0db6b000400801471005d30801e0d0a4c000c080015b35727c8014300d6400540801dd7002a7c800405be6c001e02afd800843c4bc000361cfe3c0024081bf29000204804208857830000788012080006508000d310cb85003e083b15900039880780807861002378800a792a5c005a0801a3500735080660800bf5552f3c8002080082700fe2080be18a7dc0006080366d0550c8802a080f3af0001448042080002f080036d218281004208007db035f7c809c0802db30109148048023214000c1682c400bc080018501c25c80ca080175d0010b080620d0b2c000a1e2c58004eacd6040036066270001a02c18c000a,
  0x311418002c0cc8f0006c0804b6501ec58800a08003fb00d1c48084081546f002994805a7994b8001a0db544008201d850002a0827dab0006cc80140809a5500049c800c08cbd8500007c80100800cc700702c8092080042d1269c8804c080035b268c2080260821641000cc4804c0203ac003c0801d95071454806e7d4fe8001c080002f076dd08002784c3400e4737edc00be0801727010728815210c1ec06ca081f90d000b70802a075bac00083c883c001e0800f5900bf308042080673100043c8006080099b176380803c32d0e80034c4b960000c080e6d50001f880182132b8003208107c30006bc80a20801ea1000eb0800408002b301b978801e0351cc0008b3371c003c08057d10019fc80420800e7d0014e0804608007b500eb2c8006080510d0166c88014025be0005e164a2400064ae7b8000608008e902135480445f9e9c002e03cf180018,
  0x80032b06edb0812608000e501ea34806a080078d00243080b40803f5f0014e8801808039e50024488044086c143000050803a080160710c44c801a080062b016088813208117050032b4801805b84400100800bcb036dbc802a08002f50732c0801a0813ef1000d9c809a080024b006588801219440c00a20802239002c7081ec347988037408009fd00413081c208014a102bf94817403be34001608032e90310c8803e08249e90000ac80040cd0ec000e080017508001e7049059001e0800101080022301ad2d00103bd4d400a2080018d83b0f8807209de3c002608876fb0000588048080013905d6688060080751f005938801c42e2200014080356f0308f8804008030bf034e78809e08314400541ad46c002e08003df010608803e39622c023806db3c001453a05c00400821ac01860811603000108855a03c494002ebaa608006c13971000022e7a34006623822000125b3ccc003a,
  0x80e8e500393080180ef7c000441c9f78000608007c906fbec800c0801b7f018a9c800a020d00000c0803bb70004c88020022618004e0342f4010c0800581019e2480f204b4f000e8080745d000840804236f4d400080fb44c008408003df4852c48058599b14000296ded0005833b7c00126080b6ed001f14834a0800ffd0012e081bc432de80046080060d002ba480680454cc002aa667a8006ca93fa0001608000c10216b4802c08acbd700002c801008001e709b39480b4029eec00680801727006f1c80220800517095ac08050020f200006323cfc00240803d430084a4805e206550009c0800595003738802663ca6400341421f400180719c4003642c1c8000604c47c00c00800d8d006d74812e08006cd00452083cc081b5690002488054288b2000ca0800f6700ae9c8090083934f00066c8054080062f11688c80aa,
  0x80758b000ae48004090174002a08409850003a8801208035c300303c8096182cb800488fd9d8005a080098f00d26c802c082cda1000074823a38238801c27a820402b6021e8800240800355004800802422c0c80060069438005c026540002a0800bcb089e0c80600801c8d150374802880e9a400025ffeb8017a17690c0034083602300024c800c080030516af64805a0805dad0020108018104880019408012af008a38808a23137400580272640002086354b000190803a0801bd102a21c805602a6d002ec149d18000c759a80003c100000d080002b633ac9005a839f040006081e94d00007880620807e41006494800c03f23c00be0478b00332089fbf300007c8010082bc2b0000e4805a51e4480044080e0950004708012054ed400304a9f24018a081723d000738815c11d1e000440800d2d589658800601d374002e,
  0x80ca7f0004b084460f79240018080078d553c04800a0803455062400801a06d4a40010023dfc003219575800544030600022080222b00498c8002082e5b9000118803a08021350a518c803c080175d059154801a06618800a008022250042a8802c08000a30166a0c0365e961c010227fbf001c28e2c7c0244037dac001818d2540018080312100090c8048551cac000e0431c8000a080006b14a51c809208005b302396080760a1eed900000c8278062674010c0a3f7400320800e75001ad8801e06f904002847ec5c002c104ecc0016080045d00cc78803c0802c57039900809e0800529016a2480660c8818012c0801a4d03faa08072075b44007808012d104403c81f60835fe70001e0805c53e17800580800371006798806c449460004a048a7c008a097018005e080881b005a54804e055f20001a062884003c,
  0x8017270326f4803c08005cb167de4800e08185cb0006e88060080728000a2188ec003e08000a702ee6880de0800a61152ac480100ebf8c001e081794b000b40802c0800d03031778800a1dc0640168081d740008035554012a92cca001b608d6f9d000054804808011830013ec802c082801f0006bc8018080204d002354802a56ee88006c080044301361080542cb9a8002e0805f1100bab4808c06e6840042080188f00d4f0802e08000970800377030b4d04aad327200086ccd96c00240800f0b0071bc802408027d1018704805a0801933004b50807049af100032080080f0040dc8010080a5a30001ec8050023164000c1b902c0016083dae10004688078082c8d900076880564ab534001008017cb00957c802459f2a4005a8e9d10002001f0d0000c49b748001808008f50d3a7880180803aa5035d28812a0232bc03f60633180120080003d068b6880e4,
  0x4f1db40048106314001e0800295020ee080440804c210017d8802a088f5400b420000057080948306058010002e0800191049df480ae2f4cd8000608007db028a64802c041b64000a080d2a70001208054a97a48001a08018130792048006080107b002ff88004080067f002bb0809608ce2970000248018080438b01605c801a08021c7001420803a080007103c48c80380297dc030c08006d3003b1481b008240fd000064809a3b36d00006080179500bc3480128b62600006080040f01e684803c04a3dc005608c9b0002a0806b110009d480160bc2b000c20805399005b9483f40800ed53d1b5c800c08094670004a48012037488004408000a7080022d125c810022080028701e87c80200802653001834802e080002908001fd202561002c1003e8001008006fd01b0a8805a7a6a0c002a0805d0b000ae0812e089b23900004c8166080591700193882460ad088100000c80b0275f74000c081365b0012dc801c,
  0x4720001300800125018720824808234cd000290802e08011c300140480020969b0002805ffa0003605bc8c0008080ebc100034c80fa01c7d000440804e3d00525882da08aaf4500003c80142d33a4005e080170f029cd0805003419000180d3000003c08021dd02db9880dc081f5cd0004508020080049d08004c70083910016031c8c00d402a034010008259550008ac80860929527000010809a0800c0703da94812e0800f07295ea08142158f1c00480805ced007014800e0836e2d0000b08046080690b005c04803c08051f70040d4803c91c944001a080080f00f1c0803001f060000a080017b08002a5061a3500487933ec002408000f11a07848078083cddf00003c804e01ae98020a08012d1043b84805c06fb2c001e062860002e6f798c00360684d80014080003d2517b08030082349d00019080300bdcd00156079c34008e021d08004e1da36c0030,
  0x83a5d40036130888004c08113590014d080cc331d8801280806e930002d8807e0800e5737549c800c0807105000acc801e28db18008208010790154d480780228cc00120800059080064702a3010036197b74000ec09998000608202750005fc81a49442f40022026220007e08bcca7000084801a0801b47005050803a08008ef00687c801a0883dd9000058804c080019133e550804850496000560bea7402768f2238014e61491c00420800a7f001ed88036083bc7b0000e481be05edc00448080116904ae50805a1723ec00060800373168c3080020e93fc000c0806f3d002f9c806a0429000096177bf40002081cf010001d0801008082cf0005d0803208042cb0271848052405768000808007f700297880187539e8002a08039bb002414801c1cac04002403272401821b86f000ee0804be50157a480aa060e60001c9088c80194,
  0x8c1bc000a08021b50037688012332de40066080089b00dd2880800401f800be081f9e5001794805c082d6250001e483c04f942400cc0874ed90000f48108d766b4004808006d30295c4802202f598000e0801e170021ec808e024030001e0801e8f012024801a080002908004550b9f01003a080581501c64480f208003a1451e88809608076210001f4801608008e1010cb08024081a0a5001f08805406a9e0007e08039ef0059348180080276d0f7e6c804e08001f700c918805a0800115019f8c808608028df0040a8837e6bba1401a8084dbc003e08152630020c08010080011b08001611c746100622cb6340010080116f08462480120b7678003008121b100016880a80800f7f00ad58800c08008a5005cd0802c0802ff9078ce8801c08010a50450c0802008004c100c3808114186988001e04c1e40018b165bc001e2d88f0006008d5595000050808202466c029c080694f00d97c82b608001b7014688807a,
  0x422e401660820b6f000870800e0800ed5001a448022080090772e79080d40f70a80016a9461c005c071d3400060918bf7000028803610d87c003a099272100001880060804955000954800601d6400006080015d4b60cc81bc0fd80c0062c5d9b8002e080078d30270c801402d4fc0046080099b6cc648805c08136fd000410812608099ad00ee3c803c080011919c874823408041150004fc804c082060f00020480f008040f700642c8090021c84001801e1140032080eab3000608802a0471f400240800469058c3c8004ab0f84007e0830ed7000258801808204910000a880c80800abd0060c882100800773006fc8801c044160002a0541a4003c10362c00e604ef28019c0800c07923430811c09cd7f1000008801608000a7058494807269ec580042080136d16e8c4801202c82000c2080161b026cec802e080016f080034701da01003201c0b4005a39b8280006,
  0x8033a1035238801891f8a8006608000650800083262a7d006008007e1b27a3c803e080013d080028101be3100100827b830006f08048080008b02d1e0802008088930003a080c40807fb50002e8800e080075502e86480700530f40018081a08d000e1c8038080042792e9948004080043f00350482ae0800d810020388010080214f05a438800808014b706162880f4080050b391c8081860800acfa5141c800608032b7001cf8803e08002932c93548018080092f1b922480ae08027b900112080ae080871f0092448058080000d1f16ac819208017bf06bc7080660801633026b2c828408003fb0050d4800c080158300baa4801c0f480c004820e55400620800059080074b02c48900060800a6f002234807e182d10001881fe8000540de54800340924f0000e0d510c001008007c300468c801482d41c0022027ca800740800af105e7e080a21ad094003c080521500625480a02159c40218080642100089c81c60800841004ba8811a03a4ac00bc,
  0x8001752b039080280800a3d023be0802008000951e0c20802e08016af00cd2c802408007eb0173ac8068c6167c004608013810025e0812607413c03c608002ef205128800c02d4b004c2038f1c003608001cf050b80800c0808eb10017b8802c08000ad021fd0801e05d8e400cc692b94001e080009710ac00804604bbac0012180000b32b1d0c01808016130461a08008080bef30001308024080013d059518801e08242090002cc800a08165b9001728803208018d904e7fc800c0a13e9f000014802a878218007e080024100b5b4806a02ce38002c01d1800048080037700a730800c092078001e08009590373cc800a0802f2900bbc8801438e42000480801471017ef0809a0560340074139c8400780201c400cc080766900065c806a0801e01008838804a1c1c2401620800da300d9008198080024b6722308106b9e13402a80cbc84011403d30c000a080246b0888488078,
  0x800329097c70802a080bb430077848436086a1050000f081103dab9000340811b6f000c7880507a1ba8000608001150800133015dc500540806fb501135c8012113cb0004c08007e101a59880b00df7f801180e197800240a5b40019aa107d40054195d6c0028034014004434537c0034080062f00363c8032bec0c000ae08021b31238cc800a08098510046b08006080013d21b49c801a0800b47007d50808e080b903005b14803c5356d400743cd66c0006985c480006d9358c01440801367017aa4811e08027c50019c8815225d57c03247273940012080048b036b78800408218690002a08042080016700c6fc801e080085d0023a080360820a0100159c80900800581011004808c08b21c009002f5f400c443a8d4010402530400e20801ca5004a288042067c140012080001d080004f367aa100483b01f0000e08013df0a039480180802d610495bc802a,
  0x80059502ded481ae08074e1001980810a5e286c00fa08031430636d8801e08013af062f4c805c08013930036ec802201dac00012055a1c003808001bb055e4480420807d8f0054288036123cf400425b0e5800960804577000784801e567af0003a0800a8b6cd1dc804e6faa400188a2497000a6095ceef00002484b6080049300781880301b4fc8002086fc480018113be8000408009891a2fe080060803d97001ee48038080091d002504813e100003d0f2cf8809408041b7001e0080c2080028dc490cc803008011051be26c804e0800c9504b280805407b698005e08134bf001e84808c08005d51875648042115d8000100ecd60001204c40401c20829b310004f8819e03a02c000801f5a4003c080391d0018ec801808002830195948024111f34003a081695b0002288054080405d000f60800c3339d80006080033b06749480080577ac001e01d27000c0,
  0x80fcc5000584804608005cf209cb8804e08016c003008001bb01d2a4802c083ccb9000134800444f8740140080565f001a6c80640800c9d007b24826606882800a6083c48b000054802a4967b8009608005b300aa6480540800a21002bbc80240800829381c248018080035b1b0e64802617dee0003091cd00042c0c6a7800280c4e180014080370101c0d0807008000430800089158b510134080217d015c88805a1d480c002e0807ef7000378803808003d700b7e8800a08000ad01d844802a0803167095700801234d7e40012080003d316218805a29ed1c002c080a5e3001b64807618c5400008080016702dc10802a080095f60e21c805e01eae0006e0cfc940076075fd8021e08020ef0492a480040800dd300759c80720816af9000510800c092a849000018801e039174003c08006d3023394804208000a307d0a08008084f987000310802e08001fd01b54c821008167d7001fd4802a08004815680808152,
  0x801c2700510481c29f4d180112643f8c00c60800c2f01d3e880263a91fc0030270674001601e78000bc0811cb9000728806a0e85b4001804a67c01b83c0b6c016c082b61b00006c80aa08024170010d880065f322400040886ec004e0800313009fd880500802441001fb8804605b914000e0800281047d5081002eac70005404411802900800419a78a7880e807198800c003b7d80006377b5c00021e91580052085a87100017480c208004cd091e20811804e33000200800c0b002530809011bdf000a0204ff0008c2c8fe8006c08063b3000ce0800c05eeb80040080cff1001968802003d3d80066044474002e043f200072336c6c00800806c7300eccc82d4065db4026c0800083080050903d3ad001208012b90067d880060873f9d00002c8006080026bbb90c0802808016750057f080600802e070103b0800e,
  0x3e4700004092daff000018803c080024b0086708030080632f003ed0802002669000160803491000444801a08068d1002cb080728f7644000608000170efba08054657ed800c4080032b007ad0806e01b6ac048c747eec01a20844b4f000198808cc6d12001b005e580005808563890001b080840801a89027978804a081c17b000194800a080b7f5001e60802c0815db1001148808e0821bad00051c801e79191000085dfc20001c080a00d000168803c080094f0031b080180801ecb07728080720800137080031302cf95004808000610793ec801e0804d8300af5080262d83d4000a089730000e0e58ac0016081d4ef001278805a02e9ec003202a9b000100803c1703e67080900cbf1000e6084b44042a17d9f000d408006070309e8800608019db009b84804c19f5fc005a0d3dd000062b497c0008040e040004080248507f554807436ceec000c,
  0xe6348000a08005d10177b48026225658001008f5f51000018804a0842175000044807e08d4d8003603124c005208004c1007a5882a60fcc0c00e6080359902999080cc042c8800de07afec02e8087777900004c80a2127bb8008a080768b00650c8004081f1ff00063c801e080f0e30058508032080ede300185c801e08000fb039d708052081219f00197480740800649d83a2480ac8e0d34004e084eb810000f08036a15d1c00ba080071f007cb0800c08042230018a8800c08036530353a08050040940005e082b1e3000354802c6ab84400de0b87b0010cbe87080312082c8c7000c3c80660804bf7007f08800e07075c009a080075500fa98836808039af0300e8801208216230007b480720890edd000040800c0c8048007202651c011208002dd01c0e08020242da00028080011500e2b080543be428001a08009fd00fa948028170f7c000806b0540042,
  0x303a4007203f128004e67661c005a1bad08009617ae24006a0800bb706f13880061a5e540014080a9b10002cc8030d68a7c00e208064c10004e081ee080079d00280480d0080016f0614f4809610fab800321cb3bc026a0820335000e808168080146f0c3790801e01fa9c009a081aaf10000c0801408001392459a8806a08007370ce994808612416800280800823cfac6880fc08a3300006080035f0116ac809e16a858007c08003fd47c4f080960800e9550220c805605ddd8015408007510438908024080635f0011b88038080349d005668805a03affc00160800d2d108438804402b7f00304da3f2802f412db600114387af80056082b765000514800c0b7a7c00760800bf546633880a4080051501ac00807c080e2bb000e2880427eedcc002608048cd000338802a0385840018302b6400523d68f000f0229c500014,
  0x8004fd003ac880ea3ae90c004408078dd000dac8082080387d033978846273806c0032080e3ff0001c0801208000c16bf8dc800a0808df7008d18801808000c5014b988008792b18000a08013930380c480560800acf024f988016100002f19689c8026082fc9300011080241af168001e08027b90752148018022ff400b403bcd4007205b37000c6080c07f0013248298c07a7c00540a2bf401dc2909a400c40801639156e0480905ea1fc01a40252cc00921cfa20002a21cdcc006a081e9cb0000d880900800329483498801a565d6c0006019e28004003d3f80020884078002a1d233400c008087dd000fac804608012d1000ee8801a08002570153ec80700803ee700048c80560802f8101e59880540804645001af080d20806f61008e0c80fc085c78900014c80a0097836100000c808a5c92e001c44cd5b800ae08f9ea500003480042a2b440044,
  0x8012530179008094068b3802dc0800c95005b20800e280534003608043af04bdd8800608008bf04f29480a008e1c0b0000248056d432a000881880d00206080ec4001e0b05e8100000882acbb5bb0004e38278c0036080575f000698801e6cb8cc001c0996db700000c80240804333010a64800c08004eb2325e48084081d37d00009c80744e23e4002e28ac880006080a1c5000474802a08001b1009a68802008003df01b2f8804c0800107042f90802c0800dfd008618813005620801f4059bd002040800a7f587b88819e084f7030001fc8054a3a36c003a08013193bdb70801808016f702e9e0803c0804cf3001ae8801208000e51c1874c09c08005a7016824801a08020330b14d880100801d950019c880120cdbb4007a08008dd261e208094082c0710000a880d20802b99001c8c807a080317f0137e0803c08dfb80072080bef90003a48088080063d03eb5c80a20800b230b0cd082c41099380030,
  0x8012b9004d04803e08002f900ac7080ee0806ac9000d2c8050081c11d0012a4803c01db54001c03906c002a080b465000ab08008080368f0035c08004080146b00202880ba080052f0f0294803e7328d800f00804b6d00ace884de08031c700057c813808017630fb8ec816a671a98003477b200000e0887e950000a48022708360002a0800bb70018cc803602b26000180803463001530803e0a83dc002408003b31ce3dc803a09c6921000018803e0801a3f001f54803a080299b0420a880324390ac000cbab83c001c11cc64001a08066cd0004a0808804353000081cf8800088080084111efb0806c31e8e8012c087cc000320eb28c0436080011901149080300803bff001dd0800208176f50002bc803012b21c006a020478002c0800dab0017808108026bf0001c082c07b000348802a01fc4400420b1360002408067df0004f8800e04565c007e,
  0x8ad32d0000cc845e08211d50015688078081593b002968800a0804a57004b3c802008041cb006e5480160801ad7003fd8803808084410037288096080a5530030ac801e08001bb080040f0157c10054082841d0004b8803a0b8aac000c4ff1ac006cab792c006093b31c0054,
]

theorem S0 : RSFrame.seg 52999975000000 52999975997542 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104114500014044144145004055444014115514405544155555515155155555105555455554555555554545555555505115145554541555545115144555155545555154555155155555555555555515555555555555155555554555555515555555555555555455554515555545555555555555555555555555155555555554155555555555555555555555555554155555555555555555555555555554555555555555555555555555555555155555555555555555555555555555555555555555554555555555555555555554555555555555555555555555555555515555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999974991808 0x0 D0 7561 = true := by decide +kernel

theorem F : RSFrame.finOK 52999975000000 52999976000000 52999975997542 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104114500014044144145004055444014115514405544155555515155155555105555455554555555554545555555505115145554541555545115144555155545555154555155155555555555555515555555555555155555554555555515555555555555555455554515555545555555555555555555555555155555555554155555555555555555555555555554155555555555555555555555555554555555555555555555555555555555155555555555555555555555555555555555555555554555555555555555555554555555555555555555555555555555515555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999975 * 1000000 ≤ n → n < 52999976 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999975000000 52999974991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999975 <= b) (hhi : b < 52999976) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999975 52999976 RSData.cov b hb hlo hhi
