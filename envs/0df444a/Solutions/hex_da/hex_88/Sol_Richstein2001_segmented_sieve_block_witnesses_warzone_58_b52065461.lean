-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065461
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:11:07.185413+00:00
-- url     : https://prove2.me/submissions/334f983a-9131-4509-b8c9-4937335b0be5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065461. Every even n in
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
  0x800161048d08822a080013d01addc801260000029cdc7cc00a020904002c1cbbd400100802335022f7480180832911000504801e068c28000e0800e5706416c80de080a129001f90804e2d69ac001e04e03800040b47b00050802fd0001c26dc48005c080130d0755c0802e081378d000204800609358800b0245d8800c002b538001c080153d001a40801808021fb00add080e4167d48010a07189c04ce086db8900015882da11b65c00360800751002ad880200722d8001208aa54006a08005d5016a4080360828def000414808034ecd4002217b05000320330ec000a08050350111d880060866bf900012c80a22b2e580008080370701fc488022046ddc00080808939000c74807601bdc8006c08008293d55a0800e060d7c00240803bc300cc3480181d5c9c00420803191046bf88004080f4bd000480809c08e4dcd00001895e8,
  0x8000e5014f408050cfcf20006c11696800064061fc002808000c7072fcc800203e3c8001c080328d00543080d4080799100200880300eaf68000a0800fa700867c8020026aac001808002cf00be8480180528f40028db960c00ae08004a305f4a880240800089195900809c43e528000808082b100a6d88012080071f01ab1c8168039c4c00823cce4002be08047ed0137ac83443c0764014201dda80030067b48000208001150800257015acd00040447cc013e0800eb71166d0800603f744000e062398002408024cb0194208090092d76500004080160801aff00fc84803008000e9049d4c80620eda30002a0bb514002408031210022348018d7c5fc00521b7e0000081b1870001608014cb0b82e4801a0800e71002710807c33721800621a4d64017402516c018ad3a8c803860801ec500c0bc80300803c1f00e41c80fa,
  0x80742d0005e882640800851010b30802605adcc001808006df00766c8096033b78000608008230088b48034180000d88f284807208046430367b0805007b4f000300a65d0003401a4a80092090153300001480120806f0d01bf40800a0800b0300941480140c51f4004608014e7002a7880920803c8500c43480240e5e5c00040801b650ef73c80081d9a740046176fb80030080006b080016f08cd49003207d4c40064080332b01827c800e08004690425c080f006f9e00012c9ea5c0006080008308001af02b0d14024acee0801aa0aa9ec00340802e1f002bec87b0080062b05abf4800208058d500fbd8802e081add7000cb480360808231007b00804e030bc4004a07c4b000602ffad0000408b51800326df834004608120e900085880368506440014080098f003ea48004041a6c00127d1798002a4e6b7c007e06f37800180800bdd001d28800c,
  0x20778006e08005510065d4836ad03b7800680803dab047fd8807608013930a6824800c2784e4004208006d3027e40800c080a7ed0023288008239cc800280e9838002c08002f5004db080100805fbd001dd080b603668c00940800dd300135c80420481680024080244d0040b0832008728f90000508058080467f03b280804a05e9dc004203fcb8004205c234004081465c003c080b28b000edc801a08128cb000f588046080006508000b5058ac50026359d20001c0800b47152ef8801202fd540086ae28b8008808002412260388024080109136c42081d0838b800168080004307ac908070088a5ef0000f08002080078d2a698c802a08011e7006cb8801008009eb003c7880aa6203a4016008000c1297b948012347e20004e08015d700c2dc803890f7fc001c047d54000805d9440066032300001e1e4534006a025b3001c2093e1c041a,
  0xcb19c00fe6230d80078080127d00242881260800e7101f6c480d2080047f917318819e450f4400280802ccf0571ec804e1844d0000e078c14001c049884002617a250003c08005ad01e2088040189ca8006c06762000080803367050e10801808000ef08002a10309e1001c078a08005ab5ce2400240800b6500510c83ae080002bc72090837e6e6e74003c18c53400320800c2f0220e8805a080413500070c803608008e100243880540808eaf00025080240800eef007978800602567c000a3e185800420816cf3000384801207b8a000064523040042080008b5aef10800207a21c00240803bd700046480060806c91001ac88030034fb8001c080097706fae080da080065b1b54ec809c093e5c00d85e8c4c01a208000e33f42c0819a080003d08003f1100b5d00040a436a100000c801a43ddd000420801ff30a888c803008001b7013a0c80100804d83001d048042,
  0x80ee490003d8801e08338d100026480147e12bc00404fb69c0014b5b064000c080c1ff0021d480dc0802add00e13c808a044e68002c33425000160800347008cc4804a083e5d30004308016029ff400020800f0b009e6080a008002e30055208030080067f199380800c028c68010208024bb002814800c0801877000e1c827c080238f05a77481aa080015b01080081ee01a624048c0800e6b04f61c801c08007bb149f4c8044c0bb0c000c084eaa500008c8018347ad40018c1f964002a0800ac103d180800a2a16ec001208068d101e318803292d4cc001808011ab034c6c802a0804d2f000ce0800604d74c001c080c69100020480ba08369b30000d8803608020ff00a5cc80540548c4005608002f5008c4880040803983001aa0805a033b7c006608000490b1a2083ce0831e9700067480a60800b2d6a20d8808c08151ed0003a08040080269f05b7a08024080038f03ea1880369ad424000c,
  0x803341004008801a08022e502b4e4803c0530fc0046087780011a0813b0b0003cc808c0801c2d000c8c800616a33800a2663a3c04d845944402240c72d87000004800a080062b27db78805a0800af10c0354805608069970080c880240800515aac990801207e85400182b48ac001e17c0200184080005399ed7880800804fd9028b38800c080003d0561808028023cd000a80362a000068f5eb4003608000e906aae880b624e974001c080016f01ee7c806603e05800021a2ccc00069e35a8002e616b54001e0241b000e0080d2fd00047080a208030b9000e9c80e40803aa5001a1483ea0e5b50005e027ffc0038080871f00e6b481267ff9480058c15eb800300801cb503df68801808003b929b428818008015b501e2b880500801df903fc08800a08001bb6965348002080020902f440803a0480b4000208e508006408003130a6e008054,
  0x80861700093080060696540078166c8c0002080007138ebb0800a0800aed001adc8134615a6c00701889ac025408080c9008c84800a771198005032b9d800d808004ff00833881c0c0a3f802e2080083f091b54807a08008050bf350800a02ba1c00240800df31784c480200815d85003034806408000c508001151264d5000e02c4d0000a080a4f3003d44802c080ed410003948006080035f227758800a08010e70d23b4805a0803445038430800e08003f59dc874802a251200006418c6a8003c8f19c000cc084ff430003a8802c08062ad003950800c0813c93001b088064080073700555082783bed000136290cc400960806f9d00c438800c083a51f00009080e0081692b0001d081cc6f991801e6080016f08934c80081855e400128a2d980030029048001608021d7001dc480bc080021d58f6f4802408045d9000644807e080214900091080400800aa93b775080120fa4ac002a,
  0x4dd800052097ae7d00000c81041c56dc00220800f53001a70800e27e0ec00420819bfb0018508246080002508000e3278d6502e608073bd0001f8807e024f9c00061cec9000080804969013e80801e543b6c006a080037700f9f080c80cb0e0004202923c000408020fb00078c800608155b90004f88018081342900028880f6080157f095a848024022ca400300198b4008608003290106e880100913bb7000018804a0d6bd4001e853d180030083508300089880720807aa500d43c826208013ed362e80835c30b848000408002ab074ac0803cc533580018080010116da488008081456f0034a8803a08000c108002a509fe05005c081604b000fdc810c082e3fd000114821e080066500467880120838bdb000224802413b464003c08000c7024b3c80060c0ff8000a6e13240008083d4590001b4803c0804429018e3c80342a491400180800f430036b480ba08003df02c3d0804808009eb2757608048,
  0x8040b70028e0800c080659300070880020b973eb0000048016a99c08000808112b70015c8800c082569f000650803a0309b401140e6f7c03606d407c00020800c11002ed081360800107579ad4807e088732900007880320801999010f54806608011ef001148800c9e8be0003610141401aa08b106b00002080a808487cd000290801606cb940074089e66300008c801821ae8c004078a47c000e080e7d7000d1080343514f800380808e510007a880280800a8b01a478800808086b7007678800c269c60000a08154b7002f94802a0800e091eb5388044080058f01685080229b4c24011406dd1c023c0803413008e548064081619f0021cc80e45d143402fa01b4f800060802c35000ef481320806341014a1880c808007cf5e4708805a1eef8c00720801741015c50803c085934100005880660800ed50590ec800a08133630007f880080807a9b000718802208015bb003c5480ba031e900068,
  0x936b4d000018800e0802b4f014ddc803a2f3028008c060d6000ee0c0f84000c034ddc00fe09fdcad000010809a082bb400560a438ed0000108346080009502610c825808003cb08004d500e96500206e82ec002466dc94001c0800c6d069ccc801a26b46000240800fa700372880342f499000122c80bc005009a8bc02b2094c7800583766c80150056b98008c73a3600022080013709af148042080098f1e58c8800e1cffc4001e059cc0002a6edc14002803e4cc00a20800c830b22a881ca0d3bbc008a461d500006080353b003be481a4090fa4012008001f705750c80282dce64003c1a652c004208000df048330804a080025901c67c80160802f81002d9080320800dab00199c807c08274270005f4800c080040900f7bc81880801ddb03b2dc80ba082dd03000458813c04f86001267cd3ac00140801795008b348046,
  0x8626d70001b8801c06d350002a326b4400180de66c000e080357b02cb10802e080618b00ba248042082697d000a50801208360d900054c80480865c5300012c800c030c5400c6039eb8012034ad1800e02625b8021a080096b005ba4812608005ad043938836205a60400580373740174080771b007e54802c081a61d0001e4803a08082f10038d080080800445800c00803c0656a800040aea8000362b962c005408017090bb1f4803234fa3800060803be100298480180809e8f0045ac80120801345051428801808561c7000038800a60aefc0086028478005a1842ac02022125e00110082009500008082ec025ae802ee080271700066c804808ba89500005480ba080007f08000d30291a9012e08da31700003480485cad8400060803b8900d750806c08007d30a4888803c0805d670297808004479e9800060400d4005616874000400803f59002ac0803c,
  0xacb24001812e73c001831e5dc00b6080041b0057c8815c3c0790018620986400a6080039703ca9884640804f0700d910804e08e2099000014801e03ddd8000408030670010b08024080010708001612aae1900441403e000340800e711ab5a8800c080007f15cd2080060800fbb0a629c801e08009c72b5288802c080148d129b8080280800d795aab3080625e3e040058958e2400b40800eed03692480380800277099094801c5cfe740006080f78700522080ae08028d9005f9480129c21600096080c3c7001a04809e0af3280028080007118b1a8802c08001cf0143f0803a084774005489a98401200951ea300000c8188089294064008033d3002ed48008080074f0c64cc8064cca83c00200800a3104653480ba08009f716758880120874825000164806601f1a8003008001070707f880243b1700001c0a015800120800035051b1c8008038ddc0024055d740042,
  0xba918001a0745ac0028081b6a300036c807e08000b301e9d8800e4c18fc024a0801d7100c288801e041ab402dcc130440114089b140056080059909d8e0801e080181d12f55480e2127320019208054190019ec8038080033b06f254802a05f168001c08035bd0449408006019ac40030081392d0000cc80320802d8903f8f0802a0b745e5000004805e080003b43abe08090082a30100024080784e3390006208007c36e57bc801e08001a3a950b080c018851003ccaadc68006008000492d8db883c019f5c8003408001fd0800443008e51003e080042d02b874801c01dfac009808001a303647c8010090d71700003c80440800b8d012b8c804008037f102400c805c08642f70000448022080011b04d98880fc080050b00a230801808002ab0103e0802601ccf400340800bcb1a139c8086124be000ba12d8d4001c08002a54480d4801ed060f80012080157d021e1c806608002dd12b0b8802a,
  0x66f2d0005409e8063000018827e080085903dacc803a080011901cd5880180990d4500001880b0b43e68002a0dac14001e087fc80076080022300869480060800bfb02280080423fc5dc0062286648008e08623b900003c8012081485d000108802a080124702e644805c080010104abcc80061e12e0000c5245b8009408002091634a080d20815f3d0006248024b58924006e080004f108008806456f9d0027e08002ab09b16480126a9690003008415030000d0800a08009d98debbc8014a8817c00220803307006ff0833608010bb0417b481da08005ad00c330802c08001a30357f881000800593002a1880146e5c10005e08000a308004550363cd0044080013d0d198481f2a6d7e800d61a07b4001a0802bcd051a28800438556000146468f800760822d6b000474800818f5b4001e080340100a180800c095b3cf000028800a0804ac5000924806e16d48800a80802717001e888028,
  0x2445180050afc1a8003608465cb000034804c485f7c00aa0806b2d00c590802e080011b06e154801208005d1028e30800e4d5c1c006001a4f4004614ed8800aa43c96c00360806dcf000808804c084868b0004508056cc5f44050e0800779009078800c080ca9d001950803c080002908002dd05c239001408001bb0403d080301d2e7000063203bc001c0800a3d00408c803c080016f04f584800608003590c97c88138080008b08000a31416a90104080031d2160b0822e05437c014e01b318001402735000121404740004207e4c00622ad66000c6d18a44000a169a400048120d50005a1db7c400a208000bf14911880e40800b15002d908048096ae0006e080079d211bec80244a0ca400120806e3b0002988070080dd530043088012075bdc00320800ac100cc50842008000f106749080060800529c3cd3c801e08005f3003368803c06419001c0,
  0x800841019abc802808002e3009f6c803809f40c008a080a0f10013c08066226154012008073c9003af4804808002ab0074cc80040802dd302160c808a0800a7b003018804e167a24007808100a5001cd482b416fb94003a072060011c08000c11fa4b8805e081b47500039c8230080b72900016c81f0080019108001c9063295003c8002a40026348e48006c08063b3000410807808044ab0254e080160d143c001e05d168002a10338c001204428000f208338170001dc802e08000430a7940803208005570038a480ee080871f007b0080c8194210002a3e9a04002a080055d008198803a08077410006cc808c08f5ac002a08035170008a881de421bfc004a895d4802387a6e38010408024d7002de0805272779400120801c7301d298809c080150b0037e080ea317bd400e60801f7511b280808408001df087e7880780805e390133d8806c7d605000100801ab10424b08024,
  0x71e84400fa080da710007c8801e080067900428480302d387c0032081b59300020880582db4a8021666af2c029c080065501ba6c813008a3d9b00002481aa08068110003c081580915d390000108058145fe000020bdbd4000a08016bd007098802c025610000c0548a800300802273129e4880881e39d8002c0811407000290800c080050919c8c880041bd890007e3e0274005a08229a3000b408188080ee19001430805a0801f391257ec800c0800239012f14803a9a4f1000081c1560005e0802b4f010e8480b4080349d0020ac83260807e35000910851c303f3800100548e800360800e870aaa0c8006843a20000608002d7080030500558d003608061c9000498802c020230009a081234d0000cc80325fc308003ab33ae4008002dee400220800c0b0eaa808026238a840012c14db0000a080403f02add4802408001bb076a04802c0800d69010f0c8024,
  0x80fadf00340480ba0803a5b002d80809a06423c0072080029302467880020803f0d00275c8006086948004008014b10086288006080052900ed6c80cc10d79c0006080009d080013321892900080457a800a2080052702623c800c080082706f4e4821407b1a403141b1564007e090ad00034401a780008053038000a19feb4001a0a06c45000010800628b37400160805d19001db8805c04f64000280b2770002601e70c002e0f5fe8008c0800fbb00fbf0806404a0280018087f759000048801e2950bc0024cf9294001a080729500100080be338b7404888f8dcc002e42b7d8003008004e137d3e8801a0826a130003ec802205d54001681e56d002ea01f4e400280806179003f54801a0884780054080faed000350801cb5159800080558e80036080090700e804801802ac5c003c0805a0102a19480cc,
  0x80313900193c816c0807e6b012b6480140800b57610ff4804e080d2830010588138020c9803b2080011501a784803e0f4cd8017e3ee3bc00360802fdd0889e080e04d68a0006c02fa5801600497e8008c4cce10005208005271946f4804a0800089138fb8804008000c5047e08800c57e8e000060800f5b31185c808c15ab1c000a080052f018768803208003fd052ef4808a0c38f0003424286801708fd8c8002a05c8dc005e080059f0028088006080250700c864804e1c6350012861c2a0006a5e3c740002080314b003b1880a00801b23001f9880260805d5b0019b4812602951004de0800eef13e96c80663c640800800800d811f2e0880b206627c00180801f1b01329c8008082c90900017c800402094c004a829a680034080005308000710bf40100680245f00042080197900fdac801ea60090003a0ca3d40036081807300015080ce,
  0x806a2b002490801e0800aab4133f4802c09cf34005a0828b80046080366d00057c80361e837000d89d6620000e080485500163c80421522c00054bcb50801e03dec8800520804a39000b7c8018243f84000636ed18002c08009251002e0801c08989d5000048805a0b144400141882dc004e0801d350ed170803a080028110c65c801a0c8218001208002dd05a1ac801008005d555335c80720829e85000060807a080015b050a4c86700a4c36100000c80480800a9f0069cc80a80801df5002bbc8008080006703172c801608004cf019ad0805a5bdf7c0030080013301acac80120801c450200e8805009c4e80040218208007808027b90019988006080204d00d014800e080017f0a324080122ba23c00581081ec00021000013d6f1c8805807fcf8002408027b3001b9080625056fc001008016c300321c8060080079f0e9514802601fc0000960d1f140030,
  0x2415800be06417c020a0800827005b388186080614b01aab481740808e63005d3c80860e63180034080267b00a6e0804808067df00273080f008009a97fe99080060800ae5003e4c8228080023300a4c4811a0802f45014d60803e2588e400040db0840068093d08d000034802466dc04007e0800f4f0cf208800608003a90ba34c800c5e6e6400a8080052f00592480360ef788008208029d700606c80c6112a280164baded002aa08000257f4a54800c08000df022cec802601b008006408003b90c4950802024cb5000120807eb90001f4805a070f5800de080044300541c813e242fc0004008c040003001f320014c088510900006880040825961000240805a0805fe3013dac80b6080b5ff0060e080ee08040a90003b4802401ebac005475f12c0014080b5df004c6c801608000290800241130b0100d210e4ec007a0803ad500a5f881d40800191478240825c08001257d33e8809c,
  0x8e00f0005e08000830251dc800c08001390358a48072035f28004401cb70009c0e4e48005a080366b005b4c802815542400720801609003f90801e2bbce400080800bc301cf34804808003d7077fe480780807d770014ec802e081ca21001458800c0267f0001208003cb00612c8018080165500b064802408008dd6ea504800c08006555df3cc80543a9e6c001e081012700103880181b796800600c7b480056080d513000b2c81f837075c02560800985095fa0808402ca78016408161830028f0811acee304017208f9280080080332b056608800c08064a3000b20809608025ab03584c802e084a0d1000048800c0800185028500802003b8c0006a08108050027b4803608021b30013808012080064d10d31c802c0802573049acc8010ca029c0098086319d00010c805a0800139029f00814a0811a9500023c80060908e0002a0197bc001c05010c0032080ecad002390800c,
  0x8001f7083acc801e0800409006090804edaba040002080008940a8d08168248b000012047864005408019810745e480520efcd000300801d990f219080bc08000971716288064b8eb1000080803b11007ca08016d1ac5400208b8b8c00e20817795000210812c08005c90193c88162080003b080022305fa2500d20ea9f0004401bf5800340802a8902bb0080260800c5b00f0dc800408009d903666c80785a152400b41d18f4004408080bd000f3480060409400004139758003208005d10064fc801e036148024a0805eaf0002c481e60800d8102476880380802a97001b58803c0800ffd04c09080a2b1fc14002407cc9c004c035784000608002510a06e080301332c000183fe370002008077f900445080420801003080ffc801208d0c800060db794001e14dd6000a60a404c00c27950d001da0800bcf0018ac82d603955002d0,
  0x803383001a8c840e3c949000160800ed5010bcc80301f73640060797874005c0801c8d00134c8040080eeab0002c4800e7aa3d00036081489f00013c803a0803fad0011d0800c080080f1749a8810a0809b2f001eac8082080001f08cc4081f8080012500e07081ce0800a57019d1c801a080007108000f10962810148080016f019a70801a0814aa90001ac803a0ab9d80008080110504daf880160e4bdc009202e318018c08283090000d0804e080b66f004a8c810e0807e5500f14880ca08091f100dd6480060e0cb8006e0789c4005e0825f15000120800e0937ac0040084cd9900005480c8093124060c080076101b904807639ba90000c0800a39006b58801208004e100d0bc800605a8b8001429dbc000280d7070006c08003df008d4880020801acf001f9c80220806e81000330802401e79800122d3144006c020b5c002a08001c1024f48800215b384004242e2300082,
  0x81708f00093c8006c63de0002a0582b400ae0562b0005608018df002bac801613bd38003c1f42e00096186fcc005c01af4400289f2b14005a08019810076f8815c03978000320803d2d0006448082738f18000c1ce600001a284d1c001e80d31000481d3b00003c280b88000a026544007401b85c000c5c272c016c02eb0c0558048aa4002abe9b1800780803577014538805a0803b59028b2480da725cc0002a9ab7c4004c08000fb10d13c802c074344001c02bddc0038080005303f3d4803608122530043d8800c3d5050002e8cb3ec00a808003f1282144803602137800b408158c50019b08080019730003008021d70a7db0802a0801afb01e49c80c008011590f475c802a089b67d000038815a0801af30a3b24810408046b10104148054cc781c004e080429101c70880de,
  0x14dfb4005001cb2c0022080be15000b58800608012530019bc801808004fd177edc806208000f1080014b036359000a08017330166d4801808001cf0800269015805003c07acac000884f46c004205d568004c2b341000a4080051b310eb8802485e40000183d94f0006001b590004c2017c8006c0550e000927915540172080044501aaa8801a5e129400040807d63000b34807e08eda0006208064090012f4811e0802065007f20801a080062f1167dc80f00800acf00148c80721712780450ad73c8001008043b5028278801e0862ea500006c801809f5d3900000c801e08016a9023700804a3281d40042080065b0110c8804608056170069fc800e08000711f0e408076db935400ae947c88003628b6cc000e080014b8f623082461cf52c007614e608002a53a4140030080d9eb0033b4801e080d1950031c880e63c43fc01e60d71100022,
  0x8003550d7020805408054130056f880b8080007103ae48802a0821913000bac8012961d700060244b30002a0809a910001a480fe071000008808003d74e39f08014094fe800fc0804b430004708174081e7e100141880100813171001d8880301495f8019e080011b017c4c81ec080103f00fa74804a0801e7104b2c0808408005d1004808816c0799e000c21e4fe401620435c8000a08001cd080035f0145ed004e04a9e8013e1bbd9c0122080089b0a5968802208001eb07728c8012080007102b5c0802002018000240b5432f000008800a0333fc0054080ab1100843c801e080013d0351c080260b64f400480801337020dc480dc0235a40002086f98b0001788012b334740028081473d0002f480020806c310034708018083a7b3000100802e3f73bc000e01979802340833d910003a080b22406e40692d4121800240b413000d214f464001001b9fc0018,
  0x8243af0006f4804e08016c30057b880068aac04002808068d7001044802408021e9001644804a754b5000360800065080012504fe450048080cf5500044c80cc04daf4006a0a282801d616063400520c7e7800d80adf58029008000970bd42880f008675b30000f880361c687400dc0803055005b1480ae08005cf05da08800c080855d0003f080182a4f2000180800ec3309ff0800c07fde8000e08025f901eb0c813608004450050d0819403ab58003408018b900b280801a08006f702cd948028106b0c009e08009f505f0c0804c81f2e801161e3fc400600817c6b00176c800a08001671c3038803e080018d2c7464800a03c16800025b8d54000a319c80003008011ab213ea0817601e19404540801acf00a1ac806c2dec7c005a08005031b5d00808003a400008208000c58592b480aa228cc8012671eaa40024080394d04bcf4801603658800a4,
  0xc7d778008a0801ead000a448048939e4c002408a593b0000b4802a7aa078002016a9c8003c08001cd00d5e0800a080462703dd04806008011fb00396c800e08000530328f080a0080009d3263d080a804656003620834040028080014b02748c8078091314002c020eb4005802e11c01b20c683000d0080e431000150804808018fd21384080549a0d28001a080c827000e5480b2080349707fe0080f608e9140032029ab000c40803d9d0182e8800808019b100e6d880460801ef70224dc80620800f470102e8810e080087100481c80c008005c900f914800c090d3c004c10000255c31cc803e0ee4000028080002f34815080f20607f401cc33e1b401fa087e49d000140810c036c78009286bedc01080650ec006408b944007e7485f00012080424010e080095540a430802a08cafd300008480920bb0a8007c051a8000ce,
  0x1dd28000a60c1a4000c1a69f400725f2e48003c080092f005a6080080800bc3401c90800a080028d03e5ec8014080cfc500295c8030080048b11a404801612c288008c02287000be080003508003b90aa7250096080be9f002868843401a3200240080026b00cd60801e87d15c002829466c002408000bf11081480e408035dd0029ac804272e0400038080144d13e7f0801208001eb04eddc808e0a9bf000720a923c001801c3d400680b681c001c01c5fc004e28c1b8001830ec58007404a440002e08004811743e480966f2118000e03736c002208213af0000d8803208823090000c4801e08006bb080094300270900fa02523c003c08022bd017a3c80bc08000d30704a4802a0bff0002f416b218012c5beac000605ba800002e3cacbc0002080050b00a7e0804c0802ccb00064880660800161015c0c802a08005d50445088048,
  0x8012cd0454e8801604200c004e0754e0002c01a468003a0800ae504c3448008080018d080049302a29d005a02b7f0001c0912c39000018800c08016d90945c0804408005d5250168807e04f3fc000a08010a3088d28804e09dfd4001e080160f027090803219019c002a0804b250032f8816c080078d105840816a08006cd02c2cc817293bc2802820813523000804818c37659c000e08204fb0003b08016080065522283480182528c400060800aa9031c98802406e820008408016330068e8808008032ad000848804e08043b5053a04809a08001f3045e88801404cca0000c01e00800460802cdb009ce4809e15d34000240801ad514baa8805e09a764002608002d701e1908168080025715bda0802a080004304f49c8012093f3570000288616a31ab4007208001b700b8c88056082e5fd000674807e080d44b00149080c6080963100a70c800c01cccc001c0800c0b00303c80500800551004f6c8006,
  0x800bf5003a688038080049301cf88801205d914002808030d100e81480020fc9b0001008068990004b0808c080f01f0002f880cc08194bd00062080041f0878007a05788c000406dc440030083693d00009c8048081070b000504821608000ef02ba408588080035905b5f080ce5785dc002802c934002c080546b01abdc8036329a80003408021490c1188800808001cd177f68811e0800185451af4804408705290000d4800a02ed70008401ad780042036eac006e0800d134c4f78801851e1c80018097c28000a1598f400180801e0700d404802a0806f8f00a590803808010f10060e0801e08fee4000c0caedc004e0412d0009001d9500088a6c5c002d80800137145010801808073c1001de080120800ceb00b55480d00805f7b00345c848236edf800ba087d7d90000c4805403400400101a0a3c0032080085f00f598800a081745f000204803e,
  0x80143b00166c801208088670016108024082421d00008880282ad90800740352f0006609553c00280801a2100264c8002080fb47001fd080421b2ccc000a043a580026080a93100031480062b3340007637047c0006131b3800ae17f1e4001a08018b30059788052ca5fe40066031bd8003c029550006208089d100125c837008006d3003a5c82a6cc80a0032c3f01d8001204846c0004d0809c003815d994001e081dfe10006b080460832a400320803ed70016c0809c0816741000f0880a828ac38000a06b4e400b47f7e140006a8597000020c2e0c000a05e218000c082751d00030080480801c45098a90801a0801c81002e0480fc0343ac032202e800006008007551faf4080261ad83c029a080259f09004082220800059080016f4be3e500462463f0000c0800e6b0a45f8802a80ffc40036,
  0x80035f008d9c811408006d904e81c812881d8ec000608967f700002880160824319000a2c808c390d9c0060080018508006bb010295006608b3a850000288144080f871000610804c02050800e497d310001a0800c9d002b1c820803a77c02900808509000b54802808007cf00945c80720800ddb007458805401a9d0005a08000e912189c803608006a30041d0807e08218b100018c800e25685801ae05ceec003206b04800780801ce1000ab880880801d7b000978809c03bbe0000e0302a40016050b6800c801eb68001e075544001e08016cf118690801208013192e94cc801013ad3c00242eeb040002080178d00628081380800b990178f080be0800e2f0023c480260801583008a28806c01f810007801b580007c7209d800d808008691e27d884080808d29001c3882a0080004f0819188060107fe800800208d8000a08008a500bc4c8014080074b7bdc7c800c,
  0x807159006dc08040028a40000c080017b01a178807408000970535c0813011cb2000e0080006d1312a080280802267014970802a138d8c007a9379880094100033500b9a080c601a01c006608020e3000ac8807a080139d0027f4801c24462c003e08000b30800283067121006401d68800147667b0001c068bc8002a08434d500014480ba480c300092074594024c23ab14000c080032b039b3c807e080013d00f0a0810208068ed0029b4802434912c005808007d30055ec805a5713500056080b28100167c80360802e85003148826a04f1140190080685900030c8008080ae9d00021480044b11ac00068d0fc0002a46e81c00c60802d490220208060b954a0001202948400420865959000108801e0802c5900168c80140801e8f02514480b4080b11d000fac8004081a663000d4480ba0800347005f1080240800599011bc880fe080144d00b00c80540809af700256480dc,
  0x16aa2c00420800b8d3b6f00803a0804fd9007a4c811a08008dd00778881400806a69000b68800c09206550000408034084c5610001c88032098a4c01da0802063000740807c0802275009f18801a2a6104000a172800002406bdd8002603d0640052104478003808126710018888082096924015e01ad38006408197e10000f0802a02af9c001a01f1780432080277f00082c81f609e3155000018809201d6b40012082eaa50000d0800c0247e80028081aa07000618801203fc9c005c061db400523db5b800060c61bc000cda7f3c004a0804031018c108012a545f400a22b1f98022e09c6a400be1ea530002a097d2d700000c809c05b734006208006177d1980800c12234800a00804d0f029bf8803c0d3b3000120801a35006fb480728ba5980056080035fcfbbfc823e026b80014003d7000060,
  0x299a94000608001072cf7a080245432980006080093500a6548048159e0c004608041090028b0803e08002a104b6948006080f4bd000a7880660afae4002408007d300412481a80803941009dd483843ea18c01be080151f004e80802a207f74003608024f50609408018913910008208096ef00bdfc80067c0f8000680e6a100040413970007808020ed0078c0800207f09c00600800463865a9c80040804e5f01da5480860858c8001e08103a300139480280a03e7b00000c800e0812a73000340801c080121f05b338800e0812ce5003134808a081215d0019488136085ac9d00008480d40809efb00016c800411cb7400a208005650033188032080286102222c8058080319900153c800636b1d8008a6c3d2c003e08011c50060888030661dd800100801327105f78802a100a7c000e2f0d08007208242bd00031c8096082a38008eb413ec053c08b98eb0000148018,
  0x800503003df08204126b6802a0080742d00d9588016080025722371c80061b67b0001872b220000c4790b8005623f884000c080a5fb000fec806a907bf0000205e45c00160805c75000fc0805a08001bb041f1c810a5676f800a008027b3017298805c065e00001608005b300e94c8048316134001a08004bd0043d0801208038dd00916c801e496a30003c0800b930047a880160804e850003fc80140449e400d20f76c0003a080202d0044f4800c0802e3308361c801e080024b11c268837e080043fc225e4839e033040002208023830a284c801a0825fe50002a8800a087b7010000b4800c08008bd0d1ea4802a02b4280014083660003c08029bf00cf68803618638c003608090af00065080b20805999002b5c802008007270108ac80b497981c002e04cc0800240806d730011a08012cc6024006e0b2720001c08001611950788014081a9a7000140802a,
  0x800ec306e858802a1921b4003c922c1c00dc0f903c005a0809e230057908086043004008208011ef000de081e6080408700a3ec802487cbac005008013ff0bda248052186978000c0860c550000908032080026904e9f480ea2696c800183add580058d77af8004a0823c0500118c804e08087a100455882a608005650530848180080b54b00bb7c80e40805617013fcc820e08149cf000138803e03cf640012459aa8004c08000a31905c08054092da800061e7a040254026e6c002208001c9080045d00eb21001a0806c97009d94800a080058f3130f88044064930002208008f518483c80120800097861168800e081a1c5000c7480820800fa100d308808c0800b030029f0800a7fe3e4006047366400c608011e70012f080d20e65ec00e60805a3b00266081501e0a4000760801fbb0510fc800c04341c001a1438b8020852159800c608001192eda0c800e,
  0x296d401cc0800d0305fcc480560803517021f70801e08003e50b6594805808088cf0049bc801e0810e2b000378803235b5dc00100806a93001b24801e0625f8000808021d7081748801e93f944001002631c004208cf7390000188044040850000a06bc9401e208e1cc7000068847e79887c001eb8d460000e080075500a9848016080007108000e533baa9005c0de820007001c2c00054081e79700031880027b1e5c001c08b968900009c807808008ad75ccfc806e0800427561b90800408d9a800ba0b12dc0192082cca50004b08048080044507f1a080140800bf500632880483727e8004608007270ac6bc8074080ca7f0014b4804608000c501f6f88044027520000c08033470011f8810808000e901a13884ae44f6f401ca3729680072080b867002edc80102fb8cc001eba20e8005008001a3069b1880585722380038080f5d10008088004153180002c,
  0x2e5780001a09e96c00280801d5d054984801e0855c00036024b040038082245d00008c801c0e778c000c04fd9401040445fc001c02f61c0138044a84004a027130007207918c003608000a701f10080840bb7680004080127d005a30809c4165f803380bfa0800e208465b500036c8080527ffc0012025120019c2c79a801220a103c0100be839c007808059ed0004d4805a03a2c000200802831008c0080a808019b10088f0805453cfa80030022588000a75867c002a32e440001203a6ec003c08029bf0481d48018086dfc00a8099204002008407c001c08001a307a124809e08001fd00fb90800c1544c800a232287c027004f70c015601ac4800f408006ad2d3ea0812012fea0007a0d402400a60a33e00168080415902f67080fe,
  0x80161500232880320800443003a34805808009ad0d1514803c08000bfb853fc809c06b934003c080014b028e548074080016f04f63c807208ab50001206eee400120801a23036f8880b40800f4f01f900810208c7f0300002c832e0bb6e00132080f5630018cc800208000d308008a5012279005a2ff60c00162c5cc80014062870000aca3fd400b60802615001570800606e44c00400802405027d8c809c08001cf7f29fc802a4a04780002080170f006224803a0800ce30013e0802408000a3077ce880f014cb380054080091d04c710806e0810127000134803a08005b30cd500802022fb40000c22b8a800180800e59007a48800c7c73600028080125f04e750817478946801fa0800f2900c20c823a124fc0023a0fe32400280b6f64007e080002b0e2b008032559fdc003a066b5800203f35a8011e0a710c01eec29450000a080009d94b384801e,
  0x8019ab0dbb648048a2dac4006008082b5000d2c82a008003e50b4ec4817a0800fd904dda880180aed38001a023bfc001805a484003c0557d4003440ad84002c080935500052c800a03bdd8005c7e5590008a15fa9c00160cae90009e03aaec0042354310005408016a906e2b8818a22e3e400ec01f8f4007209dc2800825abed4005c08aabf30000bc80040802135008ea4807a0800503015d6080462800003c2d1d48008081545100064c806a080cfb500165080ba0802cff0434f482b40802875012634802a0976c000460608dc00380800f5b52acec8262105180002c031c5800760800bdd0344ac80083c283c009408006d3005994802c080090701d13481200cc0c4008e08279dd000330812e39d63c00185c4c04001611b908001e900bdc0032080042d0da2788022080430700474c80540841c77000174802a,
  0x83ea410001b4809a08000ad53c520807a08000478b6d5c80be0e23b0000808229130000e0801e080017b1577ec80643989640002089cfd700002880940800335058d708038083b8cd0001c080b84963500048080af27006cc08044083d82b000098803cb7a9c0000c08036af002558805e10868400a410dc8c008201b660000c3f50e8013a0808893000e3c80185424a400d20801c8d000c4080ba47996c0414322acc001e069b9800280313c80054081190b0007b0800207d9fc00d60801a930e0ac080720823b1500014480500805c8700b92480821240c800140800b239a153080a015a8f0001408001eb080044f0180f9000a0800035080004f09fec50030574a04003caf995c000e0896f1d000020801008030d109ab0080da0255a40174114914021a0800b650050d0800224188c00280a206c00d4116dbc0058252aec01080805ad30012e48024,
  0x1105240028031cd40014158b0c00160b8278001e080020b00f804800808182e10013cc801c1d865c00840804d05002a24804ec59130005408021dd11cb08800608000fb020094805408046f901a6ac800e0819d170001d88046a30af4000cc1f32c00360800115011628801e7088f4007208000530659e8828213c914031806618c00440802ce10066bc80660800017532c40800c0816ff9002758802e0800259006edc802a081a47f0017288008081f20500188880180c82e800280cb8c800260803fdd000bb480840816073002b948022088d8e1000090810418b1c8020e0801613001014812c054c3c0014b2621c001e12fd10003c08001330800281016bb9003ab866ec00082928a4001208010e72b6670800c090bc8003c3b63c000281d1c30002c08007bb135418803c08003fb4603a0806c08014992d3ce8843604833c00900761940014,
  0x80403f00402c8014080c133003fa4805409417cd00002c8016081cc9d0019c8817c292bb001f8265900001c0a88e800c60304bc008403a20c000608020fb002ce8800e11e6640058080115904824c80500209a4010c0a03a400e0092a3400c618f088001608100b50003b48006080238308ffa080180808baf00edf080783dec0000240808f3f001ae880480803001001e78801e080253d033dec803006ce34004a080673700aad8804208017e903206c807208030ef0028108028032040005c08003ad0114c880c62d6d7c003c4318fc0534033e2c02401d7a5400ea080029301179880040800b15080f40802c0800abd09e698804e032f8c005808013ff04c05c8018080116f02739c801208003c7017fe880120327540006036fa8000608001eb0800295041fdd000c0287640012025ad000860263d402705342cc00520801639000b408002,
  0x80172304b5dc81e20801fa5005f6882ce920f04010494843c0030028cc4000a1dd4b000240801d3f056958801408051f502cc008040080166f21588080360b81ac002008020470219ec80d208498bf0000d082580800a31002680801008000251c61a080181fc0b00014033f280022080016118ee8c8014058f9c002808006535076b48014be520c00c032ff1400040821b9b0003b48062051818000a09c8ef300000c806006dfbc007e080002b06c3d88018037248001e08b2e4006e080033b004840802e02688c013208000d30c9900849e0800fd100110480ce08445c1000038802a0804285000a6480b82b464c00863390b8004208361a300014c80580800d8702ef5c80320577c0000608001e71d1bb4803c01ec1400180800c6d0403ac801c1ec6fc004a0815da90001c0803608008db00a46c804608ee7800480800b6f0223f880aa09f13c0040,
  0x34ff800684d81c80082080246b006444803202bf10001208003cb08b06c804808026cb0065748036081f787000c10800a3e8a3400380800fad0011d4802e0a839000f81554e000660801a03009074802806246c003c080032b00e31c808a97fd2800ae0801d950019a48128080017b08001eb03eb25007006156c000208044ab00c358801008001a5ba62e88054035d60001e0800943147d448042080028310362080b401e9180020080107907505880ee0203ac00908215d4012c050f7c005c9b76dc0006080aeb9001360803c08034ff0008988046080149f0da64c800208247d3000068807e0800b7b6c25cc800609d03cf000010802201d28c0020080664701c1248168c0edc400a20800745140ff8801eca24f403c00800277005aec8058080098f024e64801e0278d0002a0e2d3400080808eb1010acc805286200800480801231144618804a19135c00ac,
  0x81f951000f2480681b31ac000a0fbef80008080046908004bd0032c900540800dd3005300800a08014cb002844804408505400480803f0b000bfc804e080c773001588801c08002e71815008008080803f00071080240800d3d5d6068800608003f5960dfc801e082063b0000a08016279b6400b6080769f0196a8807c0802443000f908324c2302802fa9bee5402883233ac000c08011270023ac80c20234580016099444000894d6cc000408000c5056bd48062082b4c3000320803608002ab00c2cc80820809841001ad08014080c763003698806c0800581003e508024729238003c5572d0005408003130b2628801e0801d1b00d2a4805a080975100023880d008001f70800295028b1900266752a4002e4f2e7000c608e02c004e0800ed5012b8880e0081b803001268832408110c9000f2082c20806d7b0018fc805a0800ce300ca68803008038a70647e8807e080eb61000144801a0f27f8006c080a213000200801c,
  0xe646c00d40801c13000ab482ce0807603003f18805040e518000408010e711de40808008000a32d2bc0802a2379ec00700d97f40024020c4c000c08029230045fc823a080044507972880bc172dc0005205de4c000c1e0b1c0012080028102376080140805ba3001088800603293c001e024d700034139098001e08018f5005f6480020800971264b38807e64b344000c8efcc403540cb4445000004806a14488800020826ecd0000dc80125cd8b00028322ec0006601a8740018080052900b4cc800e035168002a46f8d4003408010390234fc803808001f700d4a4802419844c001002db7c00300801d3500e45486960bdaf80036082a6fb00006c800e083439f000200802408008e90038f880100806dcf000f4880801f93780076080143b0014dc800c08009594d8a7c8078890b2c008a0249f000900800a13004d7080ea,
  0xae26c00be080015d0e194880260803c0d003b9c803a1693c8003c08008cba493a08020080a6ff0012208018109a9000d008000710e2ad0803e0802e9d06a45c80f4071f4c000c080008907182c801e08004930797e8805408003fd003b70801a0800047080042503a46d022831fe04037828209400280802ba306f234802a0803b2d010848806c0e718000180802ddf0031508050030050001e0817d0b0006ac80220800175085530806e072f34005a9feba00064089d2c5000018800e4231ac006608008710c5cf080100a0b90005a080010d073e9c81e044387401ce08000250969c0803ebd6494001c9bfcdc001208008e1007a588066080035f026c7c811a01c218006008000b5119fb880267544d4001e2775a000480aac3000361045cc00d02b8f2400020800a9909eb00801c0edf7800080800119080014b10c3b900461d7aa4014c080201b16393481b4,
  0x800db73ba1f8800808011a70018088048080017508bd78800a080011902d9fc8024080794b0050dc819a0804d810039f8825c59388000860801f510c57d4820a080021d03926080460828b7f0001a480683c7964002e0808cb1000f7880e4080024b256560802cbcb9a8000a0800b8d1170e48024080768b0018cc805c1075ac00221208d001e00801471018e1080f8d9da80000a3615fc001a08001670225b8807e08076df0021948028c517a400680f216400222af5b80200ac461800ae09e5b401b408164650001ec807e0800409007c38827e05a314000a09a124d000018801e082a4c100006c803e0801069002e9082160613e400e238a7200020019ea0002a086f4fd00002c801c780d14007e08017a50e4198802c2a8cc000460800871003b948044bcaaac004e5264f000be0d8ef4019419d84c002a08146e90001288046c2604c00bc,
  0x26dec4004a01c7a80028077c880030080173301aa188348080118d0b4e88800208118e500054480460800c9d03d0f88008182b5800040858b6d0000608144096ae7300001880503754e800825de7b4007408004cf0102ec801c4068b4019278123000c8807ce000303a67c0000a27fd8c001e0800a750a5c90811a080119b024c3c80c208e65b7000038804c08006a301602080a4080061f021bf8802808003371f2618809808bfa11000028800c1914400010022320003e08f799d00006482a6080058f01206881180813b8f001638805c080006d080015d502b7100166a5f3c000c080075114a24c8012997a5800620801d9503a9e480647e462c0194081e149000bec80d00865279000024802a080005908002230a752100e0120560000c08001b706e0c880a0080b9830019c8801e08002b308006cd00a6a5002a0800a97209a48806e08172450003a480160808dc5001d7080788016c0002c25ec680100,
  0xc3414000e04cc10000a0801ca5003d74803e080003b17bd80800a08009071b006c8014080fd670008fc800c2c375c001c089ae7d00003c800c8a25a400500846cf100010c801602b290004208003d100747c803ca26bc4002608033f100e34880c408006d3154440803809cd1000280d45800138080741500033082a80800089080022301cf41008e0318fc006808010511b3e3c80165bace800321a836c00120724a0005405dc880030080008b08002390de239006c08005bf0043c0834220f80c01cc080acf700ae8480140237d40012080295d004088803643c5bc00284038240042080004f033c4880ea0e415c000808026ad077774800a08036d10083a080300802c770099c0803032bda0001e08000711419e4803804415c001c0ebe0c00240800aa90073d4804a357d6001b0080831b002740807c68a2280006081018900447c807e08015f70a97408012,
  0x8007db02744480260800a8108006880f0080010f053e788010080e705000c1883180820ec3000ca880080803fcd008668800a4202c4005408003d7050d24803808005a736f61c803608068b100088080ba04a7640010025b240038059f740030080622701838c80404aa03c00508f633c005a0800e6b089df883dc0810525000690809e02c444002802487c000e08002510079e8801ccb0430004a04966c00420802b6f005e88801e4283e400280800b9906de0c804e5410b0011003f43000ea274de401c823111c00660801c8b011ba0800660946c006a080031d3675c0809608001b1b0c4cc80443c7eac004e08046e500c0d080640801b9d00ade8800e080123100127c80640800acf021f5480180800a9f0035dc805408021f110242c8014080b3cb008dd480100801ad7017a9c84ac0804b0b002074814a0eab18006c1877600088086fa3f00009082fc023cd80016,
  0x800da30013a481860821acd00024081a008130b7002e008066bd7d24000a08000830be6e080780a3a70000223bd1400100800a210059dc800c10e564004a09979fb0000208030037d00001e083712d000284808a0802e330007308028080006513c0e08080080973300116080e825035000365b7e14000e5c0df800220821c4009e0800061080007104a2b9012a080020b26c01c81880800fef0769e4802a08004bd033cd0809433fa6800680386d800be0800257032f948434080029509130c804001cbfc0042186e10005a080037100828c8026bb4c90000c0700a80084080005302a7f08058089ee0001204800c002aa77588004a08174890009ac80880800b11330504803e04248800060839dfd00052c802a0801e4d080f9880120fee2400664428e80052073f44017408004b101aa9c80aa39e2580054080189d00619080820800c319ea60c8204,
  0x8110d70018208034041fb800560801997014bf4816015e9dc0422083258d0000c8802a0259dc001e1eddd8004e080972500fd848004080035b1f884c8026089431b0000b8801624fd5c00060804b490028508068186040006a080b705002e2c800e08000df080016f0f0fd1002206d38c00740800e2700385c800a08001c1416eb081823fdacc00044e00cc0086027d1800341ad6f00054080017505c3e8805a0800eb934a334800601c098012c051450001e080146b19cfbc80140803b7b02c95c80820f403803d20828cbb0000fc82e8af58040002048d70004e1f02f40006084f4590000588036448cc4000c07b184000408175e1000534803602be90007a0728a4002e0800029526200801e0800043bb1994807a080018d08002090ba83100123b1e740078103ed4001208018fd04f688807e0814e2d000e4480100b16fc001408000ef080010d0caae50304,
  0x1522d0000a294c0c004a080357700923881144fa5a00028175b30001e08000c5634d1c801e082ec8b0001f8802a0f560400a8089ab40002080f2b1000b9080126ed3440018023354001e08000ad034de080243be888008e08759290001a4829408006ad04bd5c802c04a8c4001e1ea0c0007e38a6440040080028d03bdcc82f4280c44031a3b564800240c7a6000760800edb1bff54807a0800fe9008480800a0815f230000b48012080009505b75880326481b4002a05f0500012335404000608004cd89dfe080300812815002200807e64ddc4000a4a7ed000060fd074005669f75800b2591f0c006e08003f52770d8808208073ab00026480720800c07003bd080620800779052634805408d6cb700007c800a080004f40f530804a08609970000948040084a77d00039c801e08052e5001140805002a320010008004bd4b92a080e0,
  0x995a2c009a08001e701db80803c0849f790000d880140e94a000400800e71024f60801a6d1fbc005a08045bb000448800408002dd00e31080ce08006fd0151cc80f60be388006403852001d4057d68003070c8a8007a08042530004b480ac080002b17c3dc83560802a6500c02080460800d035e49f4801813d124000c08006df0a104c80920802d1f000a28801808009710520b8800604507400be8b2bd0002a080062f3cdbb4806208039cd06c9f8803c0805213019d20812c288818000a02e89c00b4080012508005cb01ad9d00445a1cc40034085094500003c8002033db801320800713008f448016055de8004a08202af0011a480302663cc004608018a700400881384f24f800b4080038b0053d0851c08011833c93788024080c2bd000f908068080002508001df35c7e10010096fc0001a832a8c002e08005a7004830802c080972b000ec8800a080438b00503480080809da5002af48042,
  0x1057a400ba129c4800ec9cd6d0013c15970801163e0c5c0004966fb4001438c984004231b1580046080062300348c80660672000032080023b3427f4849608081c7001e90801e08001df01a64c800601cf98000c085615900009080080802a6b0104008054080119b03fa888006522e8400b2080263f004788807e45d68c000e0800f29058670804237ff6c002e08000c508001b10ba9f1005008008ad0020308012080013303680c800c0800ad9002e54800c3334e4001e0635c000a608011e730f9b4804a01b2e000460813d2d0000fc80a80a878c010818dd1c01b219d53000be05136c00b053301400a808002f90800313004d5500d2022e40000a0803ba70269c480e60801bd7093e20801208001a51f78cc805e080590301290080cc080103d00121880fe2095ac0048c4d6ec009c080060700599c81ae08039bb0474788048080017bb165288002,
  0x8d2595000028805a08005cf0044848016047a48006002689800480802395006b5880328208d40018080019103444480ba08023330c8b4080ac026ce8004e08504bb00021c8080080009d080016107aaf5008e036510002008011d745751080600801ac9002e70816c080114545bef8811a0808d3700185481220649a0000a081001b0008f4801e2626500038080017b0924a080185320900004080043f011598802008008411528188094080035f03d500812e08011470040c484420800829015ae08080080202703512080900800649021800800a089d9790000248032080033b08006c5006f590060cbd4a80064080da23002a00801e081ce8b001cbc800c3cc60c003e1345d0000c05eca8021c080b80f0004a0812008058a90006a0803c539c48001c080013d23b1d08030144270003c082cd830000d8802410c7d0001e08bcf6500009c80180800c5f1cc0bc803e080150524a3d880b802da98006208002dd0228a480dc,
  0x80046300349881c2080e87900045c802492c6dc00ce080091d97fd00804e0800869006014802a01b1f0002e080385300120c8054080032908fbd48042080001f29614880500802cad00426881d808030e5007608805608028750029d48096080102102ff6080ea06c85c004c08045c700153c8066022c68012c08000350800287177c31007208a8ecf000054806208000710a0238806608031f7083f748042080edf50005788148080823f0039d8801a08193db00031c804c082bb8b00030c80020807ba9003478803c08052bb004c00803484748800aa12a30c005a222a3000a60803599000b0480c2b293c000d60800d214b692480740bba9c02dab46d68000808412c30001488034694e00002602129c006008009c70452bc802e08002cf00e5088012080025f033654801e08021a10442688260080206500318883160800d850572c4800ebec270000a053bbc00260c81700016a3b24c004208005150076208014,
  0x1eafdc007c080394d00113480680379f40034080004708000b342f6e500200805dc1000c6480160511b000302738d0003e0804c0d0008ec81024f71b000fa080050b003d5c82286bffdc00964f2b4000540294a80032081d1fb0012bc80460f24a8018c0811d4f0030908360080241701ebd08020643070001231459c01268af920001008000a705448080320801d2300197c8006080050b00d9108042199b140066272240000a53cc64001a0805047005a58807e064a54003c19a1440054082d3dd00019480520802ab90008e8800e08202c1000094801e16be600030067100003a0800a7f073b5482b430ef2c00461a6b68000208016af004a3c800a0ebf800038080009508002510c95910036080922100d7cc804c080183b000f3c80ea16135800c61cb15c00140c109cf00000480120f0e6000125d621403180800b234ef9448052,
  0x345e6c00ba087cc8002208a7a4003004ad6c00020806085005d40806a08005f31451dc8132316a58003c71d2d0000e0803acd03b42c80220bba10003c0809cc100103880120804bdf02d03c806205b15000280800685033780800c06a60800508f3e7800b20800683033564802c0801a4d00b86c804c0a6c3e100000c804a080103f3de3a0815c1b30c80072790264002e08001b132b5188036085536f00006c80241a9dfc0020044fb4008e08040b10006d8801808001850229c880b0080044300ed8883100805c6f00400883a408000fb08001c900f0a100460d7a3c002a0ce1000084080065b026508801204a60400020817eb50029f080780800481d25c20800613ff9c000c49ab3c00161229d0001e029f640044b1e4440048086aa5f00002c804605b290006e28f77400460521b8002420df00002a0843f790000e48080,
  0x3056ec00040800943d78cbc80cc08000df05ced480560800c1123c0c080b40814ab3000a8884ba08003a917bcd48008062254001e080a0db002858802826a4c8003c0800151102510804808024bb000840805402452800b0080021d0f80f8805a0d31fc005e0c5da8022208000e31fe3e4802c2899cc001e0801867001850802a0e3ddc0066083e36f000130804e08006a376a2b4803408074e100069c80060b214000540800097080009d081c790044080026508002810108b101480807267004c80820a0820dbb0012fc82f023c3bc00c40801d0902121c8098bbeeb40028081b3ad00012c80080806791001cdc8070ade0bc003e042ea8000c080004308000c73db701007c080064d4bf798808608004a308004c10056750070ae0dd400384c7fd400160800067201d808062792c6400b4120dcc00fc081bea7000cec802e0cb10000f04193a0000208003350f91dc82d413b684030208006650278b0808a,
  0x8000a708006f1016bad00040800eb7009474801452443400f40800ec31f3b0c80980821cfd00008c80760809f950008a0809808000972210f080b803018000360337140078080228500081c8002080001f7b7960800c08001bb0090c8804663510c00440801bd70022c48046125d1800084ff73800061566dc00040800071080015b04a425000c08036f7001d4c8044089ba4f00004c80ae0800a930042e8803a8a2f64021e037318005a02ab24002e12d2a800ba10029c00360957a8003205eea400a00800f290043a4803e0804be90027388016080009508002d711d2ad0062080025f18d7d880303175a800cc0875e8d000020830a08002f90c6f8480fc43effc006608007b506688880a8080215f0068b8802608040db03a6c480280800df3003b4c801414b1bc00489d868c004c0802501000d1480500807ced000214809a25621800260801b9d029f2c809608000717321c08016adeb9c0044,
  0x80085d016b30803808010f30065c080360800301080044f00c8bd003408025cd06c62480b408000a708000d31e14dd002033fdb400be02d0a8001408005b3c1ad20802a09bb4c0060080277700652c80fa08001f701a838823c0846a003b8080101f0174f080141f5728001e08022a3000a6c804e080358d0008b0801608100b10001bc806e1b6ed800220a37b0f00000c8014080654d0028fc804608000ad0219f080c26f565c0006080a3d5002ea0809a0e88cc0006081cde70010208084059cb8000c0803865050c40807e0801f0d016344807416e4f4002432b75c0168b98d2c002a081b5ef0001708094ca5af8004408022db02d3408028082ec1500015080905e99b0013208010a30073a4823439f39c000c08036d102537482e40800bc30338a4801209e38001ba080570700207c813408012d11cb5e4805208003b900f600802c0e0ab8000c0802629034b7080040803dcf006bb88012080358f00069c8008,
  0x800c89001480801e08004bdcbcffc808a023890002408003470476c884f82bb7b8001e07a6fc001c08016cf01bf5480060800bdd0202c8804e080022d0981e480dea924200008769b50008eb9b494000602e3380030080135d000be8802a8b3c74000207ff90004c0780180002b1902c0022080006708002650d527101c8080a5a90012c0803208027ef00701c801819a81c00301a4dcc00786b432c001042ee440002080028d033338801c0a4b8000740caa7800a008002590447a884fe63bb1401b0080c3a7001efc808ccca41400c6080232f09bb58804c0800737a325408014442478003c08006fd04262080185b5c10001c0800a8505c5f880c808016e1024c98804e0863bb10000ec8016080045520e0e080140800617006dd8801c080018508001a5062d010018d93350006c0800137024c488080080316700b938802a08080c900085c800c08349cf00004c802e,
  0x800abd054e28808c1cea000124080013d08001df071d19018814dc58015072d67800100801a6b030a68803608fcccb000054800c0802911086844803008020770295bc80b4095bdd100000c8056080028d033bb0801e080b005005f54802e081008d002c88805c0814f150022a0800c3e77a8001808004074ff6a880a20801ebb0b9cbc8258080487900f3d480544585fc018a094668024806bde8001608ed1c007208055c9000df88048096528000c08001c1008be080026700e4000a08021410240488038080baa30016588018084974d0000e8801c0801b2f0015f081e0471390001288449c003608034af000ae080060800151014dfc81080360e400d2080031301d160801a0800a93029dec80040802a4f079d34801808003f509d1c48068233f14006c08eabc003608007eb2b3be08006d79e0c002ac350800078080250107103082bc0800359066d38811604b154000408147bf0005348032,
  0x808670021c08063c10017d88006028e74002808149050005dc801408061e10064b4800a08000d30e1d20806c030f7800660825fa5000d5c80a880b80c007808f88c00b60cfad000040b692800145364e000040809dc3005dd880680c1ce800580b641800bcc605e00070080d8cd001680801e0800a9700dd0482b418eef4002a082d60d000748803c0520f000f40edbb8002a080035b831ef48078080144d017e44800c45075c00200a55bc009408005930152c4808c3f3c740136108de0007409d070700000882860819777000cfc80c6261ea0001487aee80030cc3968001803e9a8004c080085f4aa8d0807a50f36c00122a1a9800120800bcb80a6348010050a0c0054080033d00768c80060afb00004e0802e570814ec804e08009237caad8831416702000660800a570cbd04807c13ed8c0162,
  0x80045d53795c802208080db0044b8807403b2000040620b8001d008000b51199e080304e9f80001618b7b4005a0800be96395a0802408001a508001fd021bb901760390a4017e141390008608006b9008a9481f0080368b002fac806e6f2d8800602465f8008e25c64400143ab5cc000a080178d000f30802411206800427d75ac0008080d3eb00022482100815edb00071c801e080083300c6e880120800481024e2c8004bd071400780801dc50063fc805a0804a6b014b0881d608030d106e4d481c008008bd003e9480fc0805c7d00060c814c0b7be400b4042b5c00042737d4002008fd783000014801c0806c5501b2f4802a08029a7000ff0803c1e8e0800660800089080008b0665ad003e08ffb00004080d34b00079880e0082265b0001788024038b40006404a0e800ce2bd78c01e608155930027b0803a080263b05892c800c0884a0900003c80900813c97002dcc819a,
  0x80224b00c80c80702dfb7c0002080e48f0020b08078080f4a30014e0800a08009771e150c802008010250b303c8024269d8c001808041110167bc801e05e478003c01c120005a1650a40238080016f09d5cc804408014212a925c816064716c00c0083226d00075c8008024ac400067899080016080006702a33c801e080398b006bd0807808001c100d5c0801208025f70009b48014080108701abcc801608000fb296e68802c06b090003c080574d0195e880d0080ab0b003fa8806c89b20003aa0877839000034802201b61800561de33c00060800c310036d0802408327d70000c8820224c63c00d8080137b00198c815ebad58800d6080027700a3ec80fe080afd50010708016030a5c002008001c900df1c80060857bf9000088800a1d56bc002c08c55e100001c801023e404007e026fd0004404c4d800a60801fb5000f5480144aba6c00600800815b0044c80b4,
  0x804ab1000ee080040852a800928bc24c004208001a5107570805a5abb94003c5332ac00040fe82c004a02cc380016558f0c0026906cb0000c08000c709986880404b72780116080254b0007cc8198080606b00ace4816608206d1000930806004a070001e0801a350273b48038081d473000c9480b20801d39027ae080687a06b0004622f464002008119cb002d5c80060817d970013888040038c88003c080009d080022306c001002634c9940052081be65001a10800608001af080020900e485002c3edbfc01e4152f6402d65f3fb8001a6dc23400041c821c000808096c1000284804c30993c0038bd233c0040090e239000054835c0fefbc0042bee5c80018080092306ad4880de08103210050b4801608009ad059f7080080800f6703f20080580800b2d004cb0800c08000ef21568880140237d00012908a7400040800f070baa448038,
  0xba4e000149b58c800c60aefac03ae0801499251f9080062ab50c00582d5ff4000c2cfb14004e080050b164ee080240800b1101d148801a0805dd300044c801e080041b008ae880d008002512a15d8800608001073e91b48006886e90006802ef6000240819aef000848802a080028302af64816602ee7800e00800a1f003b08800608cb3f3000014805a08cee5d000028801c080024b0580808098125cf0010c14d91800ea01e17400601764b4008608005cf1906a8808e0a944c023a080457d0007c882a20803dc900f7fc800a08008f9001e3080540800fd90171788080053ae8001c0806e0300099080020802b3f00058c804e1b4790002213425c0038083701b0002ec8018080142f006334801e022af000460a2143b00000c804408016af0055dc80c0080d5c700469c8094080030500d7dc81e2080295d0162708012080017b041dd4801e080061f073730808e1168bc007a,
  0x69c28007c080052f02b50080180806bbd000c90803c08003f5080067f005b39001a15c9dc009c092c2c0010080016101584c808c08014d5002ddc805440ea6c00040800ef9013cbc81bc0806e3b00261c81520fca580018174688001801cd08000614d3c400640809b7700345c80260801999000d58824008209ff0001d8824602303c00120810aa50003b8801008011a72db778801e0801b5500417c82720a2e68008a164bfc0022bb37a0001e0800f0d0737dc8062080013937aaa0801c080c8030022688020080147114e0d880be0824b39000564802c05a63400960428f80058098c28001408019ed00ad50801c344fb8003605289c001e080359900045080f008002690800599007a110014080413b009398807c02115000b0154930042a08020e302ac248012297cd8002a0809a8b0075e4801e411c48000e023be400280936b400060260700018,
  0x800ef9067088803c05c59000240bca58002a02c86c00b8074db4012008049e70022a48102138120033e046384000c0805aa101f9348048081aa550000ec80a8082839f000e5c807008098150002ac802c16786400540787fc00ca304848004e34a6f400f00f497400a208008e10050b88012080059f003aec805008468530004b480061e30880078085c2850002d8809a6ad8d4004808005a7004a1c801a04c04000ae06903400424b4a60000c080017b20a71880062ba114005a080438d02a44880100826a9b0000a8812c023010004e0f39cc00268d0478001808c04b7000098803c2dac00013608001eb0f2ed4815808008cb001a748156362a68001201a47c005469099400940800871094764810e04fc6802f008208e70001488064195d8000b40800071030eb8807e081d387000774800e0233000084,
  0x80029508002a5008819013008055970121c882220295a400c208d2a3f000040805e0800c2f001a94801808007510134dc805001b85c00122fb6100004080e84f0039188038080268f0007a88030023a88005e08082c700273c81f40805aa300704c801201a9500016080023908002cf044365000608015c1003438801e0801a030026f4803e0800029080028105a50100040804625027558803808005ab0b213881b60800dbd00568c8312080045d08c8788102b0af64002e08e15f9000018801808026dd00ebf8802a069bac0030085c67d00018c806c0804c6101d3948026080f079002bf080040f9018003008001f791903881ca0800f3100149c80de099bd80082d7d71400180806713001fd4801a0800059035cf0807608163d90002348042080006559940080303062a000300816ef10003c0805c037688002e14376c014a08ebd0500001880548945100026080026b1461bc80480802eeb072d3c802a0809acf0019c0805e0801613003d44800e,
  0x80010d08004cd01949900781450b800580802a8307b7c8805001b50800f410000254b8eb083503ea9b000160806bef0087848030080046301a4e4801a08008db08c590803408003290316c88030797a18004a080acaf0003f48042725e90002406392800360787cc002a080144d0035488012344984002a080751f0104f08040080022d01911080060801d75065cac80200802beb04931c806c080027708005fb0068ed004e04ac5001120a62ad500000c80260800337585ac081361da7a4038408012310092f4802a0da6b8018203d64c00fc08018d700c454804808374090000ec804e0800269cc5dd0801c08030cb05de888068081304b00414880a608a3229000054801e08314fb0000c080200801af3001900802276118400c801d76400460800fef1a5f208104997948001008005cf0800665003049002a080f637005fac8014080030101141c8024087a6c007058401c00da080015116966080ca01ef3c0212,
  0x8007730baedc80200800a5700289c804c098257b00000c8086af568000c606c7b4005a0801d530b48c082380801933001410821e0800dfd02dbcc803c56ae14002808024d903d20c801e454e3001a40800a9910b19881f208005bf006024800e080d643001f48805808000530fbb08800808060df0195688024080b9990002c0805808739000320810a830004f480161e5400001a14e984001cb94b4c004a080005309df0080f0082e200174082a85900059882028b8b7c000e08005ad367bc8803408046c7000750801a07f86400460810ab900069080120826d79000d8c803e07d0f0013e080107300245c805e02d2e8002043eb78048408001b71ebc70802a084248b0002f480425dc918002c08003f50178a080160523a400320810f7500085080040803a1500247880540cab60000c0800b93002da880323b567c001e080514900cae8802e614f7c0020080153d088ad4805a,
  0x816669000200812c7e798801d80815ee9000eb880d80838cc30000788156046a94003e807b6000460800ae7005bec800608138c7001ab880320a15b2d00001481e46ad4cc0116463b7000de08000a303bffc8030080c6130005e4811e080007f193c98801a08030c70093ac806408014b7001fec803608000ad0800305083611000224e44c001e08022e1000af0800c08029c300821880f608003770d2e1480844a75cc00a0080009d18ff9c806809ccdc005e080039700de18805cbc4760007c080416b0003d8807208001d308001e7087d2d004a0c0a90000a081e30500078c804208001c1011a1880480800025080010736f589000c0f88b0004e05e2cc00c008000892a45e483cc95e0bc00c208073f30004e88006039cf4000a778db80012080a52b00036c8006081512700010880203b9318002a080188500169c8006080a5cb000598809c080031d08005fb00c4710004080044f3db8e880aec32d840014080565f0010b480d0,
  0x2e71a0003a0808ba300047480a80801c2d00681c80925f78a8002208033830013bc825a08001b73df900810c0815b80032080e92d004ae4800c39ad8c0070080455500068480420b6118003c085cfcf000030801e1d8cbc00060947af7000018800e080357d014f9c8046405ae00024080d5ef008568804a4cceec00be08072ef009af883b61372e40016164a9000ae0800a610028d480a83e4cb4001a19df5000661af194002a080089fa890b080060800a490601fc800468160c00120800709c81978803e14ac14001ea12640009c0801db7001bc8801017542800f00854ff500004880440800685004300804808044ab00167081da4e523400be089e4b90000c08020080082328550080640807e2b00151880c02c40a80038150f5800be0527ac00f2080220901ae288040098718003220e55c0010080037701188c804a02ba9000a8,
  0x62b80027008000b3080038b03fae100e0142ca0001c081b7d9001338808c08003f50076708018180000d080004336cb21001e0d6744007808667f70000ec80060983780078081707b000398801e0d811c006608009a900a6d0801c0882123000168800c080a7ed0002a08014082f339000068801608734f50000fc80300a05db700000c807a080d29d001cb8833a148fd4009e19aae8000408002f507fc8080140706a8001e5735fc008a14f848012408000ad08000ef01e84100ba08002dd0eaf3c8050d258b4004208007cf2d23988154659880028a0805f95007d6c801c01ac7c0006080023b0bcd48802c05dd10006004091000280804c7300fcc080240e8e78001e086eaad000024802608041ef000b50803c0800eb704b098806008014b7001718803408003ad0933f081c408006550149488222082b7cf00091c8072953aa0004230a38400400b27940102080006704f038800c2a49800050,
  0x805f0900027080d408008a5840e688102080597b01121c823a08022250012b080043e9628003c34131000aa2ff57c008208000c10d3398801408004fd049150808408032b300c99880d8c4a10800700449b8010e08008830147cc83360937f2f00003080241d3058005a2fdb04001e08001af0f63d8801e3863dc0026080413f002dd0806a78a3ec000808166a30001648006042460008e04491c00180806253000534833e07971800242589b0002a01ed64005808019450567fc808a08010f1108888814604ce44003608023b1002180800c06cae80012456e8400160801b7f0009d8802c0cefc000540d161800367badfc000a08023dd0086e8801401ee90003a08002f503a944801e080092f00b040803208002e701930c80dc08003a100b70c80320800a6f97dec08040080cbdd00024082f608011d705070480520803a1302e9b0804e0803d79040224820a,
  0x8bf5d8018807071800e2028df401282b79bc002408000c1080020901d9850016080062b0037b080060205d400182246ac005a08028670c96c080d24b91bc00203ceecc009408005db017fdc80240801a7b21ef4c806e0800281007750808802208000c8050530001c080f2270030d8819a080103d0010ac800a083264d000090800c08004fd007ab880180803373004ba8803808a21800240801087128f908034059b38001e08106310009cc800208000970630c8801e2c0954016c085f34100008482c608294dd000b78800ad065cc0036084742f0002b880060801237000f54802c0ba1fff000004801e4b621800060f4ef4007c08003b300d71c81e61be62801580850aad00003882c8080a585005928803808007270651088082b220b4000e085090f0000688010080017f009948802c0756b00024066e18007c0801da700a1d0802c8da5f8006031f5080004,
  0x8011d104c1a0800c080132d001e18809608027b90420e480505a5ad4000420559c003c080060d23e65c8054021bdc0062bf8f10002243875c008608085fd002b408010080443f001f2080860804c010036948072081de8d00025080660b81ad90000048004328ecc004807d94c0036080035b005520801e72dc8c00606b88fc0228080142102120481ce0819b6b0011e8845c080d0850030c080305d3a20003251259c00041540bc0012199830003ea97b4c001c7c46c4001407574c00480ce99c004e08000b3016e68801e080db67000244800c080f42b00067480061082f8011208015d700377480140807dfb006e2c80527092780024085d7070000f080c2083820f00025c828010b89400084bef8c00ac0800167067d64820c080078b00868c80669547a000280805f5d00fe10802c408c98003c051c40004c18e86800f0,
  0x800b11015310807205804c0018821344004cc243b4001808020c5009b34801a0802669000740803c080042d003718800a02607c001e08361930000a88050080319f009fb8802e0800f43089b5c80620802485001378800c08000e308000f10254e1001e080621d01a3748022081b5930013e080080804879003a3081920805e2100ff94870608005571bbe2080020862c11000074801c70440c006e08045ef009ab880120802ec301b6d480700800cbb2ce3bc804212c9c0002001e500007608005930815dc80720800a6f01bf9080140252f80042080055100cfd48036021668001e0c15747000004804e080013708002f90292c10004080684b006ee8801e1980cc006008000e50800107387e1d003c10764c006e0801337001018800a17046c00aa20000059c4880843c022f680068080085300201883cc080051101d560800c0802be7000a188082080040f0830348006037e18003601de44004e0802c0f0395d0802601f7e40022,
  0x800ffb16e57c805c6cee9c003a08000890a07d08008063f80004202855c00100800b1b001e3c8002c55ce8003005237800e4167b30008214883c05220800d3f04444881d4080526d0003c080440829fe10001a8813c0800017af43408008080100304d1d0802847d4e0000c08057af014f588054022f200006080bdeb00090c800808000f15d952c806c144484001208019ed0062a8802e09a545700000c80144b25cc00dc08001510192b4805a0800e571236188012083c85d00009c800c19da9c0068080d50d003e8c800a080351d006648803808010c950aef88036b841d4004206ce4800060800b47004e5c802a08380fb0000e880340802eb1000f30801405ef4800180807ed300096880ac080002b27e160814a2fce5c0456080107b09a560833c080004908000d316d65900320838bf70006dc800ca21cdc0012080019906e128803608162350015dc8030083e077000514807057c2940026,
  0x42de800220801c990c2cac804e0802ba5017958801e0801b2f08d5f4803625ce60036e08034f100c20c8006387758000c080a8c1000460801217f044003408001010aed44801208064c700363080421368cc00c65458e000f2aa786c00ae08002773f31a0801e080044f3cd0c4801e08005fb0bcf3880521fce6c00020805e2d0014808010080d37b000420800e08002f916a2f48016080208914cbf88024080094d001d10800c08008db001fc8808a0a026c000208222000940800cb90025f880083785d800660366640144080280d0008448580080013901308c800608000ef080052f0103c900060814d790024248024155964003208008e9009d308012331c94002e08025b10e27d0803c0802afb0a9ba880420907a400183a530c0054080021d0c512480720800fd3000e2880480800107080011b03c409006008018d71ed818801e17bb3c0014080c6dd0009c48078088ba9f00008c802a052be000b2,
  0x61f4cc004022b57c0038062da400723e9138003008090e900bdf8808e09fce40024080199900d05c807a974cf000100800cc703b430803662ef5c001208002230106808012080e1610010d4800c0801e8903375c801e08000b3266e9880029d25d4001c0802485003b4c802a08150b9000cd880b00197180252082a40300007c8192238130031228819c00360839dd3000040803a2ca7ec005a4215d800480802f0b002538801e0a0f74009008029a101c044800c05427c0018080163305a7ec80d28a47400008080547100b290801208007370021d480640800139059c7c804e0803f790028f880c00807b19000438809eac331c005a9b885801da155864001608e66a700001880ae131acc002c09a62401181d4e3401a6099b6800120802d4d00188c800c081241b001a3c80b808135fd00011483480805ea500d704811061afe40012,
  0x2fefdc004c0990840002080189d00518881a20801697239a9c805c6c92a4001c08001e78e056c803e08005c9008d9882faa827dc02f808040f9002cf480aa04c6900058080285105f340806c19d868000808004c70c34e8802402f870006c0739180012082ccd50000dc80180800e9507207c802e080d62d002238807205cf7c005444b5e400361bec10006006639001925a740400800806f65001a5c803c0830ebf0007b481da0800d1f001280801c08000a308001f31541b902d20428e4015a085830023607fc9400220fb940002a78378c0026080003b08000fb10d1e10006081610500014c80a007ca64000801b14c000a4f1130003808006c5024440804008011e719fec0800213e89c00041eb604005c080c25d00015482b2080051502d2f88256c6e844002a3beea8003e080203300082c822e0800cb5126c408096080159b02e7fc812c,
  0x80183b0b0220801e08083210024cc806c1e2214000c0809e0b00819c803e08003ad032e188052089f45100009c808a02cb800098062f500010080092357c1508066428f1c00260800283190bb8800c0801a510635008028080099b00dbf0800663aa1c002a080023342e370803001dc100092021ff400046ba894002408004cf01842c80b4080652f008eec800637b4c800082bde18002a0963ac00d00800a812800ec805408071ad00060c80420800c910033a88024080071f00459080260843f07000184808e01a26800c20806b2d000fec800a080002f08000650b82f1059c0f702801726a478400620800c6d002b30804c0853d2900004881401f69d8002a08001f3080032b01084d0106db57a8004208011f50027fc8024024dbc0008080da7d0004cc802449405400220813cbb0003308002080457f00070c8012090a180076b666c4000208942c1000098804c065fa00056,
  0x80031300a0a8804601e84c002a0e6268002c1b76c00034080052f024b58801204fb8400c0080033501bfe4803e084667f0002188016080446f0019ec80ba080f1ed00016880f0415c08002a0800fd901e68483f808002e708003e5009b6d025002916c0032080003d08001393892d100d6080128f0191ac80aa0802f270015b0801c082308d0001088026082b7510002bc809a0801357016308803601c1ac000208000490edf5880460800ffd00506480300801d7500084c805c08001a304a45c80ca09b970001a080004903feb4802a0800d2103ced8800c01cf90001e81373c00166f9ee80008080210d0011c8807008059b102e30880900802e7902d4f880321fe9ac00641fccd4001458f83401aa2c8910001004e7500066080074f0561fc804e48a698002634b00402d60804061000a7084020801e0b0014b480660808fb3000580808808005c9112410801a0809f7700047c800a023fb80024,
  0x4f3520001c0853080012032d840030080e46d00213c8072080172704de80800c08011c51095a8803c080003b048ab080062f2e8400140796e4005401b5b40018082d96d0000c480060854c8000606980c004e0805f11000a30805208003f5096834805a080032901b828805a080040fbcf64c806c08003473b2d1c801e77e770003c16987800480585480012092664005a08008cb0037b0800208003fb02ac4c802808090fd001af4802a0bd6480060080062b0aca288050080296f000608831808002f9004f888360080468100c8988004080a6c1002070802a435d8c000c080033b01242c809c02403c0038080cce50050bc807e2c3da0004e0c90ac3000004800c080011b0200448004b28e1c008a08035e70012f080021f056400460800e7d2913c08044083b897000058805801c09800a408030fd0061408006021d0400c008020ff000b44801213a330000c,
  0x80024b43f1c0802811b6b00072442944006009b58c000c4e7a940030446ed4001e568038003c080285d0009608002086ca5b0000a4809c080138b244f048070080012503951c806201da40003624c57400064f1c3800240800071024200802808020c5059bb083aa08001a50606d4801cd897bc01200af824001e1651c800cc080002520e650800611fe1401080800167677d5481c21f5ff0003208a88a50000c480f04b6efc002e1bda70000c081f93d00007880080efde8001e5dc124001085e03c002c080c12b00361c8018080422f00982480a60800a630019f880680801c81049fd8801c08021dd079b30802605225c00060800cf106bf188006196c8400760800517011ca08110ccd300059801ca10040408000d311ab98800a0e87c40002082089f0006b0800c0802c4100053880181cc3b8001e08004bd014b4c8006,
  0x1096a4000e478e2800120808f4b00ba74819809157f300001480340801a21006c9c804806432c00a826634c00de08013eb004d7080d8080e8eb002ee0805a08013931b3384801e27e9d0004a0803775000cac801e0872b3f0000208126055d3c000602d6380036945104003c07e08c022c0800139014cc4826a080a9c1001128818e0822027000244812c080154108f764803a08000e5022c5080de080040900585c815882dc6c007607dfb8004209ea89b00000c80320800125050e90803603aa2c00126df100000c2b73a8000c0803b810004f0803c1df578002e083032f00030c80665c5d7000484ebfa0003208015110014a4805e059580007203e0c4013208007db15db18807a08eb5c700001483c401b69c00a8080011501958480da08010a508e918808a02bbbc024008054530021a4801e06660800300809ebf0076d880d03314b80014,
  0x80018540ef5c8082cd9bf0001e080181d0054248018364e9c00c608003b9004e7881a0088638700003880100800e27487428803670938c00060621000012041c64003c09f9cc001e16c0c8003c08006fd17e4d0806c081d8a5000d9880c808023290093f8804ebc52a4016c0803d0d01e89481a648a59801a22e13c4018e0877ca50000c8801c024210003c08024c5001e188050205c580024080069d4188d0800689c7f4007801becc0004bd6dbc0032088118006008545e30001b88046080686b002b5c829608002cf040c70803408024b5000a98800810f7f800b20800f313691ec804ac90940002808004fd23a7b08078080016f029700809c1a4168010408068ff00514081ba0812ca100377480029c16a8007208003471e725c82d4080399102148c800c0c8bec000e08256b70000988066bb10fc00340801d53016a6480660801a510252a88042,
  0x803383000a54804208007cd643ee0804c5cb33800b4080037100f4e0816408b53801de14ae6402963a98500004080010703e118801208001370194048080081844500049c801c08e53c001408041ef000934805406dacc00c002dc7c002208031210008b88006080f23b0003e4800e091efbb00001080a60800a93002a24805608000d304ee0880be02628c00de01e2a00084539568003c0829b190002a0800e09e84c00540800c0b004cac808a080f863000d4880220800c5b00606c802c3cf9dc0172080607300298880209611a80036080409105b9f480180804a41004e0480960800b1102c9808036529fc4005a0800b2300ab2082aa2a0e6400920800c6d00d7c88036826ffc01c8080019900c83c81201601bc004008000970335648074080108502cc3c801e0bc308000466ae00001e07a04c006c080004f0835a4800e077bd00018563ea00066,
  0x1c54bc001808000e902040c802c3250540046080157d0a281081bc14bc38044c083ce00060114ce000100898e8d0000c0803608199370001bc801802b0a40002048920001c08019cf0ae468800207d84c00180806d73000e5c804808123e900132480c62ef058005e080b2010001bc800242a3a80046083ca25000054809608000b301ae20806230ff4c00100e65a400540800b6f004be480060800fa10013688122199d24013203e72000360803a5100226c823e29224804ac065ba0002e1800013536b2c801a135290001808001cd03472080122449e4000ac69c4800060800c6d0014348024890acc0012086bb00042080224f047b74814c0805149003034818432dc24005a08a91d100001880320801a0300d27c802a08005ad011da080040914fdf000018803c080005303b8e080147efad800360ea9f4002a037258002a,
  0x800e1d00b3948060d416b40012080043f008220800808000112ac470803c03ffe80076080163324afd480060af4a0003606144c000c08003fb5b9104811a0327d8002689ce0c00340801147003c848060021ec4000c08008830b769c800e0800c254d00c0804ec87154006a03f9f0000208000dfbed2dc8052232de8001e0800bdd7bb6ac801408001b101e3dc8084043cdc05a4080010701d4cc8078080006d08adbc807a080087110e730c148080102b184f80800e036d2400601cfef40054112a5c0006cd99d0004c236a48003c083612500006080449430480030134ae80066025f3c000a037c380032080034707a8c4808a0800065059ce08016061efc0012025cb00054666b58002430dfe000184246b000600801a7d04b2d080020801ee30018d4808402a00400240802eeb01f57c806c89785c0340,
  0x80e71f0001f880020e77ac007876d5cc004808000f102c80c82280800a4902801c804c0a56cc002ab554080024084a423000090800e080115f005e848034080049d309e1c809005be9c043802a9fc00a208044170003488050080009501c8688040080444b031ae8800e08c37af0000448040bc4cfc00560816b0000c0822df90002f8807004c2780024052a10007e081a2c100048c800608000352c2ba8800208025e100437c80061350c8000c0d052000c03b996002f408019db0a6c88806004d51800ba048814001c080387d00984c802a08000d30aa7a8802608132f700010c805a0cb158034808077a70184188034031380020c340d4800280800f4d006408801a08397e10001cc800a0804cf300177080482fb8c0008a1e819c000208002930293f8800a08131710000cc8032080a4750088d0800a08002f50308ac808a0800cb5018fd880fc08002b3012a508006,
  0x261848004c08a2871000090802654ef54001208027370355c0801608087cb00048c808a99e580000808006a3025c7081e4080122300e8c8803837c1f800160808c53000f3c808a0800c9d001f08804a0802fcf0a98d481a2313620007208519ef0000fc801407774c007808000fb2c5c8480300683b4007801a41c00ba08001df25c8a0800a89d0fc00ea15d668003e1ba0b400b408006559c4ebc80100800fbb001dc480cc08028d508859c8042080037700bec880da080927100659c80c4080235102b55480140330c40006799f28001e01cbec003a08000ef04ca2880c80a1ebe700000882f20802e010007a480d8083c9490002048228080024b0778448002080049d66c1c080480809f73000e308024a5fb1800340801f9d010f8081f2081203700065480aa0800b891154188036081cd2300010c801c0800755b615f4804825e78c001464020400600567d400ea0800815014ab88040,
  0x72ea40024080010f012584801c3b94cc0042080230b002958800e51e5fc004675b3100048080038b31b000805c0c87b8003c081d7910011f0801208120d70000dc824432166c014c8dfc14001608002650095a0802c0a1cac7000008803c01da700052115cec019e16d0d0004410c448013608061c70002c4827808005770f007c8018080476f006b2c800a095a18002a0800dc7004524807a38fe4000dc20c7d80012080013301aa5480ea08011fb1933b0801e10ac94003008014e31a11a4805c0881ae500001c80361d33b0002e11c2bc0026041908003008002a1020468814e0800e950099b482c60810a000220f36cc0042609d6800140800059066f1080f608028ed056b6c806608ed331000058800a132534006604984800140e41f00024080011508001f701c9a90048894e1801725812ec02304eee3c0006,
  0x804879007a84802e0802a89024ea0802c09c7941000008802808000c5917c288026080138b030394801008010032a789c802c045d7c002e4544b8002a03b31c00140800e2f029be48012710a38000c1432a000a00806c5b00c8a081c20b6094000e08db0000600c72400172487fec009e082ed390000e085740ea258003808003d73e50a880040ae3c0006c177198006603002400381b66c4002a080038b36bd588048080755f000778801c080187f03753080740800871007bc880d20801d63002d1c806008001197327dc8010751f5c002a0da850001a7e5f3c009ab31dc8005a08000c70192b4816e11e4e8012e0800a6303c6048028080040f3348fc801808001cd02bbe4802601ea300006080294701a26c802e080041b0035b882480975f8034c0811f4b001f20802a8bb414001a045c680052064404001a080004912b5c08042,
  0x804c1b022b28805e0610140026083a800010bee96000ce080486d00fe8480060800c7719ecb8805297c86c052a021a4000ea178b3400345dc21c000224ff800010080040701a0a081040807a1500504880dc2ecda0015008006ad06ff0080420a413c004a081bdf70003388090080c119000268801e80b9f4000c08004d501ad4c80180806943000a7c80122d48e0001208074ab00026c804e5fd560003c080856d0028a88028026ec8000c08005fb007080800804dc30004c0800dd3001698801ed2dadc001e7d48a000a44963b8011a03beac009a1dcd90000e082732900021480460460380036091cdbb00002483a2080d94f0012a8810a08010f3002f8481c601ce4802280800b150893e88008080153d030c08803a081f295001194801e031038004a084331b0001948006828598003a5635a40092080099b004eb0805a,
  0x8591b4005808065c5004e9c80060d0d10000608005950046a4801a08001b7773030800408018a7000978803c0800f4f003e10805608001010cb14c81de4011a800e65b99cc007c080060d015654802a7f4a3000ec0818f490014788046080028d0341348026080aa1700d3008010080004308002a5080761000e01c94c01921c7e60027a3541ec0134080023975328c80460805111000738801a034ce4000c3697dc00160800277011c408030254220001e0caa1c006208029e9001d20801e02e57400340800a850c2e5c801e08000610800359118501007808010f300753080120800049080035f038ab500560800fd30955c0805a01c1bc011e24f2700224b319b800c4080184d089e8080da352de401fe080642701781080d0080071f0258f08170080a8e5000770800a2ebdd4000201be68001604032c005a0b8d88003e23f63c013654e370006c08057890004088008,
  0x8005db01efa08004080044501a9e8806e0800b3f005a94802e1d556000f0080014b080026503b4c101b001f62000e4080089f0182b880a408012d1001af080100800313004bf0800208200f900009480240801139002a8c80ba08016bd008d1080dca99f6803300800089100e78810208072fd000bc480ea31b900003808025cd0b12308018094e20004e8c52bc001c0801849001b0c801e080c0bb000330800e217c24001e02931800061f694c000c05738c00c60f290801ae0a938c020a4c62d800cc080025f00ad40800e0801247004cac80280800c91552474804a0801e890451c0801e19f0cc036c08027ef0a1a8c81080800d2b0b3d048058080002f1eaa648018a9ec240024151b0c00080856dd700022c80160801349090c1881580805ae50207f88004146a00001808007db160d1080843b8ae8001a080032b03a96c808a081f58f000080816e6183c402e82097c40114,
  0x2850fc009c0fe874003c080f9110033fc808ac7fcb000bc080065309b70880580800e35477768801802bc98005007d648000c0802da10121a0801008010a53af9808002021b0c006443a51400249dfc5c007aa15478010608003c7ae1dc4822e0820b690002d080080706000010081c26d001260802615edec00060801b05070108807e0802fa500235c804623f40000dabc4adc0016080002f0d7ca08024080a72900016882c408009fd465150803e985c4c0028080844f00210c802c08365b700005c807808006d900f3bc800604bb9000580801d870c3180803802d1d0008a0f14d400100808bfd0002ac80ba0803d3f02f53880a40805c7700052081b008001fd2ecac082320b084400560b5210003408001b768f628801e08059f50031ec804e085f77700021080ce0eb88c000608c43a50000288054a9f96000460802527063d2c80060800eef0e3e688014,
  0x841593000038805808000970befc8805008005d5018448808e100002b707e44803803ce440028080031d775b54808c08085e100254c8372080070902f080803431ffc8005c0834efd0006a08094052b780206080169700f0dc8342220f48005e890f34002a0800175080046300f259002a04d7cc002a08007c90027f0806c081131d0003a8802a048f3c003c118d4c001e06ff30002c081f38100023880181a6d08003a080028301e564800e080d783000e788022080167500543c805008060ad008b6c801608375ef00034880364d468400a80800f0700570c80980800eed01420481c204a978003c08002e7016100800408009a900cd98803e2c0984019ed7c540007e080011501e064800a0804c55008f708008cb13a0004608003b900593480420806ceb01c3b0803616cd3400d2023100002a0853ed90000b48044218e7c0462080078b1e6d608016083b4b3000084802a082dbcb0000608036,
  0x353be0002066b060006404e2b800aa0804285000ca480220812e770022808066080016701ad9c807829124c013a0339d0003a45471c007e099060055491ba7800fc07004000b2201144001a1c35080010080363b0021d8800608990400020807f15012788801008018eb033c18801a39d5c40096080422f0005d8800489d93000420902c4002608d695100002080a0033de000bc01bc38006c0803a2b04a59080d809266d9000020800a0807859006654807e08009ad0031b0800e0bb07c0064080323500150c81080710c400d4080022d08003df006cad03700592a402a801994c00540804a57011b04804605b11000120805cd700429c800c0802753052a4c8056865f88007008048e5002568803c081d1c100027080a808003b9337d40805a12834c0026091079500004080401f9a400002080394d00ca9c801208017d50108b88078,
  0x8001eb00e6b8805a48525c004e0832a29000078802008b4c8000a0800e570719dc800609ec5b900001880980800089117308801c0816ebf0005d0801a1dbfac000a037308005a080010730f54c801208000b505bfb080080b248000c0080065306d00080ac0800dbd007c0881140812b230007808104031fd8009608000e30364fc8022345678004208002d741058c80a2080312d00a740805608006d90aa68c8010435bf4000e0a82d8013662427c01460e716002ecb0a558001202b4940078b2f3a4001408009e33dd81c8028080001f080004939bc65002c08005810a9334802401bb0c001208000890a452880720802dd300175480100816ef500015c805a08013f9030d8080480812ed7000c30819a14556400a80ba10c01180d0d34012e0802975001360801e08098b10004c480124e8080007271e64c003a0823d9b000bb8801408001510f6400805808004ff002f108018,
  0x805441000730801e65a784001c168954005008011450f837480240dfc4c00120da03000600994f0003c40d578002a080ca730042f48066080029300945880060800dd3163ebc80060803401002f6080360801835045c8c80340800925046adc803e080017f00d49082560801f9903e72482b2661980032a07920c000808005f300abbc805e2c75a00014257138006004acd80010080478000808001390209c88066102f940012c2951800c41a85900072c17c0400124c8768000801fbb8001e08003d7015494801e086407b00004080be46fd1c0002b782c000120536e400100812b8100018c802608797000244197580096080132d00ae44861295e9880258262b980010080028d48e6e880a4297880000a1274f4001e0800d1f00b3d08006a7f424007e08df7800260800e8f001bec800a,
  0x3bfee0001208032b70016bc803601f5f00008080013d00d10080060c3a117000004800a08f23b7000060803cb5d56800aa0e5b4c01b0302564043208010af007750802e083c60d000564800e08012410b157880240844b0d00037080040832869000498812c21eaf0004208000a7b746d48008080155f001c9c80100befbc001248ffd80062043634000c080efe9000364800a08002690098b8803008000e508002cf00fac9005003b30800ca02b11c008a08000bf044340805c18a70800421fc03c00180800f4700ec14802a0840ded000100806408019a3000a688036185b2c000e0821fb3000590801003c330009c080006d0800115020959001208043f100048c80120801d3507341080480800167123d80806276b40c020281a938042cd52760002a0800287c40aac81f2647958005c0802b33093d3080221bf624003c0443ac000e08302ef00026880ca08686cf000024801a,
  0x801529003210801a080062f00687480a80df414001008023b10caf5c80b015809c006403deb402300485e4005206e040003808001190466d083c008f0ebd00001080ccdad59800160801051041e2c80121e23b8000661a3f400181996ec00560800053043600800a185ebc007201d7a800240d11c0003c0609d80002054e5c005a08779d5000050808e211cd400f2078670003a06d7c4000c1011cc00320336e00040080240b02c16080ba03abb4019a0815ba5000f0881c00801d09001fc881fe102d14011011124400a81582dc00f69629200048080006108000e9808631001e0804d6b02f06c801608067e50140888012134f34002a08001a308001a50139b100800800fef0ce770800a0801feb001914801e2f86e0020c4fd3180024681c80001e024914003c08021d71348cc800a08019450018d8800c,
  0x245690001008011a103c3f0801a77365c00540800047080006503cea5009a08009050a800080923562e4002e0800a93012480804808001df0135f0802408016b525e5288036081248b00033c8044362e3c001e080348b00cd2888500a44a8002a0820e2b0000b4804e08014b7003e88800c2d5190000e2c22f4002e08017411a0ec88062080d65d0067cc8018080016100a6dc8042080bff3001460802a163a14000a0803541008a48800e0800869006c44800a0807bfd001f388044107740003a6741fc002a08a7af5000018800208005571c2c4c80282a4efc00720800d3d0323408020082a8f90002808018080095f5f10d0809a36615c00b4080038f058c5c81a40803d210255cc80920808015001ac8807208006fb003e5c83c4080085105f5a480a20800061026d48816e93ba0c009e01f580001e08012af001b14800a080273700729080860800923050414801229f90000ac08ea16d000018800808000e5080010f014bb90004,
  0x37ba80018094c980062078064002a7827e0005a04ec7c000c07b01c01b608005290060e8809c093a7000ba080102b00b774808202164800727960ec0024080e197002394800606cc000008080048b46f070801808001a504c6c0804602136c008a5008200020087ce0005a0802029000f74809408014e7025e54803602e18800080b4d0e7000008802e04170c0002080005308000ef095129001c828150000c081ba250009d8805008000f102e1088118080373f02c62883600849717000048845207844c000a080160f0d7af0802c0493a8004e41e28c005a222358002874e428007a0800137013fcc8022019b60006e08aa1c002ea2790800120801565001254805016d7a400ba0800c410321b080d602c5bc007e080010718fc78800e0800a1f00d3dc800c0802a1309922c801ebe14b8003a08001a3080042500df8d001a,
  0xe88fc004e081961f00015081500521d0002a046dac000201f9a8002a2d1ef400400c744c005a0c36300098080006b080025f046d2100280800ae51e357080de0ae1bc00780801fff001134800203bea00162080151708899c801e02e760002e0800cc70a69bc8050080075110d2fc80100800167299c94803c08020690050dc84da0800115035c58824c58cc8000e01fffc00012019c64004e5f69000012029e4c00280800b29029fac80689f4cf40012082d4e1000208802a0810c4b004f7c804e080033700e6788028080560b012f48806c0801615001080802c0800757082fd8800a02fcf40080279cdc0012080a5d30019308130023f1000ba047cdc000e08003f5132a008088080263b02c43080060285fc006e6b5388015c0290b00010083a96900021084641575f800940804789015540803608000ad071454801a27c0e0001c,
  0x9d0140014080008302cce4801295660800c408002231373a0801808012cd05697085fcdb179800b4080046300a7908028040c80008a2784fc0008146be4004601f59000981bb260000a080044f022b6c80b60231a000726c958c00184e1c3c002e0597f0002a08000f11c6f7480540800029282b1c803c033cb400080367fc006a080dc7b000fa8805c08011a50317e0800c53a23800760800dff047b44803228e268002a0f6ba4001008193fd00044480020802ce3077740805e62ed4c003c6c1d34001a080010708f138800a0a15a4003208020ef10ee6080ca08051cb01229480561cbda000b808059ff012c9080060ab12c003c0800a5702229c802a039cd800bc53d020045001bac0002a0257b4001208a8080010080969d0031088020159e3800460800a9948da6480121c9db80006,
  0x86f11300005c806a08032f9043c20800608008ad0031748014080184d13009c80160800c7700b1c0806c75c49800d408007dbc1fcc085700805855001120802e0800c9120376c802a080006d0632d08006093fa9500000c8014080b6ed0061b48064151f2c001a0800b2300dd80807625338c002a2411400060022380000c08007e10545e8808033e52800b8519d6800180801567120ca8801eb481b400240804dc90047648026228368002e081f9ed0008648054029d84002a08015b502d06080183e0190008613b4b400b20800115021c00801202b7f4002c0800a811ab3c4804608051070164888032076c34002e0800fa301a4a8802a080006b0800161023fdd008c8decbc002227e4d8003808002b301ea7880be08006df004344807a080a1c300257880101e3df8004808003b902f5f880480803469000af8801a08008150045ac803c045e8c00280800d138068a480540800199029ebc8048,
  0x12eb8c006e042fb0012408035dd0010688012080157f027cfc803285acc0000609eddc005e0814add0018488060083d6e7000048800e18e5cc024a103d880090025db80020a47bf800b4098e4000b40212780034089bca500009083e623d5d401240800815011b8c801a0439a800be047f1c005a080b26d00193880ea08002e708003b300dd9500380807e7d00079c805208005cf00663080020f6a0c000c0801c8d01afe48010d2981c000e08007cf0d0df8806c08002efa721e080780800067353690801c0808d9b003408800e02d01c002e0816249001a40801408018e50011f8801602279402060821a67000460802a083df400061da800040c0803a2b01522880920343640046080025f08004c100769900360838c9f00035480b008082c700175c800a0800ceb0e92c880a4c5dc50004c080aa4d00214880020ff8440198085c00500024480166ec2980092,
  0x80771d000e48808e14169c00188f2a94004a63adc80060490e6800280800c2500757880503b3978004208905c01a22159700182080ee73000a7c810834ccc400a00804be301290c80c6080095f08c910800207a0cc002408005770231dc8028080116f051bac80a20804d27005730800c1408c8000605c85c005c6a9e4c000c086ec4700005c820a27123800dc0806403003f90800e2cde2400b41014c40070050e74021e0807115000790817a0344540246039d30000a2872a40006080028705b7d0802a0803703000474803c080002b6bb50c81520923e000ba0800607007e34801c08004930032ac8042080135709dfb08014080a3a5000cb8801608005ab06749480440802635000bd4804618bb08001e08000612f8af4803e0800a136d37b08054041ae8000a0eeefc0072080011b060930805c080d2e900020881180801a6b0091c8804e,
  0x80d48d00091480ba080c92f008e9080ee01a90401980804db100acbc800e0e9968004e01cfdc000610834000420236bc00360376d0000c08004d501db7880e404f870005e176ea402b20d2f30000c080010f085ff8802c2b14e0001e02c41c00100802c39003474802605c818001e0803aeb001f84800608003ad08004fd004871002208019fd00239480269e746000822c469c02100e0814016a080009702091881de08a000d00009c816e08002416c5130800e080091d01bc2c80101f8e64002c75341c008e0801edd0398a08026080413300275c803c080808d00217c803408004190f67d480a808017630064a481d006cb3c00480800935018f3480126e4710001e080157d1223cc803002e93c002808074e100e22c804e080328d0831d8803e099462f000014803c080ca9f000e74817e080004f0814088120086e027000168804808420d30000488038088be80018,
  0x80017508002bd0386e100160fa6a4001e753d98001208003550ce7b4801e01bf48006eb2a2fc000a080aefd00367880500e54c8009caa5010002e10bc240032080401b0019f083c0794e10003408125c90001f8801a0534dc00100801bbf00c924801208fbb5b000030803808017ff009e80801608003b9007a9484e20aed30002802f94000d20809917000ec48066080029311bd708002080042700e83c808a4784a80006083704500063480060882a000823ccdbc0030abf2dc000208028c103cf688010080189d04b7f880480800ae501111880c008045f50255d8814608014cb0038cc8084034c1c002e0800bfb0f97f88014080491900a6d080821d580c005aa20948005c0c008000163b32a400060800049037ae8805a1e51e400484b15cc00c608001bb03bb38820408001fd080027703951100ea08005273fb184806e08003710177408006080364f0579ac8018,
  0x8001a50285b4803c080010f010be48008365d8c00d2c59618009a47c1e4006e048638001c3c7710001808032b3021360801e0c6204000e08001df08002410280b900f408050e3027ae080de080315d02874c809c0804d1b0003fc808c0411040424080c623002e2c814a0c7b78011a84ff5400300b7d2c00020800bcb0ec120803008743cb000140804e08005b3005944800601d27800a0080419300076880680803fd301c148800a22e15c005008599690000ec80a608004d501cc08812208215f500034c80060813b61000f2880660819c3d00025c80300800577221b0480780801945001d24804eba6380001008001391fe420801a1f5dc4000402c0dc00180800287021c6c815608042b50017e88032080014b07fbac80c608000b301a3f883600806e4500af488196080c6b900081c802c0805e8b01348c800a08001bb813f00803008001f32abca0802c080e653000358804008042610010988002019dfc0012,
  0xca4ec001c080661d001a7c8014cc4a5c001c5de64c0048080002b08d75c8176080edfb001df8801c08001eb4541408060267480002c6c17a8062a028d0c0018a9c3fc000608205390006b880166fd8b4000813c0f4001edab6a0008e13cefc005a0800b2904e7b080da6c5534000a080074b02104880302fb788002409dfe000bc304538000c081c6ed0000b0800605065400960807a9b001388805803f918003e0802fdb01c19c807001b7d400201ba3ac007c080109101b0b48018080040f0054fc80660800dcd07de98806e01e1e4004608002a103b2b0802c0838d05000058844e36e73c006c0800823018864803c0832a530000fc80063de42000440800e6b0bae0882fe2e185c00e00e747c008271a6a800026a414c0004022a04002c080124700448c81ec1000013285784801e053f60002e,
  0x8355330000fc801a01a42801204e2308002e0801e4d0d1b2c800e29dc5000040411780030276ac80078080013712e7d880960810e5300012c805a05f7a8000c0845ddb0002a0808401e978004208015cd0337d48008c615f400666e3bd8019c0800fd300660080d8085a6fb000030800e08012cd00c1cc80280cf3e40012080013918b640801e08001510a1acc804e080027702b5788504080025900daa080080805123000f508012080f58300070480160803bff002580801408012df010a188030080041b8c5bf880160804ed101e12c80140a9664000a081ff2b0002d08008080014b01a7808006110ee4002e0803a030168788008086d38001808009d9027638811a04f7bc003a0e36d000c6080013300f99c8384080130d001fa4800201f088003c080bc6f008da0801008017b90f7b008032091864007208004eb801cf88006081d6bf000a4c800c0801b4105c38c8036204488004e,
  0x2b96800a206c17400120802b1300c9c080200803c8900a780800a0800977002814802c10e3c4027437998c0114056a3c002008005bf00a85c80640565a4008c080501d004b14800c080122b08836480121c4ff800166d7394002608027b9006130804008065fb0029d08042d7463c00aa0800c5f070aa880d004b6d800b6080b14d0024a48046af08c00206080031d91d97481563518f800d65ded84003cd44c540030080ddab003414801405b3ac002a0800eed03569880120800e7d001a74803a04e1b0026408078ad0076c8800c3441f0002c228e7800180c7408000a09a138b00000c817a01c980000e0832a7900034480287108ec001a033fe000180806859000890804e090f3401ae08064390006488074023270052e0805eb7012c7c807809f49400ba4eff700058d82fa000240a0338001e,
  0x80017553898c83b604957000480800191080058100d041003c08001a5080047f01fa990046080028d28be04803808cb6c0016080089f03822080365a0d7400060803ebd0505c8802008000e908001cf0583a9005a08036f70037548012080007f9841d0801c69aae8000e0315f400160800f7f0038d080ce08005170171ec8090c74fb4005e08018f508533880600800e7d001e18800e0588ac00060f0650004c080a1290008e88002d94d04022e705f080444080f35900101080340804ecd000c18801e0809953001ddc8018081246d000534800608003fb064ad0807808038d70039608030129180002004324000769ba00c000608004cf005478800208136f900017c801c0803b5f062d0c8024080de610002f4803cd5bd84002408002dd08006b9007ecd002a080010f0254108236034cac0016083965b0000788086d4941c006c3d6d6c002e08015f700aba88086080009d01feac8084697b8c0126080470f0048388028,
  0x8101f5001f7880045a48f0001450ac28003c0800107015a70803c210a28000c080107b0027e080244d48380070044e98001a0a7af40078a4768c0034080003d08006470407f501680813c8700288c800208030290063b8847e0908f4006e01fd8002fa8415dc02d410000259e51ac8006605f2800080ef378000c0829d000064aa0ec001c0804f09001b0c8032089228002e2333dc00180c9744000c63144c001441305c000a080b50f0056b8802a0808a5b006ccc8008019a8c007608006bb491418800608005d512c624801a080051b08005fb0032c9008a080004f09fae4805e28fb48016408255a9000200800a0847aa700009c802c08007db01103c80105324940024038c4c003c0800665004884802c0464bc00ba080003d0800139bd90f900040803e29029be080720a1e5c001208895ed0000788162052ac401460803c5b0008988226,
  0x812c9500251484042b195c00186b2904010c08046c7000f0c800808005e700a94c80160d305001160f4fc4005408006f100335c80060800d8700e8d0804808003131e5600802a0b754400400805fd500060c806008008bd796554801803a0ec002a06a6f80044088bdc3000020804c0801afb000af880360802a4f02af3c806e080037306bd80808e0801a1703116480a40801e1300444480e2ba1878008c080018d08944085200800977236a008020080d945000c4082f808021c1003ab080320801a21005cd4808a05d03800303b49080012046aa4002a22a380002a06eefc003c0800a57d712b4801008000294a11ec80360800e59663e58801208251270001a480c2081bbd7000080802e08022730102fc801e08003730046c8801e3b44bc004e0800c73392e50801808ac36d0000608050045340000a02d084002408411670002dc802008013ed00517c805209090000121d45340062,
  0x8055ed004fa4809208033eb04fb20801e08022f705551c84603d6e0c0074080006b080009704a20500460365100008083f5650003a0800c08007576f38a88058080ea6d0005e8806608055c9001c5c80a20e1d0800022df8a40022080045d84ce40803c0835380014d04720007e0807a9300540480120800167504d00814801cc50024e080112d13b3d4808a08033d30005c08066080118d35f7648028080090500da3480020812e0b0003e0801c01abf80002082190b000614804e3830d802080ac0f800e6080017b01d95c800a080003b0bbff8800e0818ce30000ac801e0806193004a80801c08005fb0037f8803e080025f021de4804208041e700fd4880160800b1b16341c803c080167501e954809662c4a800445d8db0005808982bb0000c0802a20439c002a0800af309cd68803c080880300066080421350b4004201ef4800140802875000e50807c0800107013ea8801a39fc7c006c76b0d402f8,
  0x9d01c0058a9169400600804645017a24801e0498a800545ac1e0002a08005171d0664803006bdfc001808000fb08002a5094465004827bb14001a080b52d006ba880c6189b2c001673578000085064b0000408002f50afc3880241e9720007801cfb000cc3f95e800a808077b3000528804a62b7d40024b9c4f4008ebb0470003241810c003c083101b00013c8076080001709ea48802a1240740030080114500864c80c60809e5f0016c88230041408007002839803d4080003508000b507c2e1008e05efd40006080092f050aa8801410109000060876e3b00003480120825ec50000e0808a019d5c003c099bd270000148040064b2400380800d1f06d27c805816acdc005601e7b801981795e8001e08373990002ec801608003ad021630807e08001332a8f6480f00806791001af482000806511000be4807608000710248888012,
  0x47bd4003e08010f300be00800c0a2c84300000880820800a9991b96c801208005d500a8c0801410001a5044a98803c0800445082d208028275f10001e081087d0005dc80180948fe100000c8008080024b578314806408047cb01941c806601cec001a0080003d4a1280801eaaa08c04a408000ef01863480520816ec5000258806c08176d7000180800e17bfe40082087080d00006080143feb78000a081a785001a3480240935be900000c80420830d7f0000d88008415138002a080494500b53480220a7d300018080ac93000d808012bafedc000c2add7c0012481f200048035a30000c0800eb1006498803009de78001408089d1001cf0803408002dd396d38800608000290800185c3b9dd001e273e4000260800a6702345c80a6245b98003808003371b177883d80800c5b006d48802274c4cc0024080149917a77480e04a834c001008003b300ccb4801a08000fb3ccc88803608002a108002ab0284850024,
  0x85b74b0000548278080917b00b48c82ca080aca9001d20801001cd4000181fc590001e01e864003c01ee640044048a4c00c4044b440054080025703cffc80240cf744009c08001cd0361ec80140807d0300199480123542180012083097d0002bc80360581f800780a11d8100000880ba27725c030c0804207000d3480520801e4d0c56588014080288100b48080a00801b7308cf4080020f8344003a0c43f8000608010210120b4801e13668000060810a03004af4803c0806fcd019af4807e0800251015900803008027b308f820800c02a0a8000c0807277000210801214c3dc004a0fe28804cc0712e0004808005bf98961080241260d8003e0dea0c003a0823b610000788014026cf0004608259ab00012c8008080015100d0b4800c19ab04002885221c0098090119b00001c818634207001fe03f064010c102cb40030,
  0x80075100342481a40801a2d090ee4809c080091d0b2d2c800c08018fd001afc80100802a890005c4800c03e364006c0800083080020b049165002a080018d08006d900a321000c6914e800480805b49013f0880ba021b4c002c7162dc001c0805f350014f4803209cd71f00001080780801bd115992083843f8438001606348c000802270c00281e9654024e080875b002110800a084b03d00017481c40ce40400180858cf1000034800a089190700003080540802065004818800c500c7000ea08068630065ac812c08053870035c4807208000a3080017b0b32810012028794000e10f34000880ca350006e080240b05828c80040814cdd0004bc80320221a8004c100006b336b70800c19f338009806ddd8004602b104002414eefc003e18e28801ce0801a171c5d6c80244a8724002a08091270017808076031614002c0da3240042080224f0101f8809a0801d350020f48090,
  0x2e6488003e08072cb00049c802a30aaf8030a08063d9009eac801804946400ae080babf000a38807e08010c10058a4801408007f71882ac81000803aa5001a0481ec06a07401920800cf103d3c8800e08baf0b00001c806617cf5000340800e351414688026080078b6d76e480a80820029000d1c800401acdc01a40802f4b00266480140803c1702659c80120800e2700217080962fc024001208005d103d2e08018080417b032f90808414ba48009a1c6c7400380823b15000374809c080023b014e24810c0803d7b000bc480c008001bb306024805a0c378000bc11bdf80016045c540116cbc750038e18d20c00508a223c00101373f4004a034ac0004c07dfe8005a01fc8c00440800eef19dbb480121ad12800480a3c435000008802408003df01ae10802227cbdc003c01ffec0006080050b0040c8805c0f203000120800989070ad482b8,
  0x2ebc540018198b1c002c08001e708002bd0291ed04ce080014b080015b00d4b101a2080908500cd14800e080fb1700421080180874999000080804809c3b0000407a778001808018fd068b3880840802d1d000ff08054080af4f0058f88018257b08001e08017a50052ec800208016d312b03880400800a21021c48802c0802159156040808e080033b00a884807a11d1f002b0b1ee5000360800469005c0480300801bef031b84807e08000fb034e4880025e9f0c006c734aa4007c01d19c002672ba28006408012cd00186081100800515007280852e08015f700186480041715ac0006080293f0ad6d080020800d030038cc80649a74b4000e05e1a80072375b5c004201aec0002e080d98b001b6c8054080ea2f0014c4801801d73c002a0800c5b0531d8800c029fa0001408003fd0044a880be0800305076c5c8078080268f012c548062088bcab00002880dc080004f080006d09759100e00822a2f0003108004,
  0x802c87004c1c84a20a969800de3e9e14005a0800095080010d1b2bc9004a08008bf07333c801c080824300027c8008041cbc0030080e9690002a4800640d1d0007808014a10252a08004046c38008612e1ec000c0ac6b4000a08021730052e0805a080258103210c80140806e810161ec80100805897000474808008002950aa7ec80ba092cb000400809a57000450802a08000c108001cf0170ad001e08000c503066081340813e6d00305880180800ce50014188046046044024e0ec5a004440827347000718805802f17800240800269012ea0819a08490bd0000c480b80201240008080166900184c80341703ac003808039bf0003f4800a080122b000d80800c33763800b4050a000030081ec310004e08014079fd8000412e1f000060804bdf0198cc80742dcc1c00540801ddb0032748150080ded7001c9c81e008026ef0014e4800408008a50658d4805408000c70131f4801e08005950bcbc8802a,
  0x391a1c006e8af7c0012699228400641cb60c03ce01d39000640902e8700001880202ce768004009c1c80014080155f001820800a08b5b4000c2369dc001475789400540809fa300405480280806ff700b76c803c0824f53000084822e024840020608b5d3f00001480184d4fec0046080211311d9a88044182d70003a08000970189fc80122c9538000c0800623025bc080e0080b417001c0080285ac570002c10716800040800da30024f08026080607901b4f4803622f2e8000408026830015f0801a080097105ed2480e44d0b4c008e08cbbdf00004880bc09aa0000640801df91923d8809e08140db00067c802202ffb80062c95e54003431b864002608000a3143cc0802408020e7010088800a21219c0054080a295009564800808000d30203b480040802cdb001adc80aa21851000540815c65000868816208052190016fc812c,
  0x828b9700032c80220803dc10006f0803c08003b9048ca880fe080013903f2ec802e080017b0216c0804a0801c730455e4805a05ee68000c657be000400800b93048ea0801808001c901053080300800aed0b7b10802a10ab2c00e664ac90006634c744006a08309890000f08002080555b005524827c71105c011e12ff180090080083308d22882662adaec0024083e4dd0002d4800c080293f00dad4800a022a880014080206502387080223234cc0086913780016c0b5908017a30d20c006c080031d005094800c02394c002c0800a6100e564801e080014b08001cf031cd100780e42c00058080454101d610801223526c002608001c9028a60806603aad4005e057f4800742b5250019e08028bb01306482b808d7f630000148034080403f000ffc80240883d89000054800ea11ae8000a0802669003dec801403380c001c15543c0048081c0010007ec800c,
  0xa21b2400e608002f50096a0836008024cb014ba08072083ed290003ec805e080ef2f000180805a3b5584004e08012df383b50807803f840004a0800a210686d4806a082cf8000c080043f024fc0800c080f4df0032888012033d5c00080800bb700df0c801245edd000103eb65000062904b40086080d1990037a880b202deac008008004275de59480d0080007102e68c803c08214450000e480480d758c0068b805f402220da638016607d634008608558fb0000e0802808000e948207080981169e00010202380005c082860f000058801c14253000300cd6b000d40497c8000c4e6cd0001004d5b0004208025cd0010748074ac2fc40118082b43b0004ec82dc154284000208007c90148788042080955d002bac801c0efab4007e2ae64001280796d0014a02605c003626d29000900c2e10007e,
  0x800259245a24807401e59c006001999c00c607ee1801060800a3d00a9ec8090081b005000f848162080044f0064f8801801bb2800b0080005905f64880060cc0a4004208000ad067408804e08000a308000e94944dd005e08027ef025a408060080006b27be80807a08035dd074414803c09761c005e0820c4b0015d8803c8fd4e00128080969d00fcd080961494ac01600a397400f205edc0004008000a36cbac0800c086b25d00007880020800b7b0047b4802a08002e301e9d081e40800623009e58800e23415400ac080074f0225848090080570500993c803c01b4d400c208020b906ea6881200801c5503789881d81407d80008080015d1389b880769e98bc00cc08002d700b0348012080222b002fd080180800ce304cf208068080b98d000130803401c368019a08001cd4231b4803c0805a95013cf4801808045e3009d4c804e0802b1300881080e408036b900a898801605ce740092087f34f0000e88016,
  0x326e34006a0805921000570805408050b7005e68800c08004810c2df0801e0b06ac00b4080081501455c805008002a50752cc807e0417d0021608021c10020fc80ee08012b9008c58801e40f764004e0800c0b0db33080680800ffb0d6160803a0d644c000808020510027ec805e137760001808000c701a0d081140801c4b0583c8801e5a3b34002608000ad08000f10613c1012a0aee34017c0801f67089bac82d40802d71031f2c8056080024100ef60805e080271903167481460802ec302d5c8813008001370301c8800e1789cc003c080377f05b67c804208000d31b1ba080a80c5ab0001c08017a500a0c8803e10e6d4000608000c10331708048080004309e0c080520b2914001a080611b001358801608004e106ac5c8096080077300d89080660b3544000c0802a0101bce4804e16fdd0004e08000c708001a3058d0504e606d2780068080b4e50054e88034080004908000970fa9b1005008005f34f35d0801829b2a00022,
  0x66f2bc01d41493bc00cc04fd8c054608131dd0005c08012081a0a50017148028082ef5b0000848008080af4300017c801c081259900195c80500803a5b000a1c806a0805149029f10800613b99c002a032a30002492dc78000258d3ec003a0817a010003f0807e9f88bc00ec6aa84c00402088e40026bd6650001e6736640046052608007e180000b4f056cc0060802c0900d080802c373798004c08156f5000d50800604761c001e08056330091c880c20800c2500fbb4809c0804bad00062c83d6080cb170012608020049f6000281b3630011c549988002a128dc401bc083272300005c8036080283f000ee080480810a830009108018080024b0b1fa08028548e50001e3ece44010e08009770038288090027c4800ae0812c8f00096c80120800e590142088044b840300028080bcb7002400800203526400040fe25c0008,
  0x8178ed001cec802a01c608001a080236b0b15bc805a100001d5925e080160800fa309fb1c8062080207708cf508030909650006a08006ad04c254803803e83c00ac6a878c003e1bb288000408002870cdd10807a74c1c4007008000610ba81c802408000fb081d8c8006080098501f2a8802607750c0052080f7810001c880682f21a800ae08163f70002248286080072700bbe0816460ebd80024080016104afb0801e0800269142a6c8082020c1000723a99bc004a0801ec10eb8b8802e0801669000b9480e411c9c4012e0807af500b3c8804208000c108000f1028fb5003608001191a03a88054080195b00094080840250a80076085201500023480480809287000a1480209e75bc001e081ee1d0003408034025db8009c08000250630608002080050b002eac8094080064701287c805410a2ec002c080a7e300055c80c4b13a2c006e08080230018508010080017b08004bd00a41100c610006790042b4802c,
  0x8496ff0000ec8012038e00001808027b30ce69080f4080157f0d8b28802a08001af08b70480120805f7b0053d0801a08080bd000614800a080006b08002ab02e639010a08069290055dc8012080085306edd0808e0812c250005dc80260dacd801420800463007224804a0a014bd0000108018047b40001608016d31a5e3c806c08065ad000e0480ae53aae0008c0802d1f04e42880e414b900048c069cc8000a29df8400180802e2501221c807427f194003a08006a30057d880d241a534003208064f9002fc080a208004eb48bc6c80dc02b1640012021360009601a3ac00500277c4003a2369a0002020f4a00010b64d8000149a7a08002ab55eb4003c939194003408003353b2764801206f90001b00b30a000e40800de5035c28829c10e3a0007002e2c0003e080037701423c80b408001511edc2480e808034e104c1f480a4080b38700031c82d4,
  0x28a8b0000602bbb4016457bda40738413d1400547e7d14001c34f31400785f643c001e373980000223962c008208008691692d880443688f000180807b1700bd40805a25216c00280211d40086081517f001df080160800d0312ba9c800c08002872c9c1c8024810ec4003c080015d00ef3480060800185a15020801420def8006a49b6b4000c080ab19000da4800c193464002608053e90009f880940c7b00003c2b1628006c0414f0000e08151c3000554804c08091db0103a4803627a1100032080b327005d948016048c00002408d1f8001246ce84001e080003b3f68e8804808001390344b880d20811ba50001a4837e08005ad003438836c08001cd00f4b08014080017f09e27880cc080089b003a90806c082fd4900008880100800be91d2c68807aa3799c0012085d8030000808054548ac8001e0c622c003c,
  0x429198003e2e511c00400800f6702af54809608000df080019904d10100c2080099b15d80480342ea34c002c080959b0056748006122ff005229ba9bc00782d79b4000405a36c0096094a9df0000188006080041b080074b006cb50008bb9c640024380fd4005eac099800060391ec00420b1fd800125b4a6c0024953de4000e0800a8b001d50802808038c90309c0802a08072c7006bdc8056080046300604081b0081fa003ea08084af00025c82ca7bd0e8002e08002a5023fc480729a5528002a080015d00a71c800212cd60001c0800b5d001d8880140804f81000a00807642573c002a08003b31c6ec0800c23cc280038084ddc70001d8803403ce1001b081ac50002603721c0012080006b065c008006080011501153480460802b3301fb188008693308000608002ef038164800408356b90000fc800208020c50022c080420cb8040076,
  0x80051700ee7880040812f77001440800c040a880002080096b001a3c802a145d90004e07b4cc002e04dd1800320a429c000c08015c100148c807026cbbc00263d5950001c082f04500058880c202a6140006083a93d000068804008491b700004880080b9ac80016ad03dc00060801a17000c60816e41deac001e01d3280024123cc0000e08003fd4e551c80182d31ac007e0b0a5c100000880121ddc2c000a08006b900c0c0800808013450036b0802a080038f389c84806443f95c036c0450fc01bc099e0400d80802a9701cc7480f66b31d80090035628000682fa940012199f6800080800de768d328801216771c006a1886d0000e493e4c000c20d064004889a484012c0800737769bbc80600f75ec0186028c18001828b458001c023a0000203e8e40004c,
  0x801b370011d08012081692b0008c4803e0800b7b007490802808000d3080011560bee1000c08b3b070000188030062c28002c829bb0003608060bf000844800c0800529117524802808003b9004d1c806608094c3001230805a0ca89c007a0800463005d088022082f1b50004a481dc08345a70000a480d208003c704d338812008001bb5def48806a08001c100c5dc8018080074508c64c80800c6c8c003c08004a33adcd4805e0800101cea0f082d00803b1b003e70822e02d2f4000c08078610179ac802c10d66c00340800029080029322a75500aaa273a8000c06625000120800647069ba48052085e7bf0000a88030081eafd00052880140800509015860802a03f154001208002ef006ce880580808be1000768800e1a95940082080d82b0012a8843a08ddb5100001c800631733804ba08000e306212480b4080ca0700198c80020811407000548801e080020b1e8fb4802e9820e0009c080505301fd288006b5935c00020805dd7003ec88048,
  0x801b91003084802a0dcd280062182914007008acd6f000024801e0802089001f98807e1087bc00320800337024fe881a4094a7a9000010801e3f82b4002e0618a8001a082064700157c80521ca3a000843c0888001408002932ba530806a0800edb012e94804a08002dd0099288040080157d1d6c2884700269c800400802db5000c7880960807a930013d4805a08006490e13188066080007f0a3ee48012080067f009018802068e04800520801cf90ea6e48024027b34000c92e1f400320800137458cb081900802063003cf0803e0815bd1002fec8012080332501d8d0801603102c003c314814000608001cf6d8c00804a080db25001b14801e08007e11339f0800c1f77580082080366d000d7482a213bc1000ac08021e900115880e0080d2bf000538801c080a87d000180804201c98c00560800095043b10810208116f500453485320801669000a98805028bc38000c08006794f44b08010,
  0x80022d011e74808c074f14010ca1960400540a88d7900000c80cc0800511150cb482a8020e1c001008433f90002dc800e0800aa900f1a080ac08000d308003cb016d290002081e5890016f4801e03abf8001c08028130dc4108002086d1f900002c801e0a122f700001080245d64d800660852ecb000064801c080092b00e6c4846e58f75800120801b3100102c807a080612d0031d0804e01fcac001804556c005899750c00140803f5f00dd84808a0804283000578801e085a04d0000dc80340800b11005ff4814004551400ee36b02800da0800abd0030dc807c5f5fd400600800b57019a7c80360803bb9000d80800c08081af00487880aa08769400060bfd3800f4243720000808008230ce57080242d6028002a14a334004e0822409000148800c281a40005e080281f0bcd0c821808070c30060a480c0ab9e1401ea4bc180021838f410002a080028d025f1c8028,
  0x80b58700099c801812255c001a080051b484388802808002b301c45880e4080558500075080ec0800c7731eda881aaacfae4003a080043f146010800e1067d4002e03efe800860801ad51e875c803a08001cf01042880320fb89c00360800a2126f3f880c608005d53ab5d480b208038990008e8802a0245340020062f440024080031300977c80760804d950043b080a20fb8740096080259d04efc0820c072a180204080217d0064a08142080028d00621c807e3381600090080096b2b6080804891cb30008627e014005208210c70003c080c80825b050005f081e407a3b80086080052f00df1c802406a9fc00720803e09031850801e078fec000a026220000608019a900144c800e9c06e800240802c35000e308028080115f0076e080aa1b13e40076080772d0146a082ba01e9c40136040380013e0824c05000444800608048a1004ab88032081a1d3000524801c,
  0x805e7502211c8062028100008e03a74c00ae025ae8001a086daed000044803c423f940042d4997800d60801741003234804a8f6db8002a0802ba904eee4808e09bb38018674def40102324df8043a45378401022878a00058425cd0002a7bd19400120800d8767bc78804a6b769400c062cbc40028afeabc00249c0aa40030080247900798c801a100118005808001b700a36880020805461007b7480180802b270252348048042004002a0829ffb0004d081060805fe700333c80da081d74100199081ea90396c011008002570360348004080ded10010bc803c175dac007a080526d001b58800c325c10007608005031b669c80e004d55400b20808f4b002ca08470612d40001e0805efd0018dc800c0f64b400be02fc10001e515694003e080274d00c6c88030080f2bd0022d8803a080098fafa31c800c,
  0x8000899303f084820d71bc0118080e3fb0002ac803c0265bc00ba08000e901347080aa06d4d4003484e6ac002408000e309a974804a0801a03084808801608047bf00186c80080b902400a2025ec80024080097113a0b0801c0f6ca800660801bc5046cbc803e080006d066a108016,
]

theorem S0 : RSFrame.seg 52065461000000 52065461998204 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014104104100044150445014055040000505104505504055055014100444001404015441114551011014515154510514505414554515444514414114550455514514144554505105554504515144114555150554514515411154514510454555555151555554414545515515514555555555515555555555555545555555515555555555555555555515555555555545555555555555555554555555555515555555555555555555555555555555555554555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065460991808 0x0 D0 7563 = true := by decide +kernel

theorem F : RSFrame.finOK 52065461000000 52065462000000 52065461998204 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014104104100044150445014055040000505104505504055055014100444001404015441114551011014515154510514505414554515444514414114550455514514144554505105554504515144114555150554514515411154514510454555555151555554414545515515514555555555515555555555555545555555515555555555555555555515555555555545555555555555555554555555555515555555555555555555555555555555555554555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065461 * 1000000 ≤ n → n < 52065462 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065461000000 52065460991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065461 <= b) (hhi : b < 52065462) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065461 52065462 RSData.cov b hb hlo hhi
