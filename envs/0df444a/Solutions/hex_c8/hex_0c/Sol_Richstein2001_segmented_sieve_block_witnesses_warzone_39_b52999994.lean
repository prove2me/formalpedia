-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999994
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:24:09.59209+00:00
-- url     : https://prove2.me/submissions/bec3417b-68a4-4a8e-b791-842b571196a2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999994. Every even n in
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
  0x8004270093b4807280451000a25bd6ac018008004550381848374080058f00325c81863ac0a80076086ed9100003c803c023fdc00c81f83bc017a6649d00042080f319004ce4809a0800287007ea8803c08057230004e0802a08011690a233c802c0800a8b21502c80245b2afc00220800043068478806808001bb0800259038169004c138180001a080244d0036c480460800371004740800c0800b031605d8810e0e0034040e080007fd844108012039ffc043a42abf800040805f570007b080082aa8400066080cc610003c4801e053f08004053ddf800200819f330002f8800a080006d0cf33c800e0800d8583c0f8804e080283d012094808a08001cd080052901ec59002815b6e8007208012b9007e9c800e0e2918000c0801a17000cd0803408010af001b1880021e7a0c001c0815907000d74801a01f7f800f071304800187e1c18009408177010001e0802a0c6dec162a,
  0x8cdf130000508070080118d4210b080063f1eb4001a08025270103f080640800fbb3b9e3881280806fcd0010b88004081a8090000908072135264004a08000ad04e758803a080380b003b4c818e0800977031ca8801e06667400640800335008cc480a408016f90009ac8082080f95f0022c880660a631400a849abd400064bfd500002199de4007c0206640050080ad0500034c81c00808af100084c82180813a990002ec819e059b88000608010f10d8544802e250c20001a086d1c024cc89e4c000c0801aab00904c800408001330dd5748014080004303e48c805e08006cdb25990805c0802b6d004ee88012080dda100013480281da96c01560810bd7000bb8800c90a320002009bf2000760801ae3002484800608005b302f1d8802a08010fd00dc14806c08041b702c5bc80062a171000bc24618800d0711588002a08225b90005ac805604af0800541cfaf0002e,
  0x802aeb0028a480d80802e37047574804e08189ef001800800607863c003e0818c6b000ed8807008000bf430b78800208003059e2b1480940800ec3023b4480120800c0b04daa8801e512214004e083ecc5000150803e0ed6d4000a08003735f5e6080aa423f7401c2090b7bd0000288340080a49b000978803206e5240082082a991000060803e024ac4028857b20400343e4594004411a62c001c080001f08001b1c2a9fd00660800ac101d22080600223e00098080181d1699f0815c0287c8003c155a8000160a72ec009008000a303d4c480062e08d800540800dd300a080806204732c003c35887c000a080281302e0b0801a60bcd4001808000b5033c14805208380800a802e84800143b6e7000240801c8b00117880aecba48400100804bd900374480860d45a001de08002f9377d3c83e07a2cfc004c081d45300042c8038d0cf340006,
  0x96efdc043e0800f2902a930818608010730149dc83240d28940014086ae9500004480ae086171b0001d8800c08003b308003fb005da1001c080028d008a78808c0d6750003a08000350e36348026080098f0037d080a00666f0000e080b98d001ea480306a75fc00167ace68001a08002930587548018b74ffc00068d86380040995f28003e70f144004c08000b30615e480200800de5008014800a0800fb3026970803202a6dc002a0803e77000db8804c080510d000b40802016a780001c0800655589b48803e0806401024d7c81020427e802dc08171b900013080700800e0907c59080320515ec0528080025f1466548004084171f000354801e081df270000d8801a085916d0002cc805e08001a5024f4880060453b4004409b524000a0ae120002a08c0e69000054803c081ab810001d4802624ef08002e0ba774008c080724300025c800a0800dc7566100802c2f2be8002e,
  0x2333f00006d6e214002808007b50070bc8036344ad8000656994c0012080c12b001c088050af8628006a0edaa40012028b60002473ef780060080014b080015b194839003c08085a900e9a08012070764000c0801147063744801208008dd05934080c0080ac93008040801e080961f000aec800e080546b00b8e880400812707002b08810e0a0134000c0800b990152f4807e08005110037c880840253b0000c080434f0094688026080059304e244806408030b90009cc8002086a11b000100801c3db2b8001e05ac54005c7724a4006c042a0c001e080121d0056c080700801c2b11d36081200800fe90011a080266a54dc00281179fc002a085f72f000150809271352400241e210400a008657a30001bc807e08027530361c8808408094e7000c0080c608000896e63c4801e02b6380008172ec800340e2a4000a408014d508c3c8801e082fe5100065c80b8,
  0x8026dd005050817e08011f5095eec8042080033508003770090f1000e08051a3008a4c802a356900009c080a6cf002c38803abd71dc00a408141a30000bc804e09e890003623f04400120801f9d07942080700803c97000600803c0800371010758801e0356ac000608018e50012c0802c0b3310100000880580800287172d8885520801b2300d83c801408078770003a4800a081da4d000a9880260c3b85100000480a808001b10da0fc802a726bf8001008574010001f88002080481900440c8058077ff400f6080008b080009523d709006c08179290002708002080735b0004fc8030080151f01213481de08001152f5170803208044f90094348054080195103274c801e0807ced006128801e34ccdc00240dc85c007822f7540004bba424000e05a85000100800fad36b1f0802408015370061f8810408003970731e080e40824b33000c3880541d257000c6080aa8d009efc806c01c4a402ca08003c7003ba880340359700230,
  0x8001010a855c801e08002c545989081d8080afcf000e4082be08012d102ee6c809c080629b002f1c80200808cdd00688c803408001a5012d748024080055d131b2c8002083990d000058809c221660001e08010fd00128c80280800f25012aec807e08028d500073880421000017080008b2d2ae500e040772c00121b33b0001208000a708001852c392d002a2c4de80060084147d00021880c07451080046081004900029480441e38d401e45e2dd40380351b2c002a08002650181288076080150b00dfbc800e033280012a22d814012c08027e3006fcc800c0809f37002e148062080148d0b21d8801e08394750002448016080040719cb30805093025000763387540138081832f0007a48060120b34000208001b7009dd080280800d2100438080260803d3302e034804209da6cb000010803c1fd828002e494184002c72c13c00f4066cfc039c0800923009ec481dc08717a90001e480ae4078900030,
  0x266cc0006080142f2b4d58805aa37fe40024080154103626c803c081c3690008cc80044c3c8c00367b29a0006e0be0f870000048012083339b0004608036080d14100638c8060080003d080037705eb15001808047a5039b9c80180802231004cc4802e2c34a80026250d4400660800529415360802e080862f003f0c8102bbadc0011a080127d01c3a48336027de000740822d69000448804204727c00543ab4e4000c76c7bc00649ddd84002c01d85400124d591000b404c86800060802cdb0113d480182c23f40096080068513c2a0802a20f9bc001c08045ef00e2ec8146080644f000ec880160809a9d005a3c80300684b40014080316105501c805a08bbaef00002080cc06fa48001608036bb004a1c80080815b0b0032a4801e090850001c1399f8022e0800a13003f54809608005c907d670807205115c000806d2a4005e080e791000a20801a,
  0x80005908000b514565d00960dd160000210e2bc00580824055000114800208e4ebd000028806408001b1bfaae0807808084af0020d0801408a87990000288018054bf80064080004f051150802c090de8002e08092e7002f7c8006080008b0354308008681e0000780801afb011650800a081d9dd00024c81a60800a93032e1085c8081fadd0001e0800e1077c4003a08001b700fd5080f828000054860e0c012a32b1400422cefa800043163500002087b2c0004495bf401021e49e000020b99a4005a187228002201a514003c01db2c000208002f9248c688016080d7b1004bfc8024080325d01acf4809608a36fd000018804a08061f101f55c8028020a24000c0801a87080e2c802c04736c00220801da702ce5080e40800047080022303d519042c59b0b002b8080375d01abe0813208003b90086c4802a22ef78002408064430022e0804a0802363001f0c8030165bd4000c,
  0x97f8d30000148004166554001e08007130bd378800e05c2640036080c45700196080b40813751001708805a080cfc500020c800623cdb8001e080007107c604802a0805d31019348808420ea2000be09e52c00b453b47c014606f5f00172bafe94003c0801d390265a4804a080013900bb40823a28b12400a87b370c0018084ff4500004c800446cfd4006608001df00c828800c3d19a0000c023e9800183a99f8001a4dafd400180817ac006051676c0004025af4004a0285e8004604a12400060222c0001a0800a610276ec80580802c57029db4810a08000c10a793881320803cf100419c81da080017b080035f0213b102b80800f5b0773c081da080467f0014a480100803a67028ac48006104fa0001e080002f0800071155f7d00de0802773009b58802a0800fa3128064804e0428b8000c080020b08003350130e100420291e4000216599800a6,
  0x95df50003a0814e750003848078080050905c2ec806c08039af0005ac8024b00424000e08005f30028d0815a071784004a0594c800360b9054002808cd3c00308a94a40032080586d0195c8801818ccf8004c306d80000209384400420802467075f9881bc084431500008082860800de7105c248372080364d015810802a091d04000803b77c000c080305b0006648046096939d0000188060080be9f0043c880a2080170f01172481a4080010708001af19583500844a3874005c587d140006857870001c291108001808000c108000fb1078c900080309f8001808083330008088024273080003c57f2d8000c6cfd1000c6080022d02d8fc803c080025f15244480fa080134f06fb58833808000c71fa8e880b2080017b45ecf4800806f16c007608008c323371880500800599003008805e0828187000174808c08845a700002c802e08438770002e880de0801db7115b0c81b8,
  0x8000df0800241075af9002a9e0a6c004e08002ab851f8880a8080e94b007308820c069c50020801cb00016e0801e4f000864807404ba540010771fb40032899518007c15f840001e099b1c00f6080033b3fc438802c157040002808006f713095080f008064f9000450815e08001370844fc802e284448006e082bad70001cc8048035954001203eff80072088f9c50000d481f80836c670004cc81440817e3300013482040b7af89000004804c080092f002154801a080388f00048880042ccd300042080de5900164480200863bdb000034801c1053240066080b37d002358800201a77c006408001b708001cf0629f5000e0800ab5006580800a08002c5023e1480020e7dd800521ae914003208388270001a0808a08018c703799c80d008063f5001a9483080a89c4023808006a10b9d2481a60804609002fe080cc080259d0013b8803c8cce10003408006410721c88018080bfe30002888044,
  0x80122b048974806008016f90035d4803a829aa001b80a0f70002a40ab3c005e08044bd002a6080262b23a4001c081da610003fc8084080296f0023f480300830f400500bc084016c08052b100126c801a080051100bb58800a080010d080043f01ac3500c60800fad001c6880740804f7500040080dc0836f6d00058880620898fb1000044803a30a4d000181f6320004208007730153248002db014800ac080002f080045513a701006e0804a1d0008a4801e3c276802d6029aa40298055e0c00180525fc0036080003508000971bf511001e037df401e8adeabc002a2a6190003c3a88f800f008004fd06f868802852a718003e4b29e4000a080059301fff880740c82d0003a08005990464948054080e3ff0052a4800c09f628b00000c806203f158001c04bb40002a11fc0400080a2bfc008e08000c79567c080080802653006b3080180869709000200804c,
  0xd82ac00260800593040e6880fc08041cb0104508028080f1370012c08390080004f08e3e081d408013eb182ce8801408018b900497081ec080008905e3d880340804f250003908008080010f07c48080a60800cf74b8ae4808608058c70166b880120806ca90027ec800a0a5c3000140511a800b804330800560eee9400120800e2f10694880404bf8580024080040f00bc40808c0c44d8001637a42400360532b000920803a6304c57c810608003cb5fd36080de0802ccf006e04806c080648d009b34805a9eaac8001a758914000a01a7f0000c085b1bd0000788002a2770c000c03236c00100800097471e04806e01e6e000040a3068008a4a68a4001a234f70001608000f1080011b1abc75026408022a3071274849a080089b010f18800a08108f5001be480021680700024084c2dd00021880420804531004414801208009fd0066a080488f0bd0001008274a5000690800e,
  0x800fd9013d58804e08009ef019374859c08151150009f4802e0bb968002c0eb300004c110b98003687c984000e032ae0001e0815d4900059c8016536268005008008ef8c59d8803c0802225003b60802a08013870a3874802e0803b0301203080320828de10000f4800c06cd040070080006508002ef04bb3500320806f85000710809c1fba480090080ae8f00173880e4084deeb00005080de080ab7300a75c800a08016e5046e00804808fd300090080184d00639082460802f83073c44801237bd2002e80800815220b308228488880000e051a6400361785580010080004f28ef18801a0801d21001534806a63303000e0080074b03613080400800e210068708098083e6b30000a0805408016b501a7c880240e08d0008a08863c9000034801808006653e7fbc804c0802f4b03d59c805c22c25c000c082483900019481fc1290e4001408149f30034e480180800281005c2c800a09fde00006,
  0x80c91f001830800c0462d8001802e3f800780800d872edc58800e081357d000784807808010a5006704802828d2bc00a808008f5116f34801208003b904bd688084958bc0009008013911219e0802c031ef800040800fb50b31c080126249cc004a087f58007e69170c004e08044a50013308208080004307afa081e612bd2400ce0824f29000c58828208018490275cc80ee080079d00c738802a080128f001d048038080151f0010fc80223b9130003c08005c9118d8880120800ad90017348014080023b05ce7c811a351e7800fc08404c90001a08072080fe27003b6c801668b7d000181140600012081824700024c801e0800481347b808044080093561c4488090081daf70001a8806c080025f007700804258793c01c60800757135450801a08009eb0b5bf4801e54ec80002a0881e4000475f78c000601e7f8000c08000650800097102001008408030ef0653b881f2080933d00ffe480c6,
  0x60c680016984c0c008408006790024fc800cde018c001808036f700096c803203f75800520712140026b51578009c1f2c700018c53ec0000416a4a800200818dcd000538800a0255840006307578001208004fd0279b480060393d80054108480005008009d903c220800c123bf8005429bbe00076287f340048080150b00552c8068080023b03784c806408000ef08001cf01ed7503560809a550002e081aa01d5040462080008b080016f02064900048aa8c0001865bfb00006052284000e084c741000068804c08d510004e0333cc0006080fb1b000828801aa6156400420804d2900a370805a13381400220a5eb8003208031a9001e1c8010058ee4000c0248340048670d3400925b76d8003608e024001c05901c00082f08b4004608009eb184188800231acbc000a,
  0x7b91200018080003d080011505e9b10078080c46f000600802614f344004e080074b0aa488803a28e414002c2b5d64001e080017b0149308028055d40000c0281e8001a096c44001c08028f706cc0c804a07b9c804b00a3d48023a1a350c00120800dcd070850803cda74d8006409795000360800c070060b4802408000df0c6f8480541b638400a80438e40102080004315aa40803603d8cc0018183a74001408013bb07436c800a080042502da688042080e8e50070d480261c1db8008208027af020f7c805a0db4e0005c02bf88000a0e11bc00500eac14001808000ad08001e70a99c50016080569b0262c88090080006703823880a80256c8003c08042e3008490874c150ba8002201c92c001e0800d2d0107288006123234000e0b65f0005408006850246e8801608005d11abb0c8036080c45500027080363411cc00e6,
  0x8047e1046ca4806c05d57c006608000b3058308822258875c019e081223500010880300b3fb8002408001b1082800802008000fb01acc0800a2b8cfc007a081059d002168805a01c88c0084089fb5700007c8078511e64001c0800647077dcc80300800dbd008c6480260801ac9040378802a0805bd500204481ce48786800b408004694ab090805208010a3001dac8086080016106e120800c080254f0011a8800a080d4e100191480a29559500012368d3c00c624e70000380ab9d0024008007790338b0810808005034dae008382080095932adbc803e08011a10045808054080141b09ab88800a0806b410063b4802a273990008a08102290006e4801e0800f070116a0802035dc20025203748c002208097b70053b8800208007c90035fc800a0803b590259e0800208008e9001f3c801c080010d01fa04805a2f427000180801393005340805a08024a100072c800808025cf0482fc80240802267015de480ca,
  0x6d18f4000a0800ef9582678800c81921000381a6da001021b30740022405318001208000e9030804802a020a6000120801f850007448072082fa550003a880d8082f1eb000708803208003f55380f480120c85600016086bac500021c80bc080712100356c80700dff5c003208003c7060d88831e408b8c045008002bd080041b00f9ad006602b3300028080962f00b1c0800608099cd007ecc803208004630096508072081409900010c800608017c903d5e0805804b1b00018080540d000900800cdc5d08001408d0f37000040801c037c380032080283f002da48016071b980018080944b0069a88096907764005008071cb000844800a2f0fe800180785e80030080007108001a30333d9005a080016f31007480660c5a78001e0874cd50000cc80f801bbd400ae080d661006cd0801003d3b000a85d77a0003801f2d000f608005110800737003dcd02507947cc000c,
  0x2b344001a19ed18002808337a9000138802a08142a90013ec804a0800a9f023680805e02610c00922037a00010080300d0016808026080658f00061480240800e5d003f14803008018c1000e6c802e080317f000db0805a081314d00144c804808001bb08002a1011545021208016af002d2881ba080068500309c858208099f1000390801a0801499001b748006041090004c0802e7f0340088090080058f180828801e0803c8500051c801808003f51dd12c80500800e3516477c805e080142101f5f0801ad4819c003608346c90001d0800c08005290293f880041004d0001a080bc6f00266c80126dac48000c6fd960003005c900000608b0040048477df4016808000c501214c803662d368000408009c70034e080b008bd18d0000408064083326f0003d881ac0784a0058e230e1c000a68895000060804e9500065480180a5f3ab00000c800e080116f10da9880780a00f0b000008800a0e4414002c,
  0x800581014df48016080022d080062b00e80900024a5804003c0803d8500082c80a2031b88001c173be0000801eeb000400652500014122a88002808144e90002b8803014293800d208001b1010b24805c1151e4000a081be7b0000a88036351c6c000c1ff20c0014080012500e5c480160800a2100699080080801ee30f2da080cc081208b001fe8801204af5c00580487740084043194005c0802e9700115480fa40b84000321482f400540a950403e2080a91b000630801204e44404b2084401d0003b8801001b13800209e48c800780418e8005a08006792659948046080006b030408800c020ac00044bf2d6800540f9070004018b2b000780801ae3001920802416180800060803d37000c6c800208017a5000ef8807e062be40004082402f000264809c79e774000e080109d0d24f080761962fc000c,
  0x15456000d80800137019290800ec8c48c005823652c00500807f13002bfc8016972828002608d43c00481096640024b4c9c4002a080041912b7e08018081e4a30002b0803070e110003c0332780052080015d389124808a40fc2001323c5d54024eb7a9a000400800277008a608062080678501d86c80ae08000fb080044f034401001e0a4ffc00901df974000a08002cf698c7080180801d41000ba0804808021d70021f08236080a56d0001cc82462d4f4800060812cdf001834807c25c1f4006e080b7d3001bc8800c60eda0006a528a140066080b15b0006c080660842007000054804240ab5000300800685033930801e034a04001a080adf900416080d208149b700012480600d550c001c08005b36bef1480380800cf700200c800a08006490d5000800e01c06c00040800d1f2d9a5c812c29d3540062088a2db00014082383618300686,
  0x2b248005412bd9000320800e3b019364802408006532b5cd4807c2b5edc0002348cf8002aabe684001008006a3297e648066083799100007880cc08000ad1d55f0804e080178d02e944801201dd3000080811fed0001a0801608018710869ac80541b32dc0024246774011c079ef4003ac296580074087d90014e066e3400502678ec00160800097080014b026149002408003d1059c4080323fd8c40570044c0c00f6086ceab0001108040024ff0001a0805e7300299c803c080629f011f5c805202c4c0001208002a10384248054080649f008dfc802401b47400020800059042ec8800a12e544000e728ee80022080236b04dfc4800c7635540036080038f1c065081086fb2e000421cb9b40194c03b1400160804261040218801208004698ebbf480e0080035f00ee64808808068e100023480680800287005f5c810c0800fd3019e9c8426,
  0x800827b31bd080b40be788000808b52ef000028801634b7ec002a080403f05f0e8800808021f1001f48804c0832183000090801a01b1f4001e1f76c0008a07dad400760808dad0003c0800204e3dc0070107694007803e22c0062080074b02f618800c0806fe300815080220801279003054800ede2890009603da240100082629f0001ec81a60800b29004a3880f408003fd004e9081201221f005d8089ac8700002080f63caad4001e01a40800300800295861268802e08a32400246c7854002c0372ac002e08002dd020b8080361d9c04005a080006d04f32080061247ac001223295000621f0b94003c087e9c003008020c5030154802e08139eb0021a8809c080003b08000d30ce40100b60809af700101c81b408018ad03fdbc80b608000df01a2c0827005d76003d2027b44002a034a180006080028d0970cc801c080422300084c8006,
  0x4965300020218ff00054080156b003f8880340574e0002a0805ced0135e48032080059501b4a88012080030104ec14812c64bd4c002a0802a4f000ae8803405f430002c080154301ded8802a1b335c000c40d81c002439424c00ac08035e7000a1480180d887c009208001331d42c881020d37a4032a0954e0002a01f324001884ae5c004079ec84000c080100f002814808c08004fd0ca1d480c008003130887e48006080481d018d608036084734001c414dbc0036037fb0001807ede00024080091d009f18807e06f1bc00f8029e54038808005cf189d74801208002d7029a1880020809751000cac80103b70b400680800883b045a481540806c350023c48140b364f401a214a708001208011ef0113f48048080d5f500099c80500801615003df4801c0c0324002a5378e800a8080420500d0f880aa080d013006c2c8022,
  0x320440010080062f02046c80120800a3900db008026080370300042480580306cc0002080048102f800801e08001a500eca4801208015c1022ea0809608012bf000c4c802219149004b802ddc00004025bd805008510f8009c2a2d80000aaf7814000208058d3000638802e6b3004003c0803feb00d5b4803205f59000340563880012080041b979af48002080058f04c5e0800a0801e4f0024cc8020163f1c00160869e750000608026d8d144005841d174004e0803b8100a098802a0800b1b12e81480081e7cb4002a1ec850000c1b8828011a188d4c004c0800d2d0017ac804e0311d0004a0825da700037c80dc0eccf4042607216800e4080007103e430834e08059ed0272c4802007a74c0054080042700b774801808333bb00004c801606897000c2970abc00580806c7300867c803201d198003408008830024308030,
  0x8cd0c1000018800e08010c9215954800413fb24002a080006739b19080140c36f80004058560001e1425b4001e13b0a80054064bc0000604c5240036022098001e0801549085bfc80660800223611c40801434fd18003608003ad09ae8c80d26137680340038dd801bc080cde70070b0802c27b79800180805567000b98803c0800e5923e450800c820b8800041083f00032118754000c08074dd000f64803a79488000140800b657633a88016bc0994000c7078740006080163901a5c882760355a4008439858c00800800dbd3346848006765038004c21381000680800d2b01636080d0080010f21780085c0080445903cb808004c9cfa800422758a4002c48e38c000a084a6bf0000a880060800773740ae480920800161039c88800c0839ba10000408024080017b00df18801e030c1c000c080480b0011e48030,
  0xd42254000e4cb4c000e2089364003c0801fff00918c805c080008b0800529020dc5001e080013d034b50801002ea10000e0df2bc00480fd18c00300d629400e20818a750012608014039ce8000a01fe6c001a08064db0004d0803a0800f4f00f7ec837a0800c256c17488510dca3f8000a241e3c00140807a7d00306480188a8104000a08024b5117558805c03ba500088080ab7300186080660800e2f06cb7c8008080048b006874802808010af131ba4802c08115eb000214807608000490da010803cde28c800020aaa7c002201f8f000060db0e4007208001f708003df02dfc1001409f0d410000088010b298d8003c029700004e08005cb014d54809808002b302659c8058080276b0027cc801208001990097e080a44a80d804a40803bff0003d08168080166d0475008288bf1850001c08092f30001c8802c080364d001120802455aba8005204275c0036,
  0x8000e30800151014da500246c3dfc001c08362f50004bc8024080062f02d81c8002208e880028080b8f7000348801ea2b9940044080f37700016c80100b8554001a080033b35d9a081d40804cf1002078822808002d7007d78855e0809e810001dc80881ad90c00200ab5b4000c21b03c0010083b0170001a4801808018f500630c8042044430002a3eac6c00241000035426bc480061d51b8001a08011c543e4b4801c08004ff083bd4801a08001cf00a3b880e206fc0c0026080060d00f928802e02af54001820949c000208008db06c72880460800137080016f19710d0008080083f080099b001dcd0064052adc003c0800065080031302b795002405d06c005a0c18f0004e08010a50225cc8050080027705cd74823808026810e1b04823a08329b70000f0839612bcc400380806fcd0008cc81720612300038987ce0003a18fdec000231f538001c622d10002008001a508001df0e0bf1000a,
  0x80de9d00339480c4384564006609aef5700001881a00a4a5800e8080014b03b8f8842e24796c002a0807243000dd880100870d8008c0800a49033d008046089e83f00008480065aa3f800420809c350029f4810808b5b4007e0801d3900958880f00801777002f5880624ba054000c091b1d1000014801808001b708003b9019575004208525250001b880180464a80006c875e4001c2b950c006009390c0012080020b0074d0801a082cf870004fc804c100002f40f3a48180460eb402840b78bb3000004804808018350025cc801e09c290002808005a70029a0802408005d500b568802a8cdc840146080119b394cd882162ecabc00240c5d5c001602a0a8014c044ec0026a08004bd0070e480280a4754002a6046980062080015d080038b05012d0070126924007808000ad9d869c8002094e86b000010802208036af00077480240498e4002494de140044,
  0x81666d000200803a093954002c2a9a0c000408a466f0000848002080017f09c1a8803a782034006617eff8000e351bd4009c0800449004e5c8004025e8400420d2ca800080800cb901f0588028be126800929ce4640018d364e4000c080319100a8d4801e0800b8901180080184c11b0000a3069b40036158130001e08247f10003b48006098598001e10be4c00060210c0000808002bd00bf308232080008b08005fb0303cd001802d72c01be0800f3102c7e080761176fc048c081b67d000894817c140a34006a08028d902e050800e085f4c700016c805808008bf00d32c800c091efc00020a39ad7000008805408091bd000bc0801e0807f1500043c800a080013303be50807432cc98004e039b740118080246701491c80500800fbb10e52480ee080016f0236408026a6ca8c00060800b2319169880060803437006194809a7ddc18006e,
  0x423a0000a0801d4b014a248026080028d00dc0080300bf12000ae3e929c004e080411502906880a808010c10fcae880243bd250000404c488001408002ef6eeb2080360808405009cbc800c0fcdc400300576dc00dc0800bf54975d48096080094940a058805a0801b6500b64c80567e8c080496080f413000eac82ba080041914dcc8801e2e606c000c08047990046fc801c081e71b0001a4804404dda400280800a6362e46480060a30380008080025f13082880821ab5cc002608010f3015a18800a08000c50673a4805a0800043080013304d5810066080d82900017480960800eb10bc118802a080232f04712480080804291004f34800c08007ed74bb2c8096080019989a6e080b20800679075f3c80c80800071060b54803a8012b800120fe154002a08000bf080042704a101002608003a9008024802e080b3450002888006080eb0700012c8014083eb85000244805a0325f00292080d8bf00153c803e2b0bb005e8,
  0x800e09002304805a0800ffd00112880120802ba900f6cc802a1a94300056838e440084080a597001964803c45205400040a7754001a082da430001b88018070f28003c0800de50230c081083a4810006408010851ae4e880420b1a2c003608772b70000d8813a1a88640330080348b00175480d2080025f08004cf00f98100cc08091bb0002688012080136d007f1c80a80b729c0016020238000e0a697c000409d52bb00000c800e082bcb50000e8801c08001cd3a0890800c08007cfa4d2e880fc1524c000a80804609005d308038080101f001c0080d60c921c01ce0801ce113a7a8800e03c4dc000a022008004805089800c20833a2b0000c482020808023005610834e07d25c01440ce724001808006fd00b4cc80020fbfd8001e075d6c000a08023a70047888044097fc0005208001c90313ec8006086b7ef0000f080200800265056bf0800601ac8c0072,
  0x80102b013938803c084b9e300012081b808000d3080037101ed9100a80800fbb0019a08022087ae3700009c8092097928003a9d512c0006063468022402ab30001608001250759248038ddb10c006c08005810b6204803c08046d3039394802810245c00021321d00030081b9830001d0802802c640003601aea400da0801afb062a20821c08017b9003fe882464b674c00c40285e400783ee854003e036718001c08003f56eb41080380800c250836c0803a080146b18edb4802608011830bb300801e0800e1d0024f48004080089b06ef1c80b008000ad017084800a080eab9000258805a0801f1b00549c800208006b99f35f0802a3ba46c007e0817aa30008c0802a0800527006094801008080a50002ac800c38c9940018083072500045c803208002bd0192e0821a0800f67003bf4815e08047890092f082a4080074b0059e882524a96040120080028d0abc0c803e080188f004468801c0800097080039708d631002a,
  0x290e0007c08017a503b7d880240781e00048078750003ccdc3f8000609de9c003c08012290023f480240c10a400420806f0d0190c8809008006f1028ba8800e080009708000bf065ee501306577ec01e20a6d001000008818c0801169433730824c0c720800960802291002d7c8016080013d019320800808012d100d5b0801617f0ac001eb8747800360800b9b0321fc80060800cb500429080320f4eac0004083fa3f00051c8126a6ccf8003c36bac00006434664003607117800960814ed5002964805c18b8fc01920801ec5006640818c6f591800048d3660001a080cca3001594800c031754008e092d201000018804204ee6400540800cf133bbbc8006080017b036480800602d954001e0803cd104522880540800fa3004b90803601d94c00bc022204008e088c6ff000090802a080028d143a6c805a09edd75000018835004ffb80028,
  0x80377f0302c4828a24f688004208026c300094480de083141d000118803a1a67cc00b4080263f00414c8006080115f08ff10805a08005cb010e54802c0802fa50050d4804812d34c001c3f14dc001808035710164348006512fa00018084e7a9000150802608000a7080017b045cf5000a0801ec700a7d0803208007c907cdbc801e08001bb08002d7052c11003c080da8d003548804608006a11c389c8012080004f080006b0dc3c9001e08006fb0230048002d5afe8003a08005bf00c27c807208024bb041f1080140235a8003c421070007608000e30800223047a55014c120e9c00160841e000140800265014fa8804228c3dc020aa43b6004a42544c8003c1f28e000ae07440400100803b89002e2c803608001cd0d70e8809608001b7012894800608001f35a5dc080320800aa900382c807c01fd7c0030080010d02073c806608012c106a5a8801e0806f8f001a4c8026af7b30003ca2cde8001e08037f7015b14804e,
  0x80011534deec804a08077b90095c8802808da9e700001880360801fd3000714803c0800a7503e574803c080022d5b5174811c08090370032a48046080008908001c10364390056080201100121c801e96cd9000060821e6f0003ec800408042b50051b4801e036a80000e080954b000ff4802e0800ffb0056e8814c0e3710001c08a1e790000488002081da6700116c803604e2a8001c1a1e10017408065a502224882a60893b2d00002483d2100000dacf1e880b6080029301f5ec805207ee5800f008000d3046d58803001b0d8002608080f50150f4801e08083b10031608018082d4d5000310808a45b32c003a08004930044e880140a5a0000660948c4001e4c05c8004c23a420007e0ac98b500000c800e227398008e0583a4007a0800a13036ef880240bd43000222e3dac000202e5e8002201d8ec002c04de6c000608053f3002000843e08090c500ba74804e23811800be,
  0x8025f9007448801c084c8410001e0800e01a45c004e48fc680096081468d0031048154080c1e70002dc84e00812b69000bf4800c7827cc00123dbdc8009008056e7009a0880c67ca6f402884eb4fc00080800e09066914800c080009701b5e48012080a53b001d90802e28ee7c001e210978001419ce1000420801fbb12433c800c08002c501de6c808e0802881087e2880541d8410001808245750003008026583e64003650790800300809e950009988006080098f001ab4802e768780000808016a90026f0803410d0b8000ea7bc0400eaa7ce180060181868001001b138038002799800180219b80018085114300005880f0193088002e3bc31c001e08000fb080018501c9210024080051518ac68800e06c2a4012a3d417800780808ad1000be8839e02960c00b40800e59354104807e209f7800100800d21267708801e,
  0x800a6700186c80140800ad90019348096082b1d50000f8807c799bc0001a0802b3d018aac801808026530034c481c808025f70fae4480c00ab89c015c08018e504495c80d2080220f03655080600800dfd00847081980800e57034480803a08006170073148020b25d0c00282b8024001e0438c00024080026500a4b8800c188b20000c08134c300091880f00800f5903efb8807404b80000ccd1bd08001c5a20d0008c6cf5480004100002518a530801e3bde4c00180399e40006157de8004e38bd9400120817abf0028c8808a0804121027f8483980806d930046e4815a0382e0003c426e880086080aa4d0003ec805e907ce00146086557900022480845be0dc00660801597076e40803408272650000d8801208031610010bc805a08003130800923005101007a03649400d008032d101bd448060081631b001ee480380b3c84000408009ad00273c800208004273dfc70800c,
  0x31a778000e08000a7080046904b4ad00b81a5a9400382b89a4002e2cb4d0001a5d012400540664c400180800eb1085d9c8004a49fc4001a08000655ddad8810e08000df021efc81daaebdc8006c08006fb01630080040800dd50130088060080001f6b6c288026038e7c001e62c8900036156eec005808000df080011502a24d00260800083080012501b4e900701e6e28001e041dfc00140326cc001c0813633000954800608000e5014f408006080b2c700288c800c037ecc00c60800aa90024908582081ae0300012c80660809985009fc0803208365c3000124800a01b10800b60a70740040080055121e34c807e0800b2300f4208038171470008e1062fc0012080211309f150802012433000100801d4b12e6d0800208001af04dc2480182ef29400b2080c211001ea8812e0805aa1001d6c809c0800d131051e4805e0800a97026c58802c1583b00036a6b4dc004c,
  0x1c4bb001d00800853adf690800401a3b8002008004e1003398809404e5a00038331370004008002ab00dbf081029600b4000e2838b0005e08096d1000c24811c84f2e40136080e0950024f0805a74ad14003208042cb00b908817e08000bf05886c80240801c8b001af4800c08002930bd9b4800208064f1001528801e137c1400220805e210002e880780348d801b2080083f001fe4822208096650112a080a00f1da0002a01f55400440800b650101d480ca85c230028481aaf8001c08010f1024690803c09f528000804b668001208054410002cc804208004b10206008076a0d04c0032058130003c08026cb008488801008021fb0015488050276b480004080035b0800565007591002a08133c30001bc803207c978004c0798600096d9838400a2a109d000120835bdb000834802c080276b008fb4801e0ac5e8040e0800977001ed480ca,
  0x8001c1008840853a08002513d5104810e0b34b0002808004c1005ee0801a03da1400420d60d800041f7460001208003a91fc88480420800ec30c2d48808608025190aee3c802802a12c0024080399500462c802a08001cdb2200080484b5970002a0815bef0000e48006080727f0040b0803008002230095d0800e15046c0010080c197000864803e08005a700282880220dcfa40012503b5000120245f40054080329900054c80242311bc001e080017508001a500ec41006608011450026c4806c08004cdd87df48030098037900000c800c03d4dc002a043950000c0b69e80050ba0fc8001c1bcde0002408035dd00067880420a866c003c0800a9f03f5c4804e08001d300e700803e084b7f9000034807c1a6934009208013ff0af0e880721b728c002a08009230027b0800c0801039091c28808208003fb008d6c814c05b084001005885400c206fb480154,
  0x800c5f002c4c82060c93c8028603ec1c01ca04b29800fca6fa50004602f61c004408089ff00052c8006508490002486543800100800293078d98808c06bd5000762676840002080045508005ad007b21001c698f58002a0804297048594808a081cfd30006c080960800f59001b3c803e080adf500476880340b9010012008002e701b2108356080098f04873c802e2d0078000c0803d430295b083900b94f000364b82bc0098083d18d00006480ac133adc00140f1cf4000a080013d080014b0172810024221bc8004a0547c40048081e85900064c800408000a30a2dec80200806a93000bcc801c2d930c00142bccac00180855d6300002c8016080229d0415b08062080199302537c804e08002a50108b0803c081ca150011f8827006fc0800100815bb1000348801464b4f0000a8f253c0026080295d001b70809a89add4000cd1046c0092,
  0x80f9b9000f708058536100002a0800e87005d3c803c04cc2c0038a06aec000a149a90004a0802485005374830c7c87ac04bc242d34001e083679d0001d0800a080305900096c803808004a90b804c800a0234d8003c08005510ce040800c06265800060e77a4005c080014b08001510965b5005a080392300f05080580808365014400802a080900d00576c801813038c004e080152b0ba8a0800c0800049039f188024080044906b5808008080007f0306d08028080cea50004e08002080062f00fd34801802b6e4001c080188f0993b4805c360e8c000a4ae1b80012080028d08002e700620500240802b7b000da4809c02a78c012208007cd010d0080580800065080045d02fa91000c3891a8001408ee957000010801019ee700030dc809000140b1a480016090ae7b00003c803e08055fd0011c080520966a1500000c801208060650010c88030080002f0fc82880fc080017f080030500a9e100600df3200066,
  0x80669b002494804608033cb04b360801209324b100003c806c052c14001a0274f00018036e80001e0807aa10019fc800408002d71edb54803c08156bb002844801208000431753e0802c2a68f8003c0801bd7003b50804c023b68005406bf70001208116a50033e48024161f64005a032a900072080da1d0018b4806c080ac370001a480ae080004307d7d880060421bc002a09af5f30000188006080044901314c80b48d9204007e2a5ef80008079ee8004608004eb007a048012080100f011058802a08071ef01299c801a080017b0b7940806604b794000a7ee0a0010208003fd3c92ac842609f510024c0800df3002a18803c080043f2dde0080240800125080025907fae9006e0803761004e8c805408157490001fc80240803c5300cac480120229b8003408004a30c6f6080743727d8003c0d6600001283ab74000c08000710207ec803c0800c3144d52c81ae082a23f0008708020,
  0x229e24001812eb440008ae2234003608039dd022ff080b2022d7c003808b7f8b00001c80040800a85ba7734807a6b47a0017808346d50000f084c80856773000060813e0804e1d00969c801424874c00120800a7b0097b8803c04d620005e1cc32c002c2dd724002e0806557002a90801a076fac001216bb480010033588006c08001cd2231a0801a02f4c4005a03f208005408009a3005510802e6790ec00780f2e5c000e075458001e27b494006602d160001c3666a8006c0847af10002d08050080013d08004b1023a51011a02eabc045c08001f34ae324809a73ef9003bc01dfa8005e31f5fc00660800b1b0a737080060dc4c40048097cd1f00002480060300d80018080195b04dce880140271700028ca43400032080101f1e23ec803a72517800200803cbf0005f8801c0800f4d0167108002,
  0x80067f00fb1c802c084b2bf00013480ac0800337230334807a041290004c080b1b300b538801807ab68041c08056890104b08274142a880044b69ae000360801a3f005c54801e080463d0008f88012080090503d5ec801c08001c90800335015fcd00268f3a7000340800a810119b88014652ac000040ee9380012023f1c002408002f910902c8038235894002808004cd086e2c8024026fac00085fd70c004c0852fc00567954f00004080004f080008314c659010822d5c8000e080017f0800685010f2540c48864c400fe08003f113b728816605bb6c041a088ec57000078813416a3b00088080013300da40818e08046df0005e48010049464001a6b4a10004008019a904aa3080180800a990163e0809e08008152852bc80300b44dc000c08001b1a49ee4801c08008f500eea480200806e3b00143c805210263000140803d7500456880780f023800240811f870023b0800a,
  0x3ab27c001e063b28001e08035b7004254803208031f7000488808448f7c0002808100e100027080026bb34c001c0800e17004dac80260800a99038ab8801c080031314df308014081cbc5001918802e08004cf00dfec804208000a7080015b16b5e900440306a000100804dd700ea0080ba080051701aff480481800011cff804807e08014d52b9500802a080f6eb001eb4806e3c75d000be08d985300003c804e0ba8280048080872b014b68806208003c766686c804611ed280020bde90800f40461d003da2a342402880d7da401560802911000640807208c1f7300001c8012080279b0112288006025f3c004c62b62c00360bddc8000608040bd000624803608001d300d5908018080071331ff80804202f94c00020805117001bf880460800427003b4c805c080016103aea481f208004bd043f30800c080259d053518800c107da00094025608004e0808f53006e64804e1902c00006,
  0x8002a1092ec88018096378005027d6a800180a5db7b000008802e01e42c00b008036610483dc8142ca9a58004e041b2c004408000c508001510c42dd003c08007f70aa14c804c0856fcb000174801a080015b0a0d208034029718009e0a6edc00660a4170001c08001c905a078805401afd0004408002bd1ee1e880c60800a9f82409c84cc762b9400fc080bd95005334808603f86000220ef76c00060800a850015f080180800d87007320803c053988013808011830ed6488170c22498002203831c002a08001a5037800805611182c000a080044333fcc080024d452400348e4454000e03186800240800a811361f080d80f7e4001620805c2f00538c8168080089b2a5bb480307f1b04004608007e10957c0801a074f3c000a08124b50017588006b8305c001e080320904b9f08158080283f004d0085b0080650b0037208062080018d02be14801c,
  0xf879c001a0802b3d007598806a081a7400140766c4018a03958807745a8f10000616538400200829521000c1c805846b3e4003281a6d0002a0a44ac004e08146030021a0802208243e900020480a23c6198002c080980b0001c08004080016f0c98b880020800883080c2c804228a0f0001c5866680086111404001608049e10237c080269c9ecc0030080015d08001750105a50094082dbe1000054801408a2d400820978c0001e0cc7d4003c08335470000848054305c9400420800c83022620804a200ce40120080079f00355c81740e52bc004604b228004408020e30d68d080cc03c15800d6087a0e7000054855a08008ef0d67c8800673b99400060d160000161683b400a208003d10061b0800809d180001c21e1480062080047f0084ec80820800167289c80800603dbb400126977d000e4,
  0x80097700c4d4806608001379d2a3880480800aed06b628835a0816add00012c809e08ccf49000088843208008dd00203c80781474b4001c080a105000294801e51ba300014023848006c2096b0002a08029bf05be8c80300a4a2c00401848fc002a082022b0001f8804401fe4000a0342a80005008026810062e08034031ba8003825b2c800ae0803ff1001a3c80640801a2d1579ec801a6f6e90000a5d9e7c003c0865ec00504430a4002221ef40022e241e84000808001a51d4b9c805e0801a05004938814636955c03780983ec000a0801459006648803cd0c4d00234082d0a7000108809210475c0022047c40006e0287fc000c080696b002d2c801056ddbc0008080155f0d99c4800a9dbfd800603b68f800802a1898006604f42c00e2080064715187880080809f050008a8800c08027c100b3b0803a,
  0x8051df000974800a0804e85000ca8807288fefc006e027e08009006749802e00802a6d0046688042a9680c00124d9790004208433f9000174804e080009708001e70c0331006c080e557002b988122080087100e43480f41d5aac0014060c74007c021414000e0592d0008e08236ed0000e480060802203123978802c080cb170008b080d20275bc0054080013328b26c8054cbc9a4003a0800061080011b5b11490030082521d000e58802a0820c8f0002948066aa380801348b6dc000ca02fa2400f0aa6cf40038022514057408001eb023e8c81b2080ef6b001d508004080025f025068800c08056ff003e1080180804df90156c0800206802400960800e1d007df080180807759000ca08024020be800040227100044096688003c080997d0026b0801c080098f020058809645135c000e080010f09fd90c05e0832f39000324801420915c005a091478000a,
  0x80eab90001e4803a194e98003c3b6dc00008081088b000110809c08131150001a88022674b1400020c28d000480801e4f001820815008003df6a9580810607056c0036080016108004eb010129003808000a7021818804608eac0d00003c800e0800aed09aa30804635c10c01280f231400580296f400fec4c70800a6080dc850001d481ee0b224000d008005ab1bb52080080321500078074d2000e8080235103ec10801408002090891988096080112d0e0344801c08069c100e5a4801e0802a65007848805a08000e30121a4810e0227e80356081222f0000c4800a0429d8002a08008e10087fc80240546b4003e0211a0002a080295d0034c48058100000b08000d38d1855003008004cf080082300369d005a080b10500025880088b0e58000617fa4c00a6080006508000e506996100080620b0014e04b714000808021f50036ec801e080eea30010b880d20800283011f6c800c46cce40030,
  0x24ba30003007f890003c482b080002080755f00107c801819e35c003607fb280016080047f0041dc800e08013810938b0804011f310004208389d50001bc804208021b309e0e8804409ff2002e808000f108008f50112910268055680007a08018550a87b4808e6478b0012208003a100406c80520802b33008a1880140a60600054080028d0063c880220800185080059301074d00120800043080017b22f0b1005032c35000300805563000c7080c4091158000e080094f004b4c801608001c1030480802008003b30047c0801008001618f4ea08054a424b8008a0801a9304f77c83481f23cc003e080690b013e2881ae01b1140042080025911aca8801a02fe4c004e08081310054b881ba08067df0010ec807208025e10bfb5081b2080033d08007090046c500de080366b01b1108010080050915b670804446da58002402bc400040cf30c00002151f6c003a0801655055968800c2be7b00002,
  0xa33c4005e028ad001040801ca5017558800a080010d6be884800e080025f023f18801c02aa800062a7a5fc0034080a80b005ba4804a080040f0d1e40800a08002dd01ab2c8008691a0c0034a58eec001e08009ad0082f8815e0804a0f0005bc800a09393b100001880240801ec5006720809ea682fc000a01ad90005412601801349012800436080019134197c8282068f1000cc023fe8002c08009593a1a2080600803055077de0801220c3240028108d14005608434870000408048080022d0090b0800c42b308003a08002f500864c800c20bb3c000802042c003c2494240028080a27d00369c81e808079b100ec3c817e080008302e2488018035b980024295ef0001808001673369c0800e080432700190c814e08141b90002888030029dd80014737a8002be0810f57003fec8012080303b00136081a20800fe900a46481440801b9d04b3548012,
  0x90a690005e0800e5902580c806001afc4001404c8bc0010080b9f900503480a8080017f2cb764808c08053e9009854801c28f17c001e233f7000020889fc0064099476100000c80ce080d11700026880360800c952e44bc819802a7c40216080006106b0c0800a02f49c008a08004cf00451880f00830c4700091880b40888c150000308006025a4c00363f5898001e874d4c002a08015bb001e1880080800107080011900e37900a2081f5530003a480cca305bc011e4336200018080aba70003f080f080763000540802011016a8880328ac22c003abcf9d0001e0800805006aa4800c080c827005964802a5d27d800060800e3b006fcc800c0e12c400ce93b0d8002208000ef0de00c80840801e4f0d1ea48014080286105cbf4803c3668ec004c080017b08003d10107ad061a579710001208d8ec001e8548f000460800a93bf915480120800b3f0170a0801a,
  0x36dfc002208145bd00057080a47ab9480016ba6564006202f4c8004c080036d1f7880800e18ec24001e08446a500003880760800679012444813e08031210705c080420803f37058e54800882aabc0006d370e00126069e6c003008000e502770480de082abdb00051880100800ed5092da880549b823000b686389401bc080014b017c8481500808c4700223c82165315c00028080c655006cf080387a0c80000a08002cf22d5d48038556edc000a080a71500070880cc0370b000060804423029e8c80120802275000ae08048080388f0431708078622aa00036080062f3d2bf4801a023f0000e408071e100288881bc08001a3035cc0803408022e5026208807e080436900038480c201d0f8012a1d3b8c0056045098005e08001cd039eac80064e96300006b40a440032080010f0264a08010080002f080006134e18100c20800061080015b0d6b4503f00839b6f0000748006,
  0x8462d90004f48054080a12f009064803648979000280800095029ac0806c08053db000bb8800808007c31a676880460800b476fd9148048286374002a43e498004408351710000a08022081eb5d000144804a080085d006e0880d60800bcf0043a48110080134f084fdc82980813d2d0001d481ced2e010000825bda0001e0874e6f0000bc80104785b4001a06b35000580ba660023c051f68000a0816bfb00128480f0080007108000e3020ae500020c67d0001e0c5ca40028311a2400aa080577d02159080120d2ba4002208000ad029148802c08254990000708042080149f01f304804e0813c7f001c90802408002dd0e3a88804c02c850002c0810e7f0020d880220800a97002b7480320917eab00001080520c3a4401fa023618027a8d6b1c01dc429974003a5acf7801440a9e30016801bc00003273d12c002a5fc668004ec694b4000c,
  0x7bdb04005a080cd490011b0806c0b51f8b000008801e08012af00182c81a20801e130660a8800e08012710044e4805a101ed8000a30e99401405a6e0c01b6080ca8d0001288246507ed400181bdf54000a08015d72f96b8803608c261d00005480f808006850eceb4817208034bb0082c88086037c840130085bdb100009c80060800b03813240800602b8cc0026080008b4699588004080146b056a608002087a84500005c80040804f07001794802c0800cb5003f2c828c0800fbb0fa50c810a080340f0023f080ea08036b9006ac4800a0fe77800fe0819eeb0000c482e80805707008834801e13bfe0000a08000a708002d702b35d004808163c900105c807e082ca370003c0800c08001cd019b7880208077e8002208343d90005ac805c080366d00fa64803a8aa33800986b7e980072041684000a080f2bf003f3080084840c0013c0a15f80060158c88001a998644005802aeac0380,
  0xc7e9c008a2b1ef8005616d82400340e48f4011a0889b0000c0800d0f6e2f98801a080051502dd0c803008008f500cc44829a4018f001b6081f9f70001ac801e0756880016082a9790000cc8024108894004e080170f00391881860b0e7400de0809fc1004bf081582ca820000608208c90012d48022080cf6100045080540802a550da4d880ec1011d001780800065064320803608009e3010b0c8024cf114c0032080298300651880580812bad0001c8807208002939f9cfc81c896ca5c003eb0b378000a4169dc002608115570011c8804604c6a400780800b1500ab6c805c0cc0ec001e080a70f001298805a081ecbf0004248052026dc0001a03c9940042219d5800ba09badc0184748a7c020a080017508002230126d900d23b60dc004408005bf006484800a080540d01a6e880ae12a46400266ed2f000220800805009bf48014,
  0x80033508005270097ad01b6078308028808012370109788018080759100360880580f9d6800240809145000d80800c08172e50005288018080526d0032e88014130430003c3c3ad800467f0d3400721bd4b8000c07f530000880dd0000840800e3b0068d88004384d5003f819fa00000a08f69a300003c8002080058f037808800c080092b05d1f0806a03a50c000c080090501c3bc8096080479900dd58811a1b70d4009208014710164e08378d88ed0013c74c358004408001eb0b1950800a06bd9c001204f30800180f3ac800260de5fc002a080042705d538803c080531d004f30804637ddfc001a02ce700028080d2890001e080f00801625005a008084b3d94800428b2f6c0092046fd001201ab930001208008ad00391c801808002b301586c802217ad98013826086800e00800bf5005bd880ba060c340004,
  0x331a00078030e50015c080063d004df8804086d2e80008081052f001d98802a0815e9f0001c4802e08016bd014c5881b608449750000fc80ae0800e57004b9080322b05bc00c0080c56f00651483280e92a4002a08005031188a8801a08095e9000b2c8018174f2c00d807c63c010256a110002e080102b003b34801a0b2480001808742730000b08082080156500342c801e0e4ab0001a01b1ac005808000bf0886ec800c08330650002948036080247d0020288030080fde50001c8808a13ea5c013e0805461000c7882b21952ac00681b1e640168024f3400a00800fe91300d4804e08004ff00b838805c08018a70048a0800a08011c3095c9480bc16f15c006c080229f035a04806601ff9001740800a6186c46880580c5e68004408004eb177f70808e080078b095cf480360809f3b005ec88030080115f004758807a0800923002c84801008403cf0005dc802c030bfc012c,
  0x61604002e080006508000b5052801002a080015b08005770212c5006c12276c00a220253000120428c40018082d48b0001d4802c176f44019e078fe801aa0e446401f00800cf704df0482540800bfb019f6481da11a99800760963cc000c08008f5005e2c8006ae6ac800082690d80066a1d9d4008a891928004608000b5080018504cbfd00020803ca7020f08808e0a7a3c00065f0760005608021730048148004088bcc00b405affc00360ab7c8001e1e5c0400ba2549b8001a066a24004e022b38016637242c002008064930005a4820e081b0e3000f9082b80804bf701a940802c14cf980016050c1c001203cfd80020085932d000028801856d988001c3bbe9000261b583c01660800dc900b778812608008ef00e18480620b8f8800960800f43044f0c801c073b9c002a17b6500098,
  0x8023c500420c8018ce5b24002a01e25800840a6440001208005f39abe4c806808259e100019c8010134b74004e924b700078080191b0019e0807808001cd0153f0800e08002390a3a8c81b60260480070c38268014a080026901161c806eca3da800ba08000d302bcc480060226480024080035505f050805a21587c001828fabc001008000c101386c801e08008dd00735080d20a6fa4020c0a7264006a07fbc00018077370001857ff600020098c6000040803d9d0399d88006080058f0c678c8020084d70d00007c81f604512000e602612c002e0840f3f0002588032234934024c1ba78c000c080038b080064d0046b502b20224c00066080904f000394809c09661c002ed76ee000180803e81063a5080b408032290021d8811408001c107c7a080384736f0001660948c009608000f1011d4880140804e9503bc50802a,
  0xb1a584001808005653666b4807a08018770ad6b080460816405001dc480b60806d93005b5881de08003d700675c803c08003cb0c051c80260385e8002205565c005a7e0f000006034d1c005a2511c000240805f5d02ac188042099174007a080023b1a7380813c08011830f65e88018d9a5980030080a83b000bb8802a080c659000804805a0801b3b053fd08008548c60000401d8680012d188e40014080b3e1000d54824c08330250003ac800a08003290b94608048080017b080017f00ea9102ba0801c0904c25c81a40800a6f001e8c802a05c140006430a3c8007805bd28007808027af003a088008080aae90014c8802208074dd001494804e0800c610c10f880140810079001000805ace5124002e037650010808048ef015d2080120800089080017505904d00303efc7c002038b06c00900810e4d00025c8040080018d1259f4801e28ca40000c080079f0135d8803e08008590022348070,
  0x8093b30002bc802a08004c1027c2080a602f964002403aa94003c0803023006f9c803c080004321909c804208019fd018ee88014080002b2ebc108040084c5df0000308056d2134c00460801343000ca88054435e10001a0812f5b00062c80340802c41027a148096080028701c2a8814a05f7cc045c154434022a080588d01d6f880d00800cb5002058800e0800da30b2b7c805808001d30800359010a950048080060700c9fc80540abd9b100000c8002080134901c840805a43349c00041c7d9c001a47df10000413cf9800380800b1501178880641158f0004a85d8f4000404800c004a0a84a0009608038c0064080103f0081e4801a0802dc506c1a8809002769800fc084a70500026080cc08009fd0022788072213adc006c08076db0033a482c408015cd040ffc8264080014b08001a30686b5000c01b5fc00160805707001698803001e4c8002a0802ecd0069cc8068080b569004a548010,
  0x826d79000678806c01a670001a080442301f5c480c4080110b001e248102080f60b001d70805631564400ae08001752820c882ee8125e4004808939c00d60349b0003808003f1004940827a08004c703bbd480020801c550052a8800ab7a5fc000c08002c505d92480c64db11000020808e7500055c80d0085541b0000b4803c08aebb300003c80260890eef0000f8804604c584001e080147500d4a0803e10b9f4002808030590383c480c6077d1800a2329c0400aa5a73f00054080083f01b3e880f0080156b0fff888168338668024a379ca40198020f4c01b80805551001a0c801626cc5800140805c050049708040080015b01053080380cd5a00030080659300f74080040800329004bd8802a075da4007208000bf0800115058801001a08074b9005c9c800608011ef28ec40806608003cb0ea904803cb3f6ec00460800f7f0135f0801208002ab11216480360780600056,
  0x18e89400640ca644003c08004eb01905c801a2b7c78000c0800425038bd0802202c694003008003d16909cc802a08aa38001e38a42c007e080083f01be4080140806661006fb8801624c1a40014080061100313c801208075970065e0801e08003fd33df9c810e70ed88001612327c00120805ae5003138800e0820029000214801c2000007490e54c09e0806859001388807608034f102102480d80df7c4023a0801a69001d58813202162401260802b4f000d08834e8d1fbc0032080c491004ee8802a5ae83c006c1a69540046083e7730000f0803c043c38001204cd7c00380803c890020b4801e0d1ca8001e0800599003344806c04177c005a02eca0000c37dee80078080085100276880360b489c00a208006d367a458805a0803b9f00364c80be3b5998000e13039c00220629880032a2b164009619ab780010,
  0x92265f00001c805801ad9c000208013bb3b28588102086a95b000104801cad187c007e08059750025b0808032c93001aa08012b900288484080801591000ab480401b47c400060800c890021c08020080184d075e008028080009704cbf080b4046db800121c62cc0030459a8c00140a5cec0010031a940054082ddaf000204800c14cf9400480800b9b012dec80a208068ef0015a88042080006508000bf08fe45003c1403ac000c080030500554480800801c451260c480180800833079b7c8012028e80005a13de6c002ed5d2f00048080043f44b1a0801e01da2400980c9cf400101f85940266080026b0adf3880065faefc069048764c00480800a130204048022080092b0058688072b1d50c000e023ab8003a08574b700003c801e15c318001e08000959fcb1c8018033e4c00181143e4005a62b1b8007a081c6db000c94800c,
  0x800445007e08840608006f752ed5c805a0e668800860805107037724800a2300b800680800c5b003b78804603e034006e01a32000485e9690006408001192a86e880440800dbd121cc08138080123701a1b081000a7a30018808006852aacc0803a0887a9700003c80bc1abc84001003f6fc003006d32c001e08014e301c2d880128db9f4002c080017b00d5a4808a0801ac9176d28802801e8580044080078d0073f0800a233ebc004808025d90372cc80740902ec013008155b100018c810aba517001d215efc4027e0800a93002a108030080669b002b708004021a08000601d844003608001df080035f00def1009c0800fa70160f8806215256c0054080535d00034c802408b0bf700004c8016080458f001068801223478c000682d7d8004208033c100288c806608d34cb000048806c4617c0006204503400ac0701ac01521034000072,
  0x4783c802120802831001e2c800c08050290004c4801c5d120c008c080e1bf000f7481300800d870d505481380dae740038080321d0035d4804008087bb0009b4801433a6f40090080f341000694804206c880002408024050034588058080030508007eb005b39002a3546840002080522700503080120821049000b5480121a8298006a08889d300014480300289a4004e0801145004d58805408001b709159082a8080133703abe082346487580010080298700e0e880aa0801dd7000e2c83a00768fc0026080d55f0006688094080065b171e1080ba0802e010029dc8036dd91300032049ef400220802c35033bb8800208222c1000124804c0801cf900182480bc65c594000abcee600014080c881005d08806404269000240d96c8000e0802f4d016c1c800cd5bd4400280800acf0532148012080100300150080ce08003c001008003b90376a4803c08001bb03e544803c3300cc000e,
  0x9474c01a00800a3dcb320c80d20ccb78001c381c30002c08005cb004a08810ecd883c00c49392dc0162080150b0050d080b00803a310005b0800408027770022f8802a080371b01cca48008055684003c08003719e4efc802e0f4050001a080eb0900022c808808446270004ec805a08601c300016880320802cdb0024a480360800a7501eab880540695c0004c048228002619e4e40058c7aed404860800f0d0017a081c208001af017364809c247a640008085144900003480060801c090035f8800606e2dc00303ada3400160e6c7000080802dc70006a0803a0840cbb00003c80508c044c00661e13c0000a08018a7260ab48044080010d08001cd058c3d000c080619100173c8064080002508002f5250a7d404408016bd01366480280802bf304c554801e080262900b310800ebce93c003056611400240800853055ccc806a080009702dc18802656e5bc001ed4fb9004fc,
  0x8000a7d59bc082824fc40c00780817f2100013c80280f417c000648a050006008002ef065cd080180800779049e00802092644000340803bad001ff88008cac8080016076bfc0024194cc4001a08002ab03bda0800a1dd7bc001a0806571008408803aa634f400ba080059508c970807ed666a4006208001a5080024103de7100f4176bf8001208000b5080028706faa500aa0813561000190801c080009510f48880c208010510069c4812a081ad710003c0844408bcc8009201c684001e0800427024e388048080115f00d9a88064080116f230a00804a080de5b000184801c08019fd0203ac806c08098b900ce04801e080797300096080149029c80048692498001e0800a490084748046a23f60000c0801de1003ac880aa095c52300001c8196082e44d0009d880020802c59023cec804201dc800004080490d0003a8803c08003050057008062080033b37b3ec800403488402a202ec3000e2,
  0x8000b308001010697c1003a7f4f7c013a08017bf07a43880540826fb90000b080c0080694300041080dc08037490035e8800c6d956000142033a8001c100003547e500800e54f7dc0042052b200028080b3110006908048034c80004e080155f06a4dc804a026090016e080061118bce482580a8d04017e0802593012ee880da1949840004080119b4829f4815c0803afd007a64803802749400042f8f74002a0802f29000a3880728be024005008d944100004c8016080075113af88c1b2080232900b5fc81ae080005308000a3497b09000e181724000a08000f1025b78800c73d7f000262ffdbc00160800907003a98801e080023324b5bc80320e0d58005e06cf24007e08001a523730080260857f730000a480a0082f19b000084802a1d24a000800831cdf0000e0801e3c631400529abb4000840a58580098035128009cca3af0006c0803c8501ff7882dc,
  0x81824d0010e0802a080195b001d7c80a208004cd0089b88050022af800c4d96f2005ea02fdac013c0803bc302cc04801e0801c27002058802c0805e13002140800601dca4003c08002870149ec8040084739f00027c804e0a88a000380880deb0000d0802208ed37700002480c00803857000f6c802608012c10030a0802eb7f0e400144c199c002e5790c000c86d33d00108038a20004002b560003c080538100a0f8801e08003e501c95c801e7b0ff00014123d18003c126b90010e080b03f00958480580f2364007a080083300c7f0856e13af34017407dbec002c101e64000a080089f0420608002ad965c0064080667300120c80260316d800705dacc8005c080058f191a108006038d8c00ac080010721aa34801e0802029000c308008080368b000740807205cd2c0010a3dc7c001a584768008a0cc0dc005a,
  0x818883001644807a31238002ce0804a41007bfc8086081319500017880280801e9516d4a88036080049d070c5c8014080c95300041c801808088d300074c802e7ac058019e08002bd080030500ed3d00f02d195c001a499ca80004080125f007d7080061529f400240800ffd008e5c800801ca540012080085f183238801c15dcb0001a09815c700001c800a0800cbb008f8880aa080035b00cb1480a808022e500dc4c80100d431c01640377b4036a0809f43001038825a031e3400a2333110000c082140f000c28801c080759d0003608044080f1a5003f98805211c81400e408000a31cb2f480260801c3d00ac608022db61d4007a086e7b30000b8809c08010a311d1908018786880015a08009eb79c7dc803e0696b0000a511fec000808016f701e8848040080d1810002f480800800829313804801603f18000620800b29265664806408002870888cc80620800e09016f3080165d702c0012,
  0x80059f015c30823a0801a1700cb048506049bb00058c279c0003e0807e0100044c80160804135000738808012cd48000c0808777000380800a08013870163a480e6080074b0e996080100800d3d3802808002168bcc001c0801d69001ac48078100001f08000711e55bd00420c15f0001808001f305e4a080b0032a40003c419ba80054080078d31ade080bedc9e6c003e021ae8000c465cb0005808021c102c2e0802008000a7051460800a2a6c6c0012088ec3f000078853c080fc41000730804e0801025382bdc81180800373020ab482660801ae3001948807601a2d400325c8438001e080017f08002e7016bad002a0816b0d0003b880281013b800200805f570015f880280809ba1002808802c07c6c00004b6f80800140800b6500f1d0801c019ed800a2081852700018c802a039b40006c2794c80044060860009a080004f40803c81d0081b4d50015d48192080118305f2a880fa,
  0xa35570005c21768800280801079022b188044080245f000820803c02ef18008a080018d115c64806a08006850d1400805411aee8002c08000ad16ff00801208008410088f4801608030a30242108062080c1bd0002e48016d092c00006082bfc0074333f1c004e0803fdd006cb0804e091b04004eb4b918000c2aeae0016c08010390038588024080005308000611683c100480256500044080224f01be68814a5afa6400480807ca300040c835a1cf43000300801bd904f2b0822817a8e0003a08005bf39c6cc803202540800280801ff301054880ba029fac001475403c006a08002ddc759488002398b3c01320801f910b38a0805230726c003603a0b000300800191081030801a0800b3f0a721c800cd92b8c00361445c800400800e090fe9b880c27eac64006c080701f004ccc804617e53000367f81bc003009a30bd00000c802a,
  0x80093500464c801608039ef000948810ebc71d4007808008c32a58748008049f9c000c0803551069784800608015c50064788046083162500021c800803f61c000a0545b80038083c69b0004e880120e330c002408004eb00859c8018082ea4002a080970d000d588004820680001402fee80072057c5c004e080271900c7888490080010d015438801a080007f0789a4800a08021e9000f908042080188f07b35480a4080fdf3001514806a08577990000f08116a80af401e6080007108001190cff69005e14730c00aea0e0c0001a0800f6b001634804208013c3028aa880120818a2b000674807008115f90006e480300800679077cc480420803daf04e4e0801a084e16900016c80060806a4b00212080520803e810037a48008080cec9007b34802208012af13027880600804ded000bb8808608039e5005944808208003130387a8852e01fa04028e081b1cd000ea080181669500032080016f080023905716d001808031610017b48076,
  0x3383bc003cdda6bc00040801f0106a4948012080050b01a70080082b18d0006c8819d800220801237007704801ac15c200010028f80004e0801343044b8c800603c5e80038080db1d003788800418a4a0003e16763c00c6081a5610007d8805e08000ad13a1e4804220a798010402c710029402b65800d80806901000ba8803c080a6c10034c0801c5392f80026080069d0194ec801c08017f50018fc80320d8aa0006a09618c001208f898002408014e30222608024080006d2b41d880a8039858024608086210012b48204598b0c00a208075070099f0803201e70c002a0802e7f006a8880640423f00008080043f007d6080c008009e3051e60805e08099af0001bc801a080254300f3b0801e027cbc0004080008944b58480f2082d61100089880d6083220f00005483440f148c001c0819c1b0008c4801443fc6c000c0800ae702420c800c,
  0x394ff800120fc1d4007204e9f000682e79e0005a0bed00b00000480c428115400a8081debd000234800808008ad031aec801208009ad1de22080465f68a4000e080151f2ef028801c08051a1013b008014080010730ec38800c41d94001a208002e7006a2c819203a8a801d60803437003f14860c08000b5080074502829500540805623013454806408204290001ec80560584a8003a1d901c0020055fb4000a080003d0753f0800e0c15d270000048004080037101623c804a081d003000508803c0e018000460800dab28068c803e08001a387b2d8800408000491f15b08042080014b0358ec80240811ff9001eb480540804c5500186c801803113400480745a4003c0c275400e40808bd9008db480380c14d402940808491000fac8006135e98001608009ad0152c4808408002ab007b3c8006683c88003c080674501b120809e0800bfb03e41c81781a361c00f6080017520122883f2,
  0x804c7f00a32c809624b4d8002008000e50800101018aa9003608005513203ec801003a83c0116079c6000ba73078c009008033830041d48048080b6ef0070f4804e0320e00076166f5c001264125000480820dbb0003c08018313950002c08299c9000458824624d1b402b261eba800540800c77004360803a0801b310c1cd480444e0e440064080a29500146480720806fb50128e88008aadb68003a0b52fc004a09bf60002808004c708005570043b101ee08463c900004c816c0800edb028704807402b6840006080b2130001a8803c26fd7000a02d2250003077bd100024020298001e080440b04c4f4802a080c1e1000348802c08129d3000920803c0800059080008b0acc19005e0801c2700bebc802a08005fb8c2b4880c60801ce102d1d4826408005e709180c832c0800eed0c44ec802e0800259021e70800e1af2c4000c08039bb018fdc804003921c0068080705701b4b4800a,
  0x801c2d008b5880181a11a800220f63fc004801dbec005401dc6400320a3d5ab000008800c2d8020003aac9e24000201b698001e0801ba7007d14801c080048100f3e4802a3c8520007808000d3301a10800808082bd00fc2080c00222e001860800a7b002d1480300801d5d0007ac801802e6fc00340924d510000248078612b3402e4236654041a193330018601cde400c6be4f18000a056d54001e0826af10001f8800c42aa10004e10000290800065278785003829643400060800815003d48807c5300a000060824cf100008480f60833367000078801202f994002046666c00780801a6905af14802208076b5001530801e03252c00060803cf700bce8800208000fb01b13c80700809f370080f4805a080009d08000c501cb910006088753500003c803ca0bedc026a0800aed9eff5880fc0800dc702382080bc07ae28003c083207b00007080d6,
  0x8089450001e8801e08024cb0f929c80340803d3303fb34803c08252770000fc801e08005a72e2540809e080594d0147d48006510cf800360803be1059edc80460805209031500801402d008007e13d164012425964400a450e86405b20807f8d000238802a1f1d44002818e9ac00324db0a0001e08078350033dc805807094400140e0d4c002808004e103912c80420800dab1b08b8804a08000a70464b4800a0a5090008c08163610001a8804c0800737002a60802c0802c410027e880d008000e9195e88803c080006b029a9080f2080023b034d9c806619be8000280802d1f002cd0801e080013d0110ac808a0b2e6000060800eed00720c805a0247e0005a0809eb3000a44801e4bd410001a08613cf00005c80280800295024084803608002e301d940806622356c00c6b752380114080025903774085c40800d3d5f3e08802617312c00c44baeb4001e08042f10004c88050,
  0x800139063a2481d415487c00284a2f14004208000252f3238838c08385d90002f080be081057f00330c80429a0d100032080c0ef001bc480a2717c580084080fa0d0004008016080001d1d7ffc804e08013c30b25188012170304008a080018d066600803e08001a300e09c8028cd8b4c003e02efa8002a0c2f8c000a0800443009870800e0800c7700803c802e0486a8000e06838400885e1e5c005a08002f500b3e88036080037308202c800627b580001e0652ec001e97db6800189f4d2800360800c5f001404c04808009eb0424a4801808032a7007e6c804808007d306e6f48080083488b00004c81060d359000c8238480000a0801ca50fb8ec806e0807eb900569083fa0955051000024825426b88c00040b03dc005a080031321f70880b01fb338001008005571cd298801208005f300b154809c1f392c003c1174a4000808015c5000f4c801e,
  0x40d900002a080151f0039948058095904004a13f928002a080438d004d0c80724bfa3000be1f1fdc007a0800d03811b4080761e024c00420800aab002730800808000fb0c284080120f9a2400e81408a400b61e416000100802ba900474080e40800355007e78801808024d7000978802a0a890c003203a8b00090197c900498080076d1b07c0846801c1f0002e088d90b000114801a0800167891220801c063f480048ceb398000e50f29c002a080a91300089880040800a391802a080060de3b4003cb6e8240048081cb3b0011348060080156b07a664807824fce4001437250c0040ab498c002a080009d2303a080261634b4002a19ccc000a608010f100567c802c06f134000a01be58001208003a101f35c802a08054190032708032080008308000e3383f5500229c65e800680809fc1003428807e08002ef00661481ec,
  0x80101f002cd88046080d2fb0001a4811a080972b0006788026a3edb40022053568006c73d5500026081593b001dec80ac0230c4004208008cb005958801e1f1b2c00022fcdf8001c0800fd303c21080d2071cc4034821615c001408012cd0020a480047da63c00080a17b0b000014802a0800e17014ff8802408000b501f580810e3e981c035e0801ac902f05881800800269071088801e080063d6a0a6480140549ec002e02794800200801b3b001fa88016032274009c0810567000b7c8014387a0c00120af5ee300000880540804c550229d0803c080018d0fc818802808040a90084d88206bd743c003a2b57380020029ab8000c080264b098690809608046d50014bc801e080071301bcb8815a02142c01aa0802eb70069c08266080096b0063a48130080157d0407c4805c164f8c000a08005956bee18801e08005cf33fdd4801a02406800180f0ec80054,
  0x8000c1076090807804b760004e2ac6ac00160800745001ff8806e08000f106ba048018080006b1ea414802a046ca8010e038af400c02e892c017a080cdfd0002f882a00803dc10005a88030080157d077948807608012d10096fc800ca07c4c001e08c9ef9000078806e089cec0040902f3400180806aa3002b14803e0800c31010540802a03580c001c07aa6c005a0800419363a80800295c1340006080775f00049080fc091aaed00002880e8080c0d3000858803833e9a8003c0840e3b00004080ae086d94b00003480120803ee701504080be08001b108001df0a3f5d00120c02a000964c0b540060080b69b002ebc83020802dc50b6f908100295b30013408232e7000db88034bdfba000660a1a24005c0818c5b00022c8022030a08004a0874bff00002c8016080060781e8c8800e6b8dbc001e9fe300004602898c0150a43c0401b20ddff0000c,
  0x1ce34c000a12af50008c14da88006608eea1d00004481c8048314000a1371a800022f912c001608003f103b5c8802c16ec8000045e0b1800120801f51000ce48078080903b0001a4804a09de9ff000010803a080073701ab2c8008080020909c4dc808e080108514a15080440800ad901a2e8800a08799c003007df940078081012f004ecc82640801fbb00111c803008185f500017480fe080357d0009a080120233fc00960809ab700e1508028028c8001b209fbe403ac078da400f00802b6f005de4803213aa8000240d33d8001c245a00001e0834aab00009c8050080016f20221c803c0a2844002a0820cc3000208801c0bb0e0003846c6f0000a0800ae5006c24803c087cc190000cc805a1d8a70001408001a3091bc8805a080f805001fc480f408016b501fa64816808744bf000024801a080220f0008d8803a08046c7029cc480f00a60d40002,
  0x8062db01a5e0804a08005931398bc80308859ec0028082a63100057c815208033c10032c880a0080144d03cf7880080227a80022080033701ec54802a1a1db00008080a97f00098080580811ccf0044708018140d6000149923c80042080016f080077300a6cd01b0026a8c001608031c7062748802410752000120a22f4000c080037300fd5c804a0908b0002201b87c000c080563f00be14804a0810a2d0010a0801008000a708001b101a7c10062b0b4ec003408002a104ce3c800c5a99cc010e0800abd0dbae0809208005400460804e8500b610800e76bbe4002a083aa8100004080067c1e2400221019d000540800b7b026ce88068080eccf000638803a10836c01da08165c7002f10815808009fddb1a6085020800d2d00443480020807c8b0143f8800c08006df0b140080640800c070033d880260823927000574803ab7e5f8008c036a60008e080023925dc7c80483c0ad40008,
  0x1dd0c002c085bd40048112dfc00780805ffb01c984805808063b30140ac83fe889ac0006008023bf076480800c08019a90075e8804c0800b6501065080060800acf0016ec801408036070018bc80062b1150004858d800001208418ab00044c8058080910300183c801826be54004e08008f5015720801802ded000180819697000600805403b6b8003270ec14021a080061101a04081ee09b8cc018408001cd080052f00a0bd008a08388090003488332254e9c000c084940b0002e4805e07077000149b93480046099ec37000024801808059750008f4800208092d50001b880160800293080045d00cfcd002a080c173004b18801a29a98c0168a02bfc0012080013701330080700808f4b0122a08018080017b1b129080141c97f80100080003d080049d0e66b901523e3a7c0276089c780018080224b0032f88352031df4004808017d500c99c8006080b37700016880080805b3d00653880ac,
  0x22e4bc004e06e32800420b7cfc00060804d59001ab88050078488020a04b0ac03a808079ff017524825203e6f000168cf4fc008a0ab1500078028020002408003470062b8801829d558002001c5f8004c0881d0005408028670761288056080c27b000f6480289ad814001e01f590004408016f700399880340700800014050c08001e080011b3b9da480d08984f400141192cc003408001b7241cec801e0800427080049300ba91004408008ef015ea880fc08000ad03601080d00804eaf0010b080de080224f07614c813408d904000a03d8780032043dfc0018081f9bd00055480be080135d05c6588038080037713a818805e08402400fc0a989c034e080015dd2afc8813a02ef640012080121d38e490800a0aa6ac001208002dd197c888050442c58005854ca9800aa0833ded00057480185a263c0010,
  0x80115f00bbe480121000065425e888060022ac8044a256ec4006c9797e40004080169f1763dc803809ebaf100001482164f45d800ba382f34001211a680000a36faa4001463634c006453445c0024080059580edac807204941000480801ff30030c081700c1960003608013c301b844800a0800e9b006ba0803c08001f3b67f7880060389c4004808a0c930000b48002080041b16c88881ea02172c058421074c0030080095900ae148016080539900e760804e01b18c003008014a10018248066080425504f8d8801e05712c0002046858005a0a237c009c08009350089448004bb2fcc0140211f54000a0a6b9000784a7ba0006046e06000080806dc3000650800608008150130e480461630f80014032e70002e043c7400c80ac094001e080088300426880522873c4000608c568002a,
  0x80499700d79c805201a5f800aa181024058201bc5000e2c461ac01ca080069d0671f8802a080075100355c80782e8754001c082521100009c8002de01e800522693340002046c70002266ec4c0020612b8c00160c88e0001201f7ac00e62dbef00058080024b0da400807a08037f3003f34800c35dc440016034998003c0ad5b0004221780c008a420e8800500800a1f2007e8805e0806dcd01a0ac84ee08004c1046480806408007eb09e9e88050b46008003a088359100011480fc267fcc0158080efe900010c802803675c004808036b907deec80140801fd3005adc80b208010b129ec5080b608113ab0031c4800a08023d50188d08032080092f00670c800c08ba2bd00002c807808107fb001ad480960800fe90b7b18804ca859a0005c0956b2d000028808408073810012a0804c169698000e0804205003db4801c0365c40014,
  0x80599f02617c80240801b25000f74801c07b9cc000c08008236bbdc480aa08637d5000040804c08091670043f880182871a8001e082156f00075c802408001990122dc802008004a90df8ac800a076c200006080b79100b12480200803d9702254c800c0802659001c4c803a080056508d978804a03544c005a146500002ea5675c000c08056890004bc8024100001fa2e21480e0080321d00bdf4802e212328006008000350f454880b4276c00001208c0df300009c8678080017f2a699c80b4084c3c004804232400540b880c0024046a64009865b7d400300ae164000c0800049037f34800c080110b003af48028080015101049480b04614dc0012b4de50007008001df05ca3080260801a23001834802808013d53191ac8042080004f080071302e8310038080079d28be00800c48c688002408004430ed1a0801615c87c0026040d3800726d742c003008013ff03bdbc800c,
  0x80016f00c64881166f22ac0016215700000e0801e4d0f3db48046081b86500121880140eb1500040540570000208020470585ac80540816f93002e0c8042cac8800040080031d004800801808038c50618908014100015b03812880040801e2b0008a0803e0801aad0d8c1c810c080af5700744c84c208011051212188348084be53000258800e0807efb000254805a0807c490002788024080015108007db00eba1000a7b663c0062089142d000038801807ec88001208024b50d7c6c80304afc5c002a0804ce100aa0080040801d750020888062080019108001c105d26d008e08008cb0ab0d8802408001e70591f08032089e84b00008c803a0852e230000d88020080009d058228803404815000803bc45000720801981004444804c36540c0048080d4b100429c80204569f40042035980001c16e258011408001b7009de0861401d58801d40aced0001855b9e0002a08ed99d00001c808808005ad0067d48008,
  0x808eab0003fc813a09a42ab000010808a0800a13007ccc80060311b0000c4a79c8000c01d5c00082082bc450000cc807e08002d7380940800cd0b948002a08666ef00015c80380800191080051700c0c505a085cd8c01b0080006d0531748046080006b08000e38e97e9008a0800761009414802009d037500001480342df54c001e081ade300054080420801337014a0c80060839623000390801a0916f4008207ac880054086a1270000308036081d63f00159c818208006f1005ea0807807ae70001e084c96f00004480242f4c5c00300800287891bb4802242052800062b87ec00240a5155b00000c803002de340006b165880042080e801000144803c06abb40006080005310d880804a2386e4017a080a8c700695884fe0800a9705a49c800430f9fc00d2157f500018081fb91000120808c08011390024e880101fb31800b4080002b08000472899810006074f04002adb46e000e4,
  0x5a16300012022004001608033ad000b4080200804e1702108080580b71b0005a284d6c003c080011b103efc8030437e8c003c080085316002c8002080024b00be7880123ae44c001808000e53837448010080134f00824480140b153c0090080184d000b14801208002390cec98801808000ef9f44d880d286f56400060803541000b68800c0817843000310801c284268007a3bb91c00880823383000d8c801408021af05452c820e0774f00038cffd0000283b3fd001ca080319f0192d480100800805001d04803817717c00181b7604004c0fe22c00020800347047240801208013d5001e8c80f00968c4300001485da09a1b0300001880360ebbe4001e080226703e22080025db74c001c08005ab04479c802a08002412c331080361f7244004a080013902a79080822456640024080005309d07480020800853005c80807c0876da10000a8800e3ea9440034,
  0x8000d307797080500810f07000190801c7f1718004208068d7005a0c804e052188001408004a30346f0802e080024125d82c800c4dc4fc00480f357c00260801f3900910080360800fa101efd4804008007cd02e52480320803455009f508144080625f005c18834007ccc8000608a65eb0000b4804408004e10ee8448046bb5f18000601c074001e0800a85002dc0801a08269a100042480c069f1b4004c068c1c001a032e40000a2356d4003208000670519f8802408001e70c0800808a0842703000184811a044048002235513400180800ce3197c7c802008082450021d4803c3485b4003c080340100071c803c4d696c001c034c8c003e6b0968003013dab8002408002ab005e4080d60800557003d5c814c080015d3c27ec80a0080020b99af5c84320802eeb0006a8821608ae6401c21875d80002080116900535c808a0803e230307908060080074f444a108060,
  0x18c518007208000e3030cd4836015224c009a12dad00230085090005a080030501d194801226f098008408645770000d0801e080085d02f72c801c080030101a8ec80120804bcb0023e8800c0867c6f0001e0804408000970a57888004037650004eabc2dc003c08006d9147f6c808a021c18016e06ab5400380802335063b8c80fa115788001e08026ef0026348012080363b005f888006080326f02a75c81dc0d7e24026a08001390800287022c1100100801d1b0010b08042080322900a35c803008023c9000e7c80a2043698003e0802be70c36ac819608013eb0057c080b0096f5dd000020801c082d57b000108800208011a502aa6480540806401006b84813603c33000320db494011405d6a400f6640e8801bc08298f70002e08004080160701a358800c205080001e08000614603d4803c08088910002948048075a5c00ec08019b1007a8c855c416a54001430e29c000a,
  0x802875062fc481140fc1440024080075503e45482760800133023dc080720277bc000e08000fb08e04080360800407029a14804e080064903c758800c01ef20001c0baa68001e05c364006c080e34d00078c80020a69f0000c1f1f180010080edf1001cf8800e08064db00ce2480a202462800400801de100358880ce1420fc005e0802e57000ea0808608312ad0000d4808e4b97c8008c718a60049c080060d002ce8816208004276b5b6c803e080132d0146688076080041902403c8132085d52d00010880680843dc90001588040030618003c08000d366c2708026080047f066cc4806c01c6f400601930f40010080f1d500012c804eb2c830002008478f3000050802808001371708e08002c2f69c0016080024b00a7108024127668004a01ba3c0012334c70006646135400ea1560b00018043f60002a080139f1a4f4c8012055a080300,
  0x80161301e58c800a0803f3701e168804e10bb4c00d4080015b0276dc8036038288003a080922f0012248024a4d264000c08048f7024edc800208001fdcd1a70804c41df78000e0d77ac00060800305371390803408151190009d8801e08ab4c00020801459078328801c039f3000080800c61888140800408001f353db8880620821649000424800469fabc00240628a401a60800dd500140882b202f6e402ec0457a4014a08018fd099d6880662cce5c00b00801b2f001b4c80240800a8b20d2fc802208023830006f0801e08038570090e480320827239000070801e0b8bac009c080139100f25480468ea3700056080007f1b529c803486ac9c00662a5970012245918400e4062a74000cba70c4000a0801f9d1025b8803608017b300e0f4801a0f27e8005808005cf2dc408833c046d70014c0f432801eab7b7b4000808000d35f67d4801c,
  0x4914300086088a39d0000a481aa0801f67001370848c08018f500789883240800af3004030801008079af0086d0808408019b51fe7f88026099f25900001c802299952800420800f0b06114c803c1ae584000c061cec005a54e7f0003e0803ee7009f64801208079f70014f08076085353f00023480020800025080010f2fda01005a080725500402480225e9698001e1ffb0c0018080042d1d02ec800208000a70800515016be9003a08029830093fc803608016f90021d8801208029030006cc800c06e994001e0a77c00066080215905fed4804430e93c001608037a30144c0800608008bd1c85f4805408000c703b64c801e1449f000240801d6300b478805a02655c0012080074f36f7b0802008001bb08006d9009b51000a0821d8500012c8012021438007e5ca1ec006008000bf041f64802007c5ac00162e7cd000d8058f2002423d4af402e006554402ea08000d308001af0f6ce900180660880006,
  0x7020dc005a0800bcf0061b88016080035f129954803c04c824008c9c1954008a0300080052046e240014398f3c00160847717000390805a080d5670013a4805a081842b000eb880080805e690003e88018080b7ef0012288006c37a6c005208016e10349c880020803d1f00cbec807c080011501956c8068080e585007504801c080017f08002b30348b5018e080116315ed28814203afd402e208006410024308024080332f059658817a080059500b214836c0804dd700cdbc805603ab70001808000470662e080240a80f8005a0a3cc4000608009351e237880544438f0000608199270010cc80220800233007320801e080047f03bd8480560812bd5000d48800a080067900387c8066082a6fb000318813413907000120c7462500000480400c675c000287413800120411d40012080732b0008c0800408000c108001c90b0029004e03a7340032946c5800240d3030000c0800f29003fe88004,
  0x2f0e8004e0801445001aac80d8080103902f67c803e4405c00004080284900094880681b150800cc080107b054c70807e080ae2b000b5c80160800d2d043e188026028f9c002a086f23b00002882ce0806427014874801808016d90011dc80320bf408002858bf180002067c84001e0366880094080035f0181e08044097a68001608008db003dbc815034d04c00f6080004f12c12081e6080504700fa14800202285000f03b6c50011a08a278700003480ea0800f5b113768800c154870000a08e142b00003c806e08336000ca080151704080c800894cd8400467cc95000020810efb001d44806a080047f026ec880182c9c58009e08019ed00ce2c800a080033d007788803208017c900170c80400800115038d0c800e2a4268002804e79800205743d800b4b676a0005814c550014a080cbc300032480ea0c745800c80800239006f8884b6,
  0x3e0e8002011baa8006c0800823762b60804202488c00840814ea50000dc8078071f0c001e0800d0f01ea78801688169400300f5ba4001e08000250f546080a80804409000e7080183592e0003c04363800ce43034c021c2b1264000c080041902f3b4828808602f900007480b410e50c00360802573006718800a08020ed002154803020dc6c00a2c47d60002408002390800529006409003ccb42a0005c080c641000398804e06346c000409cc3c000c08002510062c4803615da40001e023de4028408cdb5500001c803aabe028004e01fddc002c08caded000034801c9ab474004851dfa401a418ad64009617dfd8002a08024a1001b0c8008152464004e08024fb0535e8809a08d8dc03e40800bc301e744800e3fe8c000120813171000224809616f4f0001202bfac001e08557510000508004,
  0x80095f015e44800a0801a3f180e408042093409500000c80680806f1f001cf482680801639116c04802a0801dc5012318808645c614001e080094da11680806a080004fb6a24c80c816f5bc00460804f09000870801408c258002808009fd026598800211293c001608056170024788042081f95100056481ce080259d002a7882ae6ceca400ac0800dab00774c80d403ca84001e22c5d0002804c56000ba0804e3d0002dc806e080026b0064308124080099b0074b8817a0801d1b03216c802402585400263106c0003c0802a65006e38802a4632040042112010001221f634000602df40002e3607a40054080173305361c801a080001f18dc888082081a5510016bc800808290c0136080028dbaf3a8831208003e5009fe48342080521b0004208002080022300ae4c803c1b182c00c6b2b56800480800bfb0019788034080045d006a208024080a65d0095b880720914cf1000024801e,
  0x804ce703623480204767040030833dc400160803d79018b40802c08167690008088024080588d02f5a08054051ae80034c1b6f0004e01cd4c00fccc2784003c68397c001e597888002c0802cff062e10809c080125f00237881b00804a0f021ec8801008008e902d6a88050080b3e1003358802801cc080006080224f0f2874804a57da0800060a790c0012305158013c03090004fa080008902603c8102080156b003818802275d2fc004a1e3530000401d9580050080ade700aeb8809c036bb0001e0801475001ba480280863ffd000264805411eb3c004e080015d0800233066a810054433428004a08000f12460dc80640396540018082941f000d74803055f08c00180952e3100000c80447df25400ba08011f51f1b40800a03ff6c002008dce11000014801808003df031ad480d2066ef80654357970003ad7b8540014,
  0x12e7480032021cf4001609658470000188006080006b080007106ef650012086288700004880180809793000198809c0800049117120805408009d90490c8803e4d780c00181298bc00280ff96c0036100002b641f10803c0808c9900028880f808029ed016eb880127507cc00fa0801367043d7086900800b3f002b5080d80800175017c4080380333100040080001f232a70801e080275f0210cc80080cb7d400120800c891d0920801e583c0c000407b4ec003c43acdc0042080f69b004560803c1be658001e1b9cfc004408006fb46d11c801608215cb00025880a41ac650001808013ff192ec0801808001c908001d30692b1000c080038b01e74880060800175019d0c80ae0811713000a7080100805197006db0803608021f1028434802c0806caf00122c80b408003d700b9cc8072049ba005a0080340f013ea0821008000350624808124080015d16a5988012080075734eaa4805a082177f0001e080180801efd01ab508012,
  0x809b1d001a4c804208000a30224a0812808004270a919081c8080062f019dc0848c0800593008f68803a0802a4f000594802a1499a00030117300006c0218b8002008003970208b880282ea6e8002a02da5c0018080a8c7004bcc801e08000c743d298803608000fb01baa48020080178d001b8c806a059ad80032039ae4002a1395e0002e080007f06e07c808401a2d4001208006bb00c1088006a17c9c008a02ea58005055b7b8004208956ab0000748018083084003a08006550a3a7080120b30f400323c8218002808062dd024288805a0800dd500fb94802a080007f080026b01e4b100120816f2d00009c816a0803ba70331a8823ead32bc035c021a9400e21000e0017c0807fc300e498803009b8180036047a44009c083834005a01e8f0004007a8b00014034fd8004c080097126103080480b72a00008080013d08002f9010b510004,
  0x8000a301620c8074081117300083c80a60674e8000eb55d3c002404f30c000a0802cb7001890804208007db00210c821608025cf0027c080805668c0001605d93c00ce49be480106080e2190001d482e401ad1c000c305b6c0094080032b0345fc80020800d8d0d1b6080400eec20026c08c06bf0000688114028d60002216fb6c00320819f4f001e58802ec2eb6c007e080029310ffe0801ed7832c004a08042d3002f50805e08011630d6dac801e0800463003a68803605ba34001a08018431da658811a0801f670008fc8136080077301e8e881e2080354100770c81c008012bf0014dc802a0848aa90000c08032b9ee940034099c55b00000c80060803c0105d2288050090f23d000028803a0802a550058ec801e08012d101846880500a8da800220a9310b00000c810a110c2001502cca80004ea62ea400240802717090f7c805e0806191000ba0800809e5700016,
  0x80c8950005cc804c0b95d400ba08012b915693084d48f491800c0bc5b78007a0801d3f021d0c80240816b1f000fdc800c08008bf001c7c8016080435702545880120ffe7c00383924a4002208026810144f080383aaec0000c082a0fb000118800c08036e9012bf0803c08028030017f8804e082fb4900010481720b6148030608000fb080010d04692d0074051eb40012771880001e1f888c000c0800c9d0624448004b6dbdc00ce080149f008ae88018d87be800780800c770316188030080025f08004a900701900420966640022048b4000060261cc001a0846d0900010080460800a7f00ac74804a0804c2d000f20800a088a64004a7ec1e8003408004eb1b09f0815c080002908fec8838608156a700070c8028080065b0374ac804e94512000562aa96c00041e624c000813108c0066333610000c5b5f28002e0801f490b46cc802c08dc77500005c8094,
  0x8003cb34192880480fe32800560862ba500008c8064a3ce9c002a08004cf0186c080023b233400460803dc9017910805a0801a2d00a164802c1492c40016035d180026105104002a1a8b28004e052ce40196c611100128080048100eec081180cd41000a2b6b74c006e0c8ed0000c162548007c08081430012608036c0f474018208013870025f0802a08001cf00f06480b4d684f402e20800059080007104279100040693a8000c080052700a4d0806c08024f5009af88006080067902e944800208001b10129588070080283d016668802a079e9c009202a8f00120080ed1f001bb081e62a6fa4023e0d9758002a415d34002a08001b1024060807873a1f000320800209011fcc80240b71cc0046a83ee8000e072e54001053748c001e0835d1f00084080540802b6d0008b880083fdf18002a03e5fc003c,
  0x297b4800f6080137b112604806401a64c019208000c57a328081c4115ef8002817623800a808006a3004a8880780811a1d000bb8800e0800a3902c78c804c2bdff400fc080ab9d00267c80020800a13001df88010084bfc5000078800c080061110f080808c09509800a80800d4f0925b883061dc014012008004ff00c68c80600cc29c0054035dd400245f8ea40010085b0030002dc800e0800ab59963a08052081285d003174801e6bd000000c080033d1359a8805c93c8b000ae080fd85001184802808dc20b000024800c08046d3000b7c804847ec5c0050080e25b00043c83cc0800e6b013d0c8028041bd4002c5ec33c005e080001d159840807e04e324008402054400122b1fb8001e08016690011dc803e08028bb01996082b0080c3d3005d00813201f5fc001801b41400187d36040050cb09cc0016080032b1e6870801e4ee25c004e,
  0x8009a30025d480960802cff036408802a1edf5c0036326e68016208010fd08445c82fa0802333000a50833c0802b690034c8801a03fcec007810c25c001e02ec88004c08011a5003c0080080801d3501bb50800c1c4ff8005412cbb0001e0861d47000034812008027a700104c804caaa7ec001a085538001c1ef1500042033dd40050080417b003c2c800608228b9000080807205d01c0024080c5fb000c04801e0800e952517b8804202addc000ac95b8000300800f430013e080ae38e7ac011a0809d5b008310814647084c001e080050b04e09880160801da7000f5481b031b23400a808060110007d48002027338007c080161b00897080e008236ad0000b08150ab2d1001120800bcf66486c80020800871009aa8801824ab28002e080122b0fce1c800e080004f08000ef0349c10172080023b7ea4ac80320800f171e5338803601eefc00464d35800014,
  0x8004c1021310803008013bb012df0803014d7f0005408e6a80030080009708000e90c6f5903120800295047c9c833408013f901313480540800d1f12e7fc80060a6ae8002a0c09cc00a4080024b05677c801219db78000c08004d5011e10808221b64c0008082ee25000284805a16b9980006081690f00072480ca08000b5080023b0b65f9005a0740f4007814571c007808009c70017ac808628a30800be0872040030110c04003e080beb7002e1080040800f53002e388020082737f0000c881f60804445008b8c806c0800d85015a2c818e0802597000ae8823404dfe00048023290002e0800335075ef4800c17ba9400440d3964002a0b1340003001e0a001ce0801159000e6c802402953c00a6084cde3000030800e08002391e9c4c812c076634001008004cd3888b4805697fdb0000a08012230086c4806614ea70002408006d301f21880540278a00006,
  0x394c7402d6035ef800d2080015101b60c8228081dd3700009c803e080024100c8f880240814227000140800c50217800940800029057300805a080229d12af5c802c08041ab001c24801235a230000602c31400d2090260001808045f50362f0801c08001c941e8a880141b7ab0001c086380f000048808c0800d0183474080de78323c001802e12c004003684c00069c3be8004e080049302756480320800b93a799d882a64aac7c0316080074f015f90832c222e98001008004450487988092065c2c0028100001f08000530db12d00921520c000220800107023cdc801a080e963000118801c020e50001e0801615265e84800cd7d35400180d5b9400060800d0f16cb00806c45cac8000c080017f02de1080020874e5100005c800c05a2d4003008040870029148010caacac002407adfc00c634b7200006082b0c006822747c002a,
  0x5af64033cb6e594000a09f1680192ca18a4002a08000a305ab10821008002330676b08008b61c4000223ab2340098080975b00032c8096080011969f760806c98aa78012a081036d005334800e0802c93016858801e05971400120802821001288802e080bce100027c800603fc30003c08017f30064f8806204191400460b866800ba0800abd003e34823c0852dc019e3a0f6001aa0806d7f000a3c8034049c4400620803b53000460815c021b08001e08030010004b4805a0530a8000660ce24001e080015da47430800aa9e4140096037ad000180401400018240e1000b4080002508000470add4900d8085eaa5000048800c080204d000d20808a28c80c003864a7a401180df56c01520803551000d58801e0dee24002e080006b021c90806608001cda7664c8018080219700705c80540cedfc0066080141b003c0080ae,
  0x6db0d802e2080096b0031ec81e00800d4f0cfb3480141f115c001e5a8f20003001da800004080c34900a548801e080030508005290111cd00141a17e400c00801f9700613c800a70ae8000300284a0012e080277f007da480cc080e02d0024ec816829c8c402580800fad01574c801603a98000120801df9003e7c8014026224000a9efa60000601df9400320800287b182f080ee0801c55012aa482d2080157d01553080c408016db00322880a81d5cf8009608a0e130000e4805c087f829000154804608004eb186e888020080049300f92880060809b9300ae5c806604051000480801021004ac0802e080092b077334804208001bb05f2e080ae88670400020c0d00005808992330000908270044c10002a0802ddf01af94804212c078003c2614200050080002b4b898080360804bad006bec802e26b308000208226270002ec801e08012cd0014d88078987608008a,
  0x82b1cf0001d8803a058a64004e10000a31d39b880548fb44000380800329101cb0800a080017501f3ec802008063c100fde480de026e4004a4087298000c01a32000d81332100022080036d1851fc80b413ea4400300b22840012080c989000f00803e0801b650dc95480287ab974014c08cd205000044827c8cb0cc00404d85e40024080025f039ef4803c08038d7000474803e08148df00195880120825f5100060480706786fc001e0429a8006068bdb8000208043a5054c7c800a0386d00012082206100060c801808084f70011c48012417828008c080b14100154080480a7930023aa34164012a0800503005d488048be1e6800780800409015498801206f234005018496c00582e2c9c003e086128002a08015f70f787c802e08003f55fdb28804804aad8000c080005308af60805a0bd4bc00985e420c003a,
  0x79ec6c00200801b5500c64c800ac6d740004e08000f1029ff4806808002f5007a7480420801c2b004010813828d56001920698ec0006237a30001e01ff5400c6082d48b00005880c4082ab1d00006080120248ac006008048e503e7fc800c86766c003c058b9c00360802abb014400800e03256c00220803a1f000420801213007400d2080064900c828800e080109304d39c804c080d5ef00012c810207cb600090080094f14220080480807a5900021082c61a17dc010836d604002415af3404060800049080017f050b81006008007db012840803e080329f08bd5c80061fcbc801180d6c380002080007f0db844802802b494001408016930026fc80188d3ba4002e080002b08001c10c2101002608006490036bc802e5977f800323a96540004080097101f9a48020080e575005ec4835e0818b59000810811a051a44009003e844003e07c2e00054,
  0x887c47000048801a080244d02720c800a08000e55badc0802c04dd5800a804bf28005a02678c00b4080026b20231c804e0327e00196080b9ad007aac800829f27c00fc87d5c4002406fcd4001c08057af00039c800608006b9583ce0803008062090015c0804e0800f0702b05c80140883039000064800c08011ef00d05480dc080025f007254800610272000240813481002b38804408002f5d3b1d080100800c2f0f399080240800f4311539882220800097080048107bc3d020a0808ad7012ff0824e0848401000224804c0800cf1008c94807208002a108003fd00d7e900420609fc00142e274c0052080011505584880505b6a08006c0819e7d0000b0802a0803d7b0016948016080042d33b9d080020820c3f0001e4801e416d70001e981d4c005e1f8bb8001e0804fff00b79c808c1013fc0006d4beb8003c54206002440495a8038c108a00000608012fd00145c805a0802395006d408016,
  0x4d4e6800fa0804dc9002a24808c082647d0001ac80580803edb0006e481a03d0fdc01c8088d54038e08004b10204f08026027fbc002a71c150004c08022e500895880900801da502f2c8806c0802627072cc0805c0802af10018b880460815c410019448006100002b2ca330802a0818a7500009c803208007f7027868801e042fac0046080f305000210801a08006793075a4809c0837787000044807e080286100a6b8802823917800180918a80006027204000e2cd6a000820803a31015c3c80308924f4005c0c8df090000048090765a94041412c85402c8080298300a02c804e6fd1700030080085f003570804808000830f8b20806c08008052d1ab8808c0801c3303043080340808047001db880120da4e4001408002330bc1c480580930b1300000c814c0fb5f4008202dff0005c282308000a080034712a53c800c080060d0025a480620576280076080546101dde4802a,
  0x8023b1001cf4806466cd1400200228dc016608000ad0800199053a31004e03cbf401527cfb700384080165500a32882f477668000243e76c8001608059ff016d4c80a288ef1800304af7a80006020acc008408001bb01d9ac801408010b101fa2c80660855f2b0001a0800c09dd380040cb221800060c5f4c008008022730c835480160800fb3007f508006385f2c006c02eca4001e08012bf001530801ed3c59c000c080118d001af482f60800af32194f080180800469059200801c08001cd22e4f881087deba8002c0e87e000040804e53000a6882b20806c5900627c81c208a276700003080800813153001c70803475985800080800fb5002af880b80800377016608800808000d3012398804227ddd4000a08008dd002fa0802415c2e8003087dcf8002446fe30004a0801855023b24803008039290544ac803c0803121017d2c801802375c001e,
  0x80269b00291882f20800cf73dadcc803c08019a30544ec80261f8d400006080349d050224800c080121f2a5bfc801c08009c7089ff480b6906c0802b009990c70000188036125d0c001e11efb0002aac67f4000e39d7000004044d780038a2e0d800160813e37000834800e0800c950013408004080ac3900c85880020df0ac000c0982e4005a0800fa103071880a20762a40018080904100df3c802a465320000c080445901563880a6080def50014f4806808052c30004848028080b8c700732c80ba02e9f8005008045c70028e88048bc478803d6237204020408054710009b48048231aa400440223040034080004708000830382d50014204dc400a8080116324757c8018031e8c002a08051170052e88060059b28001e442a3c0162033758001cc08130006c08001f3103038803c080747b003c0080263e009c000c085232b000244800c,
  0x80aa57006d34804e0802fe70013b8803c08001751053e081f008002810366c081c4080092f00764880b8b8ea680140080655700116880240802f29026980800a080024b0800527017e45002c0814dcd0006ec80360282e8002a080024100ab2c808208002e70fc0308054080f529000fd8800602f184000282f4a800d2080b06900058480780800ae7016f0c80240801d7500139480340804f910142bc8030703bfc0060080041900a464801a0801d630154008058090d9a500003084bc08053ab00958883e60819a400600808da7005edc803a08002cf00fb588050084a6530000588012080d2f10078dc801808002c509bd7480064384d800040801c5513d5b080ec0808ce90009388022082a96b00006c80120800a9f06e7f0802a25ceb40014095b9c006a080044902f94080500808bff0031608016080550d02cf0480025581300030080033b012850804c08002830088f8805008006d9004b08806606b684003a080efc50007c881c808cb980290,
  0x1fed5c007ac0192800ee099e1c02883919140038080068508007cd003ba50184074a9c0030083cac010408001fd1666c4807001da3c018208019a31c2148809608041ef05737c804008004250196d4802605d8e0005804ac70004a08004b1109fac8046080008b0471f0802608006d9b02e94800404647c0026080a2290002f0804c15e8c803300807be9015f48803808bc180108080467f0005d882a642eefc00701b4fec0038081437b00107c804608010f30b0310801e085d095000294805408049df01a2a48030080017b02e704801e08008330135908026193f0c003c23cf6c0078080002f1d3bfc800a1470a800500800be900836880c00801f9700365880280800ec35a9f1880aa04f3340048080cd93002284801ebb9958002e05ad5c00140387ac003c081aec10009748016415d1001a4790a2802dc0803f3b001bf080620800d1f00b83c800c,
  0xc77e04002208010a5017130804408072800d208b04fd00008c814401bc14016c0240240054080046300552c804202aa38027001d838004e08003fd05c2ec818808001cf0a886c822c027b7c0042259bf00006b0d54c000e080031d17f4c88030976708010c6a6350003008041bf050430803e08000e305143c803008003a1004384801608002690167888050080f38f000118800a0800593004d94800e0475280012080cae5000c5c808ab58b000226080cf89000ce4821e080152b06c7e8801e08009f776940c802a08005c900c74880042a03600024080d6ed000eb8801e01b8ac003c57a07400a41a86fc00f40803413003d14803804be8c000608002951b0368833c70a9c001ae08165bf000234802a0231f000420802dc503d554800e080b95100a1f080060868e5d000064801208489650002c080480800139041690803a0800df30011dc805c085a6c500008c8064,
  0xb2a72804da0b36bc001050f13c0006080f0bf00343880680801e2b060c2880f4c28e6004100499000088711cf0003c248688003889c8b8001c0800aed0ec25080305d615000080264a00016064cbc00020411d0008a0f0cbc005407f5c4007613ad18000608002f53ddab4800c09c32400180805035016dac802608005bf0888e8803a0800d6920001c8050080831b009434805a0802a2f00da2080a206dd8c00a0080ab19000624801a08051800a2a1f64400cc6fb92401840803335001a6481e00ec48400de080146f005aa880441adb8000ba08889ed00003482f4080059f005ef4818c080587300058c801c17b044002a0804e350061808014206a980018027c2800100801a8700313880480803979000d38805618c4e40046080ec1b00084080423e5c44001206af3800323204440060,
  0x801acf0151a0800a08027950ebaac8032083104b0000e88012080146f00b1f482869b3448009c080006b033780802c22827800828e1a9c0002080002f27e2a0803c090f59700002880040740a0005010f60000120811ba9000cf4802a1326e800b208045c7029cf4809e5eb2a8002a0ff1240082064e90003c0800a6f08b7e8800c08011f500c90081dc070af8008204752c054e02006800100801af311941880240800eed5445c080144cbc88000c04a500001c079c9800260c94c410000048022084ff850001088024080266f048c90801a08009fd0046cc801cda08d400060803c0d03b4188090080b9800120801231004434806c08018b9083a24801808024d700aa3480440804e530003d48028080107b02ced4804e1e2d480006a6e36c0014080059300df4c8010080092f001b6c8012513840002a82d5d4000e0a1f5d500001080d20714c400ba,
  0x80016103b3d0809664f97400140800095080034705b3c50012080033d3cdbc8802e08003d71cb8dc801a0d36580018168c28007e08000ad080043f05eb65005a051388001208de47300002c805404c26400305a948400043979ec0012058d1000081889e0001e0800955009c04802a08072d70014b08012862e640012080792b00bbe8803408033c104b1e0800e082984f0002a4805a0d3910007e0a1fcc001808003e502ea6c80820800b15007f2081440800757159b58803e4f327400180804a8101335480060b4e6000402c4c60000808153e30005b0806c073f78006c081bdf7000520800c08076b70002a8801808017ff0173a8801808002a102bfd88024087620000a3291840014080029506cf7c8054080789500029c8024243e2c0018089a3bb00005c80100b1564003808dd3f900006482140801ad700f54c81460801ad50077c082e608000ad069b04801e0800241098f58802c,
  0x800b1bc001d4800e0801253210c68800427d1d00006080df2b00122480620917527000020803c0801da5119e4880ac02739000186487e00036035c04002a0803f3700b520802c0802287027a18800a19d45402be0800fa3007ff881529b14940124080101f085d0484fa094a63d00003880120800581015014801601a628003c08015d7004950806208001bb51d21c8010080285100561c801802634c008c035654000a08008dd019dd0801e0800d4f0089648038080013301d11c800608090fd0017a880280803847002118808c029ab0001208bef4004e0807e55003f708202081f27100008480500f28fc008a0867d750001d880d8080f8ab006178809c080a59d0002f08082080141b000b4c8036080025f00ba60800208c5b4b0000148004082d031000204803808002230f59ec80160800d1f0040f8806e08005db00546480821b358801be0800053038c2480f40800529a319dc80ba0be20003420812aff0000cc82a6,
  0x13ed84001e0800923004ca880108e19e8000c0800407089760804e55542c00062584980006080b93b000d5c802a0801c19000a38801a4f078c001005ed640086081836d00276880b808010c9013278801e0800a970048b4801ace73f8006607ea0403105ce7dc00fe0801d4b0013f0800428df58004e05bd4c004408011a5000df480160470b800120801bd9005c3480360800a31895e4880c8279538012408128110028b0808c04b4a801e6080026948556c81600a1e7400060813b250000c0805a093818500000c8018080b3770084cc80120ca87800141ce3500018080074f00f560801208008bf9b1e8481201cea940432280eb8006a082e8490001a48116081af5f000c88802e08002e3193a94808c080429d001fe4802411f0e4004801fa0c00660800985ae8500802408006fd27d55880040852ec500015080ba0801f4b0093e4805c0802eb106514c8058,
  0x2b6980008c0805afd00027880780805a2f02c90880100835f2d000138802a080035501442480140812725000334803a01fed80006465b94002408010910289ec8014080f871000514800c064b9400160800b5702ed28805a092c08900000c80a801f9440062d203200012080009706d0dc802e076320003008003c72a0f0080d808148af0004508072d5156c02d24328d8002408008c3015b80807009a6e000a80801181002850808c50e53802b297b6ac01fc0807b010045e480ce085a527000040801ed02de4002808036070006b4801e1dd9d80044081848d001eb080064f049c000a071130005a0801f5104614c8038080150b002adc805e1c19d000900802a250039f0803008002f914cdf0801e080217d03f714803c01ce6c004a0806601000ae8800a0338f403ce08001c107c1d880d8621398004008170ab000288800208023bf01e88482ac080771b000484824c,
  0x8011810050e4800c08004c100472c801e08000b508000e345ec0100183f5470003a080393d0012e4800c080069d014094801a087d4d7000050806408000e502032881342edb6002ac0835bf30002c881603be2a8001e0800151028ecc801e08016971a5a70807e046d34001802172c001a130010003002db500006026a04001e080058f9a9f8880c4080128f048e40800210148c001c080001720934c80680800b4701418c81cc6b975400d20800f0b021d0881440804c0f0096908018080089b0171c0802608079390003ac80160819bb50023b8802008017f5020318800408003fd1c0e00800c08004a30246a880aa067534009a0335a00044144658003004b4d800280abb58008c08002570cbed081b6080033516c92482fe0800b2904e6a8808c08038c900a510801802306000542e70180012080115f2b23d48070080139f141dd48002080b795004d90815c0c560800781cb9680244,
  0x800167243ee880200808cad0018c880ac0800fa70071a08056080151f0011bc803608004810b9d58801208002090800355017195008e08131e70011e8804408023c907310080c41fcf6800ea419e8c003e312f98004279fd24002a02ec10001e7b579400600800ae7014a448022080005308003d103e01100960f4cd401e608009590d6db8811a080082901c7dc8384080075500684c800808003fb43429c801828f1fc004e08028ed04a600807c08008dd093c18805611132c00a8080183b049e048046080684d00738080920954f400a09753b4004eb0f580004208003b909d95c80240800277087dbc806c0800c957d71a480142cc6240048160afc0046c1c7e8006e080470f010c64800604bb90004e0ae58c002213d1f0023c46fb98016c0800679040080807e080ab0d0009cc800e2b62c800363caa44023208014710010c8822e30d344005008102df0025548024,
  0x80003b08000e304ac690184082bf550001208038081ab330004f0803608006112921a480a02357ac001a0800eb7024710807c080049300382880240800097032a3080080800e6b026240801e02519c002411dae400220800fbb009d98806e9bbe2c00340803497028764813208006831648b080c864064004aa4610b4001c2067cc00fc91e8dc008a52ea38001a08053f3019acc80284ed404000e074b78003a4b9bdc000c66b25c00507f008400460801087004e90801e03f42c002a0800611003b40801208011ab0050c4807408037750012648054080033b006c44801c0801dd700288c803e0808baf000458805a0802443000b84808e0db46800900828f63000108805c0800c958065108232bd242400140a36fc011a52c490038213e33c006c0800e2f00ad34800e0812c25003e68803a3c0da4000ca3cc2c004a13b9b80010059d180060,
  0x253644001408006fb00b5fc801008285a700027c803c02202c0020125e94000c081ad17001ae480d8080106903d4e480dc080009d1d07b480ae0802c87000828834e0fcc84015608001f308002090208510008030ce0007e2cf0cc00043f4254002c0803be3000484800c0809ba1000194803c0e7d1c002208003730800377010a110032097474002208e6987000018816a129c0402700dbd34006a08bd40000809f2300046080002f080008b1869e5403c080af2b0094ec802008013571a5d6c80880802ba90006cc80800811f6f0001ac80b4927c04002a2fc56000660288ec000a08001010ab6c0801e0801d870010ec804808003b3040be480069c10f80050089aba700002882140800223009ea0800c0801ac905e0c88030d19dd8006225565c00343ffb1c0114327cfc0002080033b77fab0808e080694f01c89c804801cb6c008c1781a401f00805dc10024cc8122,
  0x800d5500fd50801a08055270005a4802202d55800323261140016080042d465168800c08001b7273e10804808001851b2a00803208ee07b00001c801c976dac003e4ba56800284135f801760805f95000674809a0920e80044045470004008006410050d08018678840005003dc60000c08001e708009a9007aa900189ba458007601dd84003060444c0032bd35080064131fa001ce08000df039da485a82c502401da2572c0004204b80c000a02e6f800020801b73000ae4805a0f8770000608008831234c480be0d6bd8001408000e30800251034dc1001002b4a0001e0802acd030aa480306be22400440ff9c400300804d050026b480162726d0000c64eb58006e08018c101f73c801e041740001e59f324001002e17c00e00802ba3004b44807889513c00ca080518f000420827e12b80c0028,
  0x8563ef00012c80440b7d6c003c023cec0052080325d004a88804802dee8006e0802c690009ac80161a16f0003c01dfb800a808006df54c588805008024fb00fbd88012080060d08f1c480480800329058cfc800a02baa00008082dc01000370800a08009f703ef94806e08072d90173e0830c080622100818881e4080eab3004bc0804408173870024c8832a0800d0f006db481c246b3e000780805b4b007ab0801614874c00180800137cb5224801a0800607002aa0804c08023ef040f38800816de78006408034c900e8508014081553f000518800a0800d790066fc8018086602f0000248024080159b01ffbc80600802a7303a4f48030a1826c001e02a5a0000c0800e2f00e47880320273c400c452e66c01587f324c01620802e01000b48800a061b3c000c080018508001fd03267d001e5d4800001225c374012e0801a6b0084808106080787700494482000803623001ef483d8037f9c000a,
  0x800029080063d06817900260808f450035bc802476f324005e080035b075318803e080641501a8c4803608012b30cd40080103baf60006201b524001068208c000e259ba0007e08007bb001cc48114cea43c026a0801505262dc881ce0714bc0040080594b0064ec8030080019900f954800604a460007e5275d400260801ad70034b8803a0800611008c64805c0e82f40064080016100f3e4812001e6cc003c080305b0479dc822808002bd1d64cc817c0f32fc0006081cab300017880420808d29002be48024088985700008c8004080abc100051c8062080125302e58080b408004432e3348806a1125e40042573540001a0e1c4400180800841abf9f4803c05f5cc006409ebba900000c800e0511000018080538101075080461cd0dc00120800283046e608680093d4c500002080dc080464501d298804408b8dfb00002080585866500036082292100024c803c2203ec0060,
  0x28fb24003004be04002a065b2000920801e130d968480167e61b0004e080003d05184c805a05fa00004a05fb1c01b63f460001e60a2cd400dc0800dd500150c80964a625000900800293164bb08164b33218029e09064cb000024805068d23c0004135d8c0002080139300458080045ffc880036022e24003c0f8574002a08001a50183c081340803f37002d08802a9799cc0028080072706c594801a08073bd0023008034080d4f5001278803e2dff74003c080cf610057a48022080007f02df60818662e17c031a082d30b0004a0804625952400bc0945ac004e08054fd00f38080161283c402fa0800083080024b0deba1001a74468c0022085be4f0001c8800808213fd0002a8809601ab1c003a08040df00196880020817d97000244801c0808bbb0008c4801a154c1800362d79fc00100812ec50000e4806e0800a6f012fa08394,
  0x2ead340054080366b000634800608012fd3afc4080167b46d4003008021a1003504802c0803b1b00a8ec807008008bf02744480260807d09001550803a1bb8a400a40801ca5172aa4802e080013719eb28800e04c57400a8089e31b000044848a081fd6b0002e880082a9f280006054cac0022072e8800620802f41000ba48064adb68c002026324c00342d0354012c0e54f400b008000df03ed14804666c9c000320908dc700001480cc27303400306af06400d8085980f00030481000941dcd000024806c0802ed3070ca48012080004f080050308851900085b4f18000a01f47c008c080009513b4e480cc99017c017e19d448018008003ad036cd8800208001995ee7b48246081fcd50017a880b20800463006b94800c07c22402c6081c13500017080840800fef006418801008007b501e3488030be8f1800200800095060dd8801808027e3076b988072ad76640010,
  0x8842cf00001c804608000650667f880260cfc5c00584dced401520d8b980304080017f0469b0802a030744001e08028f700114080501c2860001c0801c3301cae8804a076d840096cc3988005e0ed054008c080013945a2748048b3d01c01b0080051100e954813208000a3080014b05ed0102aa08045130023dc8026080189b000d60801008001e7080031300c3c10032080087101f274801c019e8400060f547800480800eb10326b880120801bbf000ef4800601c5a8003c0800409004e608008080059300e930803c067c480096035344007e40061000b808004eb006b4081c20800f2500633c806c08008bd348ec480660805453006828807e0804df901fb24800208039cd02e1088030020d9800cc96b66002c8d39ef001c80802467023a0080024524ec001008000c108001510d76c5007e085970b000060800825beb0006c37f618008a0801cf301973c802a6cde50004e,
  0x80035f103ce88052080033500846c802a38f1c000740227f80024082bc9d00013080580d5c6000e6080417b00159483280801c5501e4748032080015100c620800a080098900198c800e080050b1ebcf0801c7979280042080ce7d00048c80241590fc000e0806179010b7080c077dfd00364358fc8000e08038c500301c809608615e3000080803a0a8ffc0260080047f01acec801e08034e1001bb0802808002a108006170060c1000212ee7c001c08260170009e4804a0a4ae65000010800a0801567045e7c80600800af3004be4803c0800869c58a4c800e0810549000268803404d82002e84a98500048080006d0800185204cc1001e082308d0003fc80440eb184004c5d31d4007e080521b020aa882a60802d1d028cd480c804ae2400100a2bdc001e01ac100008080010f04cba0800c080095f08da58808a03277c004e0809953004858803008037030007e8804c0801849042ba0803801c2500036,
  0x8000c1080042504dad1005a03a804001c0aa6c4016808004a3003d5c801a080bbed0043c0802e0823a43000a14804e080738501774880140800ed117b7208090065c8001ae021114022e025f08018008014b104ba38801a0db70403105e5954003608036070004c8802c08ed8cb00001080060803167000b8c802e08004eb004788800e33817c002a1466a8006c067000002a096b54006403f5ac01020802897003d20801a080038b00c26c80d6080095f0b2500805c08001cd0235788054087437d0000e0801213a68400160806b87015c3080ec0847b5b0000c880ae10182401c808022030bc944801251792800649049e000c005f0a000084e1b7000dc083a58f0000488066080079f744a1480186a0d7c00360801a230c717080ba0800c772d6c3c802c588ae400d2080a7ed000680826e08001251b70ec80480237fc020a080033d009000808c030ab80018,
  0x80023bbefe6c812215f4b80088082b82f000078824e2b86bc001c01d94c028e08041210005e880564a35840072b6cab8021a0227f400183492e4000808006f1028bc48012080bd710007d08118b726400008067af000720805dd3004ce4811a0600e8003a56b614002619f258005a080a349000adc8052588c00002a080022d02418c804e095fd6d0000308006080159101f2e4803e023bb8003401ede000260c74fc003602ad5800460c822c00bc080021d92dd24860ac10230014008320470002b0806a08033b90619ec802602bc70001229dd6c000a0800c612721a88030ca4088002a0ef13c003608009ad00ce88800608001cd0aa0648012080ff8b0005e88002c5b3540034024fe40008080b0510018c4804e082d955000070807e0209d400060804e5f0170488004150c00002402a8280104,
  0x2f62400360802a2f008f38806008ff625000038805e08026650418bc807e0800c7700b2b081288fc9c0032a080005304958c805855cc5c0080a6840c000c08001c9025894801c08002bd036dbc800c036c3c0008081319900010480ac0800c731f9344804e115cb000360800f1700144c801234434001e808003fd00bdb080e8031c200012080076d0044ac8098686d8c001c080042507af1c801e080b80f0001688026062e4c023e0800d2b008c10803008008dd1021b0801819590000c621497400200d06b4017804761c011a25e390001a08076b50003f480520eaa3800620803f8b0015648036080033b122d0882640800a491d8540804c0804d9b001ab88020080035500500880fa080d7a700437480440a2ef4100001480120801b59003d48800c080193102107080d008015b5000b70803608000b505fc0480c80800347080035901201500c44eaadc004208003fd01b1c880920807a0f0084bc8004,
  0x180000748186c83d40375d4004805404c01628dd630014a0271f4002291f5d80036183cfc007a08009e301f0588006041b540028029e1400080800607009a6480360845845000040801c08044bf027a3880180805c29000e28803008349a3000048803c080002f0ef400802a0fb85c00800815f97000d9c804c097c057000024802408015c5003b7c80cc080a0d900cb4c82360801867007c58805a11285c009c082820b0000dc85500735b40048091eed1000024801e86feb0003008000bf0156308008080146b001600801808001990101b0801008009a3005bb080b0d45ff0011408003050156f88022080077908c6c480060800bb9045fd880260d3244001e080b50f0003b080160206ac002a077f70005a494e1400080370b400ca08026f50007c880ba08208b70007ec806808002e301946c80f607d7880082080279500090c804a08c0f7d000070812a08002414899b48134,
  0x800259011a3c800208012230c32a8814408025bd009400801003fa2000c616215c00140807217001bc4801626ca000020080025f2b4a40800a0982bf100000c800c0800dd3006f24809c07cc2c002a4e7ab800620806ceb005384824c0801b3101853c84ce080047f07f4f080160ea9fc004802244c001e0af3f80042082ee710005ac801a0dec20006408cf1630000188006080049db30c7c807803339c000c081645d002ff480240800ae504f56c80025fa6680016da417400560803eff00a12080360802d89000bec805260a4d000620981dc002801c3bc003080099400540805d3100035480742a4144000c2f98f4000c080016f00bccc803a080013908001d300fa3900305006b80020080060d005198802e083f94001e021990001a080100f0e716480b208001eb03f348801e36fa1400ba6e0b380042081f55b000b94802408e1c9b00003c8288,
  0x8355b50001ec800c0800175d7151c800608001190800409013741002c56c348001c08d258300003080620834f570006f4808e032f10006008007bb002af0800c10d35800a808004cf0a1da8801e080aabf000894804a0222880016ce3ae4004a044ba8003408019330609f080c008277b5000090801a080061100523c839074f84c005a5279480048080de41006bd880760801db7016224801434a33c00160807a65001c6880060800c410054b480540800b9b00ec1c801e080079f07e0a8802a080c25d000ccc8018080232900ad4c80483f3a2c001e0ccdf80036055ee4005612ef80004808191710000d08016801a2c000e33a3780040436e78007e080009d375bdc800608001cf03d920805a08013eb00d77c802408ffe4100003c81c2080ce990001e080840e03e802d202ac1c02700811eab0017e480520a32f0006808006ad02b46080be2704140008080266f00172480c4,
  0x6ac250008e08028db0007d480b008ad43b00001c818a081d1fb00018080660802803004af4801a08000c5080061701a681000a080011b8fad2c8012081c05d001ea880140355a0002e08015c1000e1c8258080074f0ac614822a04f0400082080033d79769481fe0802d3b0042c0811a16f6d40018085c16d0000548044080061f0073fc801208000df080010d023871000c08039ef03d0488012080a4ad0012348034080045d04a0dc801e34917000200964ec1000010807c020388003e01e94c005436a76c00400b12f4026602a92800b4080de3d0001c0805808002dd040bf0805a8816340008080ac8b0004dc804c08009ef0019a480ce0803623001e2881080a497cf00000883960800e2f1dbafc807008000a703090c8012080332f00cee8801e0ad2ec0006a8fc90003e081ac2900017c800cdd4d4c00a896139c003c0804ac300161c800a080052907d8208054080026b00853880560800265151c24837e23a9500076,
  0x811cf9001ec080180807b1d000330802c0800f0b033db88058080b647002b988008080015b08d2d880060801a3501613c8046054ea0001e07c2b4023003a45c004e0803fcd0028e8800608033a3000e84802a08013c31075e88078081402f000118803a106c5c004201b5a00012735ad4004e086ee270001e080180af1700018083ca33000240800e080b9e7002494802408008e900448c803c0800047080008bc62c9d00904d26fc002408025d900ce6c81000be23c03121000013d7ff288018083703d0000a8800e0b957c009c066614008892af5401ce2af6d8027e02588c000a0800e2f2278388002082abff0000bc802a080060d0149c080a80ac25001561b93140042387340000408080e7002748802c49c4e00016080024b00d2b48026080017500ba38801630c65400145c24d400e4080038b00b9a48036179320001e04cb040024080222500541c8066,
  0xd0f34400f808001e706f914803a038730003e081012700251c80520bfbb000b6770d2c007c1459a4016e0908523000030807e7c7e14003c085779d00021c80bc06c58c00ae0800be1001c78803a08066cd00029480085811940018080044f057ed4801c08009f50237e4800e08009ad0050e08054037828006604a68c008a06617801ec080006b080008b036b01027a9d316400860864e3b000100804808003c704f6f08028080348b007da08012157cbc00c8081708f000874800a019f38004a080ff7100013c806a080210d000e70804808000e50409208096039d1400b608028df002ea8812009c068005803ba78002c01a980002808007f71bd110802a081aaf1000624807208038d5001a28803601e2340024080037103911480500800dab0011d4803cd3291400280800683009f0c810e08000a7105fc081e0080223900b1008416080384707a56480046212c40006,
  0x218ea400c204dc3000520800617015cfc802a0805dfd000fd880081bd25800b408000bf6a1a808046080e8eb001464808a095760000e59359c002a0801f7b0204b0802e064d34000e083d9a3000058805e0ee7c4002c044f2c00340800c8900a04480620804bdd001be881c008001370b5ab880c233c28402ec3932f4004e0808ba30003c0804e08055f3000414800e01f168000a,
]

theorem S0 : RSFrame.seg 52999994000000 52999994997310 0x410400000110500114000114100000414410014410104104104100110044150045104455544004115514515104555545555514555155414515555515545555155111144554155555515545555551505514515554155155515454454515545555555515155555555555554555555555555555555554555555555555555155555555555555555555555155555555555555555555555555155555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555515155555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999993991808 0x0 D0 7618 = true := by decide +kernel

theorem F : RSFrame.finOK 52999994000000 52999995000000 52999994997310 0x410400000110500114000114100000414410014410104104104100110044150045104455544004115514515104555545555514555155414515555515545555155111144554155555515545555551505514515554155155515454454515545555555515155555555555554555555555555555555554555555555555555155555555555555555555555155555555555555555555555555155555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555515155555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999994 * 1000000 ≤ n → n < 52999995 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999994000000 52999993991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999994 <= b) (hhi : b < 52999995) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999994 52999995 RSData.cov b hb hlo hhi
