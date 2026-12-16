-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999926
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:17:01.539692+00:00
-- url     : https://prove2.me/submissions/756428aa-8ef2-47a7-9f02-c72163c56da5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999926. Every even n in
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
  0x9858c001a08003a908005bf008c5100820802db303ca8c80bc0800b6502b23480246a199c00289cafbc000e0800a9f0046c08024310b880030085fc57000298802808034e1076f0880741a4fe000040538080014080015d33341080fc080835300b27880ee0211a401fa08022a3007ec880ae0f5a44001204c5b8007008005d1003bb880060949b49000024802087e7f4003a08003cb00622880c88ebcb802b8084dd1f00005880400800f2555a598805c0800013080017b0c58f10048080c301009c80801249a17400460825a750000f08078080064d1b39608012061f8c00720800c5b0a7ce8800608005e702bcec805c080bc4500015480ae0800191a8b008805408022910abeb080100281d000180802cef0375c080062a857400426373b0000208004fd004504800a080266f00067880302505a800800a5212b00000880060d47940082080024b024768801808002a501ffc8808401ae50153c,
  0x1f4c80022080739f00027c809c085d46d000294800e08003012e7320801008006d9068100804a0c0e9c001e28ab7000282937600018082148d00021080064a76540030083598d0001bc80140a688c00a89e229400180435dc0090080aee30004f481a8080422f00078c803c08000c5080028101b385011609450f3000028833c08106c90003d081500806b27001670804e080289707807c8010080417b000a2c806e0300680010080183b07f8488012b49c9c002ab95d4000724f6fec007407e5ec003c08000e902260c80e4080138711ab7480340593040018023874002002b08400220915f7f000018805408002592b1df08068080037300dd208154080467b007bd880b40802141050a30827c082218010e08010f10191c480920501e80114080045503a7f0800c072e0800843ce930001c0800da3004848806c08008bd0ae600801408a62950000c880720de4940028,
  0x5134cc00102475fc002c080067f01409c801c18963c00800803e1d045c0482260800125091c0881a408013ed005730824c12e9e8001e08d2f4000608548bf00003080360806ac1000c9c805608013f9062918800608003010e773480340806949022a94803c08000e33ef4e4802008182cf0023548102081e4eb000638808408015371091008012080031dc5027c802808007c3004b24802002d25c000a0baa98001402893001140800161561058805408010f107dfc08078d83850001e08006ad0065bc805808009070087e480320c590000a00273c000380800cf787a1b0803608004a302195c8060084fa4b000034804c082ad330001bc8014080150b0717c48162276ee004c808017e1014990804605b3bc00662fdc1800cc1d17e0000c0800d8d2a77b8800c0e9b50005641fe0c000408f4cc0026080259d086a1080ac08004d500595880c008f8b2d00004880540b7db0005c,
  0x8038410068e480060804f3f001b88802e16ca4c012008023590037bc80060804c930149408014bc5b68000a18ffe40056a449f800580800f0701def8807808007db00382880a2080008b024a2c805c09d96c003408280ab00008480f608008bf241ff8805c032cb00006080220900121c80060815d570014d880ba08000e5a027c480181d4c5c01c60429a80024068b20002c2c8c5800240824000042058bc400ea03660802200493c801bc48c7b00030421e90003203a6c400823204d800020800eb10023bc801e23c278003402538000325184bc007e0bc3e0004608004d501566c80083f8aec003c0800c89005c848052084e071000348803008028db08dcd8800eb49914001c106ddc004e0803f65000f18809208044f90042ac80ae0b2a1801440800c41006eb0819c080009d0800265042df900240801edd0568b0800e,
  0x800301007af0802208030710050c4804208008ad002478808c0809985000590800411ab28002a132aec000808035090004b48010cfc1ec00600802eb701ebdc807204e240006601fbe4026c080061fc69c748012082c9db0002688084080096b01eb9080160800b6500b0dc84d4766d7c002a0804b0700061880440873a3b000040809008084410003e0802e01aa0c00380808d410131d4800a147fc000320c1ce400540813913000b0c803c08768c006ad3b498004a081d50f0000ac801616a148005408000890a44008080084c23d000100803c04bbc8002e08024d700e0948068080013d0de1dc80f0096c74100001c801c12cf3c00bc080098503e14c816801bd84009c0469b40018080031d1f3c84800a08003f50dd88080c0080016f06180084a403e808002c3437200006080661d002114805201f590002a05f004001208000710ca69880023b4ab40060,
  0x9c24b4001a705460001e0836337000124804e0351f8006604720400040801a030026648002080110551a450801608247f10003e480267e02980016020a0c000608008a50024008092113b0c04c008011a5002724808429dfb400ba04f32000242a1068006e24fc74001008001bb0301748026080112d00175080720f90ac00068ac52000280800509beab508066080059903429c806c21db24004a129958002a0802aeb0b3adc8018081b44004809462400940802fd1000d14801e08000890f1020806015ada00008074a50000c0800059570ae8804208000d30ab11c80300207f4004008001330106d4808c04303401e004a804033c0823603000104821c080201b11b2dc809003cb44000a0728e800120800463003edc80a8081f8cd0006cc8002364ea000c40997f8002a08002ab0062348014729b7400c6,
  0x8028df0011ac821818e35c000601b8d8002e08001d3bb00448084080076d00735c8012080009503390080f8080082300b710807c583d280012a50474000c6126fc0020262694006c0801f0d038974806a0811ce90007b082fa04b654014a74f478008c0801727003890800a08011471cbf24804a03adf80022082c0a700048c801a3ef3b0001208005b3bbccfc80ba6fa208012c662bc001a804401000ba55a16c00020800bdd0015688022080269b01ceb480440802acd024844802a02f618003c808be0001c03e4d800d804450800322d8dac035808f76c0054080cea5000684809608294dd000090802a1136f400b6080337300aab0803a0801a4d03cce4801e02ce20002c196e680094080004905dba08290025f00000a11f7b4002408001b700db84807e080268304bac8800e086239b00016c805e08099bf000510801e,
  0xb02d8c00480802c170011e48400ae1fa4003205ccf0000602e70c000c1595d40028082c61b000054800608080a500063080847a6688001e3281c401ec080055d016e3c80c60b26380198080909500a5a8800c08004c7056b808002a665d4000a235f08001261cb3c003e1008080048081763b002798801e567f7c001c0818c7f000f9c808c0801367153724804e59b87000ea98e82c01800362b4011a1e33b801480800301155808804a08007130036d4806608006fb2c14a8802e081a16d00198c802a088414f000048801a08033d300604c82b20c04d001e0080045d8f5330801808000df0b30e08012080051b0f373c801c0c507c006608010b10093a8800c0940e0000c0800aa900448880140800481015aa0800a08151bd0003cc80120851361000048801a0803d0d008b0480700263f4000e080303b06f238801c0804d6b0246c0802a08619c01d4,
  0x800c410097888700138648003c5965500090c918900038080e6e9005d20805408881ef00005880120802afb0017bc800c0d2f440010080021d0177b4800c06527400248dfb3400360801169078b108048080dc270018c0800808000833285d0806c08011a7000ed8800a082308d00065480cc080df670027b4800e08033c100085080d8090101500002080300800d2b0485008006d58cec002a07bca000f4083dead000048803008001fd080075500b4a9000803a3180048ae5078014808001f7008958805c2cbf3001cc080b9ad0062b88114061050018c0803f0b0046f880540800cb3034a10802a06c71400020a145800d804a1f8001e03559c002a0c1d68008a67d80c0034080277f0d4904800e0803055061040810e0800a93012e2c813630bec8007408a1b5500005080ac0803fbf0070388012a0878c0032105770001e08005bf01976c805253f3700056,
  0x2b368000808592c300003880700808105000348816809139802940c3d20017008010b1004dc0800a088344000e08059f5000d1080060806521000734805402044c0024080049d00befc8004026a9c007a0351e800280b12b80062080009554f6bc801008005fb020c7c800c08000df02dec480129ba97800a40af6a0004608016db047de480145d79dc029202ee7800800802f6f008dc8818aa2bcf40174080013306fd44802608032990004c080c016214002b608129d300044480200269bc00b820465400080803b45004c3c800608044090004b8804c1a841000084df1e0007e0801c27004fac80225587e0000c0800493033c18800602eb6c002623ee10001008000472b63b0808c080061f00eab88046080206900078c803608014a1013500801a0800eb90384348006088ad7b000140801606954c0024080015100b13c81880d352c008a,
  0x802bf90013c083c0080067f060c40803c0cd79800580800a63006df88006080e97b0006b4803e080328d000550802808000970f12c08030080224b001da08036b8babc003808001c10b2dd4800a6a02900060080018d146d30801e08003290ac1f4804208000475e623081260d619401a00809f7d00058c800a080113901e69080080800cfb00f74080880800bfb0a4130812608001f3307a34802401e894002c08419ed0000f480100800ce34103dc8008d2412c001042576c003e067e58009652673c00e808008ef033e94827202f938011e0809c4900048c80e605c1b00046066a14002c08012b3005cec8070080085901e99c800c080127d0bf33480140831cc90004f4809c0d9f84007e08018b3001c18808a025d84005a0802b13024d9081cc09f438002a08313ed00005480180800557002cdc8048157df4001402d1f400960806ccb0138d080b2028a4c01881238ec000a,
  0x3d3b20002e08002d7052944800c08018551fd13c806e352e10009a08001fd1b297c80260893a81000110802414c2580042080011508001d3190e95009408004cd0139bc815e569720003408007373d44a880080807187013eb8806008013bb01c5888010341658000605d0fc0090329f340054019efc005408019b504083c801e0800053080025703cf91003e01c2440172080095500f630804e080159b05f7b481e608024b5040ae8832c08004ff047810800c08005cf038948800c08005d50a8a0080587e13b00002204e44000a0b1a680126080087100315c803c0807a150147b4804a08000b503bda081020801999063f4c80a2081b865000c28804ca3560000380809521001c108022050b140036080003b06aaa08002262234005e34782000680db770002808017cb00270080600282c00002080085d003fac80160800d8504f6b0808a041e74003e080098500418080d2081f0401ce,
  0x8211a9000884821c2be92c000402a63c007208004ff88d8e080240fda880024080130d0011d080480833f85000300801a0812ca3000194834e080139f0042708046080051b0ebfd480d8088b6d500003c810813773c00c808022ed00956c8022030090000608013df1102d480320c06e000040800c11335e98808c0800469028e8080040976657000018804208006830150fc806808001c90405a4800c080124113bc0480761193a0000601f10401d601b12801c6045abc01b60962d000c8080057754d76081ae0865ec0086083e9870002d8808202313c003899f50c0022606cc000080973300088d858e0009208018b90a967c80420800d1325dcf8801808012d1156e98801c0900ab7000030805a1c25ac0048080bb6100048c8030081c6450001ec805c0800e6b11ee4480a802000c00ac0800a9f0a87d4807406002c0066080028700729882644876700198,
  0x807e9b000308801608000d3080014b061b0d00680802ccb001a9c80300304c4005a1546e8002e080eec90000fc80e60800161b1cb80802830837001a608148ff00085c805408017bf00737c80040368ac004a080009d0a4720804208002bd08003ad00e06d00100804b7702220c803008462cd00015c80240801b7f002cac809008014b7002d0c802408050350320c480501f8a340004080079f183b94817a08000971bc1508246211c4402002ec90400220800115030180800204298c0040084846f000054803808adf4005408004bd0037ac80720c28000112082364d00006c8254028e8c0016080260b00061880c8055ac80040080326f0270a8803805b5b80022080444b0009b480120633600008080051b023f50800c081c001000ba880300800e1706d67880480800bb90024588042bd29ec009011392c000a01eb10008a427d7c004808008f50081fc80383e0cbc00de08017b9067e80801e,
  0x53444007801bcc40160021c0c00320800b9904e7d0811e080438b004584809810e71c00dc213144001808005651dd8ac8054080448f00d47c80b408000e502928c8002080a2a90002f8801208003fb08fccc80961646180016080044503f2dc80480802bbd00051c804811abdc0074d6612c0030088731300007c81e006c88c000a08003010738f080a450a778007008019db15f40880120b4444005c04e18400c608002930cdb208016080131905dbdc801208028030009f080300805f11018e70803c080ba7d00034880bc0316c0025017e26001b808116e7001bd081620b9b1c002208456b50000488014771380000a97e864000c0800061067b9c805c0807f63000b6c800c080049d19174c806a286b300012493dac001e080057700327080420807b010033848092080028103941880165fbf44006c080026b1681a480180347f4001208000df03fe1082cc,
  0x8441ef00005480066584a0001a0800053035a34803a7bc108003e1b10fc00161f0110000808002b30800481013241002808019cf020df080480be7a000569b7be4005442c6dc03b857165c006e0800fa1009140801808015490ae1d080160cca740018080028700786c801a084105d000280803008005c90045e0803408000a3022a8880e02a7348007c08005810084008254043048009a0e7e340032080028100c5c0801001dbe0008a0809dc300024c803e9074b0005e080b867006ec48020172d5c0078080025704bb54803a2cb0b000f221a73c001608002a13db2a0803cadff8800142621000048080bd1d0017f0802e080030502871c80360a07e801be3942d4014408446d50001dc80100805461001824800c1ced74009e64a7d000160db4bc001410af0c004808016e5001c7c801c08044db00dd64806c06c87c008c,
  0x88f62000c63953dc0198080485b001d94801e08077e9004ba88014083b5fd000040804804b9b0001e0800043035ee4801209d6cb100001080400800239040110801a05bc4c00480806085022d4480340acdf1100000c802abada700026080b76d000304815c080045d038c0c801e01fa9000ac221b38063608171430019bc808a0803745000528800208009f59e83cc80062ea6c8002a80cec4001608001c900c948802608008ef5b86dc8054083d33900067480180802e790049f480041c4a0c00060803d1f000b70800c08005cb0047b8803e0c7f040088218904003e0802e1f000b90800c0800a3d9a01a8801074dfa80056303fd4002e308a9000080d8100001e080410904b10c807e08005b300cb3881ccb803b0014001a8900198080288100728081c00800bdd130b00811a33e814001e080001d08000591f50f100ba08eb25b000024801a080ce2f000748801008008e9795b58804e,
  0x802773011c68801e01a6fc0054080391d001774806a080005303780080240801b55001068800e0a852400060800119080014b074771005e08042dd00744c81941499bc042a080100f00b808803c080011b18cc6080ae08012530312b480c208000ef107800810cae21a8002a0927e4003e141908005401c97000100807c190050d0806e08015050172cc801847038c0052080010d1afd608012080023901242c800e0ec7e0001208003b308004c70045ed003c080021d0351ec803a08003978590b080201d7c7000580806fbb0004e0801408001c10f8a388004028bf0000c0800d2d00535880060bfe8c001202b4b8005008267c70000f8800c0800751020030802a2bc30400640900c6f00002482ba04d9e002bc3a26180032081b551000104801208003f508006c50060a1009603769c00040828757000264800c08023530a3a1c8092dd44100036080249b02fc8c805e080003d08000970cf169000602a96c004e,
  0x8002dd044ad48012027b600070213180003606f9fc009008056150005ac81dc165b8c03fc0799cc0042080004f08001750913c1007815aa900028080181d16ff80802a08000bf01d55c808a080058100a578805c14ba60010e0b177c008a0802dc70037f0801276c32400b808007e12d3b1c801e08018c7072d20804e05b284009608005d5bb12c8801208004c70ab03c800208001376c8950801c0800443622278800c080016f00c4e080300800935032040801808014e3008c1080660801951005acc803c08010e70039cc8078080d27f00753c8006080529d0002d0802a08150b9000114804e0b58600018080010712225080268c5cf4003008002cf0810c4809a042ab0003ca5b62800784d5128007408011ef1ae000805208009a90116c4806e0800bcb01768080280802263009a50801208009c70209f4811a0730f8006c0be500000c08004eb199cc8805ad70c4c002a9cc3600014,
  0x80156b34338c80c00801b2f1064f480180800f3100f0cc81800832b2d00027c800c3e781c001405fa640028080189d2585dc802c32e67c00460804a5d0003a8804a16f66c003c08016150012bc8016b5b7b00026080230b03863c8018397dfc0078080227f066704807e08006df009848812c083c7f70006b0818008050fb024fd0838208008e10d3b6c802c01c8ec009408000a3080015b0c41dd000602d420000c08000c54dde888068046d68004c0800e7d002ee080d20808231010d4c80782a70ec0012023f88003c26d990002c4919f8000a04c4c400260801093009088801cc5838000920806c5900688c804008012af017dfc8006080064100f0908068023b00004028458000320800581016f34800608000bf0294d08036080675b017c0c803a0800c1104dc108014b73fb8007802fd2800520caeb400121e4290003209577c001808024fb018eec809c,
  0x800d030053c4802a171d9800245fd930008a9b880c0056074c9000120801d990f21c480b2080008b08001bb0c92e9000e08003012bd5fc8012082cb800c608021af00260c800a01c27800440806fd7000e00816c0800059080032b07597904f21454dc001a08020630033708006028d0c0034080095f098004807a05a71800429e866c007208005930047c080040910f8000c0800f29061620800c081c6a30000a8808c08001190a2f10801e036d54000a5fc8e0001207d0dc000891ce340090459b0c00100803e2f008454800c08007cf0077c48026112778004c08008dd1d7e7080ec08025f9013c18800c11f3c00060036c800016253884002a057900000c0803095001548804e080bfe100042c80f80800557015004814a080004308000fb49ed29010e0800277006c5c8436080007f04a94081580836c350002b0800608477c005e0801f0d04a5c8806c0800c91001d108012,
  0xa1313c003c0803cdf00227480120801c09066c78804808072fd000708802a1bcf84000808009fd004f4c80303151fc007c0800e170028bc8026080043f080078b0043d10046080eeab0001a48020111dc400de1051b801a21421dc04b2075d6001e008ca1c300002080420814e0d001edc80040914ac002408019db060a2c8032230d98003a8369940006081ec31001938803004e6a800a80803fcd01e618800c0812c47000120801e70f4640050210544003a5147d0002004a890001c08005ad2aa0f8801201e054007a05e880006c080051b003b1880d620e9a4001a08006bb0059a8855e05824c01b608014d5005e60803a6eed4c000208070c7002cd880220800df3004b6c803c0815f53000144800e045e30004608000ad02a504807e0858bad0002b88018080538702bf688020080099b042248804e0d9afc0016080cbc3000ff080484c3500005a,
  0x3076800560800137023a8c81e40801acf01185c801a080629b000e608054a34a98007808018070010588010080835d005208826c01af90030407b5b8000678b6c4002a01f518002008019fd009fc880241e00e00004ab5088008003df18005e04e30c003c0800e4b001b248036080a9370001f880740800293041a1082a602299c013808000e50800313052dbd000a080028104c5c0802408003f13c0348801e0547a400c00802e390008f4806203f59800122b5074002e155a78007208024bb00309c801e0800e3b14a0d880ce08009250de70c804e08004eb121960804c849648003e22964c000c08021c7044f4480820b2710009c081a66b000108819402b8d000d0080359900429080960800277018f2480b4024edc00500800907019f64828e08000ad08000f101c8210040080071f029fa08110051b800012213c74002a08002cf0800305015bf9001cb13ab00066,
  0x80008b09df988018083df430000a8800e08404e9000214800c04d5c40012267440013204e20c0394080004308001cd063e65005008056170087348004081ccb1001ac4801408001af04651c80360a4d93f000008804e080193303677c8016166470000808317b70000a080a81368d0009a59a87c001208002590070f88012100000bc0561c801a080d43b002560810008000d3027060804436bd58000c08001190307008028038a9000080971dd3000020800c8cb798003a1fd28c00d40925dcd000014836451d82404820800773058ba080060801b4100fb8c80220800209011bb080060804e1d0181a480420802c35032f40800804fc7000ca08000e50800139011b15001e0800d4f16b120803608013f301a514801e65ea88001823f778007809802a5000018802a08001b716a574804408330c10009448024369ecc002416582c003a0801ab1119508803e9d3a9c007233d6e8000408009250250b08084,
  0x81a8d90001a08006080230901b02c8042c98830007605790c0036019ff8041c08006fb28f04080d608001b701fddc80a4021cf4007054f5ac004e08020b902d090803808011a50054e080280800ce54b9a50802008002c50082f08012034d44002438fe840090668e94004c03f3e4000e0814fe7001df0804611208c0042166b00001813e45000363303b4007a080007f02b4508072080028d014054827a0802fa506859881201152d800e408001af08007d300a17104e202f4ec000c04d29c000c172024004c0807967000f54807a080962f00b81080520829e0900044480140631e40012d444a0000a05c6ac00187dfc04000808049b50009d4803c085754002808036070016d4801a12b3b0000a0803c6502184c801412343400ae07bf580052657d14003c080625100041480ec08c1f1500006481cc0801ec1068ed48072,
  0x8003df95dc008036124ac40020083b9bd00004c800608005db040e988016026364000c08002b308002cf010fbd00061d314800180800e1d0033788012080acf90001d4802055b05c00d67f4c58003e0801f49005dd4801608013d500eeb0806c080074f03c168803c080026500dd4080bc0802795003f0880486f4618001e082dafd000604802a06c60800580825b31000168801e0ba7d400201f05c4009407380c00300800c7300f7d4863801bc4c016803406c009a08173c90003008018080013908001f7085bf1000c080fdc90057a880860860ed500014c806a080013d018a3880d20cef7c001e47ca4800442ebe50001e0800d21005764800a0800a7b0020a080180801a3f186ab08020b1eb1000180804b3b004e8080900800095228560801c08002774e9a08801219eda40060160164001208060850004e08012080061f061cec80125658a8001808115a9000648804e080009502c9ac8116,
  0x9d33800a2081a6c9001b6c80120cef7000360800a49013f1480061c91b800a208010e755f35c80140800e9b425644800a08000258a14e88002080092500247480100800fe9012b64801a26c2a0001c2a9bb8003208016e50015948016080042d0041888102058434010a077f800046a63a6405523509d000ea65dd8c002687d190017e084753d0001448008080015d1a39ec8006080bc410001d8807817f3a8005a080074f047ca480240800f53009c1c802803c3cc001a0800577019e88805208002e7011a248038186914000649c1c8003a1e48fc004e080009d019a288020069e48001c035700000e2bf504005e08012b53bcef88036083078500026480800805c4d0002bc81b02860e405ca01a168012c080083f10e290801c0818d3d000978805c139b80001008000ef080046302e4a1000e041ccc000408007c3026f9480180306fc0006,
  0x80045d01fcac800403f15c004e0800089062c408084a97688002608014990151fc801605acc0001402198800546380b000460975fc00180801ca500156c812c080c7190004a4842608016d301be10801a1230a4003053d76400d60800161190ad08062077ca40064b7cf3c006210b40000f02d536000ae0801b6b005444806a21a5f0006e0619e4001008013871cf6a4801a080011b1c3040804802d170001e08000c502cef480523f52b0005a0430d4006c080010101389c800c08001070585e4801a0800377011a088030034e280048080076102c76880280810d89002b98800808005fb0c8a8880a00800a570085f886b4084456f00018080380800fad001a9080040865759000048801a1e042400660807b4f00038880940800a97001860803218eaac000a080004708000c52fd7f90066047c4c001a08007731ffd788016038a54000208027770938f88010,
  0x281f40018080524500d2248042080014b19f8c080b60800bb70931cc804e529a6800528d72840002059d10000602f51c000474a6cc00868a30d000fc0800b8d50e718802a887cbc004c080580d026d3c80508d98cc014e10fad000d208073210002dc8008080035b01c1ec80f408021b307fcbc8012192b10007e040f2c01c40809d5b00044c838e0a72b0003e35ce7c002e0800e5d019788803e1893a4001c14d1d4000c02556c000211a11800520800ae717d4ec802608005030053c880ba080819b000d24809602be68004808086b3000898805e0802f750089c48090080458f014d3c800c080262900189c801208b5235000090800e080095f0020a4800a024420006e0c412c015c080080f01b134805a080215b0aef88805e2a681c01167fb5b0004808040910147e081665ee1d400de09505d70000188014d6db900006,
  0x80004707b96c818601cf20008c08044a1001ce8807287699401020800ac10f66208052b5bedc0224080b01500c67c81de0219a8001408002652b511080640800047080004f06baa900a80bfaa8000e0e993c00480800db70d3564801807310c00640808fef000ad4800e0800419404e788070080009708001612c6d79001808000e502de28803e57583c003a0800c41807b588002083a819000064807c0801a05003f6c82d608000e30101d0802c12ac8801020839d5b00007c802a1807a0004201b79c00f4080159100345c8152080038f00547080dc45a698007a0b8532b0000048024047324004602553000fc08005a701a898800c788880001e79c2e4001e14b5780072617f340096631b4800020800d3d3176448072080091d2185d0807e08000e3067ffc8036a73e48004602fa84003208028f7009ea880540d483002e0082a12b0006f0815808002a5013ae08016,
  0x80e4cd0006c0801207329c004208caac9000018800c0800fe9011580802078b740002a18ddbc0004165d5c005c6615ac00a22d0638008a95acf4005e3614e8009c289920016a13e49c028608016eb047100804810002f900e010802ab92f8c0008083fc070002e4806408002c500882c80120551a0002408005175b5558802c08a08000ae01c33400120806ffd000500801e080033d079e1480ae08028db094e288166081281100018c800806d9ac017e080cfd1000db080f001dfd00030080007f057990800217f2c4004e0800ed50043d080040dcd88002448d320002c0800151015ea8801edbb7dc004e195a9000e80801f9d013b60800ec460fc00180801327015bec803c080030501a8e4802815867c002608051f5000a0080760817e87001224814429b02c000808005170800581009e0d00040800f0703bd9c8014080079d2965848010,
  0x146720001c08003fd0117a880d8080115f010cc8805609db00900001480940801a3f000edc807808a061b0000e480921128b0000408081bb002358800c03def00018041b800050c17120004608001f713887c80500265f4008208f27b300003080180db18000505e642000520839db50000b483240801795004224806018be7400c602b1e800de08069b500da34805a1cd928000e02365c00300801c8b0227e4802408024c5031034802408000df0d9ccc8036080045504594080160800199080046302798500da080572300896080d83bced0004008026ad0018f080a4037328003408019b5006600801a08090c50001f4800c08007b509ec5480ee0800025112a8881c402aa7000120a7c740004100006566c21c80ae08010e7093f48800e080dd87001a8480e446cfe40198273e74000401e09c00a2080c55f00265882300800949254548800a0807d750001d48012080d4930044108048,
  0x8500c90000cc81649bb34c013808fe95d00001c80c40806a2b00858c802c1ac47c001208034c9061b9880360801c130069ac80420872f610001188198080028708002dd0150f90280080a83b00c6a8802aa320b400140802047027fec80460809c9d0002d0801e08085cd002364805cacfbdc001e0af420003a08024df04095c802a145518002608000c50f1234812a080b76d00616880180483a8002002cba8003a08012b3005634809208003df0760d08316134f64002404abbc009c287f1c000c08004450b4ef4805c080080f0401a4816216669002b208001b711f834802a05c5a8005408016331b63d0801e2190040010082f3a70000b4802c0f2b54003c08720af00016480400810fb50011f4805c080708d003cdc80540804879000544803a08016090124b0803c4c3488000214a8b400220320d0000cd15b78001e08002090308f4804a08045f50195f8801e08044230005e48006,
  0x31fb5400263f9ee0009a0872127000084818e080014b06ad308070381ed0008a0800115169ee480b00645ac00160813d050000f0802c1cfbb80004084bd000480677a00014726488000c0804ac50003e080580801c8115f090815e20c2cc0012080036d00fe50802202253c00240827cb500032480f2080002b4c342086d60800af12ab37c809e02714800100d0f080036083ac5700020480361632c000080800683289e70800a6f354c00140d04e4000c08000fb19db54800a08015b50c3f18801408000e908001c9156ca1004c02da98004808003c701f42880540b8890001a080d8fb001054801c0801ab90024fc8014080032b00a24c801052c3d4001a08174e500048880340800ceb011a0080060baffc007408008830072a4800a0803c35001218809e3c3d6c001627f5700042080024b08a804808408009c700702c8074038e2400dc08000590e8d7c80d8,
  0x26c800028e08020c310a4c48174560b1c0004312e9400060822e17000bb880120806a690008c4802408010c10058ec804208af4800f201ba340280080685900737480263baf3800160802ee70117e4801e082cd3b0003608060080179f04cf20800c0506b8002a18000117795748002080085d002290800408002830c03a8802a01bbac00184a7b04001a080085f011f30801208005a737b6ac802e08027c5017130815026223000141683e800306cd0a800240800e5900478080b80800095358a70811403316801ee4711c402080800907003204809608003ad0860d08006081689d00027c80b00800199242e1c8028160ddc003e05a9680150080005308001c90349d9002a269f6c0070109c5c00e40800191030f0c80864f64f000120808e1f00e26c8042085324f000038800c08000c1035cf0802a080835d00c284803008034bb01a6e48022080134f00292881220606c40184,
  0x816a750003208028080028d0f4fb080a40805c7d004288815408006b93b09a080ba080068310e65480500800e270ae04c81260841eb10001008342040954025241e28800300801567082a788016680b5c003208b0480016080285b0220a4804a1ce5d80082081f8c50002dc8018080169f00627c8032212590007023e9b00018080006d562680800c080025901e9d8802608128bf000214804c06db6c008a080a0ab007050800608000d30776f4807425ec0400a8082bf0d00028481540fb4fc01140802ba901d97c809612a1d003126bc094002c9b818c004c01f2b4000608013bb00195080140f8a98002a0748dc0034080245f00cb1c80123f7bd8001408083ed00b960804e5f03d4000c08032f900383c801208010b1004ad88090080132701f1d8803c418d30004c4972f8024201ff0c00be429fa800860802c2f02c714803003f23c0036,
  0x3c33c00012081181f00015c8020080fc9700295c80240800c410056cc80460808209000708805008063410035988030dcf1a80018080011500e378807e0801471001ce4807801cb5c005a1d688800345e9a700014080cabb001c48801e080062b01b56c8018080035500a114807e08004ff08e1c080dc24b5080084538980002a08044fb01a2a480140804297006cc481ea0807051014f108248021e20043c11b0f800060800035046cd4c0020802f0b0585e88004080137b0194d080c8080035b08003df006c8100120800fa7004b4c80160b4cf000060684fc000c080332504b81c801a081cf5b000188806608f58400300800dd500136c807e5ce2b0025c38a37800d80869977000108800e0560bc000c94e47c0058bb2bf400380800d0301718c8036033bc8008808047e10098e8803c080010f0cab008006091dac00140802a250022c4803a0800a99029868800c0801cb51a3c408050,
  0xe42f0003609a66c003a3457500066080380505dbf482c409a0c6300002485520b59f8002c080404500040080463221dc00a428348400060da320003cc1589800048771a000c6dc7cc4003617c9580044083264d000560800608000c101e7c4800a0800c6d0111008002080067948dc6c801e08010af064b40800a08041ab007b0c80260d32a000181bccb0009452744800b60825ebf000a9c80606a2a4c00a208001e700db88805a1b4324003a080443f02d5d0802a0816a330001a4802c08016cf2089fc803a080359b001a1080066242f4007e2afb880032165a54010c03a80c015e0abc1000302578d000a004155004380809017000f00800c082aa3d000828804e08030b905a1a4808437658400060860c050000488104107450005208030ef00b34c80504e27bc0048033974006008009fd0020d4802e,
  0x2367c003085011c001847a87c002008032d1047d04805409cf44005e08000650822f080260800175080049300b02d004608018c10214f880f0080504701dda882240800b89023cb0800608024df0e5f34801208018a7000b8081743bb79800300808d85005818804809c501d00000880040879aa700006080cc080127300b95881820879bb50000a482409944e4007e2f6e580016080a5d9000f6c8044145d0c00b8080030101376480300804a5d0034148078080002b08007e10576cd0012081efdf001950802c026558000a080b65900165c806201c3c0005808038d700285080301b78f002cc023ff800880a8b8800321a40dc001c229e240002080685d002968804603e6ac002608078d9001670802e08004a36cdc8c803216fdb000040626e8001a0252940018080010f01d7dc8016529068003c08203cf0003c080900374a0000606eb2c0014080007f03c244801e,
  0x31d7c003808006b9426c4c80040800a3106ef7c8014c8627c00f4d4db34005c08130450000dc8028080510b00ae9c800e04b3a000220c429c00140800a3d19fae480280800a6300843c80060b6da800f604d01c00f208005990229b8804c080062300d1d081d008007eb003770815008006478b89d0827ab81bd401348f0bc4009602384800b4080150b12a700802206995400320c76a8000409cc300074aa44b8003a0481ec0008a87c9400520afbc0001224af2c001e0800049053ca0804812b07000300802b1309e070802c0807f5b008a0880223e217c001408027550005bc801608007db007800806c1bf798001a02887c003a080a397000180832621a4cc025e08001cf8947b880880805b01009fd880b6080098f021f94807002e71c001e0803b23015f6080300a5a800038080049d34cf90800a08006f1275fac800c,
  0x807e2b00b480801c124698002623d1fc003c09977c000608036e3030418806c08055d901366081b00800bf50034c0812c0da6080186080091d01d864821008001510dc274806408012b92f30ac80128cae1000a20a3f140048080276b03a9d48056080422f0018108018d771a000a008002ef009120804208016af015dec800c117ce40048044ba40006082fe610000788008083d9df0000b8808408018490a10908028083baa90003c080121c6c8c007e080062b08006bb002821003603f4d400960800a7f00bef88090080044f00a3f8811608d8dc7000014803c100009528dc3c80ae081badb0000f8804016efa800060800cb5198dec8036b34d50003c035da80072080551b00795c80600802b9700a3bc803808029ed00163480060804a41000898859a0805029006884803a081563d001650802a63c9840030081fb7f0000e4800c0a9af4000e08571d50001488070080091d00b388805a0804ac501f7348054,
  0x8031db00e994813836c5f4000e48bd200036083dda500038c8042118150002e0812f4002c90740c004e323320000a08007791dde6480065e2600002c08007e128c948801e2641f4007608000df026e80803e32ab740042080001d0f6880802a2f6c140070146f4c00740819be90003ec8006083b7790000b8803a08041bf017db48038080d549000e2c80cc080dbb9002d44805204b6a8019802c1a8044a06a914003e02607800840800251021b9080180800c3100afc0806a561534010257a248000608002ab00b2a4801a0800bcf001ac8803c080033b9ccd108018d99f000064050e68006808ac745000098801e1f4cd400060547a0008e0841f530004ec8050278774005e0804a3900037880d8080158f043b4881560cdecc00380807b9b008d148042055148001008009f50019c8802c08000f161f960800a49602c0026,
  0x367d8400e80a10f400c006a47c00de080112d063ca88288082a455000558823c700ff0002e0826dcb000a14803208006fd00857080340845967000048804e08001af300714802c2caecc00940802f570006e4804208001f300a4288002080224b00107c801c04542c000e109a30008a0807d3900157c800a08001fd035958816a0203e400960807b770005088034080038f00e0a0800803d2d0003a06c00c010442b9a4016808011f501eadc82d408022ed000f9c8036080c56b0001b081b00802507008f70802608011ab006f34802a082508d00019080540b2076d000008800676c21c001c04ac4c0098080019908001df012afd00120aab700028080010704356080d8656f100008080ecf5000160800a0800517024864802a427fc8002c080c623009d60804008016a92d9c60803808082bd0010f08046080065330ff9c812e0b4c58020208002230a7b14846e08045bb000498801a28ed4c0004,
  0x80366d00129c801e083027b000240800608393d90003fc8096080096b16ac8880d20800233be5ec480b6080333500be88824c028be002e808057610004f080040808243001038803608024fb0d74b4815e0800d817762a080420802a8b09afdc802e292c80001e0804e0b005124804a0937df5000010800601f5bc0004080164f14582480980800445009efc8096080840005e0800a9303b9f4806c08003a10057248026030b60003a2cbf7400240839cc10004a4808c08068090040e4801002fe2c002a08050b701f2188300080403f015d3881e2188e4c000aabd5c00042082f4170002c4805c0800b8d00a604803a0800c1100b490807a267eec0028080037111b50c80fe085e0210000b0800408967250000188042080afcf00072c814608003f50d91988034057a5000381bf860002e0802581003e6480080d27c4004c0a83bf700000c81dc0810d6300022480ba08000df9b4d30804876b32000580805c390002d08026,
  0x8008c300372c83da288f20003031e040008e0806c6700378c80483f5d84000c51c8dc004a01a138010052c2d8000e0801bd90054f48018092ec7500002c801c084c2eb00012c80620802e070ae7608016467ea400080800b6f37a4948016080079d908d7880080cd9480034047f40001e2800003bff7acc05c0803ae100059c808208016c3010a28800208088f3000c74804e08041110022288084080095f002c2081ae5aae840090080119b122b74802a08039dd00e790805408398470002888092080083f8764b48018177b7400f625a73800840802273010160851c0800b5116fe68801c32cf10006608183250002948008080a3790004e4803c081172f001cc48052080090500331880200820c1b0000f8801008001b700ea1880480802ec10273a88030081b58006817b318011a082091b000344800a082f8a90001b0809608002ef56e8cc801a080019901ba30802208004a9005c4c80360800c251386008042,
  0x8000350798f0806208006ad1e4fc4800a0800257080025f0067990104080050311e270800c02c0f8001e0800e1d222d04805242b5c800802205f8000c0452c0003635f65c00642ac8f4006808fb0e700004480300800a4920d10483220800065129bb883b640beb40060159cec0006044fe0005e232704000c71d054001e080298f079ef0800808007e10f27408040befd40004808002bd00ad10801e080002508005ad0b5dad010802c3f4004208004690266a0809c07f5a800540802159018f008012233784000c080049d65e494802601c56800120800a7b33854c8124c1e66c000c02255400060888cab00007880260808a85011b64800608002ef0070f0807e02491400540806d0f01019c804609afe000386a60d0002808131e7003de0801e0802bf302853c80684eba8c0064080035f0fad4c80c8080073789d7648006d810d0005403249802da,
  0x81810d0001408022041cdc001211f2c8000205d184002408014d5001f5480400772ec000e0803bcb005bf080a20819a2700008c812c08005771b1624827408007bb011b14817602db8000fc04fe2800460802db3024b048018080015d01a9f4807e01d910000e5a87ec005401a24c002e064290001801a88000c8075a90004808066b50057e08046080b705002dcc8026556c180064092ac0001e086832f0001ec80a8081a9a70000b4808008003cb0273ac8024296c1400a00b541c001e01fd700122617dd400f00801cb70056b480220a765800e00802441075fc8801202dc4400d613ae68035c08001fd01814081de08004fd00b1b4806e1726880006dda134004608016af07c590801808e020000801a0900046bd48cc004ed1cd7800d408037f3002a808094b212f8003c0384600018,
  0x800c9d0301b08026826a8c000403839400c6b6193000e0082e877000590838e08001f3cf648c81dc080221b000d84800a121c6800360800ae5043794803c56409c001a25be30006c08032f9021538801808029d7005e5880ba71011400ba0810d230001c081840802149010d5880067409ac00240810aff00015c803095274c006e67bce800960b8e727000004803a080c2110017e8806e08aebc00fc080010f4bb09c809c5223ec0226080007108001f3026df102a804a320002409ef68f000008801c0800827010b6080503b2340003a08001250148d480200f1aec0012061fa800160800233057c84802a0887b8000659211c00e41cfe84000608005d1394b788060082f0b900061880142ba7a00004020718001e0800aa90015b48012dccc98007808000a308000df043cc9008c21ebf0003a0e1a8c019808140350004d4817c08004e1246854802a,
  0x85607100015c805c0583040046080001f44aed08008080122b003e20800c09a678001e080014b08002090341fd001208019a30133888034080003b0fff00800c080031300c708800604ed8c002c08004a300b51c80b2830d6000020809521000dcc806a080015b080017f1277b9002c6801d00028a27f2000120807c1900c2c481ec0800edb1c524c821208002b3193880800a239a6c0008048ea4004e08024dd04ea4080360807d3f0006ec8016aeb9e800308a0498003e08011a7000cdc8042140cf80036080187d173434801250b4d802a008037df036ce882160d9f3c00180801655132f4480a6080244d000f90802a0814e43000a8c802004a11c00660362300004082a3dd0005b8803c08002396d2870805432ca480062080179f000c9480760800b8900b028802408025270630308044069278003a0801ead000b7c80480e8bb4001219abe00068080511702375080d2093f435000034802e,
  0x1a1774002a0802813003a80800808848c9000050807808025e101bf80801e080032902deec80e81ecf24005a0552c0003c0803ad500514880064e732c00b40802b1300e8a4803c0db444000e080a59700194080240800de50069f8809c020ec0002208033b9005cf481400c77215000004816e0800f956084a080fa08e946d00006c80d80800f1701755c81b208018e51c1bd882380811b130003d880b41f1340006e3e7cdc00b201d10000b60fa3b4001002ef8c001e028128001a08044450024148060689f5c002208001d30e34008012080102b0020c480260241d00090080849100b650801c08006df0210188062092c5c005a08003cb020bc0801e08054f700350c80720628a0000a0800d2144bcec8092083cd370002f8808e161454025a0c279800a0952a280024080892d000870805c8b11c800d2080085d01af0c82fe0804b85001f08819e083311b0008c48024,
  0x31e180044087bbf90000d0806a10000255a9fcc800e0812bbd0011208322087a2eb00017480321a2b580010080db23000618801e084954002608006850057708034534558007806db78011608009f71308ac804605c4000014046af80022052f5c009e267b68002808030cb00070880860840e5b0002ec83c60800151028870807008036110205b08014202558002e14d414000e080864d00179080340800bf50bad98801a0800dbd0ec324806408301e100099c8044d7947c00640800aed003e4c83207c391c000a400d28007e0a3d1c001e048e7000e65d0b8c003008104bd0010e4802e08094a500a608801a230c740012080224f016630800a082804500009c8020111c74004002610c00ae0806caf00282080024d377c041403106c01420802a5f000c30800c0817e250005888006b4fffc001a0805ddd00fd88803c0800b99490e2080a6,
  0x8010c90011cc80460805efd0027008078343bf0002408005e700e8c8803202b63c000601bf68003a08056d5000594802608000ad08dab88066201cbc00823e78e803e0d240e801bc0816eaf0000d080b43a26e80004083be0002a06009c000608000430f30c080e608012290042a4805408091c10003dc80101bf60c003608003f550fac081440803707006af8800e0800329031b448066534a9000420e8ef400460800167080040701f2c1000c08023951003f8801e112d34000c035c4c0008029ee4000c75f64c000a085210f0000a880060fabcc004a06a178018c08032d10087a083f02a70000042083022700004c8010081ec7f00056480300809f8f00018c8054080008302787c800c6dea74003c08008bd57f32480120248a00042088313b0000e4809812befc000a080227f0037c8800e080696b00605c81180e966400540801d9f0144848006,
  0x800301011e308016080066500e01c80500806f9d01b6a4804e3e856800060a8a24003407dd840032708730005a0857e990002e4805a080a1ed00066880047e57600018080043f02e29080b0061090011e099f8400b4088f71f00003c8162155898003c09145b9000030802c080a0bd000b488024080b855000310801024a3b0008c080146f003818800c0556c0001cb0d768023c3701b0030a05940c0044d39a840046080631d01e9488014028f4000042be79800840820cff000210800e0800493007fc4800a08003ad184500804a05e75c004268c54800424c301c001c0c6c0c001a080128f00533880100803f590020e88038092f5f9000028807c080142f044cd08176080398b00754c80ae080a6c90009588066080015b080041b01351d0060080004f02d49c805a0801a511f2ef880a00d3ab800c6080038f0040a48138080050901b24c807208051a7005268809e,
  0x4601c0052080157d0026408006040efc006e08003e5017f488096080038b911c8480400801391009abc804208000a7080021d1cebe9000c0804255009c30801a081cb49000c048022080045500727880080804ea100ec68802826e788006c0b5aa0002a0800d2b00173480a408c102700004c80280801cf3086c1c801e0a0818003608083cb001c8c80c0081c73900012c8072067d580128a3d60800340801d1b001a1081ce08008dd00b5d480c61c8cd800f005ac48001424760000a20855805000134804601afd0038a607f5c005a08003d1080051100a939002608001af83d89c8004080245f0c9f2480801c1f740030082359700007c807e698cd8000608b9fb100001480400801c45026b14803c080010f080017b00e365002c7988a40066d5b65000b40b3218000c0801b7f00373080120803b21006a5480ac09d8e400262f0968006c08005270864b0803408007cd3e7fd880440d88800018,
  0x874f98005608001c9011714800408003f1016a6480aa0800727007b108046318fcc002a080122b35ecb0811a0396cc00624b4c18006c0800bfb00434080607ce80001de0809883000fcc827e429c58018008247f10000888018080570701c46880ac0800af300474080a80868bcf00003080cc08072430024d8809c08309c5000060803c080023b163728800c0802b270048308002081a96b000184801e04e9b000be08b16a900002480082064bc001205ff60003c076f5800041a77e0001a08021af038fbc80fa05f718002c081737100022080d0065b8001161892a4061e0528580042080028d080031d01a2850016165c78000640407c002a08005150800655002c8900260916e3d00004c807201d348007608037d5000a1480140800209012994801c08001fd0711fc8020081bb2d00170c8004080e2cd00563480920803ebf0060e080041686d800540824f3d000090806008041ab00d9508026,
  0x80045500bd30803c082789b0005e880380800907064f78801c0800509da91308096080006103042c800e08006830038c88016054744001e7473c0001a01ac8400d008cf1c02f40916d4018c0801a0508b7f481da08010c1001bd8804208000b308002b3081b65003e5539b8000c0882e000360c883c00049d69a400063127e0003ca36ed800241f2120009008023450024c080745050e800420800ad90017848030082740d00095c8118080026906dcd4804a08012df0015d0802a081f4990001b4800a08006fd14077880320808261001f648018308fbc000605f608008a0800be9591c748048080153d002d4c804e0e41580066089104300001c823a11646803d048f7380084080033d00468080080dee90001203ab14002ad9a198001608009855f205c809803a77400360844dcb00007080060fc7dc00540800223080067f00c89d004c05cdfc0036,
  0x8003711b5844803878175c0004dc1a240096080d44b0049f880540802b4b000e40803606648c03ae0800a93025098801820d588004aad600c003066f47c00662fcc7800960a0c54000602a0500054056548001c080064100c9908014057788002222f4dc0012068820001404b3280006144e2c00f6080092578fac0805e16311c0042071d0001401faf80001e08b9ebd00002c809c08219f100008c802a08005b387579881d20800b1b005a6c826408023330a5ce480120806cfd00079880245a7f200078081002b00147081940819a0b001198801608006653a24ec801e0803551002760808c080169f003c28801e08027d1000ba4800c021f440060253a0c0052080001d080002509c9f101882ced8000ba0800a490020ec80660802e2d009c40813e09182f500001c800601d63800420800e4b15c0348018115b1c00720d6de00088,
  0x80115f0192f0800608009a32d600c80a20800a630475e0806235de5400520807beb017778837a0435bc001c028a1c00200870a8300015480163080a000f0080165516dac080980a0cd1d00001081840800029083b38c05632e3b400043be26c002a0800593874e00801a080068320b3f4803a01d238006008018770700c8802c08004b118e240800c08000490f273880284316880008080111500c298800a0801cb518f354805a080082903e700801e080543700621c8050080085d0ddd0482a0081444f0011e4812608425bf0001a88288033878000c09d9d2b000010802201a5d4000c4bd49400181e3e7c0060080004f08001d3188185002a080064d1d757080488c8740006088e78000e4036828000605f4e40012029b980078080064909a908801a01a0fc00360822d0f000a48800a08034ff01fb3c80500802a2500389c806a080078b1d427080720803d910004bc805608005e73ee3a0806a,
  0x968124002a0809715000db08024033f78004a4a4cc4002801dc64001e08007f7142cf8804493eea000940836283000198803e10601c00d218a9e800d09823c8003696e034005a029ad800601effd80056939a9c02f204eb28006624066c00360800cfb0057908018080003b03f7e082ca08000ad0217d481aa2452c8003c082d4001640287c80012198794001623c208001406b90000308c7fa0000608007c306fe74800cbc7604000c080067f0118c480d002e82400020800527008a40809c08005f30425388016427c14001402d3d4004e67a5a8007ec0daec014a080013301cc48806a188f9400800807121002c1480ea0801ea109c1a0803c0864a0b000268806c0800bc3454930806459e728002a0802069000cfc801201c890004835364000b6080026501716480b2,
  0x8031a9053b6480246fced4000ac1294800ea0c1134001ab69e900012080a76b0007548042d7d968001e08006b900c914805a08003fb06eb88829e04bfcc018208086ef010a9884600802b990032e8807e08012470017348008083b66500004c8036365c8000880e3c70000602d7d4001808007ed02784c80c0084d28500012c80800803d79068054801005f61c001a026b600004026dd8001a080131903c53c80180d5eb4002e080037329e668800c02b08000200e9440008a56dc44003c4b3c94000a080013710d8e080de1abc44003c080092f03846c835008034190049e483300888e0d00001c8018246334003a080006d0d987880086010b800420f6cec00108245ec00980805c7d0042dc80b208000f1d1da80809e09091401a447decc0018080096b0138c4800c242ccc0054bcd49c000a08203090012a8802a,
  0x82ccbf000960812608002c50213b480e6080eb3f0003088040acec1800500813a17000818800a08110d7000324801e080109d3350e880380800dbd0035688022088a51d000144805c133abc0022084e461000048801808014a10cb7a8800208041110260fc807228e53000360801a1101413480360809881002728808abfbc4c0040030234052408052c9020bac8130081a02f001a4c806c066d74009c080003b4561bc800e08563ef00007080480817d4d0005c080120800d810c0c5c804c0801945002c7c802c080038f0496cc80961a258000420cd24c003408011e7002db4801e0801e4d001428802a4e7ca40038101464016e080624b00cc5880183333c8000c96893000580800a490324c0803e081dacb00053c8034c9374401ca08261e30004d881429ead5c00a208002f50055808114080005308001253070c901e0080930b002b9880780806dc3000bb8800e04837c000a1c17d8003808008e1001928808a,
  0x80930101037480360800137080013d079ec10072085fe6900023480200a77c4005202d3d8001a080962f00025c807c4eddac00260803f3d0217008004443d780054081598f000ab0802a087bae700003c805a080074b00caf8801803ec2800120800b650527ac801a0854a2b0001c0805205c01c000243f8e8006c0611c0001c079a280024029dc00072080026b14f0ac801a0802273000958806a284e5c0014080017fa41c44808e08002390cae3081e819a8c001a4080335f05313880c00fa358000c08001a58f2d60801e080078b0052cc805e08004b107a088814608025f708100482520800649224518800408048590334b080780827a870009c08026080f0010019b4807ca6c974001e080094f0231c0800605c724000c2ea58c0008080266f03479c8048073f54002e4ae6e0000618371400420adbb0007808006110027608066096aa4000c08011a10011f4816e,
  0x80033b0140b48012080118d4a0e78808408484190001908012080e98f00697c8004080005902afcc801208000c10800101216061003e0800f4f061354804c080302901eabc8002080e3e1000e3880180800a811b4d6880cc08033f100238080063ec914001c092f1a300000c80240800ad902331c8032756d3000be08005b305d63c863818bce400640802b4f02367c8026082dc11000070804808001c107df00803c03fcc8002a17f75c004608004a301561880300a471800123af644004a08029d5001e10800a0a5033f00000c80780800fa72a50dc802008e067100001c8006422fc000220804e1d0153cc80060810bb3000c308026080001f0a7e9480520801b7f001e0080d408001a578a0b8804c08254e90000c0803e03369400125da1e0002a06b4f40082083fb8004a0800ef9581d0482d00827329000194843847878c004c1d22fc00180819a4d0004a48042080003d08003f103c439000e080169f003ff48042082556d0008488046,
  0xdf4d800ac0801ba7000840801a14882c00280800167022f7480541e753c001e054fa8002410000132483d0804a63062c0018085acd900007c82fa44946800540800a7b0054d082ac08005ab79adc8802a0800a3100c79c80f4ba948c005402796c000c21215400da08052610004588004080018506192080202e08e00088080061f00cd50803c1adc180054c09b1000242042e800140800035080014b100f4100400f3cc0003c5f7858008a08000c5080015b1c9c450020080091d006b9c801c08034910009b4800c29664c00060856cbf00016880c00864d80122080121f00434c802a08033a108c30080180804faf018a7080280e868000240800af1007bd88054032fd0002c080326b002b78804e080875900238c80960af19002da1c88c4037e0813dcf00114080ba0800bc30084e480200226e400307c75cc01120806c31000fd88018082ed3b0005e8803e,
  0x88e7f800306bd768007e080cd9300267c80321bb588005808011e70b1798809818fcf800e208001fd00819c81341a45240070080006174285481f40800d2b4c705c80cab17230009608004070503c4834a08002d73292f08006671bb400048c70b40024124b0c0002020a50001608897a9000054802c082c93300037c80361e39a0003c0800f4309b1c8808808002696da478800c21cf00005a25a97c0054236c040018083635b00063c800c0800425048f6c800e165ac0001008002e300762080a418ab68002401f6d00072080010101d774820e08021490020d0804408004c708e768816e08202c300091480ee08007bb0fa47082ba043c24005208015670e1c4880560ba09e1000004808208016f70019688072080028701293c8038081ee09000074805408016b50304348010080b58d000bdc800623aae0001e709ac4007409afa2b00001481900800a7fba6b348002,
  0xa617400880969540026185fe0004603b16c00980802ed3006e44800a080027703c6f080240800125b760d880a40801e070ec3c08012bbd82400c008004cf01145c80045332ec00920801cf3012950813c08001afcf1db880020b851c001c115b84002a08089950001c880980801147029d288072639ae4004808c6dcf00001480940a26c6100000c802404341c00260801bf7006728802e080017f0178148066668be0007842f270003608003713f927c8042080079f056b8080a20d608c0024096f540068084013b00038c807e1032e80028826758016403a0f0019092c49001800433b000ea02667c00f2032dc8001008004190112388080141f5800480803bc302b1d88082089baa100003c80080d7dbc000696744800962ec25c0060080023900e63c821008006fb00286c80be052fe0002c08068c5004d988058,
  0x800a75024ff0802c0801d7d005f38806a08033f1029afc81500c61ec0080072134001008000df08d864800604b258003c080081531fb00815808028bb003730806008000530800065061f31024c328fd8017416e770013838b520001c2142d8001808003478c125880784380d8001a080041b030a0c801608019db0097f8804808009890ea6188032080544900065c8120d73564001cbb0cec003e08000ad0800251014c01004608003359a5bac80e6aedf880058080dc3f0017e8802a0524dc00486a4f34000e08193970009988016341a8400785bf824002a080244d00139880120823053000fb48030080003d080078b0407c500ec08013f300816480b20561d8018c0803cd10003f0801a08082cf0106cc80c408003b93050348048029fac01020800fa700b5e0819e080024100786c801a0804efb005870803602d82c006ca7567c006c08f8371000014831001af3400e0080051b46f234803c,
  0x801537004704803c07713c00320800a67115f30803c080375d002af8800a03d37400f006050400fe08355d30000b88484049980007808023a7065e5080680800dc700b240803002c020000608f8fff000034801e01c8c80022022944002a121f8000320824613000c648006084406300019080340800827155f288042508d9400320389c00022844b3c0066080011b0346b0804227a95c001e0802e9700177080300e28300092026fe400ba080127d011fa8811a08a009300007484a408106c9002e7c80040d6974008645794800160800593344c34805428e21c0012080041900a89080ba0ad8ec003e080006d0525808040281d0000300f5b20004208046d301c74c81461e80b0004015bbb00002040a740012082c61b000068801808030cb000c38801c100000d182b8080443068d80046080933b00c92480360741000048,
  0x69426c008008758170000dc809a6b8a4000b008022670271a0804801f910003a701a84001e080de770001e080d2307adc04560801b65003ed08066377a3c0002080137b02d0808040080282100510080140805a5b007e98810612465c01b6080002b08000c7275ee1001808000e527cf30801e0474e40002158f3000247312e8001602cb4400320b2f78003008003b3021778800c1692a000240fef18002408020ed0e93f080180800833026720806608be6c300006482b60800ef90154088266080096b001c64801e01ed60001e02c974002e0800259080026b027259000802b238004c08025cf09e5e080c0072060002c0819f6d001318802408118a900014080120810d930035ec80a0875bbc000c0804b5900d584805c080577700e534803008bbc7f00006480960809f05005780815c08023ad002458802855558800f6080064900437480260541c0001c0323e8001e,
  0x80028704504c816808006c5004c04800a080040917d630801e4a32ec002a080a64b006fc0806608004cf04e75c80260800cb309da38801c6803d0003208002c51683d4802a08005cfa02b7880280c4d280030080357b00322880300800a670e4cd8800e0a3054001e09b739f00001080fa13548c001208004d500ff788012103d34000e08040450081e8803c1d2600001014aba000203defa0007802b570005eb39b5c00ae04087803b6080c51b0068e4800465ff64011aabca50007404350800640666c0011a04ff5c021002eaf400da0807907019cd8804208575b1000134800608d0933000028803604c42c004e056a2000120803bad0017fc800408009f700bbec802408017632505e4801e080249b0618f0803c0800b5d85e198803c0803379061800807a080312104aaf4800a08011ef0445c8805c05a2c0005401a75800d606e79c003c,
  0xf0cfc00f6080321d00801080ce1e392c00061c0b8800120854685000034805455aee4004e9959800064080006103eaa88080c5d45801f8080c22100018881920b7604002e08004b100f6188014385d600028046410002c0301a8000408563b1000090801808000890471c0805008005b3026360804e080281f004c5480a008024f501efb4804a0a38100004080008b0800095905a7901380800fe907b408806608003970041048002346d3800820847be70004bc839c03bf7c00b6080489b01a540809008007cf8c02a0801c080521f00184880aa3d55ec004601efd8006008006a11e8f2880600834c31000228801e852894006808028c10043fc803c11b2bc0022080014b15e3408128080015b02ae508016d0aa840008080c93d00023c80360805701001d688010080296f01da48800e01dd740106080ce99003780801a754d74003c0699ec02a60804a8f0182c883ea,
  0x3e5e200028080c0d3005070812e0d3f1c01120800ce30669f081dc081174f00050883f0086a28500018880100802c9f0007c88086080aa35007394803c0a2784000a26fa0000061088f4000c08120950001a4800c06f6840062019f00001608001e707b32481220805491015eb080480805bc901be0080420810843003a8480822ffb9800180801091018918801a0802429006dc48028080618b0061bc802652bc68000408005a70637b080560802ba900c794804693f31800980802225000f28801602760c0032080e4170003588076080880300bd24820066e95c0124080559700a47c81e60886e870000788044431a10002204f50c002a0800599004d288018080032b01657880603295f8001806cd08000e08016130011d4802a08287570002d8805a0836f850001c48082a15a10004a08019a90180ac80c01c89dc0090080007f08006f10221e5022002514c001a156d880076,
  0x8006551bc6a880b008917fb000128803c08009ef522a0080a00a7f40008a081d06b0000fc805a0800133073a58808c080b8390007a0804e080016f080017f0f922d003c085a0c004603c3c00018039810006c08b0bc90000188012080085f0056f4803c088cee10000b480720800fa3084528800e05854c00ba7ca4b800643bc2e0003008001b10800239062d01002a080118309776480240813a03003a5c8098083894006a08003e5080074b006961008606a4bc05f8081aec10015548018082e54002c0800f5300149c8022080b201004008801e3408fc003208004c106965880065c8a5c00a608f3023000060803801eaf000b20801da5009d2c800e152fb0006c080413b001a18806c030b00009aa2c7ec002a554028000624345c003e93f190000c0801d750012c8801c0316e000480f0c900014080cee30039b880420803ba70017fc8036080010d03a238804005c388002c,
  0x340b780048083a7b70001388032080a58500962c803002f5f4013c080015d00a314806e080e7890002b0813808069b3016940815436f0d8000c07a280001e0800bfb0e0ba4801408018c10026ec802e020640001a083fa3f00032c804c0801505002364801207d13000380804e8b0003e0802227f0e4000c049854001208056d5007aa080680fe8f0009c0749a800d6081681d00011483e0338c6c003c0800347021f4c8040084b3310000cc802c0827c410000c480702f54ac012c2b31f40030d6a4e4022e0800397009d08803c08000670800371030cf1004a080037701262c80240800757b9a2bc800c080024101d7c480062b73b0000c340f58008408038a700f13080941157880002035f7400b408005e709308c81ce080015d00cbe08306080189d22a30c800a0800377b47d40801a0801a050051dc802208005ab0273d880389ed4880022d1616c000610000132901188018,
  0x8003a9077e3c802808005cf032c4c803e080263f00f230802a080017f113e8480240812eb10012c480166ed7c800620818ba70024c480220cf78001a00803085000d40803c2146b8020a082a5e300008c82a60e29d800040647a000020385ac001e080010f08001910d2ee1005e09aa040092080091d00c8c0801c13ee88001e375024000673f2c00072080010d01233c82ba0800dc70a1d3880220e8ca400420808ac10023a080083e0b10000a0b415c0024418ecc00180ac219f00000c803c08036bb00165c80380823ccf0001648040080db250009e4815e080281b001a2080b408048010122f883720802e1f0018c4809a0805035012420803c47b338000e0802c17000cdc80340d677c00320800f4f018b00801852c190004008001397afaf080901206f0006c08009714aa94880300836a4f0006788038080038b0ab9988022032904010a0800955002dd0827c08003b91ca5e88070,
  0x8bbefd0000788054080085302d7e0806e0801af30252a480420800c95011f8080540804bdf001d988094080658d0159308006081cc970002ac809802ff6c00a208003cb04151080c4091068002408851d700006080a4539df8007c08af600012086028700003c802c0800b5d5706a480123cc280004c022c98004a04a924006c0a5adc00520812fd7000c78801a0579ec005203390000840579780050080014b9aa18881a20811d11000fb480fc2ad74c011408000e502e7c482ac0d4244002a0801a93025ed880320c3e46f000004805a497ab0004208011e71936c48054080025f032714807601fb180020037b3800be080bd67005f4c802608006110ea4f080840801e01000aa880060801ec108e864803603eff0001808027a70039a0802e9c3abc023a238bf0005a01af6400060800d812643f0800e080357d01f1b4804e080e717005bd8802a083b59300007c8054,
  0x85cd6d000048800c0800a7f00906080625881cc002a6f9578003a0804be500f6fc8036080074f0094f8803c080131900117080b023add0002e0800af10c9954806c080011501ef0c80920802965002a98804c08976cd00006081021b60e4006e080003b080006b0cb54102be08049e50096ec840e1de1f80070080166900ed18800e30fb2c000629e360003a0805b2b006bac801e080017b010fb080121019040002080049300425880126622040016080049d005e68801e4238c400e608054d10003d0800c0ae5e990000088022057bc4002a084e8c50003c0800809f8b0002a081dd5900010480160e77b0001e1c14cc00262eb8c80004071be0002689d73c002808019ed16de14805a0800ce50188108168113e8000240801c81008f28808c08007092831e0804848b2f0022e086b5db00005c82c2087f30004404ea78007008001e783449880500800f6b519d588010,
  0x42348001e5f901c000607c2900020b91a100012081b713000ab48094036abc00062b4fe80032080694701b50c80300802cff000cc480160800a310b7d3881d008009ef004c5880e208001190800265028a350032c9ddc000c41ca778004e0f38c4001a08070bb00cfb8814e08000e503d4c483e408165050003cc809008b4887000024801a1e9230001008041930004b0805c08024cd01e87880600294f800060820e1b0002d4801e08039e5000790803c416cf800420302b4002a080b9a10025008006374df40022080022d035eb08042080094f001c8c806e0802ee70017b0808e0801f0f03f0fc81346e0a4c00280837da500009c802a4ac298007808001cd01a298807a08043eb00cc7c81d86343bc00b00929ae1000014830a080a745003c6080ce5bfd5400246c47ec002201c2a801042bad1000300800313004af0803a089544000c1af3040006,
  0x80187d1d322880281d4a68003608000c508003df016b3d005a080025f00a24881aa08001d308003d702652d010a08359004d20800e1d002a5480800b8424000a080e3800985dc428001c136a1000080800f25005d2080480800905012dd080240485d80048353ab8003408009d99077d0805a08005fb029b8c8048088a08500002480689b33bc00240805297021b848004c563340048080006b07fecc801254dc08005c0800b5d075d00805e0d2c3c00260f608800a6d5ed0c000e080009d08afd08010029b5000782a228000ce05f27c00a8080106900eb9c801c3df6bc00a2080151703bc2880622dbaf4038e048cd801e8080ded10011988220a4c028000608001d306c2ac806e04ff400004080f8650058f880a20806d930191ac800e075bd800104b9ac8000e08003c70c999480480899cc0004d03dac00360800b6f2a27488060,
  0xb7b5b0000225519400061d64800004ae6a680008a11788002204f8fc006c4ec954000608001a300d8c0803208040610018ac801608020ef0719d08002b7544c003a080106901d71880144a4430004e5536cc0018083b4b3000214800c08003731e741480060801549000aa0800a080276b000834804a0808df5000698800608164110004c4806c5ae44c0096080100304b2688090c39f28076810e748007208002d700556c806c05d6ec00040801a690e54c48060080069d010a04802c0801fb5028534800a0826c80078480708004208003cb031efc80120800f4f0038108036082646d0000e48032352ca0000a0e5794002a1124b8002492c2500098080089b02ec40800602791c004008020fb000bdc806008001074ad2ac80a20802615007350804e10e0cc003c5353ec007802310c003e52a8f00130088c8010000308014,
  0x800517114b448046082a5bd0002d080300898b0001a037aec007c0800133080015b069c25000602b75800440341b0001c4b6f18001408038d5020b7080581907a000381590d0010e893354046608001a39fa6c8803c1c953003b608004a9004cf480160802a97000fa88008080661d000e3880040800bf50040e0802c11e088000a0816bb900048c8042080245f0076b0803001dc100024080039700eb38801408161e70001608010081140100018080060800eb900efc4801208738a90001b080563feb5400940800067080012502e855001408022750009dc805235c1300012080075102cc64803808010e71355b4800a0800949008b08804208006ad0529bc80080803ec30099bc805a0827883000940809c47d068000c0800655b081f0805a0603ec008a0f5db8006008012cd00a288815418aa40055808033f1034950811a08003a9036fcc8162023868002003cfc8001e8766bc0046,
  0x8001cf93948080421051ec0012092bef900001880cec3163c00460800515bd4170811a080048108cfdc822ebf20e0007e080c9970003e480062017c800180809c7f0005e88054021cc00180080179f1f5e4080e608041090010c4803c081066d001e0480965c839000060804e53000344801808882a30000c4806408002a500c9b4801208025e1003d6880080800c89717e98801e0806a070002fc80360272f000580805f3b0012c080509c63a00054024d180006080297501043c800c0802ccb00207480a6072078003202f3a400b808017bf0017c480ec0805c89004c4c85985251d4000c024594008c383adc002abed3d8010c312ed00042080059900744c801e83ffd00038080122344f7e08064080015d08001cf0dc4b9006216a1ec004c080008908000a312cedd000e08079b100b4e08028217ad00026292ad4001e0b19b800540804021011320801207e9440030,
  0x81ca5300172c804c0b73b400300806c5b007c8c801431b32c000a08006c538a4b080023535e4007e02d410002808000c50628e083320d4ffc000a03d3c800380887cc5000038803a080b2bd00312c81740815593000e0480ba0802e7900796880842741a000060982d4002c100001d38ab9c8006453f5000ae08026ef073edc80060ad16b5000008806008149990006e8808808012b50047b88072023f34001a0801297024220802a0800fa101415c80f00ae2fc0052d5bce8000e08125d10004f48010dbbcc400500809fe50002fc80060885bb30000a080fa08007cd0025bc823c06f01c000c4a97d4006c08008230193cc800c572e0400a008003294c292480320a57e8000a0806f7d0019ec8030080094f013674802412c36c00c205c2b8003c0229d0004803cbc0018a0803379000ef48014080031d0b006c800c03316c0030080ba250029ec8046,
  0x1d2e0003c08009d92f34d8802a968e8c005a0a4ee0001a01ee2c001808014e70081d4800a0597d800140800469005980800a39021c0014060724003008009a3005ce480c00c56740058080052701799481ca2fd3a000f608001fd00edac801008147e300102c805c1e18a4001e080009508002ef08fea10064080235909d368802a0800871010e0c800e0f40780022195a2c003cb9a8f400c008015910028d4801a0c014800ca7d7d5c049a08011151ee6f0808a08198d300012480102195ac000608008e9009330804408007eb0309b8800a0800f6700a0a4801a15d4e0003a08005e701e84c8006082929700006080500800d3f02488080460822c2d0006e48014080017b1372b480422ffa88004008026830016988074080c457001420803a03abcc01d6080004f03ab408058d390500026080064d02c8848010153e64001e0836131000738806201b05c0060,
  0x800b29069b4c80360820879000e58820ac3b5bc015208614050002008024d58408002460259000420800ae71b821c8034080051b0b745c803201a02000600459a00016090391900003c803c02c9ac002a1b877800440f7c600012042ecc00820ac428006e080c72d003acc80a209f03802620812ac100369c806808008a5009bfc813c844644000e5a9a70001c084f223000048801407291000fa0803703011acc8006080766900a110821c095531b000018814c080003b08001912ca74100a0a5780000300874200006080048104602c8056043238003001a4e800720d4614004e07b8680004643b00004204e3cc00720843735000288808c080277f04958080fa0818c2300039c80ec08298cd0000648076236c2800ae08002e3051804807462ede40004080457d006d14808c0878f110000ac8150080033b19332483d6153ee8003c,
  0x80014b3c4080800661cfec0012081061f000b70803808003fb0068e0801c0f289800120800fa70c1b24808a0801b9d067ad0802c08017090e9648801e0800a1f01077480e2043f3800b0080e471000178817a03c02c0546080501b0054c8800a66d134006609c6f39000018802414bef0000e01a7f4000601aa68005a1b973401f20830d7f0000d0801609b1cc004808000df035cac803808005275bf19c800408bdf4d000024803e031160004e08a62af00002c8016080006b03e748800608013ff02286c80782faabc004a08082df001dc880040ee440006e08137c300066480520800061cc7a4080022b61540010085ac4002a242598000c103e90005c7e11080058545c580048080022d0fedd8801801e108000205ecf400904bc154006008002f502be9483520a758001080804f2d00081080320c6ea4500000480b20801849153b888042,
  0x4d7b40042080025700a5f0800c0f3b2800500800ceb01b4d881386aae580030080095f0217e8833008122110006c8829408000b5080010701fe41002e080188f00399c8054064f74003c05f4fc003c0800199b230ec800c08168e3002bd4806805498c000a080883d0003f08018080101f2278e080420802e570a9e24805a0800557005268809008e27ef00004880484a6d4800620857ee900031c804601daa80002041294000a08003a91fac70802c0800649048548801008054c5003048806c02628000e0080712100074080820811461000a44804e08191cb000d208018d1dff00050774fb000065f85d4004608023510008e880080810a4b00014880427b7c9c013208008f9a6e64082f8080004f03453080e008170ab0011b08258141ce000f60800ed50014b48040080080f00402c80420782d0007208122750011ac804e08001df030e7080b00802ab9000650801e0800c41005d44803408022250048e48036,
  0x8045ad000344806a0801a6b025068801204425c015608064db000588800e23ad640018080c02900284c806ad63068002008006ad04b89880365c3dec001e080003d0c55008030080d5ef0004a080840800d2100326880460f46a4001e08013df3a0d70806c04f068007e08bd0400321479380048cb162800c02a8fa8004e080fc43000adc800414ff04008c0863bd50000c48042080208900552887fc0507f0000e08060d90050e480780821ae50000f4805a080084100f350800a03051c000e080119b001160802a04f64c0046080010d08002f901188100060800aab0c7fec80d241ded00030ac3e300024080c93d002478801e080090503ae0c80420f0168003008025bd000d08805c165ad0001ea72f4c002a0816bf1000340801008bf20006e083ea5b0001ac8066082c93b0001b88078080392f0004d880840800e7d031f00800c080121d0d6e8880040807dbd0121208006,
  0x804eaf002cf4802608002570110a88018080011b0370588046080094300dcbc808603eba00064080044505b788801a0803367000d3c80960804771007ca88030080295d002578801e0c221c002a065c68007c0ef2b001040adeeab000008834e04af6c03ca08053fb02cc288038080a2d1003098801ca19130003e08042e300aa3c803004db640018511354000a08081df000990804e08004a9019104805a080340012225bb24001608036bb00093080600800713033930802c0800287005eb8800c0802f05002020803a080008b56b20c803c0807f3d001674807e08011052359f880540803af30051f0802405d6a80060095bf410000188008a7af980010058a58000e94e0c4003c22884401020800b0309b1408318080ecdd0021d082ec107c2800a83a22b8002a080011b08001bb08b615000e0800eb15b17f88054549050000a080038f08006f700483d005c05dc64005e08053990299b8800e,
  0x2302400240aa96c001e0a86500018080062f45e1e080280800b1574e6508038080049d009760801e078fc4001c0b1a2c005608060850280c0801608000c50800455052a9500aa099ac000700c3ba00056080c3ad0041cc8016087fea100007880260c31e690000048036b9b3d0002846ae8000c80800cb905819081cc08026ad05b3088002538214006c080285b006fec802a080268100da3880540800581005180802a0802ed3001bbc802802952c000c08006d90110f480b63e3d28032e0800c9d004494825a080021d0088b8801208018070021c480480a2d015000014807c0807a05000234803808005d5080ffc8028032eec002a8a8f58002402de4000180803cf703f330803c02833800d408018490b06f0806408006fb007ab8802c0bd890005e04be04000c757e9c0006040dd0000e02f7f4003677e8f80018080085f006a4880240803ae102f950805e,
  0x26e0bc01b008000ef08005cb00ffcd003208004c7080050b008141000aa4fd840012080acab00b1a8803e081598f0001fc80dc080045d0048fc8002082c309000070801008020ed0040b080440804205001f4880600230d8003c01f6f000a638e08c00540800b2901299c824c16818c031e0809df1000348806e0a3e94003c6097e40046081e223000078800e08048e502f414807209c983b00000880480800239009a888004080015b0c15308006080377f0275c480020374200016080775d000ef480060800359104988802613afe4002e061ec00008080017508003f1029331002405c40800242d32200006031e5c00120804a23000b50805408027af094fa88024080021d050c00808e080c59b001fa48018080a931000aa4804208002f9080094d00573100080291a001da02a0d402e00800ad90065c4814a15a728002a3609840014080023303be3480a008011a70690b480d20d0ea80324463530000e,
  0x9f2cc016c080115900e55c80a40806ac1004f0481189d962c005c08007d30776b4805a0845cfd000050801835a7400088080045d271230800c08024dd0ba558801a97eb8c00400804d330003248014080018d041bb4803a0801915005f28804a8186a401800800e210026bc81c63437e80098c36788014438311000d6080014b08002bd00c9e50024c5be2400c008010c901110c815e0a21c0012a0495b40060080575f000c0c801e08000c71b2070806212541400a6080031d069f6080360805e6900069c802ac034e0000803f170001e080142f02b564802a080006d080013303f40100040800641060e88800e080059500c55480240923b11000034800c0fef74001e0803e41044fc0802808001611bec7081860e7054026c08001c10f71d4804822f61c02649a0e7c019e0bb10800d60806a3700063c800c0800df30890c4802c080160f00197c801008005fb0f55748026079d500076,
  0x1d78a40052d1d09001aca0afd801f00800a8b00b538801a66aa84000408215c900018c8024080c97d0002f4803c080060d0045b4800e08179bf00016080540c846800340811ddd000150800e0924bdd00001c80340803e63005154800e22109000240803a870033b880340800de729e5c0800c59fe6800cc03945000540800329678ac880060806a7500161480d40801c3300166c80de080082385940880be2fc90402768addd0015e08d779b00005c80420965b001f605607c0026dd55f80006033424001c0803ba702c6ac80b60800907010bc8801214678c004c0642fc001aa0c028007608115d900222c809e057df0003423e8d80026080048b01bf1c800c0803275055ff4808e0cac680006081986700047480362d8fd00008080017f033f2080a008008f5054720806c080031304a4488162080015b7dcfac803c1548cc00380807ea70002448078,
  0x180000bad2140801e0800ae70dcadc8012cebe60001808588dd0000308014c11a2800300800101016b9880b203138c00247dc154008c117fac0004080244d04299c805a8cadf8006826e7f800580f0618002008597d30000b881180281e8004808018ad002b3880ae08000df0bb05c82ac08009433799ec810a08000b30736a08040468120001401f9e8000a02d4a400aa977650001c080025f0530e8800e0800097080041b0748f500b80801b550326c4814c080314b000f14816608002a109b77880200804c930017988054abefc0004c080abd700043880a4046f6000d00802ee70a0a40806c08022a300b658804e53f3dc000608021d7000840800802c45000e408068990022d8801808001df0542d8800499e3d000cc0800dbd012588801446f99000be0a407c0116083cd5d0003e882ce08193ff00135c801ed4e53000360800355080046900ba0d01a61daea80012,
  0x1c0bc8001645861c00240811cf50004748044054b2c00041d38ec002ac1c0b0002608005db1a43ec801003e694003c080576100ef9480c20806a2b008c38833a08010e73d9ca482e8081e5bd00087c80240800a132ba574800e080042d00a300804c08306b30006d8800208005bf25e34c804043d994006208000df03eae0804e080a897002f6c801808cbf8300005c802808010f100a31480960814e49001788801402a95000122a0d9c001c080110b44a9e4801808001b105583c806c0813b890003e4806608312ad000180801e393954001491b31c0054080059306a064801e0800e752ca2a880be0800b51002934800e0800ab500242080240862cdb0000388006080128f00154c80360800d4f02c960804c205f38006829103806060fe68c000c8ca36400120772900040082f2730003f080620232f400d808016250014bc809a08001a3041718809e2a7cf400341637c40012,
  0x2912a0003c505b7800484f87f80036080017f013224801a2ddfb800600201e8009408021e90009908006080363b02a92480420efc400068080075500313080c47747c8001e999c24002c080229100934c802e0807075007878803c08000ad209400801e08006a31b47ac802c21bf6c003a03d038007803205800200d0eb8001c08000d303e4308030080009d017250803e89999c001042204c00980352b4004808009ef00794c820a0c49c0025c080d12f00268880840809c4d000f00804e08004d5020ebc80180800be90b5a4c802a088b6001f2080048b131f04818202bdd80060080afb700af18804e0800c0741b8a4803a0801633001428805a377f1c0014080017b014d5c801e0805c0500ce90807024393000120c402c01401d4a34002208004bd003888801408000a716d860803a083b59d00005480d4167444004208011c32fff80800c,
  0x67d3dc00140847f7500011c800408000ef015e1c80020801c09003db8801eba6bfc00520819085000288801208002390199ec80260804819001348800c08000290917808082506694007801ebf400e410b72c02e805fcdc00980bf3140274584a3c007e08001a37a27a0803e080058f030fd4806608003df2b704880060351d4000c08059d101a02c802a080401b00062081b40801639051eb8810a08b904002e08004696faba88032083691300071c800c080038f04d294801003036c001409911c000c01e35c001c62ac240036080040908006f100508900323e1b2c0082080ddab0002a08050086e4a3000040803a080dcc010493a2ec0112080001d0800757080761000e58d0fc00881053b400080806a8d00022c82225478e003f608099bf0001b480d201c0100046080acd9003fb4801e669708000c08921a70000308038080658f0035c0801c0801025542da88054,
  0x80008b080024107b1bd0056080358d07632880240801db3017e10805e3f126c01b270a7d001200800035523eb08288037360006a08001e700ae84803c5b4dcc0024088214100012c808002734c00400800d3f43b93c807a08004b107be48800a02be54008c08003fd0079fc832421b41400100a5dec001810000d30183fc803c08029a100ac748024080103f001014801208517000140800f670016b8803a13239c00667d92f80020049768000408004bd448800800608049450004d4801e08002f54ed0f88006040efc00f005b89c00da0d6b6800342962b001bc557268003208005990068a4804e449d68000c0805d95005f20803a0801a03000c248044080154329b1d48012104200008808004c1018b708024080b26d00016881ce080030100e6f4844408001a3050b4480080800a6f05600c802e08007270024a88002265f0c002a02cfc00006080080f001e44804c,
  0x9350c500000c800608001d3010e90801e069f0c007e26a7080032080157d32e0cc806ccbbad402d6080bcab0005b081ea08002c500bdfc80740802b8d00497c801008002ab08007cf00722500840801e070c6c54801a251b58003408029e9014910806c5d3cd8002c1116a0001c1000089053ef880ae08003a9b2e5ac80420a0758003c08002415d417080080bccc000180800d6903adf0800c1381a8003008004cf02156880ca09ee5c01348e8c4c00100800bc3002424804a041b2800c6080ef63006b44800a205d28000208009c701ac24801e810a78001605181c0032025438007caa4f000014afabd800e208214cd000414816e659a7801b6080026b08003b900b2ed003608002773b35e0800808028d50056908070080476f004e9081560801915006a5c812634bac8002ca627600024080521f000e6880d805c9a8006c07379000285b6500001e,
  0x84ccf0005408075a100046881f20801a17004efc8086081209b0021b8808808000e5b245f88224080065500c7c0802a0800427004c54802808005ad7282ec80080801933002654803c080a691000754802a37d0c0000409edd80008cb3048004c67ad30005408006830cb9288032049ea4004608085f9000e28809c1ca640013a08002b313d44c8012114298014a0816a1500035c83342f1084000e08170350000b0804c0234d8002c0d9be000a0080013d00d92080061bb99400180afefc00d80800ce50293c4803608b242d000018802c42bf500024085d1c1000268807201c894021401a0f4000c080056500a11c803c1981a400420804bad000888802c0818d5b0002b0801c080161503211880365f49240050080dda1001f1c80949ec9f400500800209030104803c0800a8b0062ec803008070c30021ac806402dce4002c058dfc002804b15c0030,
  0x802419002044803a8289000038912770001e082d5a70001e4804c0822b4d0000b480840800c116aa9c4801210df10005c080041b003ec880e45933f001bc0800d8b0059088184619b9000bc050708003c08004bd02bca08018103670000a08008294cb66c80120815dfd0016c8805c06f880008808118130000f0805accc0cc0126080016f08002bd019111003008014cb0019b0803e198d2400240e43040022080098f140a48809e080051500866c807e0801f9900f8f0832a08027af00dacc800408032b7019c2c810e8418a8006c08000715af78080860810bbb000a34803c0e27b400d20800ac10a65f88042295a2c019c080076d038934808008004eb1ede9481b008f6b4500004c800a080183703efe8800601d814003808007cf004e948010022d94001808c9f85000084803686b350005410000470e10d880667b0744005408005fb01158c803205dcd000040812cd9000228809c,
  0x310d8000c143cc000100c49e00054b432e800240800e2f102c90800e080062b05e19c80700814507000414807808006c500231c806e4827880090081ab13001f788016aae25400120856ad70001f8802008001cd1d0768801c08008db002280806008021dd0036c080120801f9d00309c804208005ab1e5da8800c080021d03b100805403f3480006080658d000384803c08005a7080094900288d0008080a3a500545c813c08243e9000174808608025cd011a4080e8022dd00110080016f080017b017711012a0802fd100198c80a4060404007c0800a75b981ac8158084a8c900025c81602639ac001a6318e8003c354b20002808000b52d4bf08012020c64006e57eed000880800295012cc081d408065e300058880f808284c300011880d00508f8000e08003a9077fbc800c080dd150001ac800a08000df08003770134410038080149f20acb08040c8535001940800b65203b5880e248fb1c0006acf6980032,
  0x4c1040092080033d0a46c0805e080f47500018c800e10eb380024081a785001c60809c13595800120527fc000c0708a4004c02bf5c004e0831dc90000a8802024b2d8001c080001108000ef45ed01007a08000a738b3b480ae0801319011890805a0814ab300065c81ea2c7d9805dc080016102b8f08114100000b32953880028800fc00060805aef000f388018080933d000a4880420ce312d000004800a08051e3000d5080140a3def9000008801e0803ba700119c800a28b288003808006bb08006fd0034e900a0080c1e1001f0880123af86c00080803c9700977c808e1af8f800029a1dec001808061cd0035ec800c0625ac0004080035b0050f480182dbd8400c8059834002808000fb01a64c8056255c080018080016f5c2ec88006c13304005416175c001e01f718005e5d2e14009824c0c4007e0801073005320839c0d6b080324080a4c30003a08084,
  0x800a3d00341080520b93ac007201cff8004a0801c090066dc83e20805e8500567082ba08018670040c4803a08011830738d8800c0800083296fd0800e0802921009c3480585d6f0c0024036924003c0b7024003808002834de27c803a9011a002d2080215b000efc801e0800f4d36b6c080180801fb5000e90800c081577b0003e8802208116fb001674802403177c000e0860cbf0000d0802231d7540024080f115000414802c0802947001a8c8064080477d003e0480200656e4001e081213f000b6880367f148c001c080006b08002d708e1c50002080028dc5818080820808da70018b480540808413004e54805089ef4c00660820e2b0001b8806608004498de4a480dc07ccbc00c00813f490010ec81c80800b7b01188c81ec0abd51f00000c82ae0800049067760800c08008c3001b58807cc7f4100006136104002680381800ca0801b91001c5c802a080063d09747080840801efd052db8804408002b303a9c0802e,
  0x80281b0496dc8048080065b076bbc80064f2770005a08075e500058c801e02e360007c080021d027ac88038080472f0003988012087a149000094809c081159d00019481c60808c390001b08272080319f02e1a480180805bf100821c8016080f409000a5080e602cf9c000a4ba050003c08006bb0d87988008080024b02777880100d6578000e043a5c005212c438001208063c1005c3480020802e010006e0805e095e14006208026d5004220800c0839f80076080004711f19c838004a6d4000c0882340004141744004402c87c005808000830560048078084c9a30001a4814030172c00360802b31002a2880420803ad5019e4c8030022324018a3945f000b652881400dc0841d9100018c80300800bfb107c1c80020af4c8001e03dcf4002408008dd489cd480dc08180ef00111c8018080116f03657c800808000b36cded4806402c01c000808006c500319c8012,
  0x8680f500003c81ac086a1830001dc800a085f680018080013984994880a808045d90053e8803223f35c002a08006c5021fd080280823a2b00048081ec26968800140888da7000080812c0960e800c4080048bc0cf6081c208000491fa07c80263e8990008e08001bb00e31c81805bd9f40078087dcdd000144800e0db8480060080e1970011d8802e2edde4002a0800607039b5880260806aa3001a54806c028544005e080164f001d28801a098e02700001c800a06abf0002008003050145f0805808051350068a0806809dacd70000108082089611b0000fc82cc49321400340a20e4000c0b45940056077438002208006f10209dc80a20800029261300c01a0800b9300a924801808022730147ac80069d7650007208013af03c3ec802ead54d002100801d950074d0800208016070547cc803608001f70200c0801e3ac66c000a8c80b0003808026690cbc00800c0477f8001e,
  0x808ebd00051c8018081b35300066c80445baaf4005a040d3000400805ced002b50801408016a9000b7880280800a61004c08803847880800700473b80008433ca8000c0d81600088081bb5d000330801a0851ff10000bc80221f6d580032cf518c0010b11974001a080326f03dae08136080075105157c80ea01b5a0001a3da644002a0803e57001df880964855fc011808006bb7de2b480d42f37c400d67a28d80042c78dd4001a372fd000120800295018ee4802e080ff8b000ab080060801a6904626c81a60800f5b004e58806090b228001805c108003028a43800160806f530118ec804e0800b9b05550080b40806e750057a88002080206500127c801e083398b000248804e3384d40034020304006e29f55800060d4b24004802083c00546134fc00f008025810043b48072080167501a6f0813808000c10415008046,
  0x8142c9001fc8800618b6c40042080bd8b0001f8801a08016090126ec807008030fd0010ec8006085385b000048801808007e1004788800c08004fd016920805a0801fff0091448026054b60044e0801b55068ebc8042080006d02a30080440802359114808802408018d900277080600800557005f50800485597800300800ed50199c880a80807b19000ac880bc08021a100d9c08172980124000608006a1056550801205f37c0002081e121000178801008d6a7b000078808008001cd080025f040899005408002e308004e1005fe1000c2e04f800240803bcb00050080d206755c00520808641011028801417681000280804c0d000540803c8df49800bc1d9b10000a081822100065480180802d0706d674805008caf07000074812608008512cd6e0814a0800281010d0c81ae39e250001e081e94003608002236b93288186023f3403080ac13c0042a9bf680046a4b5cc003808004bd19913c801e080039708003cb008c51003a,
  0x19d94c00ae11afc0006808022e107573080d00c3870006c0824193000a988014080d823006f70802a0801c4f059984800c1c8f5c005a080ef6b000b308066080229d00137c805a10ae10007602f85c023a82c5f002b20802047005754803008003cb010f2c801836e31c006203d13800060814329003b14801e69413000060396440060083663500010480725cd1a00024082b0cd000118803a01ab2c0002080006b0d67e08046080092b029acc802c080563f00f3bc833a080f2810025f88014a87fa0002208036af003594802608008cb013a908010080092f0077d080020805e07001b4480180800133052a3c8012081374b0000b8800a5a14f400440806e81006464814a082fc930004d880ea080017b07f48c80a823b084003a08568450000f080e608010a50273948076c0790801a0080388f0014f8809a246f24002c04fc84002e06bf10008669347c0046,
  0x9384e40002080830b00f238802e0b18dc005401cb6c003208062ad000620803cad5658005a124604002e081d2c10016f880d2080017500f7bc815e08104890001188076178b24005008004cf003f7c80367a9c00000c0806b7500045880108e5648000c0801ea10014d080b60801d7500edd4815c080511700034482bc08021f5000c9c80201bf9c400460801c33170c58801e08003a101dba4831459395c0058080015d7dfb2c80300800b8d3d3b54800202f8f0001677c7cc00301e111c0026080120d004558809c27304000420461cc008208003c7018fd8801e0800eb100b25c820644f330000c6cd92800ea082457500059c8136c4018801320802b2701bbac8008083c9c100041c8022080a8970008a0808c0807ba900027880b40367a0002a4c4bc4009a0f784800500800cfb001958803c0800fd300a940802409b1e8015a0800209777d748054,
  0x80365901aba4800c080025109798c81160997933000020809011e000011e08030ef0429cc803e03aa98002209372bd00000c807408000350565f480d60961b0000608049b500297c805008057e5004b8c800a08004090b973080fe0455bc01140612c40244080d8910052bc8084081f1630002648102081c4510002588080051f98002263f9240078080bb9d00096c801402f46400060431b0003608108c7000ea4806a0bfbb0007a4909e400942e778402406b5c8c00ba16ecc0000e9bc34400064000d8001e080076d0119a48084023cb4002805559c00500802e790012ec80ac33aac4002c99f3ec01da8b8880011e036f840188081c1ef0000dc8040c0defc001808000b301896c801a080295d002a108078099b2000360800e1d001754805e0805a77002e98803e065fd40100080149f001a7c8122080015d00da488016,
  0x833881000094802475a07c00d22a7550003a080004f080016f08c7fd0440a025e400220806f0d000e58807e080c7bd00648c806e08000c716bf20809608001e73ee4b480480800a1f013d3c8172080fdeb003a8080020b0e9c0042080261500d6d8808240473c003040b39c002c1b25cc001c08013690abc0c802c0800557003454806c08044ab001d44803a2545e0000ca857180012080035f2683ec80180800a810051e4803208001150203b0802808199070000c0806801e110008e02a684003e0816bb9001aa8806c21e80002528c3dec01f807c9f40046550ce00090080008b080075701e6c10084080175d00706880242b7cd000a28010fc006e04bc10001c080011900f168800c379e000012088fa4005c0950e4010c0800827068e5c803e0800b6f1dfa7080605902d0000a3ba5f400660800fe90078f08008082351b0001a0802e0801d9f0020348090,
  0x818c4000613a13000240a2378001436c400005208006490050f4802402f91c0006080366d0006d8801e0801697000f24804258e55801580815ad500012881e613bdfc00160800107aaa7e080500802c590a8b00801608fe2c000601d8080030082ec3f0000d8800c08062a5000690805a0b6f940036080a4cb00351080a4080003d0940d8803c08043f900713080342b4238001e08026f508d0cc8138080b8c700069c80244d99ac007e02de58004409c8319000010801608001e7080078b00a41d000e01f0e80034080008b0d7fa0803608006f100d2fc8054139ca4003604536000140800fd90020c880a6082556d0009e48054084e48700017480e4080640300b34c8032080c8930005788090080a8c1003b68801e86fa1c00c408015c50029f4800e080801d007c5880360801e8900a5f48126026ea0019001e540000608001cf0094ec801802bb3c000c080aa6b0002648068,
  0x80009508002d702df85004e080006b05ca00812e08154f1000724814a130cd00090b960300084080016100ec688198080010190890880b808010794d3838800602106c005a38131800f208b8bc025808001cd0bf2ac8046080033b3555488030112db800420717fc0038100002b08000d308f44500160938037000018802a164b8c00c61417c80014036460004e08f842f000014803a0803c01003db0802002b390006c262688001003b508007255d85c00480802d3b018ccc80180800595002ff4806c0803a4b00077480780800b93001d048006111ba000480800ac1003b10801808091c100042080620802c69003ae480ca09a5a8000e1c054c037208000950800257117129015c0648b00018080741500ba2080348a6a08003645d9ec000676824000240805689009fd8805ccf2bc0003a0800e2f142134800c029bec0012080fbe3002850804e0805c390003cc803c,
  0x697800066059d84000c14fc340014039b2c014408266b300079c800c08012c1014654802a057c800024080474b000aa88234186ad000b40831cd50006c880a6080013722bcb480140800ffb0108f48034080030503186c802647d1c000cc081bb1d000098804c0244b0002c090e08017808006490038888096b8e0b401b2037e6800a8089547d000028805e29de04001e08000d303099080180a46400042080dc6f00105c803c080043f003e0480b44d535c003208000c10f42f880888186e8027e028e1400ca08015f700232880fe08092d500191c80300800709905c8c801008167f90002348024089bcdb0000cc80060801d21025b48806e080c43300346c80ee08020e3092df080243f73c80054080015d08001e708f821003808003b90172108040080016152bc30804a08020ff0010c48016478cb00024080004f09b7a8801408046df014b408076080010d02f574801808006fd002c048084,
  0x800dab01eb34808a07e6a801fe0840f610000b4805c12b9bc00161a4fd8027095f4a8000e2af784006608c4aa100004080540808da7001528819c041be000320c35b40054b64d04006412498c0092202588001692574c002408307c1000054804208016ed03e1f0802c080c979000238800408005d51c54b08032105b24003c04b95c00a8083e4f100008c80a0080085f5a2f1c80ea0800e6b011550801a0803c85015fa4806c081980b00037c8048082c5310000dc81fe080068300b15881b05f89d8001608000e3084eac80300800b9b011c1c801a12141800220835a97000144808a080077900ce40819e081b1c00320800cc738c06080d80830fd100005080300dc8d0004208014b70215a4801c5a0684003e01aea80012080035b8823448082080004706039082e2276bf4006c07349400780809f7300078c8002080016f3936e080520811a1d00063c813e,
  0x800d870036a0800c0801b050284d880280808bff000348807208052ff0050c480440800d55002a8c8102080b8bd00183881ba415c14003e58a60800060800c2500274c80ae080028d080052f0070f1004e17dd64004808018df00509c800a021990005608029e90894a48028080112d00279c803c72f3e401380800107014ebc804ed431900084080011b080029300cd9902463eab6401aa02df78005013aee80052080315d0031a4800c081ad4001408030d700dec4803c653234001817c70400a6023d9000262267fc007008382c0008c9a264001e038df8000c1b6e00003a1405ec009231efb802161d9dc4000c08078fb001dfc8012107000008e080051b0bc93480aa09ab0f1000010802408012bf189d188028080016f25d7a8809805546800c4311940003e06a16c000408098c300045c801208002ef31009880ce081ad770001ac8040,
  0x7ca10001208017bf00366c800e0ac310008e0800959001e54805a080179b00588080d208002952c52b4801863a5e4025212520801320801073086dcc8296084149b000118805e080ddc5000aec803208037a9003a188054105bb0003603277c000a0892e5700003080320807bd300065c80dc290cf4009608005950d8948804461ec2000ae0446e4004e083df73000088803a0800821636dd48020080220f02cc5c8034890a0c000808017f3183a34801208002931b43d88016080438b0005ac80140c4b74006a044af000b608009a972f704803660abb8004214b61c014a0800871024e0080520203f4009c0296dc0252399480007808070a50006f0804e0800fa10056f480c0128d6c0056080060d033788801ed42094003c080ba2b0002ec838e2b6e78003208064f901fe7c800c02d9c400120800925001a78801812b5b8001013db680014,
  0x8fa34004803d1ec002a0800035c90f708006024a5400d608001d3011e08800e080d8d7005c5480480806983000514804804265c004605ba10000c080258d00a428800e08020fb06bcd48028081ea6300009c80240806ee301d25c806e0b0abd1000008804008002ab076ab8802408021fb004da08038080300d0875f0803408002873c0228801e080047f080048b0079d5001e5e45500048c5778000500e86600012aef32c066601c57002c40801cb51c1ca8804208027c5003d6c801e081d18b000098802e01b33c0002228448005208010bb00306c8042230820001e080234500362480142fae54000c08001fd3c6e6c804c025464001e05c07000560802a5f015bec800402d1bc001808001f700fef4803c080afbb000204804e08056d5000bb880b608006bb15718480301976d4001c08000f101c38c801e094561f000018803608003c70bd03c801e23ead000240826fd10000a8800c,
  0x92d9ac00a8080013338e82c801808040a304169c804c0e63c40006071280007408002bd05f07880581677d8000c08057a9000a50805a1ff3ec00c683fc10001e0888e3d00005480060fc6a8002408000bf080016f296d01055e088c44f00002480c8080056561406c8040080090500bb5c8018138fcc000810511c00525f0310001a080f79100021480360801a0508473082d0083e96b000110802804a340008a04608c004a0801d0907f65880280805261017dd8801a0800679008da4802a1268c0000c0801b55023eb880120d4714003408006c50856d4803808044a502fa44808e08012df3cdcb080600808acb002d30802c0801c4b1a7c98804208026f5028a5c8064080010f0ca1f4805401fb5400b603f2980064caf8900060080039704281082dc2b28b8033c08013f30607208018080017b198990802cd604a80036080772d0070fc808a03a778007208a8ec0060,
  0x8024f501cec4800408032f905ce74802608000c504b550805e029bd400386dedf4000a1432500078080000d22a8808044080a1410009f8800436c51000aa0888217000074804c08030a900084c82a80803775008e548336020e1800360800a2100ebe48090046784006a1396c80026080055d02300c806c080943f006a5480de026218001c0815c8f000690800c080003d2ffd48802a06c204001e08305030001f8801a38a6bc00160833e63000138808408028df0840c0801e080786d00d254803008007730150b4803010ce6c00200801669000acc806603a208005808006530038e8801e2642ac003830982c008e0800f7f004ec080c008007cd0054c080fc08070ed002118801e5b3f440146080060d02cb00821408012d104add8805c0800bdda07660819e06cac400ae5a2a3801389831c8001209e434002401bba400221ff30800140506c0004e,
  0x800b3f002e988026b3eb94001c0223440012080b3810011108074096c680076080088323847c83f816ff240046080044506ada0802418d30800441eb15000660933e7900001c801208002f932b160806416d9e800420813b29000cfc807a08001750800593011621004e0f9c5c00b40602a400280800821bc3d0c81046a874c00220690c0009c091b4150000188096025974002c185a040012080004f089120804621906c005009ef49f000014802808007550d5cb4803e02d998004c01e030002a0c9234001e03cb40002a080028302cd9c80f808005e714b9dc801e0802173009ec083a0080035511a6008090080664d000360806608005930363b4804a03d780000408013ff23c778805a08002570abe348074c30d4c016008001cda14dd4814c01beec000c27f61c0064080306700807c80c609fac800028b7654009a10000a709d320806e,
  0x329e440072052c98000808003a14c0658801608006cd4387ec80420831679000048800e08858830000448006081f2bf001160801008000bf0192c08014794e28009a46266c001e08049d30163988006558aa4001e08001cf080039701b2a100187bc390001a08042e3003704804608001b1032f10805608004cd00e164800a172d70007254c3e4001a01d8a800f008001bb008f488172c2856c03320801c45002a50825c080b45b0011b88002023be4003a080335f005040800690e7fc003c08028070237fc8014080030101ad2c80525967300032080142f020d1480a80804a39000b24807c6ff9cc001408f229d00003480a6080060d016e3080aa0d0bbc00163344100020034f70003409dc080018080f265000198800669a8cc0036416d00005c08000a7022da8800c08002e308cb3081500801fe1010f108088080025901fc8080a80c61500030080310300bc7081bc,
  0x80007f0a7cb0805a1c44a4005a300e080054080002f14b340806c080023b08f4e8800c08016cf000c10801271db74003a060d38001e08018a7004e0c80a8080032b1a730c80140801b0502dcac80e812e4540188082ed400100800827c7b0fc8078bdf66c006606aab80030080a6f70003a882a008000f105ff2882a00800f0b3e57b88042080454100f26480208e6da400dc8850540032080063d054f88803c080040f2facb0801c08002830176588014080023937a8d0801e03241c002e080141b0021d8802c080326301dd40800a08076db00843c8014082ead50000748006256888001e54c80c009a03c6a800144004e0009001a840001608013eb2bfd3480140e056c00720a789bf000008804666f234003e080080500668085f20800a7500d10480980a8bfc010e08005e702dcb0801001d0100008691520002e0d7b5c004a080038f0220d08082,
  0x803659076c5080da0ca18c00ae0f9f8003a20801d750027a4823a163478008208080f5002e74806043c98c003801be2400584ef1a4001aa5419000acce4618000c080006504d0408080080f1fd000dc08028097b3000a808a78d500006080360803ad50619448002215b70004608063eb012474805a2cf070003c08000c108005ad03dcf9001808000ef1a6088802a08000fb011904805001a734000c488d64000a3e87e80074080150b001b4080100800cfb39bee080300800af100804080d80293d0001e47d1a40096080844f0062288054080184d005700805c08003df00684880c40dd04002a008001c103e280803c08008e93d633883fe22b4dc002826bb84005408ac8f100006c802c159cf4001e095a80001008020b9036c6080180800b7b0028b0805608128dd0000ec801608050930007f8805003e558005e313ca40054c19fd40002,
  0x803707001a988012090d0c01180869d5d000174823a0800f6b01a19081e61579ec0342beeea00030053e8000320800167060e8c802a06276800060803aeb000fec801e520b8000040802fb30522a880144bf1700016413844001a23983000180800cbb04a6c0800408010fd0019088020080e6530011a8801c080016f0ba6c0800c026ef8008003b548006008005bf031d188112080020905324480b606a018003c08094b50042e080822051340008080c56b0007fc800c02dd8400760899af30000488056081e8590011a4810e0803d8503bc80817a080c24d0010e481ec08076b50001e482da08010e703db0080680838e0300049080040817d4d0001388014080006102ec00802808000bf015e708012042d74000c080021d02c55c808a7d40600012080094f098394802a5ec518002c0803bb90089908028080015b9ae9c0800e080138b08d9ac804823bb44005e08099af0030d88024,
  0x8028db00b2988014b12bf0008e2e4664004408011c548fea4800a080020b37615880a404067000040528d8002a080708d00021c803c080485b005f6480140eb2bc008e08ef38002603bb6400580831c21000684807e080ae0500c000806c0801a690945a8802a3412bc0018d3d28c00181415c4004408185b70010cc80520800779018258800c08003fd7525508030080160f0a3dd0800808000e31093c0818a0801835006084808a029778018608f484006e0849b770001d08048081f3030008e081f09c84c002f00776200010080089b002ac0800c08002dd0499f880983d73380024074fb0008208000b5018a5c801808146b70001bc802a080051501093880380948559000028801c080026b4fb4808042080128f004a04800e0800e2f77c6e0806613351c003413f854004e197a300014141d88014408009c700b4208006292c64001e08a7bd50000288090,
  0x80010d08001c900ddc9005a55ea0c000c080c4eb001a748036083b34d00038080100801d6900c420801a486dcc005a081b18d001748805a034f9400280873a0b00003c800208031b1000a70803a02d6cc0044080aea70039f48046080658d0051a8800c080a8370002d0805c08005d10fb57880781d8628008a2dd6240094c2c94c01a60429a000ca0cc42c03908a52ec00ba56cd1800020800427128a64803c0816c0300097c80065d46d000480800d8d0fbae0804e0820e40060470f8c00547565ec0004080100f013aac802a08001071d0a008012080050b0295ec8056132110004c080576d00079880247109d00086080e005007b44804c0b44740032096de8000a080043f003a5c808c2e71ec002208a395700001880600802ecd027fd880f20845a2b00040481a40c1d7402d07bea2c01c80827af900012480fc0223e4001825ce7c002e,
  0x80288100604c80ae43b8f800160802a1300204c801208c1f51000018803201b31c00062b2ec800160801dc50012fc8018080674500318c801a0801e250548a8800408005292d6ff081140802185001338800203752c002a080170f06d1308064037a58004a0bb11400280a78b2100000c81aa1000337008370817601f6ac03940806b0f000a44801486b2a4006c188dac004c03459c0078080b2150045e4805a0ebf80000c03d7e8008a092f9400c8356ecc002208011c501c0808060024e400002080b73500033480300800359030c74802a2adf7800300802a89019198804208059bd00093480220800d3f7cc3e080022b8464001226da480048085f26f0000288004080139100a1a08038bcb79000a00800ffd00eb50802c02db7802800807bd3004638809c08001fd11dd20828e05a08401da080017b0630f08006584694000808027350013ac801e,
  0x219f400180686ec0034081234700132c80300832e6d00042c80f80800859023b54800c08043f9038654803a080247f01042880140800e0901dd8080460203640098298edc07322aa4200046082cdf50003b480422728b00018364e60001a08000490688e4802a08002e30ce4b880580800c951f43e88036205f8c000e0808a350021a080280904b0000c0801e3d0028c880140801ba7024ef080720ed08c000a0b5758007e80fb7400020a008fd00000880240802f6f031e108006080b6ed000d5480880304bc000c41f16c004e241440001208020a1002424802a080007f0d207880260834cc7000074802e585ea000ba08008c377219480a408001eb396a9c816c0800cc74dc28c85a20800f0d0abbf8803c45a1f00022081973300045c80c2080037703cbc88016080d71100648c806e08040eb001b808040020700003609290f700000c803608004c10166f880300800257080028702eba90062,
  0x837f7500038480aa085d1ff00005081540800aed11a5588026054cbc058809d18c000608000e9346c0080843362480030080023b1b2d08800a0800059042c0c80360b9808001a08023f90007e480400800ae500ec1c80a4bc240c00282d0084001e08034c9036e10800c0804e85007c3880203e17a8001e1253bc003008d7f390000148040080035f03936c800e08001750266008028130ad0002a6ce27400500800853009a4c805212ccd8003c08001a500a5608048080043f0714f0800e0262c4005e4e66d800e4197850028e080650b00e994807e080017500a48880cc1266c00342311a240020266f74001ca9d25c001e085375b00010880321a1f4c0072080092f01bdc0806c08157a5000988802ac1dda4004608007576c9708805608003b900938c809008039a7004cfc807876fa74004e0800a85033950805208002c500615c801ab83f28001e,
  0x8200e700071c80700e6a6c00124ec4380026080094917531c804c0800dd5019e848078080006b080025f0759250006082b90700007880a80800c6d043c0880320805afd000f3480dc080def1002b8c8018080f4850001d482ea0568b8003c080040f243c508046a3d88c00681eb2c400420800a670da330800a3e0f4c003608017cb01a490802402647800143b7160000623944c007e3ff09800046633300096023fc4008a01c230007a0800a8b0022348546080076d0053f08028080016706e940800e166c54002e11197800601c3248000801b868000a043c1400065d3fd80062bc5e7c011e080031d0058f88060071b6800540803e77008a30801e080e9950001ec805005bf6c0018416adc0042081c4a70003e080460806dcf002a3c800c08013d50021fc803e08ded7b0000408010094e60000e14ca74006608004690a77f8806a,
  0x30898000c612650004608024290ef2a48014d982e4007008006a33da94c80144c08f4001e403988014802203802420f103c001e08065530005d88036080474b017dd4803a081c4bf000708802610000c5169084803602eaf0002e12846c00560e31b8048608aca9300007c8010080a6c1001164801843d48400087006fc003a7344d8004a1f729c003a08066b90005a0807208027a7003abc801e08000972f178080a4080035958fa688108122828004c080d829000990818c0836f2b00004881d408022b7098f70802408000d39c559880320afc24009625ee6800ae0837aad0003ec805814da5c00444ff01c013608002ab3cbb6880c20805e27002a7c800c2f1b3c002e080022306360080b405971800180248b800440616a0005a6be664001c08001af045f2480c609f64ab00001880ce0809a9100098c82d608006830064a080d2,
  0x80010106f8a8800c58e9e0001e08000ef038dc4804e1755680060d44a88048c4588900070080006509de908002023ecc000c082899d0003648006080467f01835880220cd74c001e0b63b80014a00100000a01b3e4004408001b102c0b480820803bf5002a608048085c5ab00003080300c4ad0000c08004c1004458802c0800335048400804c0801a7b001818800608004eb00f564801e08092d700ea6080540b395800080800b7b4b906880960801cb7001b4c803409354c000e0831c6100012880041076d0008c0800841009d8880d22313ac00b2080016101ee108032020cec00520800e5909e05880420801feb000d7480ec080fec002404e6ec00841a201c020e0815c1900024082d006c7e002a8082244b000f7080245d58780058250c6800500a58d8000a0803e570026dc80302c3f1c0036080026900829880261b4f0c0042,
  0x800f6b015b74807e03c2f8007c08000590610b08038121d8000543a0b0800361670d400101e363c008038cdec003c0800ae700266c8034ad29bc003c2f3e8c004219131000c60802e0d057e3480980804df900e77c80de083d517000508801c08001b1080035500b7c1001e0552e400121b2160003c0950001000018821c4f0a7001da08021f100849c80020e303800421a5acc003ad4340000b60ad50c00362c69180196b027dc019835313c00240bf3ac0012b383e0001a0802203012454802876e62400860801127060b50809c01a8e800f608007730080bc803008005c9010d14802813eb0400020c1588002408028df000af08004080016108001e70b75b90008a4ba08005a080d08500226c801c087ff9d0000b48002021928002a1c8f74001808281f5000a34809a08966cb00003080b4392ef80308,
  0x801aa701e8088030c5f8b80052080179f00134480d20afa7003f60800d210085748092080009504e2208012080024b0499ac806a0803d850601988014074f800022080f8d7001b2480320801ea1015728802a0394b4013c0804e4f03e094816a08001b701fd4880280802287000d38802a3f37bc001406f0bc007e8c81b0001c046e48002c08029ed000760804e0802665000f64804808036d1002fcc800608017cb0b8828800c03f89000b479fa68001c0803277020d30801808000a70168c0803c0ec7a8001210003d100524480500912b31000014810c08008bd054dec818608004a38a3d20806029a9600038081cba7000230809606b56c006c0802da1000a7c851001df2c00a0080f97700105c8036080008908001af06f7e1007e0801a87002604800e08013eb120628803603d94c000c0800e2119a0a4804c02358c00120807f4b0061688020ac58c8005203abe4000c08000c10b4c248014,
  0x2767800c617ae6400a204864803de0802659018aec80ae0c1b3001be08001df058c3c8012028210013615b3c400200800f250ba2fc804e0801541119eb88072080015d038894806c2aa36400160782a0003c080352d0294d8800208068570100e4801e1b008800103fe6e8000e084dd5b0000348004539a24010a08004eb01bf50800a0800b2d0581dc80300801d5310ac1c80020b3168000a080788b0064ec8056879308008e01d244003ea388c0006a17802c007a080259f000bc8849c075240005a05712c037aca4c680066083a2a70005e480400800083123d5c805c080047f1e9164802a7d9d40002e08000c508000df042e3500180801b37000e348008080090700c56c802839e34c003c99b93400080800a630239548006227e4000120ce2ea900000480060817ce7000110804626835c0024080040fa8d2b480180820171000084801a,
  0x782b8c0038080094300625c80540d487c0072a0da68009c0800dc70096b08004080be8d000a68803e30514c005813b81c000c274e6c000208003d100ac0080240215f800180825345000148801e0b804f1000004808e080010fdadab08050080c1e70001d081985f7220004e0800e9b00768483ae08083dd0054088264b43fa000400806ac10187208018052e30008c080224f004f48801c080039704cfe0801808008718752508006080013308352c805a0802e33008250800c069378000c080013d054a80803cda3ef8003208001cf345b9c80221028a000360802b13008454804e01beb8004a093849300001c804608022030132788038201db800640a3200000e081a6810001e4805863029400b00802ea3023444804896ddcc000c085088b000284804c080089b015e34803c1616dc004a080c839000ab8803a08009ad169194800808006d30ef0d4800a080221b0a8270800c,
  0x8006f1009d688012083ef050000cc800808085d5000adc80360808329000b088010183af80050058a98002203884401be084055f0002f880160804531002ab4812c080095f00354c854e0805fb3000b68802a080b2ff0023bc8016080f3670016c8800e082692f0000a4801604e6600012d0a45400ae0b03a00002076834004e04a840002a0800371095cec801c080172303a8fc8030080120d001eb4800c2ccb2c0038094a2c00be080026b9f1fb0801408208a300054880362918e4001008006490c85448042080a53500b3e8801ebfbf2c001804b7a400ae0800305036ff0800812aac0001e283f0c005a080988100e51080180806f790010a08090080843b001a8080220800af101d2148038082f4fd0003bc80540818b99000e2c81de080051b2545688426d1b914007e081a7f500012082b4386918003a1a7054000c0803aa9000ce4800e08638bd0000d0802e01b15c0018,
  0x66f000006080259f009eac800c12f99c00121a56f8000208614c003a0803be300294080140809787008cc8805e12525c003608025e100687080180a65c0000c080144d28b85880564ec08c000cbde60c002e080025f006048800c155a9000c0895a7000260218540322083a1c300006083da080266f05067480240801a050502ac800a0347d0001803aaa0002a02dc6c00180c3bdc002408003373da0048036080008b5c64d8806e08018d9141d6c801c080842500476480082229dc001c083825d000234803c08000c101bbf48060c33594000602929801080defd8001a08003d70205e4800c0800dab040ec4802493412c002e088ecdb000048804e0806f7d01d8748038048f4c006a903df8005641ca1c00362a3a70001e08003df95e30c806008d93570000148160504f54001408026f50609ac807e08078590002b080c4,
  0x80108504274880360831a4b0007b480545da66c000a0800dc9002a90802a0803d0d00837c8066081c9ab000330803c0801169000dc8812c08013c3092b20805a08029ab0044f480064030e000d40359a8000a988e9c005408040450526ec804e345ba000380805e13003290810096a29004863cd38c0066100003d7c3a8880420b4e4c000208068ef01237080060fbe3400060801877000bf8805801bee8001a954f4c01f010000431d86bc801a080468100aa0080c608b2d4004208005bf00df90806c0802653018f58803c08001df009e608010c80b80001a08013eb0756bc80180801b55030a54805e080236b0116a0800601baec0048ab3204003c080007f080012504142501760bb16000768fec8c010416e43402b805cf0c012603cdf0001208002570a2cc4804608007b585b60080680335f000180adf00002e080045d0ca9ec806c081fc7b0006b48066,
  0x2e97401640cc59c01424fa250001424f50800480767380022081f74100009c802a080c24d000b40803c337278018608006df04ac0481e836467c007c08000c708001510130bd008c369b5c02fe084c5df00006080b008056750007008030080002f105ce0800a1a6e5c004239dc98006625d334002a0887c23000048801208044fb002544804408d429900004c8022080042502a9488008298538002208017a5017364800808090b90002b480a208033a3009cb080b49b35a8005e4003d4005c0657ac00d61ed8d8006e0800d01032614807c39e51403081c90fc03780284a4001608001a30a9e18803c880a700038048620001c08043eb000468806607f0bc000c0427a4001e083eabb0000a880300800617015e28801208004a9012f9c803c0800371011b2c8038042b9c00060801aff022ab0806c080cb29001fd880546a2950006c,
  0x86eaad000024806008006d3db8c3480c20f861800ac080048b10a2e0810a080310300049c8040087475900006c80fe940b700204087270300006880300802be7035bb88028048108000c08015252a114080060802e3700cef48008081326500065c80600800f530024ac803a080018d22fd7082d0082a63100027080480802239000840804a088211500004c805403a7a4002e0820f800849a8120011008005031af480812008021b5012ac0805a080204d00076c803608104b3003ce08040ba98a0007259d4bc007a0807e9b0019b8804e0800c4109311c808e0800b6f0089708012099f57700000c8020080b61b00173c813042e574036202c798002e080011501acac80b61ef4400010080005308000830872a100240298c80014028b10007c08007550a9f0880320664e400062dafb8003a0805b1f00069c8012025cb0001802700000240805d05000348800c996ae0001a13291c0088,
  0x802fe700b520803e08004fd00677c80220806221001020800e5a1cb40016081143d000c4880540804f7500105080325d153403ee4999b0001e0805a1f00660c827c080052f36117c803e0807a5900020080100801a2103c8a0814009046e90000208048080220f07da50807c2ab5f80036080015d080029301155d005a100002ba0e3d8801a081564f000b44804278140000162c436c007e0804297014958801a08051cb005eb480180801a4d000904801e08017a500305880ac0800137b0e6e0803e6c70e400300814b0100035c803c08007e126d98c8018080f0f7000184803ad131a8007a08099530020b480720807741000290834c080028d04f278800c088f200050080052f0086c0800608006d901d9d4800a08002a5080059500db61003c0343c8001233e9dc00140800ceb022c6c801633b2b0005408015171fdc28806c074d90004408433330001b880d0752988004a08147190000f4806c100001d7ea2d4804e0b3f000022,
  0xab2ac0342080439300d87880cc08020ff0068d080d20800bf512561c803273e74800480e4cc8000c0800371039c8080600800f951b754080341bf738003c085fb3f0001e08020080293f006f2080120c5fe4000c080238f0542fc8060080025900ead4801e03b4080048080035f05340880f0269af80090114ef800220800a7b00fc24802a3aa340001208404f3000204807e5338e0008c080091d009de880540804639003d6080a602931c009c0a3d7c00261ab27001b4080156b0376c880322296dc010e2a61b8028e01cdfc02287f3154000c0801c4500c61c80dc0805c29004854805a08002bd00ce588056080a4230083b480040800a8b0c9ad4804808018710c4f148024109c44001208003c72661a8803c080032b54bbb080a408017410688d8808402bb40000a080387100114c805a080099b02833880240800557019230802a11345400062c7b700018,
  0x800053031218801208001af1dc88c803e080004308002b30577d900360800b23b059c4808208001cf008a788018080229101f7b8801e0801541001254813808052e500378c80fe08002e3172db0807c144a680020081219f0002088004081db570001b080089fc8e00030080008907a300805a5f17ac03d208005291d36d8816c080031d004d70806617d90c0060080164f0133bc802c080098f00bbfc8028080cfb30007d48212080107b010f7880c6086646f00004c800a080dde70002e8804806cd080018081c61300010880ea0800b6f0bf40c803e0806d3f0019a88012080b54b000254804e095308003a0a56f5500000c80543247bc00141feebc003a8f81d0005a0805bd5008e44803e29db20016697d13c0012080aa8d001dd0800e08025f911159c801c0815bb9001eb4800e2497400012027c6400a8130c5400660800293080035b01348100be027c84006c08019ab0c321c806219dab8000608011c5015e2c8088,
  0x819780042080062308eac480263a0bf8008e14bf44010424ad4400220802a010094b0802c79f43800700800017080059f18b1a9001e08001cd080058f01a6c50036080dfd50067b0806e03517c016c080a56d0063fc833208c81c500002882525d1e1c002208024cd0058b0803c080b8f90058c88042080016f00e58c8008080020b08002dd011aad006608073e7001bc8801c08023c500ad408006371514000c080032b80fe448050080003b04b17c8046187b30007a2b9bdc0016080136d001350805066e65000465132640012080007f032400801e080227300d7ac806e0c8df800420e602400ca0812f83002c1081ca05eab4005408006410065ec80ac1e86ac0120080029308004b10080f501e208001cd047038800a1cbb4c002608007cfae443880602a1558005e0e59440164080280d00560c80a006e52c007a080285d001ea0801808007d30ac870800a034554003c1691340006,
  0x8001c1b4040081b605495c016c080b62f0004d4806c080156508cc7c81740800101015a14829a0801bc50830b880b408025190fee208008087a3000a20c68cc00660800647795dc08064082784d000d68805a13cac400064252c80018024768001a0cfed4000c08019fd0104b480722be29800763575f4001408024170d1fd4801e01d488001c08001d3083c7080a20809cd9009b04805c08d0bc013e0801cb502052881740bfd50026a08016a914386c815c594d5400c0770a2c00282bfd4c00240800aab037b9c806608000c1026700801e0f812400c2080a7570014c08004082072f0001f8809202f2ac00062270680022080319f002f7c803008019810025d4802605cf08000a021d2c00c60815bab0002b8807e1fc5b40030080378d031884805c38ba1400d0080007f04c0448062080720700190080040800a758fd25880d208032f900ff6c8036,
  0x66048001e0dbf3c003e08003a96edf7080660800049080005922014500ee0b78b8001208235c700009c802c0800d0f04a15c82e00d725c00d20800607003a68800e04448c000608007130c44c080820471cc000608001f708003010082b1001e08008270035dc80140803fe9008644803a09571ed000018801a0823fb100009480545d290c00be08002a1009900800208000e9080032b01757d005a1271a8004e080552b0009d480b208023d500250883b4080f9610058e080a20e2464004423622401d897acac0020080062f053fa4803008054fd013e5c807861984c000c088e55f00004480162051d0002601d0cc002a080040f0152f0803608090370040548060080005904696c807814f1ec003017efc4000c0807a1b013064800a080052708007450054790008aefea8001c080009515900080485dcab0003c01a80800c60800b2d1db4c480300801aad0359c480020801c4b0020f88076489894000e,
  0x800529042030803e0801345417544801e0801ddb0020a8808417663000b411b2b8003c833b3000a00808eab00039080621a0b9400be08044d7019050801e08004d5007c7480e055798400249b7e2c00040801d1b01de1480060e49a8004408008512462f08016080109d0bc0ac80120802ddf0057c080fc0800083080023b037cf9018861edb8000c08006000ee0c0eac00060e6c88026c089f5c500002080340801051001f68803c08001b7029400800e06cf94000a4934d000ec1dfdf8004e6cb33c02c20803d6f03f07880f008006850cc0788008294bf8002a5921b400220802c8700a470800e03a2f4003453535c001a21e91800360800c5b29a364801201dff8001e080e2d30072a48010081f25f0004d48014541f540028085b3c007e0c54480014104510012008021f10067f0830402c6e8005601d7f4003a,
  0x8468e90002d880060801f4b00097480300e20fc002208045f700907881b808002ef013958835e414834031a0802d890968a88060083f9830005a8805a075254001007317c006e080013708001f3082619004e08018070019cc80040d61ac00023adf60000a08c1871000054805608003a100b0e0801630165c00bc080080f00e89480180800e27048e84800408039250006248042632ac0000e039c7c000602e3a8001c080e1c1000ba0807a2a5b54003608013af1d9780801008028210118e0809039b940001801e1b00098081315d000a60807e1342dc001e082058b00011881b025b7b800a608001e7027474820a08003b30f92b880480801b25007158817c08001e736a4e083ac086388000808003b9024928805208003050082748062080a7e30004108064080027706e89880024165e4003a08000f18586308030080019900c090808c0c39f800180b65d01000008802a0b437c0022,
  0x80149f002cdc80540bccac0014080188500b00c803029fe3c00161ff200014c03ee2806460813ad70021848044582d94002808134050000cc802c637d2c001061890c0078080686b000a74803e080620900c62080c0a70fe0001c08000c5356088806e080557901a93c80120382d8000a08001bb231f8480780801d351cd0dc80320809e5f000400806a0800565002c9480b40802501041ae4804208000a701be40803c08428ed000168804408006530031408010080357b04896080060807a05010be4804ad49c80009c08021c100377880be01fd4c007a01f868012407a6d0047408003a10151988126080155f1588a48002d6d91800126022ac001808004c1023f0c8084bba5540006b538d00072080b9a7004e74802e01a310009806f580000c08018a700a86880408df3a8003601d5a400420800ab53f2bf8800eaf708c000a2948b80020,
  0x86eecf00002c8088422d9c001a021b60014a08e704900006480c003fa9c02682000007be3e0c83e407f5b4006c0867f97000174800c08107950002dc80c60800241035178801a44df740048080012508001b101534d001e0801079007dc880220800ddb04dd54809208013f30019f080a202255c00060801fa5026c8080160846ad10000b48026080098f002678807e0244fc001008009230ca5e480620804423014ab88016080040f343bcc803208005cf008f988040083729d0001f880808d21080012b91f2c00225ebf90002c0817fa5000188800ac1caac002a08612950000f080a801fe6001220805999000f74831c0800e750029348332080bd8f0002c0803401b7c8003208006b909f79c80420831d770001908120bc20900084045718000a08039010006cc806e080a81d007fa8800c08000e5037520800a080035b005cf48056094ea000221152b40042080028701e978800c08007cd0589808012,
  0x1bcca40096080062b0025a8800408028d50324f0808058c75000340405a8000e0800871002fcc804c0800a6f00984c80240801a3500189c800e080056519ec70800a084d74f0003e4803055ecfc00020809f23004d98803a8c8e0c00120800bf515ae00804822db50001279971c003678c7e0003c08a0bf1000018806c080fdc900261080129d8e4c000e08eb0e70000108022ddab4c00c0080041b0099fc80262bc7c0037008007c3027de081c22ae03401dc080a4d10017cc814e0800115269538803808009e3005a588030897b38000608359470000ac8052080015bbefa288020022a18008806382800145c6e900018080177b002fe0801608001b709777c806008002ab6acfd4800e080030503053880c4037230000e08096d1002234804cba7494003e036c20000c319f78000a08019c700225c800803412c001602f56800444011100006,
  0x80031d1990e0801a080073701cf6c801e0800c5f009190800a0804a8100042c804e8fc70000146fd688002a125e9c003002287c003473df7c0018080008937c3d4801e0802cad009a50801e047634016a08002690427c0831602682c013a01b220019003eb80001e0855a5900015c801a081405d000370803a7485fc005a08003d7019a88802c585970007643d15400f208094e700e5c080100829b55000060801427eb28004c08000ef0139e0801208005f3bb55c4803c0804be5004a04802a019ef0000808017f5060560808a2f71dc001e0800f53002d508028081ace10003c0801e08009f5b34c3c804a080384b00fc10802426aef800ae6e2b44008a0800a7b052438869c08006bb1a9480801c08003d17e6258805a08002872241fc803e1768d8001c0820617000f6080080806ff500a0f0801e0ddbe40040080001f080038b1c365d0030874c740066032e080092,
  0x80274d0164d8805e08000ad116f04801e0bb1d00048080305b082320808604a804001c0801b0500113480a208001d366fd68803810a518000c4c547000429680cc00280800e6b003924801e180000d080002b12144140360800f7f00fd4480060476e800fc08010c90179d0802c059698009669c6bc022c08b70400da02a2c0044e0800445009204802004d03c005a08017a5008bf0802e08006ad080081500270d0006080232701ad78806c0801d4b0612308038080022313a80080282388f000964dccc40050ac3c24000402334c00420804eb50004c880185eda1800020800dd51d4fec801008004cd19e984800e0d0da800040c3ea0002c080083f0023d880e4080006b1cafc0801208029e302bf24818c04b87400420800be9025d00811201acdc00060806e81001b3080180298e0004226c24402000f3184029a1fd4380052080463d004d948012,
  0x323c000580802ea30723f0800e08003a10074bc8034974f3400900803a790011f4803c394a4c012e08077ef00a988802a0812f790000c480120800d1f16d1e080460589bc000817abd400240c03f25000004802806a8fc00065452e0006608fe03f000054868661452800c60801d530e108c80300800d3d00377c800c080103d56992480400838f0f00006c8060134c64003cb4830400083f365c0034080319105768480140ce914001208001a308001d304e1e9000a081e4db0009e480ea0800c5b150f6080027a175400c408025b10156e4804a2bb8000018034870000c080001d271168801c08005d1046f80805acc852c001e01a670000c0b812800d4db65b0001cbbe798017008041bd000fb882d0021e9802dc0801139004060810e17c1f400540805b1900275c8006080cedd00019080280800b5d873fc080121b1dc4000c0fe4fc000e,
  0x6fd96c00247a5c3c00420c5528001208034d30230fc801e081c80500047880460a2b1c0002080b26d0007d8801808038cf0442e8804c84a8300008078b2001f62fd9b4001407634c016ca1c5bc0140036dc400c401ec0c01d0756bbc00188e9b14003008008ad03ea94807808280b700008c8048080052fb67ddc802e23aba00024584748001a0235b400220313200014081961b000368807808001a500b8b880be080062b56eefc815e0444b0001008000c50e3a30800e080a8c70028948004080076123741480361516e00002080082100dd6c80f00835c1d0000f4802208002771214b8812808094690119f8810016a8c802c4093660013a320054003402aec401280800cb302edec803c08000e304a7f480120801bc501ad9880480800b7b1a9078800c1facb0000a0800a4900168c80500843ed900010c802e47c8200110,
  0x18334c0052b63628004e080008301b71482b4104194025c0e27dc021205e8c800160800853143bec800252c328005acd3b1c0042080007f08000bf1ef861000c0643480078087f17b000028809485e930008469232800084077280022080062f00960c802401a8440036048ea00074019e6800180803c4f00641881020846bb500026c8016080756b0065e8805c06566000be77d41400a82e329c007a032b60000a080e5cf00051c80428e834801a403b88005d602331c001e08000ad0394c8800e080038b00dd44801810279c001008009ef002e74800e0803623000b508030080092f001a9080360812d510001b480240812f0500053c8082080630d0009d8801208003fd0045548050080dd89003bd4801808010e7000f2c8066137f38000a027d2c002608003c701554880280805ea50005b880920806791005c0c8004080844f00024c8014,
  0x80a2bb0007ec800c08013bb00747c80c0080142f006abc801e26f028001e082343700024c8030d469940140527e840022080091d00c0d8805a09fc3c006c08000ef05dcfc803e080094d107e108060989770003c0d4af800960807b1900c97c8106db62a0001a08007d30073f48006045b60006a02c4840012081210f002bf880380891e2f000038801008003fb2cef98802003a018002439c85000f402f6580084088ea9b000120805a4e20ac0018087f97f0000548048a52ae400780807bd30028148152081171300260884200800c95025538821c0967a0001027e340001e0802b99001e3c800c080103d032d6c8006080210d087360805c025aa80048cf84c80034080107b00bb50805a30533400080c0a040012082218f0001b880be04769400c801e974001e0803229002a80801c993438000e08001c108002d70544050016080003d0daa0080da,
  0x25e54001404c964005eb6ede8006e33b26c003a0802aeb00082880a869994800141696d000f4348d0800560807243011e7c80900805a4d00029c80821a8008002408006f7b16b10804402df08001e0811fab000f34804601b660003c254b68003e1933cc00b80e79fc000e286be000f460c19800840805d31001290802608009eb0c805c82460888429000038850a081918d000194803a0806f8300033080388acb60000a0801b5901b9fc800608e5c000060806593000ce48072715f500018080669700246080021748b400543600440004080008902fdcc802409c12c0030984564001a6df8b00006028ea400be080062f415338801a099484f000014801e0800e210321b8801808016190025488076080c64100147c803c08031c300627c82180807a2d00f1ac808408001bb77d454810e08004430037f080348bd3b8007e,
  0x4921d400ce3e6c0801aa1f1224021606bea80054083358f00052081ae08006f100f084806011f874001a0803a79004330800a0879c0300003c8014080010101a82480520801837056c108020080061100ef50806c6992980010080e0710067c8802408016e1005f10803c08141f50001c88026080079f12f634801c08000df03305480a2080003b4c4610813e08b77c019a3c5c80001c080028302ee1880380800137aef93881bc19a26000400bb56001220800503080050b00ac0d005a03c03800580948180014080002908003592361d10052080d1410079148150082e92700039c81500889a401080969e4000e08006f1030a00804e37a1a4000a080b2c70015908062d776140034080011b33318c800e13a90800220f72b404260800293080067f008779003c0a5f00000808001d3008d50802a32f8fc003c08002e306188c8028080368b01011c81ac0814345000cc4806608018df008570800a,
  0x80dded00169c8052088b0570000f08090087030003614b9d4002a8a68d0007a081a3530000c4802ed2ba0000aa0800b2d004c6c80046bfe5c00206e447c0018080970d0034b481b40803b5305393480da0ea8c8011e08100c10013448032080882100131880160800043080006721f8f501e20809c650056c8810608003b91dcb74815e080055d1cd140803a53e194002a08002e315e838807208011590026dc803629206800140800c2f00bc80803c08007c3c401188060083537100006880ba08015bb00301c80180842a40160080d6c30001a482a00be0bc015e08003550db418809c18000114bdf90800c0803a67001b58800c080047f27d88080160801ca300081c8008080d0ab003a4c8066080055104f2e8802208035c30645248002058ed0001608073850026f4806c080057702349c80a80802cdb000fcc8060080085f00858c812c2ce43401d60841a0d00026880180800e2f00af18801e0436e40028083367d000114803c,
  0x672380034080049301de2080720651fc0062080246b001378802803b4a8007e080393d04dab4801e55ad30006608007ed011ae480681740c40064080038f08cff4801e0803ba5004050803c9ba3a8006008025ab000708815e127ba4020808035ef000c6c806241dda800cc08085fd000470827c072368006a59b0a400121d3ac00042c36b7c01a6080430f009290805a36f4fc007c08024790b385c806801f5c400060802a6d001ef88004031e6000187124d000260a2f8250000148012264a400052024cfc000e6e3900003a08004ff156a5c8024080139f2717ac801803a86c004e02adc80072080894d0029dc863e080004309fa28801c08016bd01bc60800c0800dbd0028688020a10de8004e080076d01cb44800a0803707001818803c080050909b5e08020088ee000360821b750010dc809a080023907b780804ec272ac0008,
  0x8003cb03fca080f40800d690040088012024f6c006008003b92a8904801401ac3c001604e480003e14a14c001c0816d290013ec803c0808ed300954c805402e68c005405b1dc0020030c8c001c08095bd0003e4800e256130009c7a1238000a02a7d4007208003371fddc0806c0800d4f0f3d68801403df4004c605963400247be064000e145150011a080576d00982c803cb90dbc004608006f726f7d8802c08153910007c0803c,
]

theorem S0 : RSFrame.seg 52999926000000 52999926997844 0x410400000110500114000114100000414410014410104104000000110004051045145011554455400455510451441455451551455554415550415515555455555555551415555110451555541551555555550455555555551555555551455551555555555455551555555555551555555555455555555551555555515555555555555555555555555555555555555555555555555555455555555555555555555555555555555455555555555555555455555555555555555555555555555555555555555555551551555555555555555555555555555555555555455555555555555555555555555555555455555551555555555555555555555455555555555555555545555555555555455555555455555555551555555555555555555455555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999925991808 0x0 D0 8063 = true := by decide +kernel

theorem F : RSFrame.finOK 52999926000000 52999927000000 52999926997844 0x410400000110500114000114100000414410014410104104000000110004051045145011554455400455510451441455451551455554415550415515555455555555551415555110451555541551555555550455555555551555555551455551555555555455551555555555551555555555455555555551555555515555555555555555555555555555555555555555555555555555455555555555555555555555555555555455555555555555555455555555555555555555555555555555555555555555551551555555555555555555555555555555555555455555555555555555555555555555555455555551555555555555555555555455555555555555555545555555555555455555555455555555551555555555555555555455555555551555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999926 * 1000000 ≤ n → n < 52999927 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999926000000 52999925991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999926 <= b) (hhi : b < 52999927) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999926 52999927 RSData.cov b hb hlo hhi
