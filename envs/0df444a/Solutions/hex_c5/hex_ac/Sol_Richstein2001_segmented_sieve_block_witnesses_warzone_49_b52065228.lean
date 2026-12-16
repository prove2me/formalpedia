-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065228
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:40:55.085109+00:00
-- url     : https://prove2.me/submissions/dca6974c-1a2b-4000-83ab-5ea4b0653777

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065228. Every even n in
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
  0x3553dc004c085cd4001a080007108001a50978390046080570b02ea04800c0b373c002a270c3000268bf48c0012d65ec0001c0ab198007a06bcec0046080011908cc58800c348210001e8b6ecc00060801bf7120af880060c82a4008c17948c002208001754404c080200803ae5000500801238c864001e08140090006a0802e08014b1000c3c80421aff40008c09343cf00002880540805f3300e80081a8154a70006008016d319845081e627584401fe080052f02a378812e0800955583e5c815609080c500002080ba08003cbcd7ecc802a0801c13000e0880060807d39004ef4802a080004905b798801c08000675bc8c08054034ab80056080c0b30002848022081412f002358802a0733a400082428840088080160f00611480a21aa810000c2321580002020b7c00060b31c8000408018d1092ac08038308f9000640254b81488,
  0x884a00078146130000c08000ef01c6f880aa0801069007b7c806c0800bfb00193c802a08003b3252b9880302da348001c08023f9061d40801841097001565ec1640006080035f33b8c880120f498c001a040e80003608011d10090048070080024b75536480aeba3eb8004e0d3b84042c080517100434480de080161b07d0588092085d79300029c809c080bc23000b8480300499fc002a0800943002a88804e080aa57000d4c802887582c000608008050161a0802013aba0000c9667a8000c03aa50017a0809f8f001774801071166c000e7e00800060627a4000660226b4002208001150800329011311006c064e180042361c2c002c0ad80c002a0814629000f88800408ce2d300006080fc0800313166cc88014038680024c0808c6f00041880f64f9d840486080a3c700803080340907edb0000188006080186700111c80180801b370089ac802c,
  0x19cc08009e0fcfa40286080010f0168608018b636700024080075112e1d8800e044e3c008808002a5013a6480422b3ed8001a073ab4001e130a380016048f84006002a8f400ea0f1b480014d16ae000a808041e70007308028080033d8bb00080300cf7e000148f924800400801c270009a8800285aedc036c29f02c00182114b4000404d99400360800cfb010b788042cad37c000c0802d61018aec800c088ddeb000024804208006173210c0805a89aa5c0036080064d1696208002080425b00b4f4800603a250005e080049358ec5480ba8a0a2000f866bef003cc0800fef001978800a080074f2055e4809808388bd0000c4803c1fcacc00060801d890015d08018072520001c080004708002c503eaa9000c08003a926c0708042080018d080031300bea5006801f0c40078489d0c004c06e7cc0024081c2830016a48006,
  0x206fc001208004ff0040f0801e0800d2100d90c8016080bc77008d18801e01cb240122081262b00020881b0080743900035880fc080101f001a50800a08021dd000714802402af6c000e145ad80010081056b000d9881440804577002bb0801a080da7d002c9c815c08aae4001011a78c008a2edaf0002a08030c70047dc80600804627007ecc80360a5810002c04e4d8003c36c70000c40c7fc8007e080184300173480800814f530001ac800a08001a500ac9880ce92e0ac000a090457f0000188018d71138001a0bbb1c004c080026504446c800c0843e6b0001bc8024082c8c9000084809c29e0d4003c0802363006a44805a311c880006045894002a0802659004de88026c529fc0040080089f24c654804e08001b7c71310806008000ad02f43080240800a7faadaf8804208001df0669cc800e0a65867000008808255e56400ae1196e8001408031ed006a00804c,
  0x80050900b1e480300800aa9006d1480140de604001608007c90e9e08804a080e903004b448432185f9001da0800cbb00397c80309bf08c008e080472302868080783c9e10007e080e3570007a4803e080fd990002f8801e08014b7006ff4804608015911bc15080120805c8700093c8018080080f005f9480060802197088290806e0814c750024ec801008002a5015a14801227a1d00032080e9d700034480167d96400006daa69c00300eef7400420800c3184219080cc08007db2695c8800608003ad01035c805a080074f009618803814967800780800e2f020eb88046ae135c022e080010d19053080020803745003c648022019a5800609b2c38000e4a8e1c002e088461d0000f08012080983b000abc800e0329f0001e090d8f1000034800c080166f0233bc807859c61400420d973803a008dff2b000018800e08002a50cd19c801c081f6ab0006548026076f580028095c7b70000188002,
  0x25735000160b5a1c004e080004706d008802a09a65a900000c80740802969000d848016080083f024d80807a08105bb001e948006dadb80012c080013d03158884380801ef70d7488822e03896c002808049e101e7d4801a0803ec5001538803c0379a000100300c000080806ac10135508028082694d000060802c080023b194908806408042070081c080200806b5f00088080220801ec100a4f4803c3e7e1c001808193f100009c80300286a400620800b89af6fd080165b6e54003c080096b002724800805ae3c003c08002a50760948022080433700cf0080ba0801537004a048006080a0db00108080441c1c38001008001b16acb18816a0800329080038f007365003408012310088ec824c7ea19403f23eeea000d608199e50004a480080803fad021274800a083d70500009080380809dc30002e0802a08011ab001cac800a0ca96800720805b790017dc802c0803bd100347c80360800c9d003e50800caae708002e,
  0x34f0e80066189a84008a069ab800ac080038f004fb08068080332b0021a081fe0baa64030a1174b0002461f8d8000608005170a04dc804e210060007a08599450000c4800a8939e8006801dc98000a0801acf000b1c80380406c4001e022238001008003d708006a100403900501fe89800401c5df800680804e9b03b888805a0804e3d001bf4800652ba880012082f3b70000c4804c0d57a40006545df000061aeadc005c0827fa9000af48006080860901456081360820a4d000684805013aaac000ca97824029208000ef0800905012d3901560801b6b0c60fc82b203a278002c095ef0002e08002c501fa04800e080a5800120803f3b00b4ec80820800aed194eb0800608006410046448038080064700d8bc801208077ef000fb080240e9cd8003c08052db017230805e080005308000e304fb6d00a81ccb540048080aee5007ca48020080018d020b4c8012,
  0x8002bd3d5acc802a08a6115000070801e252e5400100804639023bd4806e080023b078ad880180802831001088804808003df0cacb8801e0800d2b012b8c800409c3b4003e02cee801cc08000bf029b80842208002510091548018027e6c002a0e05e8000a082496500009c804e136188000c034f5000780687000006870a1400500835aa100053c803608003fd2c9308806c080089b01cd50819659db64001a031030001e0bdd340076081d6e70001c8806e56888c0100080065b31abd4800648be200092a288ac001e931340050e41b8fc00120806401016e00802a0800107019b0c80060800223080037300bd61001e08000431e01a480080cc03a9000004801e0800a7f0434788052092e53d00003c802010f49c006c084573d0002e4803a0801ff300eb98800c0800599019b90802c080017f02ace8801e08001a3008d94801c080055107680c803c24fc54003008bb3c0062,
  0x4f626c003c0800737005ba480860800cf1004c1080460803235056b5c80380844941000064803c0818a5d000a3c8016080f38b000570803808032150037c080642ff0e800020801ea1009434803001a5e400540823c57000074801c080af57001194800c05c8bc008a080425b00fac880a409c1c00060080004705b180801e080009d01fb9480e40b34bc003408003b9162c5480e008804dd00004c803c08132af00055480821690980008022a18003008002f5008c788082080284901e83480a45a8bac00f40802e2500eea4825e08008f9035418807208014b7144d148060c2592c033e080050908984880060644740012080f5c90011788016080058f7199f4804e0cdc200002ab1abc009a08015b5003768801a04cb94000a080078d3f3720806e4188f400281a447400181c386c000e2fd0f8001647df9c001e08004c70af500801e0801a3f01c14c80140816c9100026c803c,
  0x80005908001250ba2810054b9bc28000c08000472a1e4080060800cb50046b48046084b03b00007880080800d790033e88016080011b05e4348098089707b0000ac805a7992c8008e02858400120949db500001880240800eef00198080320801d87005194802a91b9c8005e08002410304148324084122d0002c4828e0bf508000203e234001e08001fd009c28804202ee14002808096fd0032dc80b6080ab710001888012032a6400720dca600024057058001e0807af9000514803608014a1000d908018080bf6b0034008018099cd71000010805a08020c502bfb4802e08007550228c0804a080154319579c802e08cea9700003080720801aa70016d4801a080c34900027880e84929d8013e1f0c2c007a08009ef042e78801c02bbc00072721ee40056b4a97000844c08880004080358f003f60802c08043270023988022080033d005d3c8114080a05b00039c812808013c3001bd4810c0829c990001bc8210,
  0x8000c10a4af08060080073724555080380815d93001d00800408003d703b2f8802a08000a7074ff480d23800003bf8b0080c202884c022e02a320000abde13c001a08006bb010ef8805a0802159000a54800a08003e59dee708050059ff0001e0804db1005b64800a080016f0800377031b6100420802947003b1c813e08380ad000720802a0806f3d0028bc801a08011e70328e88018080009708002a50176490036d16d64008eb22960023a0802113030bc483240800c0b8a0f3c819e0e971800a2080001f265d7c802c03cf34000608001010800301082dc1001208003a100826c801e0587e0001e081619b00120480363b4b18002a02eb7c000608001a508004fd023a29001e0811a25000424811210d5680030084042900028880020800755080e7c8012024f500010080023b3a095080141b4138000c2b417000ae02d7cc0088080867d00af14802a08017f5016fb080380f782000060800b651ac1f4804e15e3f8009c,
  0x293f000220828ea900027c8014089b76d000034800a0a8030000608020510047ac802c080195b078634801e0800517434b1080180802ea500094080163c156c00360801615119cb8806808003010cd83882440808f990012908222080114700248480a40800f59013bd4819c0844365000084801e081fc0300099080060826f410007448078080205f0c5454800e26aed8003c30eec000420b5d74004e08007cf2a25a080d80285b000ea77d08c0004a16424003e08594800400813db30002288068080164f001f7880460248dc00201a017402160802f83078b3080b408210df0000b88024080c09b003e6080966c2eac00580814bff000c548012180ba0002a084593d0000fc80060801e890075c0803e84a6fc00220800097060f00800622e3cc003c080002908000b305fdfd02a24e296800289892080036c2717400360800761009cf080805e12d000120aa254005e,
  0x6abf0400360a82e0b000008802801e88800061ec8ac000c1fa07c0068037cf40094080006502d96c814c080017500f56c803a08000670800653051a81028a081460f0002a4801c516a44008c01cb7400640802afb003f848030080b30900066c8296080033b0a0258801239817400ae59c52800a0374988001a01b8cc0018025fdc002802c3f40012080025f08002930096f1001e08004258e72a48020080a12900448c80240828099000364800a0801343376ea880563ccebc0010080166f000b7c800e0b86100018080955700224080ea7640fc002a0c5c18004c08001c1050280804812b7f000140aa78b300000880280801e07001b1880382806880034080021d009060818079962003620800a6100a8d480282dea24023c0800ae7062f6c811a080062f0063a080d008acc000200803f59000800801c110ce800243c318000241cea980014,
  0x80048b021a3080520801e1700c56480ce084bd2b000230800c55a4b801ba90abe4002408086630001a48062045388002a9ca7fc00220802d49009b4080360808ab300158480020e605000167ed2fc003c08b8cc0042184218004a0803afd02eef480b26f54f000146f7e0800540805957001f608042b93d04004608000e3565ef08002217bdc002826d02400500823da10001ac808209024d9000018800c3470400080080349d00c2c0802e100085f001df480b004fdd4006c1c6a2c02260710a00056ca433c020a0804d6b000e60808253dfcc0030080010f087144800c08023f300e0c4801e080043f008a48807803d6f801b6bf9bbc007e35ee30005014d31000100802363004dd0803c2f9ec8009e06add40096269590003c55c4a8006068c0f8008a080092508a26c803c0204d40024,
  0x49fdc00040800ed1001a648014080035b004e1480106f1644001e0801145000cd88090070548000c08d5d000380801c8109db2080187e1ff0001805ddc00004080049d015498802a11c814003659cb38002408044ab000570803c0942dc5000018801e06696c004e0800dcd016f2080440869a9d000028838e0802e0d001cd480fc08001f3008c7c8228051c24020c2f79f4000c0cd0b4005a022150000c08013f3004258804808009a910bde8803c080446f0159d080100d51b0002a084377700009c801a022c28003407b66000508d6440000a2ecdf40012066e28000c08000117026f08020080361100115080060830c9700077c800a089aa990000308018079560002a08000d30800907015d2d00509c1e1c021c63bfa400782de4bc03ac08008210227c480120800fb311d768803c3b631000062c3fc4000e065d68003c,
  0x1ec4cc00d2115058001808012bf0029c8805808004c7058ab881221deeec02be08057ef00d37881fc08005270480c080da08002a50413fc80f003affc0016080080f459180809e0800c730b16d4c05a0800709006a90805808003ad9cc420803c8bb108002a080135706a89c801e741dc800361b51540050081ba0f0019c48010080002f0c330c800c08048130003b480080941967000014806c080244d00d95480060801bd705d0e0800608004e10036ec801c080181300aa948006080198109be50805008048a1009df0800608003d7c2f4d4803c6e2b5c004e0800da3001cf0801e1a10d4005208001750478b080304a133000240803775004db880060806b5f00038480180802303068b2c803c080097700216c8062098cd99000010801c1034e800a4080ecf5005990843208010f1000f0481449447dc0198028ab400461a1eb8011608004d51033848034080009508004090211ed000e080094949deb8802827f6d8004a,
  0x80073706ae84803e0800883040cf0802e0800083024a2c8110021f14003a0a53c00014b70cc8002a09b374001208008e935f3e0801e080060718095c801206b5c0000a2ed76c0020081fd7700026c80160804d270212408026052db40004080002508001c10678b500500824a5b00012480e2080037301c63880aa03f55c0124400e54003c08020e701832480240801b2f009ad4806608000fb08001b7035521035c080c6b90020a8800a02619c002045ad540006080103959d4d8804c0a95f000680800481032060803c0800b1b608248800402cbe0008408022e500ff1880560940fc02b60861c0001a065aa400280801345002ae48020083c059000044801c080213504787480660574f80002813754002e0802b4f000618800c08016cf01500080f208194bd00146c8018080007f01e70c80340681b4002a2a393000020806f1f00145c80289f8e8c009c0800293080035f0122dd0014,
  0xaf470007260e5d4019808d779b00003c80de03d50000420803f91000c24803e080003508000d30c9e01007626badc003894ed0c00060801b23000de8805208d96c031e0804ce7004a88805caf3300003008021d7001220801c1c4e08001a08004d5a14e6c803ccd13bc001c080089f0045cc80800803e57021d0480180800dfd0149e4808a0800053a3f94080061f0ebc00ba08062db0004c08004080543b00463880560801669003be4804008c2ec300002480022f26280022c3441c004208000ad38b44080e6693d7c00d0251cc4006e0800ce3029a98809c0800581028fc081501000025362fe0801642ae6c0008622924001241ccc0001e0705ac005208493730001e0800eb6b21c000437cd9400060805cdd0004508032080b48b002d2c8004042a740036080183b002da881ec080430700048080f8081c03d0004d084cc08001f700dcc8801e14436c0048,
  0x12eaa80030156948000c054150001408006fb0039588028158718008002c7c8001608006d30556a48030161a5400180b0814001208015672b46e880300800283011fb8808c3d3700006608000710800083049355000a08005577b6060800c21f468000608006a30622a4801e1e80400042080092f011934800e9dbfe00054d93288000c0800c25007be080640a5408017601eb240456080003d08004fd093e0100fc7a59b8007c1d73f0007e080039702bc14803208035bd00b450802a04181c0028227604000608001e7060300802a08013af01359c80320801e4f000988806c0b9db000c408000c793e11880060803b7b004074805408003e51aff94805a312a8000062ec94400680ab4c40058088e7bd0000fc80c60800f4700a48881340808ec700970080101b546000324bef5c002808121a5002034808c026adc001208000591a6a708010,
  0x821e5900007480160804b130004b0800c0340380008080ebb1006928803c082ff0000408007f75acfd8800e2be0c40042823448001e08084470015ac804202fa5800223d7fdc00620807f430004a081860802beb02c294804217713000e29a32fc01525cf7980048080015d8f4c68802207baa401be0800fd3000e688460080018508002cf05c77900260828cbb00092c800abe46e8001e0800ae50019bc8014380c8c001208003351823b0805ec3c4bc003808a8c4300006480a2080da8d005440802408015410c1cd88016080257300909c80180869afd00006c80360800c833f2b5080020800059646e8c800a080cbd50007f880d2080059f03492c801208005d100ced080661b77f40078081861f0001a4800e080289701320880100800119199c688018d2f64800600800065080015b065dd9003021faf8011c0364d002640801cb507989881c808036cd000c58808e081196f0000cc80848aaa1c0006,
  0x74d2f40062080448302c300801808012b3009170801e0827f4d00034c80280801e6d025fec80420800d6901e6c08014080025f4271488052080eb6f00111c80b608047bf000f38804608006fd00348c801e080018d601740807e080b68300b394815e6b2198003c271a30005e080026500c35480bc080011501525c800a05bab800023f6afc0028294bdc002a08006a301d5e0804408032630232b8803a0800161034cec80f20805323000440806a08000470bf58c80ec57e43402e808043f103eb3c817e084baab00007880022ded34001c04ab8c000e05efd00064080121f024d0880060816a8900021c803c08070630006cc8018469c44001a08001190139c08012081066d003154805e0800281080028301d8e101380800b9b00ddd081d408000c55eb978801a08006830069d4802a085999900014080464ee79c00020801c19002f508006080719501636c800ca7204c002208003c700586880360800e75002d9c81080800a5700e43c8038,
  0x8293ef000830803a080970d00954c803008086e900663c800e25498000160d4eec0036b1919800b00807c19001948800a0800f0b0bc1548018c565140002080015d04aec0809a080025700a1c480d20804ce101de6880bc0802a2f00239080700801fe701c7d0838c0801aa70082d8800c0412a00036080aa810007fc801008781f10000848024187be4003e0815edb00011080a608004c1ceadd4804808005b390432c8008081855300257c802e4b5d1800621318f4011a170f90022e080005902dfc4800608002e708a238802202e7f4000c080376101626c803802dc1c0046043cb0001e08359ff0000b4804e36853800065cde04000e080009701927080be993e0400ec0801c450af17481021f30b8006a0801b05000bc48014080010d08002cf00eecd008275f40800360800761009f6c808408001eb010b0c83fc0800d55011c0481403ff9ec0012080080501e368803080bb280082,
  0x8887f5000064803a0674a000021987b4000a0800511005118801e0809c35001d4c80c803ffd40028080ab05000b7c80020db3b800520802c390309fc815208000ad03752083c00800b1500152080480809f61001ed0803aca779c0002020cf800ea060cbc001608007bb05c328804a08031b100b21c801c0b05740032090a7800340801a7b03fa808036080089b01fddc801a08031270051208054080015b0204f8801802865800580801faf04ee5880120803d33000a2c80660800269028c0880961fa3c4002a080033d0850388084089183b000060803204448c001c08d25ad000054801208002570104a080a801c71000d410b9b8005e3ce6f4037a09fe4cf00000883520823b490002c4804e08212d50005e88152884d34000411b4c4001808220df0003248096080059300b0d0805408006cd02a8b8800808050ed02c3f8803c0596000030078220000c367ec8000c,
  0x802cef00066c80660800cfb46b390813a01affc004c11f034001a080079f02a530800408056710003788018080354100e59880184bce880006cc8064001a3390b801ae08006d90081fc80aa098048003008087b300030880340800137015b70804e08208e7000bac8012094e3000260800cb50055e4801001fa64029a0801c45008f7082c0080010f048f10807237096c00483927a4005808030a3005d9c80688a6aac001c6c62f4001802190c000e9a1d58000c1273c0005425eaa800280802a9d0131e8806c08011fb0079b0801242de0c00480ef0ac00260802d610073f082ec081c47d0000d8801408008bf5657b0809c09a1f800e4036130008408051cb019e08812a098f7c003c080013308002b3031f45004e080002908000591d01010162cf9c6c017c023c54002808005a701314c80260280d8006408427870002a0801a080300d0156f4800c,
  0x21c48004408019510fe450803004cc70004e977e8400360bd4780084080004f08001f707b88102f4057aa8015608a5bcb00005c8096721540001c08008e900886881020750540006120fd80056080ca3700391c800a08000ef01c368801e1140cc002a080a56d00031880d8668e680032280ad400e808000f1499bfc801208004a3018a2080661388dc00900807d6300be5c802c1001b40004201bac00240804d8d000804807a1fb238005e9c9f6c00440db51400c602d938000c08001c1080020b0633b10012080227300691480dc0801aff0807b4800c080775d0002dc801208079f30056b880323aebfc0162121ed0040208010e75305ac801809743d900001c80180800fd90eb48c80820a276800540800abd029820808c085f599000188801e080030103a474807008016390c08ac80080800139553c4c801c0801bef007f44804e2284c8001a17182c001c,
  0x48a20c00260804c570003d0802883c76000240800b57401ce8807e03fb640036080e84f000cf08096080058100444c80540800151019644800c0809995005034807e07438800181d0028001a094196d000014804e09e47c500000880220800c6d00681c804e08001eb043c38803c04641000260814615000d2480163b0cb8006e0800b15a418fc805a0a638800b20cfce4015e17db4800280806ffd005838801a7a774c000a02faf0003602034c002a0808bdb00d6b0801808001990800281016a41001a080071f007d14802a0801edd0c4918806a080c4330003248060080060717040c80240800fa700ee5c802c08003fb02657c80d20802f4b00206081d208012df001464804e08018fd102360802a248a24000808008ef141274806a08000830529088060080020908005f300d639001e08051470049d480621c4a2800b408013f30089c080f40bc11801985d46980012047fc4000208002e30908808004,
  0xd25f8005a29329c00340803d97022254803c18afec0044082188f00014c804804bcbc000a0801499001068801e080040f06b79c805c605b24003008051a7000ba4800a08005c902283080480629a0004202160c0014022ec4002e081cfd3000af88008893e18003c0b5c90008a0809f91000f1480040800bc3007344805408016a90ac764804a084b83f000128801e3cbd94001243a4680018080481d00f8188108114da800544f1110002e906ad4006608001df08003df015b5900e608348e90001f4806602af50003409440c70000188018476bf8003208002a1035edc801e08199cf00111880240856663000110802208003d109246c803c0802cb300144c805c0873e8500008c801808002412f24e481fe08046c7000bf0821c08038b7014558824c121b80001209626c003a7c612800360800167080031300e55d000608004d50a971080180af440002a100002f4e585c8078,
  0xad03c00101e62ac00b6c7bbd8007808165010011c881200e99a8007008003770120d8802408003010579c0806008009eb02b380803c3d276800c808006fd01e128810201d1c4028210787001fe085817b0000f48042080025100e8d0800c0a56c80010080a4e1000768806e06a424001690de90001eb9733c000c080329f000d14804208836bf0000a880422e0d6400082d3b8c003a10000530800071040291004e02aad4006008012c10cf294801a151e40001e08007270063ec807609dd8d100001880780681d8009c08015c50026108018082ccb700024080d80803af3009f3080122676fc0026083ce9f0000a08072080582d012f44805a080025700c15880420adfd4005e080041900562880240b0b8000500316a0003c08003a100c1e88022167a3c016e0825817000ac8802c080193303b2f0857c6e7308001e080028300e97480548b9684007e,
  0x80635f001a50800a312fb400b608004a90048d0801c042df8002a02bb9c01ca248c50007c46b408039e081982b0016cc80e8080092f00317481d608156950024e0801813ecd000ae043ffc00420816997000670802e08327e50000b4805408011e7096f24803045b5a4006e08001190853308012080042703df7c800a08798cb000168800e08014990965e4800a08010a30017288032dad04c0058586b6c005a4361a0010a08000bfcbf57c802a08154d30000c88058391608008c08063f5000cb080ac08002b3141d3884fa08003a9051bec800608008bf0085e88012080518f0025f4802208009e385d37080e4080189d0036d88030080035b04ca58800e080422300091c800a0800d6921a4b8805c0804e3d0161e08018080f8d1000ad0805e13998c002a0810c67000360800608000b508001610209f5012e053b78008e61d964002c024f94007c0801867003d5c809c0802c350073bc801a080015103b1e0801e,
  0x319be800a808018fd00a438801615ab84005a0800b2904c9f8823c0802b690925f0810e5d2b3c000a080020b00888080380800ef90492508004409848003208076c300eda480100232bc000c08006bb269e5c807e271650003602cb5c00420d248000de08039e50107ac80480800f1701b924801a08006f14403008010033a2000264e98cc00120a21700028082be650001e080622d17e40052ae1758000c08026150518a0801e08003df00bc94804808006a30075fc82e802115c001a080bef300025080b2060fb40042084eac30003d8837408001af0800281015b0100240edcf800ba082021b0000ec804003c35400020c2740002a021d1c0058052c74002c0809d3100025c80547fa11c00722aa838006c0821bc3000500800a080002b1c11b4802608005fb003460800406be08001a0804adb017a74803408011450ddff48020180003b048f148006,
  0x80cdf70004c4802a092048000c1e1df00024081881b00048880a208e2dc00a608f494f000018800c069780000c0e1df800200820c71000088804e0800511021514801008006c501e204802c26f21c00a808009a37154e480ac080071f1cd6ac802a08005a70036a882361fdd4401ec08001150156748106c559f8008608014210ace1c80c40800611095f3480320a3f10003a080046907a5ec80061bad1000fc08003550059888026080069d0067c480700800115019a6480361c08c0007408000c50874d8807c080064d04f8608008080bd59009f5080240877480018266438000a0807f390018fc8012b2782000360804e0500051c801a0804505040d8080d2147a1c004812390401b062de2c00760800371029100804e57e694003c08041bd00747c801408056d5000adc800421120c001803252c0110988a8c019e0803ee7002690804c29e0c80020,
  0x903ecd00002080d2b834fc018002a5d4000c08003a122351c8162080094fad0d20830a8a65ac00c801a34400120800e090052588094080042503e430800e08000e908001070ca13d008a0800bb90116c08028082220b000ff0801e0804eaf00c1d4801e0a4448002c0801807013c60804201afa40022b14c68002608011fb27169c808850069400cc08017f3003e4c8006083ad0300064881b208a153700004c816e08054550331b8800c080010743ee0080b20801c090d473c8068080027700c7048010082a3c10000fc80060209a0003834229000b4080881f001888800a027aec001e08006a300caf8801e32ea4c002c8bc55c00060950637000028802208001f7019efc804408020c30959b480580800cf10021848026af819003040805f7b0007f8815810ac38001c0805125034c208024080094d329ec88054080413b0027f0801207b444022a123c680028465ee801325fd78c0014,
  0x21fadc0028087982f0000fc803e1a05d800761a93dc003e02374000062ccb1c00a8081fdb900039480064316a800100800da30145c8801e9df29c002608004e104a110807e0819e7d00096481bc08006650042ac80600f51bc007206e8a8006403bcd00036044004001208000530d23c080120530c400840800119892ca48188082241d00007c826a0bc890001c08011ab02ab28802a21096c001208012c1117180803e050b54006408002690212648014083b23300051480403462fc00064977a8001e2c3bd4005a0800f2906880880800817edb00233880f41a3370001a2c660c003408046d3007134803c251c64008a0804a4500c5b8800c081758d0020d08002394ffc00162e2b40008c64260800041445a0006808356210002b0801c0801e0b02b36880d2100006d10395c80301bf26400062131680014,
  0x6f43f40022080003d5359988032044cd4000a0acb60001408057c500faa880240e05f00024048fe800640806bdb0029a0800e2566840118068604006004d21400c608098c3000198806c0801505061170802a080049d03b1248348080016700ed5480121000293174dc8801237c884000e275f0800840803037024620801008016d9079680802002e340002808044a1000b10805c0d0468026829cef8005008005ab12d838800c40d050000c2439b80012080de83000e2c800608010731d3618802814a55800e64a129c00903f730401909707f4001e0216f0000819e74000220b90c400fe081e0070000808010080011b35c52081801a7ae001560e35bc00180824feb0006e480180807fc300051c807a080009d07ada0800c0ab02a900000880b20800c25045024801226b8c0009808b597b00005081ba08005ab01311c8014,
  0x4df7400016080285d004efc80140d555c00be2d8f7000020807fb500ec0c804602d7e0006e0802fd102341480100800035128b5c835c080db3b00338c8006080013708004b100bda100360800b65001eac805e356d4801d60cda2401420800a6f00193880440802275001ac080101fbba0000c08000b50800167048a09002aa2bc9400060807669007f9880388c6c38006a080004f080006510e8ad000203c7a000249858b8004c13e000000e0999d400244e3a3c00eaa8c4b800a00800dd302b0088024080013d0228c082de72ffbc007c08000f1036d1480560800f6b009da080186384b0004c01bb5800240d0d1000440803419002048806c080440900041080fa080e68d006b9480fe01e980000a026844007e023370007808003f1027d80810415c54800b8081ef0d0005588134080403f0038208150080d4e700440082a00819775001cc080047ccbd8000e,
  0xcedcc003c08000fb040e3c80600817645000abc803808062dd00124c803c297cf400060800773004d30803012b09000183c83000084080f02f0001a8811e08417cd00003c803008435d100014480a21d37d8000c08007570042008042080039701a22c80c217c19802a60802b6f00256c8216080002b080052f0992810040081f2af00120081082d7f5000141fed780010082919b000138803c20a090000208000ad0298c4800c41e12c01361c495800260b39d4000408052b101c8b48008081cf3700145c801c0d1de4001e08038d701761080020807b5f00064c80520800f4f00d938801e080013706641480260800fa7002d2080240aa518008210e51c002a080021d0087008054080906d000d68806805076800183a989803160f8814000c080082300402c802c0802a8907c904801002bbb400060800d13035430802c08001df06eba8806005edf800b808018130040f880a4,
  0x8028bd0007688042ae15b40018222bac0014024cec003a12afc800127b9684003001c0ec0042452df0009e0800e5d00e41480ba2708c00004342d3800060d752c001e080463d01215080680800bcf8e0460801e0770cc00101c5dbc02be0805381002e68829608103bb0037cc8066053470002ed16dfc002a03dda001860800acf006834802a18b1c0000806caf0007e0803a870011ec803c131c840046c8a81000240547f8001a0801931220b6480b4080e6cb0010f4801e08273f1000190801c0800b1b011da880180800a39017388806e01d6fc003408f87e3000024803208000431030008018080030508005ab00f89100ae0527b4045c24291402500800b3f011c4c800c0a04f400120f32a00068080d9f10080f0804208035c30072ec8078080011b85d414801c05cf6400421666e0000e0517040004,
  0x239ac003c08011fb00132c801e458e8000200f884000180801d35135770801c081ab37000c48803c080962f001560802a0a1e20700000c806e09b570005a0800251011344807c080035f1fa1848240352ac40402d65600001843f050004e41e734000601b588008408002ef0328208098339ef00006080172300106c80faa66a7000680802303036760802a1b587c004e037430001206313c0022081bb5d0010c880240801d990b9280805c0800a61063608801e0805b97000284801205def800180810f33003988800a08005578d62ac80080480dc004e080307101c868814408001670a70b08036667e94008e0802e7f0009d880360800fbb010ddc8072080042d2a535880020801f9d0b9dd482820802ee70005b0806c0802ea500584883060800bc300151c806008fbd6100001480220814345000a9880540800c9d037680802c02fd38002843c398001a08286490000a4802e,
  0x801e25025fc08006080008b01b5e4806635e65800340812e05002b808044080092b00cb388006080005908e12c803408007ed07fc7480200802077007aa48016082b64f000b28803002bd2800080803aeb008458806c09d13000f62e8a64003a08000e31322108008080006506aea080587259d0005008ea77f00007080420219d4001c08020e301a12480086f12ec00342fba6400200803cf703f22480b208002232fbab88038b219d8007c080b735001230801e08084830006e480025482700012609bbc001c77165402d83546a401a40be6fc0324080152b0b968480060800581003e38800a0d6a7c001e081e521000198801a29a74c00041b300c001a080402100a9b880820249fc003c0488ac0030080008b02c454804e76bc9000680714a0003c080013700baf88018097138002e080319f01239c802415a4640018080615b000bc48018,
  0x810b5f0022f880180846d71000108803c2ff6d000ec0809e8700876880d80800e7d0e99f880160805e85000984805605bcd0009008011e700a2b081560a369400e40808491014d6480420800259008b288046d88f34005a07a6b800601d182800120802e0d000684802a080020908bfe0800e080125300400480220800a85099cc080062a912c001e0947580018080031d034db880ba080081507f6bc807a79ac20010c0800e75035d78802408003ad005580801e74c1e4000e0859c75000188806408002692da560802408003cb4adc1882ea080355101c78c80541742b4001e082ae11000160801205346400460809d55006d508044080763f00f4d8806c08383810004d0808e08002b3038acc804e084158d000108806608021f100155481ce3bd0f00038c1964000840800f170057588004080028103f03080080803a6d00e320803a487e0c00e40f31d402fa080658f0004b0804a080f7eb00041c810e,
  0x36c394008e0802d89000a20801e089bca500009c80568992e800cc080c3c7007460802e2c48f400501f76ec003c172ec40016434640000c0800e21003378801208189dd0000fc801e03f7f80024033a8001220800419a3a03c8004077e440084080b9a100b0ac802406d86c001e0800623009948809e0812f35000be481680ade24017805151c02ea080003b0800059056799001e718a2c00be0801c8d0014a080021a73dc001232cc38001e04d1ac001608550e500003080ba080008908000a72599bd0038020f0c02bccb5be40012081e2bf000270801408009eb001bb8803a043fbc00201fe66400646e5704001a080529301c1a880186aa6d8008208015370ada24803e08036f70376a880427d9f9c002805c09400e0080364f002164808a24826000d2638a7c00100802f2700df44806808007e10509448078080010101fb148052,
  0x8109750001fc8024027ac4000c080025f03177480460800641db6c0080ce01b9140048c0385c001c080e13500039c801a0800679b19b9880240801f0d1566208028244050001e080646700648c803c080f6cb003ad4802667c5d0002808002e303858080144db0a8000a0801dd701254c80e070639402c204c80002be080169301b60c804802a294006c080001f0b5464803208038470055288034080281f0006f080380ba260003601ffc4004608006f7003bb8801208000bf0fe5ec80026ec9c00006080009d080023b02d1b500160808413000528812208002c5048cec803a0804d6b002790801a080006d08004fd0466fd0024080fd6d00049c80641569cc00687723cc004c080004f080007f02cb8d00180cfad400365cc238005c0800607013b5080cc7da428019e503434016e0801727051ce08210080a12f004c0080be0ab474000608063ef000d38802010808800d008aaa610000a8800e,
  0x8008cb79e3e480321aedf0001c080011971e96880020321d4001e08023c9034298801006e388002c04ae60000c0807af900eba880069ed96400220805fd500028880da080035f0077bc8042111a40000cb8f3a8004e061f3400160800ac1001c2080080800cfb001f10805a083dfd500025c800c9511f4001e0804be90066f88078080018d57d438801e0982cb70000148066080467b00bd5080160476dc02c601dea801e4254550018809ca4000a0080004308003c7092401004a0dc234001ca618bc001408006110039ec80124cf658003a08001c10610ec802001ccb4006c08002d70224a4801602de10001408007ed305f4880480804ec1001a78800a080ec1b0001ec802008062e900182c802208017330cace08066c248f4005a16b2a0003c0801345044ef8845008024d7022d8881e808006470346a881b4080026501af70802a080051b6ea5dc8030080f2330012248038,
  0x791fb800140803e110005c08024132ef800420f804400180f3434002a01c4300012080439300956c80fa0963d80018068fb8003011e42800a40807969000200814808183110009f081640800cb30b1d588018081f74100095880347efcf000b01eae10004e080556f0002cc836008028c1001b04803c025a3c0064080020901293c80420800d87009870801e08003c7008d3c802a0800e4b15f900804e0800251016b24804808020b1000834801406c7b4000a08009c70863588018080f1ed0002b880c808013930e046880100802527002508800e157c9c006a0804723040f38800e0e0af40024953d8c00302ebeb4006a1005f0025208000e508000ef26a81d001a0804c15002a98803a0807a690024b480b40800115015354801202bae8005a08008dd004704848608007510030788018132138000208053230135a48028080863f0004a4800e08047fb0038c8801e0801147000fa48004,
  0x866718001e08e9ec0032083e4800ba080399100b8648054082451b0002d4802829088c0018a98b4c0002086729700003880c494b5100002372ab4006a50a5e8020a0821f650001a4802a088414f000150833c030b880036080092b102dec808c9d1d74001808378ef000694800a15de30000c080003b0800043045df9000c0801459018ea080620800745539d64803a9fb9b80038080b105003038803a0800e571ae7c4801a296a50000a0803cbf001164802c0763ac0082080210d024f608042080058f019b0c8078021e7c00500802e97002944804221ee780024a66a8000c650380c011a024a4000180352d000041c5eb8000e060614000c08173d70005ec804e080095f2909d880120dc2940018081698d00019c80cc064c4c01ce0804e1d001c7083be0808c1700c18c80a4047384001c0803bf500594c801e08003f50076988048,
  0x7fe35c004e97d30000240805c7500329880cc080230900086080940824e7100007880da373634000408032f3000c3c800c080093501602c8018320acc0086522878000c08051df000670800a08000650bf5bc8054aef4bc0138080152b0071ac82d203b2000100080003b24b40080f208061c90007e4800a27f9480090326898006008002ef6a91b8802a09273c100000c80060876f870000d88252c05214005608013690021b880340ba9f0002c1755b8003c046e40004e0801fb514c18c800615fe480034025710006e080016708001a301ad4d003c08001190da354806c080156b015bb4804c081266700011480300801163037fd4810a8ff5d8008e080042d0049d4807a08e0e800a23189340094b92974009806e36c0168083264700049482440801bbf1059cc80060800a61019c0880320802d8900611c802a0807b77010e108012199574000a08000ef00f1688030,
  0x800a7f42ea50800a080607900128480ae0801d5300090080422f3514002a08040b7003ac8803c01b810000205a7540040b544fc00b608017b301fcc080e41dca98020a01df24047408003d70060f4802808005cb52e84c80080800151410f6c80420802a4f070268801c08001c10952208060080a40f000660803cb9d61800380788c8000a163bb4002c08005510245fc800452152c003e08402430003f8804c080122b0ac350801e082e3a500012c8086085ae8f000088803a080019101d19c801e080241709dfc880320874e4006a034c8000a277991c001208001cf0800257016819000c89d00000140b1058001c080378d002160800e04f23400940802f11001be4801e080143300cc60808a1f0ecc00fc0800ab502fae480360251b801c819b888043a080c6410005d4800a1dc9d00026081b47500053c803c08008ad00cc4c8012083e3b3000628800410000115330a08002,
  0xa26c000265bb55c008e230208003e08003c7015b5c810208006650b781880ae0c994c003c0804337000dcc805403445c002e0800047080018522980100aa3b65f400604a8ef4003a0800329b029988024021c900054080baa10013c8821803e6c800b8080021d04f96881320800a4900171c80d80800a9f851574802a080006708000e5027a8101f2080156700de6c80c0080202904e7448062365b280012080035b08004a300a7d500100819e770001bc801208286a5000210801a080c047000914800c3567f4001e080033b017db880a8433a980010080221b002a18807405663000780800515062b6080303e5840000c89b5980018b21c080004084c7b900003084d008a5731000050800a0804f09001f2c80b40800e5d06a11c808001b59c00542159b4008208004a30038e880ec826ab0005e10f3d400320481f000600800f4300be708034928a88002c08089950058108060,
  0x801ce10008f4800205ea98003a07293c001a086930002211adbc004403ee7c002a0800779007570804e1000017197d14801c08098dd0005c4803c08033fd000444808408006233dcf5c817071f4ec0018204fd4002e3cb79000480ce5e000440a3dd8001608137e300021c804813817400c008095090001bc803608250b50001508014080e3230001288022080c6130022a480200816987001e04800408438f10000848006023d3000367521e40086082330b0001488030080452b0050c880340800bc31064d0818c09e5380384080025f01ccb0802008005290127f0805e080015d2fab4c801e0800949129258804408001a301ff708006080b07b001024802408007e1004b94800a02d858002408000bf050be08008241e100084087c080028081102d0008e8803c08000fb08002f9024cc1013ea742dc001e237318002408010215852408056080011901eeec817a019a600070,
  0x802ccb000748803c08002e3080040701730100342021b80074083a52300023080040821db7000228813e07f35c0002c4431801960804783003e9480261108d0001017bb900006128f7c000801e46c002810a0dc01c403127c00c051113c0024708cec039404cc8c0008021ab4001c69b874001216b540002c081565b0027b880940829ec70003c0805c7d99d8001c080002f0800035c02f1100264c625c001e02b98800480801a17032ca8812a46d4cc002c0c19383000004800a0819b6700040880b40813b6b002610807408038c5038788804008040bd0073f8800c320d300012b9c034002a0801169026988803c0801d9f05cca0806008a2a0006c371088004a08000a7018fdc80ba080030102438084b408000c50ddd488006080768500144c803c03c8c400320268f0006602e50400180803ae504d2ac800a083fd330000608012,
  0x11ce1800820802a97007d94800e075958000a0800a6300804c800c0800e7504806c802a03ceb80128154718003408002e30211b080480455a0004408e6b3900002880540a25b005d60801d750f22b48040080169700f9b4801a080038f007810804c082d3490004f880c2155a34000420163c000817995400840809d5b0001fc802a02ea8000220fdcec003603d29000327fc514006a0803b1b0042a88036577a640012332e0800127c6df40032082888f000080802e06359400aa08000c5036e50800a3ae84c00966b3a3001501b4ef002fc4d5bf800941d5b900174080671f0002e8806e4e61fc004e62cbd000101335f0005a08019151bb6ac802025295c008e64ca4000560800151bfb714803408005d58390dc80bc09204cd0000348040275814012c080259701856480260803be3000910800c,
  0x1f1e3000642a4e180074bc9f00004608001a503fabc81400812db500031c80d608255f50008b880500587380082a073f4003e080cbb30040d880c60801d9f0137d482b274e88801f808087770005d880486191480028080071f052c98801a080cd3100062c803a08013d900174080060824605000324803808002410b665c803a09f8100014081fba7000218803408001192ac2408020085400001602e77c003058f7f4005a080120d05ebc080489ff81000600800089080009d543b710050080294702bcf08034171618004208002bd07ebf4800208008bf00a1e080a829c17001aa08011630069bc81fc083137f000114815e415f48019808059f3011a088052329f940024759ad4005a01b168000608008e902b62c8042085f6d50001688014080015d023f00802a08000f10800199010295000a02f9e800500801511000a88802e0802b6f04107c800c0800107013ac480c8084207f0000dc8036,
  0xb16b4000c01c41c00501269340118080000d536d6c800c080230304d58c80480a0e54002601e38003280823729000ff081580805341000680803c0a9828000ab3e794006c530b5c00b60c9790004007f7d0008c0802d4300ce38801e085dac300027480160800a390138308062178d5400041781f4007808009430a70ac80420f55b00150080004308000893d67d1000e08004a900a57c8046080027701573880a40340a0004e080685900085c8036080121f00d29880a6037adc01447328c4000e116f38001e0c940c00641fc164000e02f998002808002e30179b8803e082667b00082c8118224d0c019e02961001c81ab50003020800551009e3c800401c98c000c0804a1d0004ec80140831ce7000064805e081e515000138801a08030b906787c801208a760000c0803a870003e8801202b1bc00420d87a00018,
  0x1c12000341365d800bc06d6c0029e0800409155a9c82280638dc0008028a9c0136086250900019880740802a250072d0804636e8bc003808001c9c9139c800608000957e5c9880660815f79000124804603e8b0006e08007730036bc800a080062b054000800214b4e4001e2ae0c00040346440009c1f2ca800560805deb0097f48054080b70d008ce480280804159000984804a08080f50008b080181120a00010080561500408080b4080020900d00883fe080ef4d005e9c828e54a3000012080f5d100040c802e3c3a80000c2a4ab8002673e2d4002a080172700e1c880840371c0007803b0500024080013308002f501dcc9000408005e70076808012080002b3b496c80120820bcd000fa8800e08392d500005c80284b57cc006001f8fc002c08014b104383481c208002950811108016081610b0006fc801227dc20000c080a82b000498801a0815b1d0014b4801c,
  0x1c075800140a3b5b500001080300800cb90046f0807c77c628012605c28c00320339f8004c08022670068d080182fd0c0000208001510486d4803405079c007a08020e700296080060801ead020044803608000b30e6108800603122c0016094f00b000030803e080055d35748480ba02c240002a26073402460d99a0008208018711facdc80600dd69400b408550cf0001a480fc080049339a61480140800d1f7dc5ac80420a4483d000010801e080fe0300296c8042080005903edd0807e080fa4300580c812408001cf274d64810e08063670008d081ca080059f052b5c80820605b8002a081f09d001794800c0800355017c4c803008181d50009fc803801e164002e92a3c0000e08070750192348018089445700002c804c01a1cc000e080033d17a740801202d67c007057d0bc005c0801d69001364800a100004f2344508162055614003208018b9001238802a46111c002a,
  0x800e4b0508e880540800653050e7080180801163127a6080360801ff300343c80060b09c6d000008803c0800dd500211080900804b0d00e170804c091452d000018802c080045d05f2608076041e74001208002f5007770803e24a9dc0076148a580060276fd80024080624b010c208062272c8c0064080011b0800283032d25002a080095f0232808014080e76b00228880a20861775000194827c0b9aa81000004805403e09c01f625b678001e08027190139ec801208001a30800511014e99005c1898b00058080881f00444080600800ffb00120082cc58451800180ca9280046223644008403b6dc00020a77a0006c116048001edb289c000a080dbf7000ac8800c08034370491a08030024900004a08157a9001c2480240800373004574800a080010103efd080c02f3c7002fa080887b00a404807208006d908aeb8800608034a500596480140541f4009c42eadc005a08016750179f88070,
  0x9218c002e13a628006c080016f080078d00d381001808022390012f0807ad9fd2405260824ec50006f08038080160703c860807c080021d03fbb8801a033e0c004203daf00042080c853000244805408015110082948022b257800014441d78004c080092b007740801e082800d000eac809c0800101080016f00e40d003e02f450000c0803fad008a38800a0800d5500e55c80423d8420000e02269c00300c33c450000048028b214b4001e080c6910079c880480801ce116b76880620803c5300361c806c0803dbb00f35c803415d65c03e4120a14004808005a700882c801808000fb06909c803801db640012080010d024ed88034080038b22ce0080b60851b9f00014c801e09ea0bb000008805a080cc89008b84804c0f6744002408a03c02d637723800d2080025903cc6c800e0800b65007b6880280802029006468802c080bbdb003df080480801a3501cde08016a07f4c0074081b635000274802a,
  0x80004708001259f7451017e08d204007e04a68800f0080060d00ae4880d808007c3003ca8803008087dd0091688020a2b33800120800f2900db5c801e0804c070126e8803002136800306632780088837d9800c2ac9e4402aa0875a0004810b150009c326b980086080b66300706480a81879dc00482fa6440058082ca1d0008ac800865ef6c0046080051700b820806e09a0f4003c051c74016008b449900003c804469151c018a08007e1c57b70805c0800185043f78801c044c40002605080c00760800377009d68805a09738c300000c80020809aeb00073080400392d0004280a9e40002b5ef3800280800cb9006528803808024430880d8801e038c1400ca08011052df258802a08021f100123c806c08116030001a480bc0302ec00880800a1f0385ec81dc08000e501a2fc803a040578000e341d5c003a0800125022d58804a,
  0x5092b4008208002dd108cf080d2081353700185480d8080044502c91c81d408001750217ec80c60823383000ca883960811213003c5480063a63b0003805c440000a0801c130053ac800e0800295007bd08030ba2f30003050a1900022080045db37264803804b94c00961469f0003008002810084508042080043f4929dc800a08001a51d1558800608002ab00722480020800a3d004208802a05e80400120d50b0001c080891b00025880541d7ab000ea02760c02de0802c8700e180803c32b6d8002a081792900298c8004080ca3900411c8024124e9c000ec1c85800340804193017160809e0810c03000214805e091cb49000018810a085f74d00002c804202255000c40800b2d010c98816a0840a270002b48106080076d003fa8802609f884001608026690006308032080b0470041fc80240818757000bcc800a080056501d3d0801e080008b1c1c7c801404829c000a03c2580014,
  0x34fc00012080051b011044800408003e50720b480500805d0b0005ec801808fa8c00c4080754d000eac8054d1ab94003e0d793800fa1e0d5c00320802807000640819c345ee800aa3450d400120801d9f0e33f0800cb9eaf800300803d030033b880a027337801ec0800aa9040f808020080006b030dc080b8080010108005e701023100f60800e2100194480ae08003df00f5e880e0b5be4800120ca634006c0802eb701294c802808289cf000144805019384c0046044fd0004832dfc000aa02a1840030762b14005408003ad138784803c080483101027480840801faf0013fc82680823d83000bf48044080cac900380c800c089715900006480be08000710774488026080127132d904804219fbc8002e11d384000e6fae1000040800fd30079f8803213e614002238d000005604669c00060800115011458809c089a5d1000050803c0800dff3706b88012,
  0xbf78c000410cfa4002408006070598ec800e0807f3d0151c0803c97e8f8000c08030fd00a270803c0525680076081d5b70005ac802408004a9257b74804208002f90b250080445e0e0800ca080470500ba9c823a08007b54ac490804208047ed00a1f480b6d0d380028208242b9000164802208005c970aef8807a080395b0009ec80121158e0002e0811a910001bc800848e68c000a05922000e4080064d05e218806c08005cf015f0080240be128001823dee8000e211504002a20acc801260800f4701521480188b5e14001c080156b00576c8078264954040808005570fca2c81a60800d8700473880c483a09000080802753002480800608cacaf00005c801208039910068308024b6da88002a083632300008c8004080f9110047ac801e08014cb00d650803c0800b1b004d8881026abdbc005c0f99dc00b20e1b28001a0800cfb7c195c805a0711500018,
  0x82b18900033880220800d2d0040d4801808104b300063c80200805ed900462480228ff1f0003208001eb0c18ac80180805639000d04801c0800b6f42a194804808157b700015c8032020290006c080094302d11880ea41107401b60804025040388800a02571c001208001eb009600804e55842c000608077f9000ee8805008006650096588028097a28004273a8d40032080300d0174808048080375d028450807808039bf006200801c080092b4f4d18801408001f3010d60805408077590005a880041440f00054084e5630000488038169538004642f7bc002c0c5ceb10000048030080e789001edc84d2080224f000f90808a080013d47346c804e02b5c00020d43300007092b32001a004fa6000cc1be368007c08056ad003e70807208cd6c000859b8340052080078d01333880240827ccd000210802a79f82400200835a490000ec80660800ad904d4d0805e080046901119c8014,
  0x85505d0002048038a04d040006045718003a0800ae700177c809208881ab000020809a08032b700948c82de08000ad4ca51081000800581d01910800e106694003a08003a1ad44e0805095d080008a02dd7c002e35e3b0000e512e3c013608052090136088048080028d0d1da8801811620800ae0800aa92bacc48114080d50d0076a481140800de50012fc80360801da70d88708050080156b00b5308004080800b0136988014080085f00cfa08024081bc13000088800a2cbecc00380827aa900006480ca3931800474089c023000048800618d4dc001403d334006008000a3102cd4805a090af000300800251080028d0303d1004e080003d131744800a023fa00008058d30001808001fd25f2a0804e081d36b0002bc801262afa0007235cc5c001208146e9001388806c080130700d000807e15b6b400363278680096080455303dd1480660804b5903836080220800a7b3d2f6c80aa,
  0x80010f018d288016080cb9f001e84802c05263c008e08003b90270d8800e0826eab0005d48046c067e00060081dcc30001e0804a197a8c00a608006fd03e1c080780800409011850803e19192400968293d8012c08181670006b0802806df8000260800241283b4c8160199734020a05c220005011b540018c2383b8002808000610d3ab8823008089570041c880b403c37000460800fad004a4c801208000d307aca0801a2a3194004e092e90001008292990003f0800e08004ebbc55ec800608049df000d888022d20114002a4e9b1000124e4e9c008a080002508001257d2969030602ba7c009208014e30427e8800449314000800800af3003f408034080127d042e88800e080023305fe54804606f0f0001408067270023488046033abc000c05ed1c004a2950d0001c080cf5f0040c8808c2bae0000163ada84005005b2640040,
  0x3e970001a080112d0275ec805a0800551004178802a026cfc0060078614000a080002f080005908d601003e080492b000adc8022087c8f70000c08024044688009808005650043e88064080010f7515008230095114700002080642191f800a8080004f09c1f8815cd5eb5001b2b6b85c004c0800c77170db48020080033700fd34806408d4e3900003c800208000e906bc98809c0901aaf000010800c9c9c0800760869c400200800065024e1480480801327001e34800a080060d00d8d880307990c8004e23b2cc00f201a1580018292f28001008032d1043e188002025b4c006c08002833258d4815608003ad003ef080340801273022e78803652e80400b6080078b6017b0807c83ae8800920380a4003a0810673000120803608224210001d480c6444eb80282080759d00054c80c60802d6102d258814c0800cb3004d00802869e190005c829558003c072080006c,
  0x81bc9b0000c480823cce1001140813f6900034880de1798bc003202840800a60802821000c548032080458f047218811808002b300d7b883ae080094900846c808008014450053ec807808167ef00052c802a09767b900002880220f861c00260802cad0006c8800c08000d30205a08010284c40003e080086900d5a480a8080185500e9d480520811d830007b081a00856f7b000310808e2af24c0050021fd4001608f50fb000048806e21e524002a1d67e8000a0800d2106fe948018099b34000608001f70260288032080013908001c10b689d00180824d070001fc800c08000d301c69c808a046648032a08004fd08372c81364a75e801a00802c77000ef88012080357d00176c808208001070800577018b41000c02fbf80024081df890014a0803e0805a13000ebc806095d28c0046180000d3ca308c0480800d87013998805a53e4f4001e08021e50791588072080065501ed2c80aa08010b104b5e080041c9a280024,
  0x805e49001c4c8006a121c8000607d72c001008008ef97980c802604fca00006083f9d900013c80181769cc0096080083f0049d880ca0800305009d448008033854005204d670004a78639400600802383023e9c80280800755004efc8018133e0c003c082e3a900006c8008080154320fd1c80160eb9c80032091701900003481e608000df080043f01e4d90282080007f6dc334804c0801db701fecc805c080040f04d134807608038c90008288036080430f00084c80bc0804bbb006b4483780800fd30022dc800a0801c130009f0800c0ad3b8001e0801feb00164480020800c2f001a08801c080006b08000a702aa81002c01bf680010040a88007208b165300002480260e6c1800700800c61003978807206086400320800a8b002a508052080014b1efec48002869cf8004c08df3c3000030800c080076d0714a8802a08062210011ac8012080002f19866080269b79c4001006d0d40008080047f00632c8048,
  0xa8104d00000c806e080b37d0006d08060080018513b5f0800ab511fc007808127f70043bc800c0802a6b043a648044054b3c0106084480d000060803c0800c770d9ae882122addec01a450aac4013e0800b2900208080720800313011aac803c080668900038c8010040ac4001e0803ba504e04880da08025930035ec805a082a2090004a0800408077350092e8801208003c70bcc648012081bb69000f90801e083f54500009c820c02011c0120c0349c000a082440300016880540800d010654c0803c080006508000b3c04ff90120080004f23d858802a024714030c08002ab01026c805a35a0d8002c080082111d3d08022a5bea4003008027b30c9324804e5ab250002c080283f08ba6880242bb490000c061288005a08001e708002bd01507d0012080097703cec080dc080946700acc882e808034450381d8816e080004308000e9586dad00680800e7d014a7c801c08011fb0065048032080051b173770802a780d9c000c080341b0005848030,
  0x80166d056240834c4cc068003e082e39900020c80400800e9b08f964810a039808004e03cff4009c0b764510000048048d8d81c02920889f0500003080c008000890800251074e51001e081715f0005648008cde83c00060613480010d02258001e0876e6d0000b480540801e8907242c8038080098902a274800a080467901f3b0806c0929b8023417f310015e080b43d000194801c02010c00260942e3d000010804c0802b690086b8802c3996400016a2a56c00680c35a4004008041b70032348038080118300ffd4803608000b5020528800408052c30098a0831e080fb1b0005dc804a061af001020800bb77241e480600831cc90001248016984ea0000e99079400360a5b2ef000008803401b030005a3b0a240014080008371249c804eb1b10800400800a6f01d2f8807e08001cf080071300d56d009c11198400601c9fbc0002083363b0001c0802808026ad03f45080a2,
  0x800509016bcc80026ddff8000a4747440048080704f005e44803e08026830054c880600801d4b038608801e0d9b5c00c6164b1001a80800713021ea080f008005c9005340807e080064900273c832c0811e150024f480041a310c001ace0270000acbbefc001e0a42e000480801949045a508012080b165000654805a080082933178880080800377004738809c08007f788b01080a8023920000609d0c4004c22970400627cd81800e80801ad7029bc8821608000472bf464811008030fb0053d48004080020908002a10110c5029a081e71f0001e081a408003fd00ab1880440800bb9005d508072caa434001e08000c7631d90800a080052f0b5854801a061cb800280800a2138044880140803af3007610802208000b5080010706ede5000823be64001652df100014d0c1f800d0080078d002328806e0805917007f6c800c08000df08001e70218d5000693b578001e107b1c00040802ab9002ff48092,
  0x80003d080004f04a24900100801d0900ffa8802c0800137074aa08064058158000c100010d06918080ccd94a7800660579cc010e080042715ea0085f40800fa115f7f880420806dcf01188c80260806343007c18802a0803853003b7480484e851c0024081883b000224805e0256e0001e0800257062b2c802411f394001e080ceed0017a0808c080010f01a438801e6fdc34002e080071f09f2708014140dc800044e06c00038769ed000580844d4300006080080801b7302c6f0806c0800565a82f18808448143000ee2dc48c024608008e125ec4881a6127754024c0810d35000cbc808e08611f30000a8806606669c002c0ac694000a18d7d0003807c0a0001008005030aed8080441892d8003c301a80003c02a178001e1872dc00040a7604000c7fe9e4005a0800883007758802608b3ea900004c800a0492d8006e080f485000f2c8010,
  0x800745003f78802621b05401780800f4f02525480240803341000d8c80540801b470057cc8074092d5ad00002c805e097ed804da0800ae5079f2c800e08009eb07f708806a0b15940026081173700014880520800fd30189fc809603379800480800d3f43eaf8804e08002810a0b54801408d1b7b00001480663b9ff8000a082665f00009c80249ef60400320a52380028216828002001a5b8004e080005390169c803c08071510027648072080011b080023b024ec1000601e74c00044fe51c005602650000220a9cd1700000c8032080e287000f38800c08058550004c0801001ed2000180442b0019425542805a01eba5801e0c9bc0800042cea40002408014cb2b882880360d7ff40008047aa4001e16d140005e08cd9c00320806e45001ca0800a08023510041ac80140819acf0003f4803c07823c00040800a9707058480842752a40002,
  0x83196d000078809008008cb03c5588068153f9800d80802fd1000d78836a080028103122480ec3669dc025e025a80000c08130190000e880160808ac7000d448024025cec000c671ae400480800eb117d9cc80d8551ff4003608004cd00d9b0808606e2f400b8080092f004fd4802008001bb0340c4805e09ed8970000188032096630700001c80041e20ac00b40801bd70008c4801a457550000c7a8e88000c04828000300800e270acee0800407240800540800107c452d08078080005308001c120c581003603828c003208036b903607081240c2fb80108030fa800a2082d8d5000a1480aa08052810346c082160812e1b00200c8184089832900002480aa080085d556918806008e7d81000058804c01dbe0002c0800869018028800a0858af90002f4800c274854002c143ef40010024144004808009a99e5e54807a08006234fd1e080060e890400164b27480138,
  0x80dcb5000d1c804e100001108000652f4b31004601af04002c0848cd9000364816e0801c3300a73081120975f9f00002484a008001330800425011f25002a084cd7b0000c880360800cb322508c805e0803d21005f7080fc097e7800fc056880000808112990046f0802867296000140203c8005e0801b410034a48036080322905e230802c08019b5068a28804601f05c00440802309002774802a0840aa7000590802468df98011207b5f4000828f76c0036781f2800a80800edb00db08821c0804c7f000fe08340080003b07632080321980f40024080055726e60c803a03a800001e08001c901311c801408028610055c4801632e0b00032080181d0e284c80f0081ee530003d480041116cc002c080bab50009dc802a3a26b800760800c31017d2480060800be1007980802608001b7080025f074345000608478690000e88034059c4000c61360bc00de08001cf080023303e149000c02c2200062080908b000dac800a,
  0x803c0101ce3c800615b1a800127e5ebc004208017c900e19080320cb8ac005e070bf0003c080041b0089b8801a329ec4006408165b90001bc8042074aa8004e080d5350001ec802005cfd40180081d33b0000bc8040080069d27066c801e080026501ca40801208080a50006cc80ea0bef080024a4a600000208156050022f48012080028700a7a8801c08043b5010da08032080535d004b34804066e10c001ada1968004608118cf0001d4801e08051d30054c08096080fc610008dc822813fe84005c081799b002a8c811e0804d95014e5081eeb94c94003a080644f00a50080202296c000f608f6023000044802215741000c804cd00004e08003d1c0f13480a002cde400a20800025080005924642140300802ba302d78080209ffd40000603f01400366eaa88001c0800071080045503f931000c080477d00e92880020800c6d00182c805e1dad3800500804423003ff88036,
  0xd4838002408007db29c7c080922a3604001c08005290907ec803ed48028001608008ef001d6480240804ad5001bfc81e608005f3074c5880e0159c6804b00810e0700194880040803f7d042480800c08000fb00eb6880ae045b34000204d558000c06aa50001008004250cad7080065b695c007208000a708001c9267ba10020080004f080013d06b9e1002a080fd2b0000f48028080292100075c806c080055d0340bc80540881919000024800e080229107fae0800408002dd03ddb8804811edb800080808a850076a8812003f90800ac08000b546416080669bbecc006208220270000708028080385301f8c0803e4da6bc01c208029a103ab4080a00bf70000380802fdb00ccb080de0803dcf00041c80102ab3c4005a080074b442200814c080026555025880188cc6c80004061b30000c080002b35464880660800b93003c6c81380d361401ca080a00d000418819808009f7003728800a080010f1e099c8030,
  0x72bfc003402e3ec0026083ffe90003a0819c0b58d800b4080fd51001a4080c23d298c0036c45cd00018885020019c0805b0f0002b880140802e8501ab4080062c3ef400cc058664000a080006b04a328803852005800640800833001d10801e14706c00b4020ae400260807a65002aa0805425c05800e2185b5c000c06efdc009e2afa6000640801223080ce880682f15d80058082d69d0003488030477ee800200ac23800dc09ee8000900800199cbb9e0837803867000208004100006080010700d69c805808099af0006848078036a8c00020bf1800030080e3c5002560802414445800061621dc008a6a1578003c080011900d94081ea0800bb709468c80a4296b04000ac14610009e400844000c08056d500032c801c0801d7b065d24812c5bcd04000808013d50af364800a,
  0x80042700cc10800a08016552bd0f480ae6cc54000540800445040c088042080095f96384c80ea080b0fb00024080c20818b930000ec802eb57be00060080008b0eaae0804a13843400a20806947000398802208020b1005fac802c396424006a08001b7080048b01ff0900365b66bc005a080e80f000318802c0800f2950ed20806c0ae3f8005a39f6d4027010e4cc0058d7e20c0044495b9c0058080051748897c803e3bc090008204160403500221cc00461f656000780800935302970800e3659cc006c0800061025c4c805e08013bb07cbc08012697284003e01df2000f6136eec0034888b0400740801d4108d9448042080295d0054208010080007f0335408084061908004e08000c108000f101557d004e08000fb08001511f5c01019e05906400c60815d37000ca8800e08001bb0a008480040801e13000f0c807a0803c0d02972080360800ce500b29c803a0801ae30435c08056,
  0x80ae6b000474804408c41d700001c80061e0b20004e026d5c01d80814cc90005c48198080637d01d3f481d4080c64f0008ac801408013df006964805a085520000408008410098b8806e47caec002209d2a800323e19ac000c03064c001c08750bb000024820405bb0c013e100002f080003d07f381007a08152ff000c64805e0378f0002008000a70800161046cd1006c08671e9000068800c080011910e6e08004527a4800440806c5b000a30807e066c7c0174065414004e2f0e100034080030507ad7880f8117b48028c066120000c080863f0085c8804801e4c800420801d870684848036c19ab8003008066470033a8802a08779e900018c80427113300030076bf00050080095505c950801809382000ba02e244000a08068ef000558805c91352000160803c6b004494806e4be93800d8082c70d00008880880800059080023b0450790014080060d0087d08060,
  0x801a05001ed080ac0869bdd000078809e080092b02e8448004080076100b3f480300fdd04005c107554002a42c8080076080034701dab4807806099c000887bd4c000a08006f11043e880d215b814010e08012fd0ff0788098120938002416d45000ac5559d800c008028310c6bb88008019ca80072082f9ad00004c8024080136d24d27c8070080011b026004808c0800dd300907c804208008330056008040080d261001c80801e01b2640006299178007e754d6403260802c9f00aeb080cc08008271007f880220800d8507259480140800c4108e0f4804008025f7008fdc80300a3764003e080472900247080420801945012dfc814402c86400a60800bb9001998802059db9800cc06b560010c9e8db8004208001f704dc7c80060a8e88009e0813d33000ff4800a148ab8000c08088eb0003f08050971ff000941edc68007e53157c000c,
  0x801b05001b6880160815d310003fc813e0813fbd00015080b60800ad9010c8482ce09451ff000018802401d820001a0800611005bcc80120282e8004c08005652b1070800e080398b00256480423f9d70002814a180000e080033d02fe9c803603611800a045025800b008079cd0147988010080016704c69880062eb2c4003c0800b89b078f480200767cc001c080023917dc0c803c080636700b3c480b608006df146728807e126fd400060801e2b00ecf0804e0800199070394801c080098f00198c8018080222503ed0c804a0800805002398800607b1dc01020334a802dc619c90012c2cc0780022080435700801c801808005cf00377480301186a4000c2838840030080019108001c10bc03500961d68200030458f4000862ea1a4028c02730c001e0801ddb10f3e0805403d1b8005408244390001b08038083226f0002e0800c080014b06d088807209605c00ea,
  0x19eccc00da2208e800540804be3000a40802808003590500d080060800f6b004adc800cbd16a4000e08038050101b081480806251018660803c080b52d000a98800696753c00d236be08008c1ac6e0001610d7cc0014a5850c0054080083300ad6c802408009490019dc8328d0511403020801d89000bc8801808003fb02324880244b7970003408002230074b880844c3e6000560802f270015c480700b14a400b60568e800340800259014b808030019f20006c08000590936488012080013d00e67c800208007c907e5e080d23814cc001c081cc0d000204807a082cc17000230802208012cd054c9c8036080049d040e60803601be340002080015d08005d500c6b100b8083ce5d0000c0804a0809a250002b4802e15f2d000926254cc005e0800233197cd082840802513097b3880ac08074b101a19080140988a800045c62e000480800727043530806e08dcccf000014804e,
  0x8835a30000c8803602a99400540802d710438c4801808009f700c2bc80e40800745008804801637f7a00032080a993001184802e0840693000120801a487ab4000408149a70000e48018080010f08002570108cd000209acf00096438bb4001204d720003c0804fbb01b8488120028898001c08001f308003d701125100020838767000334801e02df500094048f1800200800e590c1b8880120834ff900011c800c08002e31167dc805413ef2c001e40a068008204d064002617ebc8000a080011b00f09c80de0800e350076c8805408234e30007e080d208000e308001df01173d019408018d100228480f0080003515f164813601bbb8003804b628009608001cd00d0c4804c039e3400ce0808d85000578818001e99801000e5998008c0800097084b20805a080467f001d2480b201ff980002080159707a314800a87da70003c0801bc50009d8802a0858c2500024c809608002e7012738804e,
  0x81244f0022c480120820bc900086880340298b000cc03c6d8008c8f09c0003008072c7000fe0801603183c00141ac5b4007e189c50001e0801f1b10069480483ee264000c0808699000e84801e04e37000300405d0000601baf4007008011ab0d44548080080187701040c8174060c3400821503d801e80804091000ec884020665140018080159102c57c800a237060008616471400167e33d8003621d314001a761f68000408006cd008dc0805408650ff0000a8800608005cf0dd48480b40801835004674800608043a90004f8802602fe24000a080008b01b0d88048080b1dd0094388042081a62f0015548026080406d003cb880900803cd1005828807007a2f80062090034004808073c1001dd484fc0802f4d0058d4814405b1c400120403e000300800a4907e90080fc1bff1800a808030bf0038b8803c0818cdf0003c08014,
  0x45944400120800a751e9be8800e01cf1c001c0800097080013902475d001804d7fc000e0800cf13087088042080040702e1ec800408925b500005480020800fd130f2c8812410b1800122081e8a50000bc83b4025c9c015630eb78003a7a79fc002608018551428e88004080166d02fbe080200c04a0010c4af47800440cd280003a4571c4000e030370004c762e280048080125f00dbd88018080298706e568806804de780018525d480052081f0d50000cc800e0803fd3042b38801003c828000e100003516d36c8016080022d0bf310802a080128f0a91ac803c13782c0002123ca000e208525bb0001a4828808107a100108c837e08002b305fd308024080e6570058388042083a5af00026480320565a0000616a9a4006c080cf7d0001ac80b80800c7722f1f4801408011390029d4807003e514011408000a30ce3c4800808334130008a4802e01c050001a,
  0x80015d17a3f081320806a93001e3c800229e9e8002810af28009c04566000140b0668001602bc8c002c080384702cc6c803c067424000a08003470d38a882c4080006d24a9e08014222cc8001208005ab0046dc8046bc581803c0080062f04d50880127a1b04001a0801b4f000b5080541db2e8000c0807e3500181080120ecd64001890dec4002e132480001e1638cc00200802e0300268481300be0440086080049326945880dc080050b00b76080b6080092f0309bc804693799800ae08008ef33d9ec81a408001d304fddc805008002e700de2c808a0a1cf8f00001080580800595395ee081da25094401800801a690037bc8018080028718acbc801408001cd01d0a480060a73cb9000008802a097b1c003c08001df0075bc80482912b4002a08004eb003c8880240800dd5004ab0804e08045050014a48034085568500003c81ee01d410002e080060d06282c803c,
  0x8025930007e4816c057b04006c6245f400b00811a9500020c8006025b40000605e6b4000a1112a000b6cf0f2c002a0372e000040800233052d5880ec08000c5218f0083700800053049fe08056080402b000cbc802808073e7001be4800c13caac007e08032b3045bd0807208265b5000e1c80aa08002390777e8801e028c3c00f002e634011e08005b3073080803849d3f0001c1728a80044080c1150054b080460805e7302763c806608647b10001f8800c08002cf005760803811e630007808003fd01ce808058080406103429080240800377005328800601e4ec00261c12f00016080001f1d34548014080085f3d9384801608043f1000e70806e080163d002e3c811e080095544edb8830202d94401e60cf39800600528c80048080e2ff000188800a28311c002a6dda900026080538f004684801c080249b000654814c0803c5b040774803a0cfa800018,
  0xdb8400384022db8004e5389bc000808000e9080022302795d0012082ad33000788802a080529d0046648082087c3000546591480014080a3970068c0803608005e708194c8018081492700040c801c593a6c005a05719801740801843053c1081a608003cb820b9480609800e40036c164f8005423935000400340b0007409dc08900000880ae03110c00c00800107018d84801e080177b004210802e1000061c5f904814a0864c000980226300190252ff0003e08335e3000464804628bbe8005a0801619007be4806e03881800061a7994001693762000a877e4d000f8048be001960a51e9100000c813408242e10000d48010821c1c002008005cb0243ec80827dfe38001208032c9001524805608007d32462188010080033b08003590044e9000e09799c001006c1ec008a027168005608097a5000e3c8046117bd0010a,
  0x81466500123c8002080c253000160800628dcb40016080135d26adf8801e5afb34008a029298016a5a9854062410d84c001c14bdf4000c080068525284c809210ca48000a055f8c00440bfe7df000004802a0801ca508aef880484063d80070080038f0c02e880180804a57000a38800e25fa8c002405c53c0022034fb0007e264894001802d0840008076124004007701c0006201a98003c080016f080046301bf31001208c55c00180490ec0024183eac00482d558c014a080102b022dd080480800a574fdac0802a080124101611c8140080073708bdec800a2c725800240801cb7184e30804808017e1001080800803bbf000641d1d9800a2080045d08007e100336d0134080e42300017c816c1e0e640032080512502344080240892f110000288076080008908000b507557d000212ba88002a080f5990003c480fa031d4000c0,
  0x803bd10058a4808a08010fd001428804a02169400181c5dfc0040167cdc004e115698049e0802f51001e0c81b61f6da0000e06b3fc0060b2483c001208b74c3000020805e080ac5b004aac804408007eb01f48c80040ac53c0018087ea5b0000cc807e33a638005408012fd011dc08014080011508001b105a9e9002a084f7ff00015480280800e5703cce4806204c43000063fb8540018053ac400240802beb003f7c800610f72000580800509009e10805c08002a1006e78805a05a88400a208001c101634082f427f41800d896b308009a080134300b4e4800e8f67c803180809dc300447880040800f07003ea08060205fe00012080125f000c84803208078dd0099c880b4080aabf000a90802e0866ac0050080014b010c64804c474cfc00080802e070032748076678ea0001e08023e30085d480780801eef001be4802002d8cc000c08015cd03593c801c,
  0x8001334fce0c800e3598a8002808120b3000408808408004ff00dd40800e441224009a2edeb0003e0841b6f0000648030080004903e3848046086389300004880b0080144d0076a8800608f7e49000064820a16a7f8026202df54006298da000064082839f000168809e1000013331204814e080025f1e52e0804e08003f50264e480029b1d40004206bb2400ac393c6c001e08002950800577007699002608001d30800241029e9d00100395c4000e04dd200010047a00002c146548007818146800102cdd0800c60806d3f0005ac8026112c400040081e3b5000240800e0c9a1b90000048018022f5400b2025cb0006815e44003c415e0b800c2080037708006a3007fdd017a080097100604080286a7bb0000c0f1788002a3c504c005030961c0054081276300133c8066080030112be7080d6402e34008008061cd000404803408013070057548030,
  0x28674001a747c5800180805441003518801039e028000608004fd00e31c8020082d0cb000094803496c4440008038f6c0030080091d0136648018084786d0002d48078080a2af00028c8042086ca09000050800a0c0b3400f208151a90008a8812a08016090079a4803e08000f101523880780800a93004708803408156c70006308024080698901a748806e019ec40048be2bcc00fc08033c1000b0c816e2ba22800b4080689f0064a080300800d8102b10081aa8b951400360801dc503484080160800f5300378c804e1b0d0800140800c77002b3080a0080cdfd0082b08006217fd4004e01fcc800300ecfb8000ccd1fd0003c08025cf0024a881140800bb7005a908020080141b0e6d70814e09fb37900000c8054080015b00ce9481dc16f4bc005e235bd800a208001f30a9a4c803617ff8800e608052eb024d7c8042a7816800780800151056e2880840804a810050608016,
  0x4e1b400060800fa7001a98803c0800b15003440804034a340003c0800b03010098801a0c23240036025438007208000c508001910130fd0064080018502f25c80c6060090001e0831c21000474802c033b8c043e274160003a08137e700036c800c08006d93ba894801208002ab04cbf080180800709210f00802a01ce54008c08001c10800463011af5012a08003290cffc080380800d55009cb0800a734154006608004cd022bf080620c2a0b700000481bc55d404001e1b94b80094080085195a6f0803e337f6c002408043390007b4802208017b302f1d880420800139341ed4802c03e564001c216894003c1551e40030080f4630002c48056138370002808000ef080016125002100300ed600002aaafcf4022e080010f1f76d08278022ea0001c0ab8b8006608006fb36b4e4800e226340006a0806917007c5c806810cc34014e08000e95d810081c25e9e0c0060,
  0x80e90b00257880e2dba11c004a080022d1b8600803a0e1fb4001401fedc0106080153d007818801408013eb0c5b30813201eb14001e080cf9d001b1080540cc6b800580801085013d5880260bc09c00280800727114f6c80b60800125a63d3080641430e80158085fce700003882d608b04fd000014809a2eae38004e0431c4003e60cec0005408050a1002638804618d7f40072080001308004ff2c16d9016e05b56c003c0800923ccac4480421920f0001e2ad14c00320800d0f017350804603c02400084292cc00168f19d8000e080017f00a624800a1d365800ceb7a5f400360801d630008b0801608008bf08145c803062490c003e081580f0033b881600802e3f000a68826c0804483000c7082f43af7a800c0090a2a3000028814a58f214000a0b56800012275cc4000c04cd4c00548867ac001e08004cf07fe60800e,
  0x25aed4000e08012c100483880dc088412100006080600803463000c60801403b0a8002a930ecc002208001e700a3e0804a73b7f4000a080262704efa8802c0800bfb0fba20804c08380cf000138802408000ad01a10080142ab1e8006c0800d131a9800806a080468b01a4fc80a40800c7727b5f48034086d6bb0001148026268cd0005208028df000a2c8038080022d0cbd0480043e820c00300a8647700000c801e080f277005808805c5330c0008ad6b61c000a7414f8000c08004bd016380809c08030c700241880980800e2739e168829e3a3884018c08008bd002afc81dc0800af31623ec8006082fc95000500806c082b5130009b8804008008f9068ce880500802383005cc88016ce847c0018081cc9d00081c801808ba079000024804e080283d000d20801e082cc510000b480c8ceece4001608000350484f880201de8980006019f3c001e0afbe0003c01ad88001c277830002c,
  0x80012515fcc0800c1d5428008a085e6c00a2cd3b3000120802b3f0c7bb480180fbf340018080ca5b008fc480960801bbf00b0a0804808000c106b0d0800e082098f0000c480300800b1b03335c80124b1a900012080099b001c1c801e08007e14171d0800474e12800202368a8000402cf4000060800f4f082134806204c8d0005a1b413c00520800a97002ec8855807e07800c80405f80012d7e5ec0004735f9c0006060ea0008028c2e0001e08029ab0cc19c80065e7e88013c080037101b12080204bc560000a08051350010148074139ec4008e82147800328e49b40018080355103c77c80180c48f4006008636c10000a4800a08000b50dcbf080540802bf3010728801808000350d7a18806c2e89c000f8080010f17f27080de02ecac05e608005271a9a788030580c98004208003c7006c9c80140800cf102b1448004,
  0x5e500004a14ffe4003a023d48009e07ba1c00fa08017d5175038806808067850049888058080006108002ab0c6b8900180806ff500b238803c083634d0002a0805608002cf096d34801c080951700107480a2d02f78005008003b324b5588084090e42100001082820803a6300247481fe097d50016eae8c24001614aa6800aa08020c5001ebc80280800dc9003c9c804810000654d39348006080055d00fd988018737808003808001611bbcc8801c080078d0092108066080094f001a0480bc0803805001484804608034a500312080240deb58000e0824dcd0000a48006080022d1063d0801019dd9000ae0805a29001d1c80e4080010d0b81c480320819def0004188028032058001204afc400320800af1001c7080463318b400180800e2f00672c803c08031610182dc80620e1298031e020c74011808001b7012f848162afe4f8006eb6098c004e100001d601810805a2e532c00ee,
  0x8014cb0ae1bc80c0080d23500029481580802f2905843c80ba034918003c0801835004e7080a2080003d0800101320055009c38d33401d20855b23000030805008012972aadb0801008272fb000e10801208000a302369480600ea30c0006080023b1d02e080143a8068000a04f9d4000c080402b0011dc80300800b1b03000c808a080011b5b8b5880e6080184d0bb46c8334080103d16d4e480485ab874002c08059db00c77c800a0819f250000a880300b5cc800201755c800cc080025719e430808e08031450021fc808c5c3c44001c091f2c0252080035f04a5e0800208010c101d3cc80540800b99002c848042080139f000d10800a65616c003208164ad0006c88060080092f01c8b8808a0859f9b0002fc80fc1c799c003a0800089080025915e779002a171e34001e0272b8001e08cb0a500003c81221daf88014e08001a3048f9c8080137594000c34ea6400240801607004664801cb0eb24005a,
  0xc1c93400300801bd9040dcc80420802173007840804006b4c0000c08a462100001880600800dc70017e8805c0800bcf023cf08228080006b06d3a080f0080009d080032b0242010414080148d0514b8800c0a2bc0005a3975ec003a72cdc8001e04218c0018080006b08223c80260822d410000a0800c319f28000a03bb2c001e080401b006cd8804408015c1003f70803a08003e501a40c8048089274001808001f7029db48054a6b78c002a08000c53744c0801e0d9a94000c95bb3c00de1289d0013a080009705f6d4828c087fb40014067dcc01da0d0808001c054090000c042e580038080101f0925b8801c0806695002b50800e51d8dc006408007bb0c882c8056307c40002808bcb0004808176810001e080360800115012c6c80c60803e11005fb8803e084844b00003480960383c00046198d74003808274f90000dc80160304680006,
  0x238e88001e0b3dec008408062210026bc807e0d2f2800400802665009708810e082d00d0003cc8134443aec032802c13c018e08030bf0637a88006bff24c00062ae9f00058311a600014034888002242d734000c1d7ef4004e2b5cc001e20cec8c001c04dc1c003250e720001005b5c000063b53a400060803b23000528800e0d2b6c001263bc48000608b3e8700005c800a0c22f80032084c78300007c80e208004c7c284a0809c08002b3080034700f619059608bb705000014805802397c00065ad680001a430ae40012024ae800101eefb800180454c80068094898009c08002f901cc7080220fc03c00080804ed10011e4803c0a517c002a0800bf50089b080ba747164007e08010930d8ac080043ed5e800680622a80058080039715cd68801e080028d02c04c802c,
  0x33af8000c080586d000d20801e080cde70012fc80444d80f400420800301082b888154080019108002cf049e9100a408023090011788016338394001e080004907cec0801245c30c0066080002b0d26908212331a4400f408ab3401b20815f910021e080a0080686300156080b60a2a6c00180c17c7100000480d0080096b241adc8062255ee0001604145400200505fc00460581b8000e08010c90a0f0c800c0807bfd00580c80d2082429b000230803612bce4003a08007dbcd10108012084720900012c8008393a1c003c083440f00028c802e09a5a800862000007328b2c80600800ab5078e5c8310092ce0500000c83da08005d102f6388046082ab8d0005c4804e31de20000873db100022080082102676c80241ed3a40054080202d00168c804e01ddc0008c080191b022f58804603297c00600818cb9001134800205fa28008202079c00080800251051cdc8036,
  0x803b530015c0804e0800269006e64823a08029a702d4b0808608826d500016c8072080120d048d408036080061f004dfc808a080f2b9001cc08016226ca4001a0800d2d018f20800c08018ad009998803637105c002208083d7000a388014d459d0008e01cd04002a80df0000380f259000101c63b001b208077ef0033ac80240808a23005f2481d2703aa00084080027702e36880d808005ad1ff6688006019b6c000808004eb07f1e48006034f4000100838e000080802807002450800c030c8800540800e3b094eb080480804d830008c0807205e70c063608100ab003f50804c0800335146928805408006fb178e30804408695cf000038802e0832a670000cc8068025fb4001c08033f1038784804e0c8bc8002c080812f0002f0806045bef0007020625000185752800026080016708001911320ed001032cb1400600802755060b048030080187f00168c8032b88bb0004c,
  0x2a01c00ac4b23f4008c080119b00442c800c0ada1c002429e85c001e091c555000028803a7bc2c4004208042850090008014080f977006118800a0800761103d3480801d869400123731600048d9d990005a0804a0f000f5c8006080059f004eb0804008014e313b6f080200800d794c1bd080ba08017e1001b4483b4312e5c01ba08009a306b940800859eff0002206dcbc0042b37f7800060800ae700bcf4803c6ba7a4007eb03e98016a02398400120801445162470802808007c3035160801805f9d0001403e6a8006a5f6ff400b60800d2b004418801001bd98001a08016c300640c807c0805077002604801e08004d5080067f005b81007408193ff000c8880460800b230c648c801e08006bb0f15f0846e2f427c003e0800c2500c2388054466e1000422b3f04002a137858002a03784c008a08008f90641f0800a0200dc001e,
  0x803c4f01d3b0801205585c001e080081529f090805e080158f0622d480080707140058080109d002c4c802a0310e000060800f5906cb94800615976800140816af90018e08006080044f0050148016a0fae8006c027c9000aa08006df0037dc801e08010f300e60080b20800175022ecc80360803929064770809808038e10167008024080004f08000e312efa900ae0802a550219ac804e08001190b69c080c008e840002808003a902feb0801204532400c8544aa40142978eb80060080079d0376688080495ba8000a080092501cd6480360840c1f0001f880982795680196290acc03cc3190bc00260ffde8003c6f824000220783b400780800edb3e0424801a0800c898081f8802a0800f250123648052524460001e7c56e4000e080029500cef8809a08295c00600801b3101b564804a08030c701e880803408009d902e788804a02cbe400a208002810620c0801e,
  0x80290500059c802404f594001e0803ed70013488006d3211c001e0810a8f005270804e08087f700223c8030083b1c700058c801608023270b4c18806c02c1f000500dd81000580800d2b08f9a080145e15a80048504128002a0846a1d00007480ee373bd8004e0a482c0098049e4400f001c8040084080d531004994802a0800eb100c3b0804006de90002a92949c00b408fd72700003c80680810a7500011c817803bc7c017012045400700804d5103618c80fc185fac001e0802cad04c980806609b582100000c80120810bd70001508002081a8c300057480180946e400d60821e0b000210808a01f7ac00020805a29007718800c0800199025d8080a0080914f000240807808000c52100908036081d395000e048014024fc400240971b4005a1f21c00078046c1000823ba834004e0800f290a9230814609b16402160374c800b4,
  0x4a8474002808004c749e7d4802c0800ac1006224805e0802e6f0721b0805a2294040014080063d01259c804c02b95c001802562c001a01b908003c42e420002e0800685015a44800606f888003c0805d19004b00804806de30000619a5d4000e04785800c008006530035a880587336f801fa0802c35000aac81a40800745182bc4801604c590007a0815ed1000274802e0800a671ba320805c5b8bc800348cdcc0003c5309e800660686c4000e08009fd0027e080c4080081503d368801808000e50bc23880480ee9f8006c08001850ce4c080aa1a49f400e20a1238016e100002b0af1048008080061f013bf4800419785c0002030ef00096033f94009608004a900e728801202fd4c00700800025060c6c80aea1e518036008000c12988488098319108000608273b90001048052243b580038554cc80036,
  0x55f3180010080703300172880a2080084100747c802a08013af0056a0803c080b587000cd8801e10000614ecd1480500801459002b1c824c08000a703faac811a082400003a08034d30023dc8018080b7050006b480441d058400dc08010c9017e2c80120816d53000348800c399ba0003e080abaf001e7c800a4961d0001e080033ba2a44c800e18d76801a86504a8025a01ac1400b2053f10001a0802b550bd32c800a08046450095b88006870354001e0800f9558da00800608001bb0345e4805a0cfe40003c0800043100010704b2590008c3f8c8002e081267f000f9c804e08056ff005f40800614820c002a0801faf02a8a0806e0800527ab6db481c28ad90001da08ea27500002c800a09258fd000048803048d87800323a11bc00600821ca30002d48004081d4130000fc801e0851497000030804202511c001e0800137050f70805633a97c01863fd31800a8088d08020a,
  0x40d518004e1aff2c0016ca9230002608043ed0021d4804008002f57580ac806e459aa800404357f8001e0818d1500213c803eb097d0002808002e78376608062407654000421462c006c08002e3cae50481e8054bec01ec082088d000e24802808003b9043c7480020807381000440801008007ed026ee0805c9873f8001c0801b47007c508036113bd40008071764004613a268012e506174010208001f303671882be035684001c08017f300c42c802a080020b17c04080420800335004ee4801a2e3168000a0d9614007e0800eb13e35c88014331c10008208008e900bf0480960baea000e40d1c5801d604eddc0006dba120001823485000900801edd00565080600807f5b00e7b080be04737c000c05669400720a8df8008008007f70492f88084034a90004e08176a700016c800608008f900b9f88108,
  0x801bd7000f18806e02c2240048080c4d3000e5480100800593005e74801808005dba7f4fc8032c3b408002e080028701b06c81525a830803180800d3d01ae288234804a70005e080ade700087c804a1c3c40004c080610f00277880b60800043080006b3a477500cc2e00fc000a080244d001410800805ba8000340800b938940d8800615875400020dbce8007e157dec000a080203303f1f8800c0803541000960801e080059f307e9c802a0802573000e70803c08080a5000ee8801e185364004e0800043080007f23af01001805b9b0009c080bd4f000438809008049d300e0288060083d93f00034880e4089266900009083a808006df004da080c21dae2c00ba12ce68002208069c100033c802c03b674006405a0240026105ce8006408207f50000f0802040ecd00034a3cd580054034f20001a0526c40024080159b008f5c801e080007f02ad7881ce40e1fc005a,
  0x857f050001708034080158f0679f8803608007ed003edc80120801b911e8dd8800c080063d00840080b40743b800620c2c240012027830001c10ebe8001e05eb0c001808083cb000e94806ea5f3b0007008001bb6622b0800e0800427022f0c80042ca78c003c09bde4003e254498001210045c000a08140f30006008006080024b016c4480360800b470022c880de0803f5f0163a4808c0437fc00100800025a29edc8050080186713b4c483f425c23c0012081bef3001158803609a3ec00900800971003024800c08021e50015cc806e031e9800a80822df50007488276080103f025d548018305734008408006550050248006080a83b002dc880221632b40060079194002a0808ac700a1708012080193302fc4c805a08625490001688054080eb850002108008080351d001100800c3fc15800188c3e48004c080056501dd608036080033d10a10c8018236514001e,
  0x800b6f01244081c00e9f4001fa080b0e1001dd480100299ac001e083b9b30004508036a7c67c0036aa4888004e0800f9506c00c8014080636d01e884801881dedc00040846a89000084802c08003fd0f433c80940803d2d0155048014080026b06d63c803008085a900167c805408051970003c48378040664002a18587800280801a5100535880140804c2d000c50802e026a9c0002088fd07000050806412ee6800360801837001d94800608001850197d0804808192d3002400806e0801b651f436c81200681dc017a105ad000520800989018e34805a080007108005fb0219a9000c08008837fae80800606b934003805cc0c00240802abb0110e48052762d080006c45c54000c0800ffb002bd48044080f1210001dc802e0a4730002c0eaa78005208006df004d9481a60823ff900080881b0027ed802043909e0003a080783d00b27480140800f31069cf4802224f7800038,
  0x8005270074ec8090091f94000a0800bfb0017a080501f8800005e069fe4005a02e110000c14edb80024080477d021b1080440561c8003672c43400580705e400080d5e5c00de083a463000140812a1d6ebc00181ea4940128080007127d6b48048081ed6d00094c846e080cf1900188080360530b400520801c99005910801e0810f3700111c80e608011d1032f788036080d195005a3480f6601d50001c080273700397880720800f47011e14803c08000591cbe7c8032027968005a0808ad10065e4800a2bd970002409b6109000018803604542c00c608000830800191025351005c077c08003408286e1000db080240803923002f58802a4b414c00240807a4b00093c80480800869005064802008051c100176c80e20a5eb8031808000292669e8804a0800d0f2077b4806008008513e82bc803608001910d893880604878580064080000d08002f9396c01007a03ff440066,
  0xa90bd300000c807804b59400180e13e40038055abc0040083ef410002f480c00866bfb00003c803e0e701000700800f251a313080241769e8001203f39c002a080001d07aa30841c090a5800480800337cbac88801c0800265014a908030080045dd167308054080043f3a20a88068085cb800900801e1700c44880840800c9d0d3b50803a82d604001e0e5b600002080007f2e447c80220e368800060804bf7000e04803c0daf04001205d150001e0801ae310d07c8104080983b00061c806aa3a658002a0800e870104dc80440800265007f54804008004a901c98c802404cecc005001e6c4002e41d918007e0800095bc0994801e08001390102c0814c21c2d801cc020a9002fa08248110010d4801a0819d210001188048b55cf800881de7b800667be814000e08005d5002c2080180806193026690801e019edc00ac081bb8100198c80a4,
  0x80021d08002dd03a1f5002cc6f614008204275000e608008cb146624832e0802a9d007a288030080110b049db88018080b413000f18801e096609700000c804e0800f4d002dc08038080091d0055908042080281b0015ec8054080e1ef00012480400a3434013493fa9400ae06dbe00030371f8001a28c4eac00680807879004aa4800a08012d1009738800e080007f0b17e480246bdff4007e08008a5002198800ad18044000c080832900e604806e29021000d8080300101d540804005a540000606d50c00d4080100f000e9c800a08070f9000438806c08005fb77cca0829608085d3003214810e4862c8021c08006b9005320800c0380780240067eb8002e8ebe64002c08051a70004348018080074b00c8cc8010080279b00216c800c0800277011364812e08030d10736f0800a080a2f700176480421f003800320804d1b0003ec801008009c71d175c80120482d0001ed6ccec000c,
  0x80013326f280802c080428501ec88800a08020510014048098080279d017e1c80be05b6f8020a08004cf0071f480b608009a34f0e2880ee52fac4003809109b1000044802e080024100c24080140a8c880006080a111005014803c0d00ac003a080425b0512a080380800bc3010eb080e20809cd9000a8c81340812f49000d54802402030c0006080004308000ef340851000a08068d701d0c480a404f37c008a138040001208001cd04c52c803a0800065201558807408006bb007b40853808001257e1350801e08001670156e48068134e04002438d254003417a9fc0024080064701032c80062c4cc0005002b120003602af2c0018036c34000a561ff0002a0894bfd000024805a8d0588000e4b565c01ec1a1f44002a282f20008a08091db0009ec800a14b7e80002085b5850001348034099a0b300000c8012080065b008538809608001df048384801e0806845003900802a,
  0x4a67000030080028302bb6080960800e2700828c80b60657880058080051b3a1bc880368129f4004e08100c1000630800608350db00027c8254080f8cb000e6c807e080824300b4a08016a16664003c0800a1f87b3dc80141b610c001002dccc000c67dc3400780800c07017d5481446863040086044338019e16c16c00f0093846f00002c806a0846ecd0000d88038423278003c080136d000c4080d20801f0d00b8f4823e080678500372080ba03c2c400320800cb93145a88024080048b1c8400804604eb4c00124b9570001808793f7000060803e085212300002c800408005db6d0a34800e0801a6901b680802407f0e80022065eec002a083544f000120802c0801d950ceed880100800c9100913880240800097080013716d0a10090081411f0000c080140a0f62100000880b23249e401ce0800335005da8824882c4f8000c080022d00fb908012221914007c080090700354c802a,
  0xe3ac4000457c39c001ed4e758000603ea9c000608027d104ed2080260bab7400a0085ca950001d4801a0800137271ba0801e08052e5000614801608008e129899880d212af5c00cc0800d3f027e7c80bc8fb1740078894ac4001c0801df50042cc803208003cb83bdc880460d596c011c0804e91003efc81c801e1f40244080069d0031ec812c131244005408000e90491648054113e1400680805b670012a4801c082abdb00056480da1ff2280018765848006c0806251000370803a08007370f048c80920815b4700135880820a84ec003c14f964002c080042d3b7ae480363de818003408038d501e450805082d8d0004008006fb0f123080920849b2b0000f482701eebac01ec08000f123f56480a05e77fc000808486f500010c805408543c002a080264b005f38801208009490082fc804e08a085b000028800a080e61d0001a480120802ff901acd08018,
  0x7323d800140800fa70494908012425be40054080ec7b00034480060802b55003188809a6bcdfc0014080094f001d3c80280bd96c003c080703900a74c80680803c97005354802478131c002208003a101819880c20801cb50f2074813830ac5403760885ce500007880020803e330045f480a2080052f14b6f08028081a681001da0804e080007f080026904fa7d005064877c00708d726c001e83dd38000e0c5f83b00000480240eff3c003a0c7410004205af540042287778004e0844f090002f4804408002dd1d644c804e060788009aaf302c00141396e4026e082d30b000390801a51007c000a0801ce1007b4880989ab698004e03a8a4000a0817e570003488080084e2990000e8800404f50000200807dd50004408022081e0890000cc802409ed9c008ca99abc0268023b2c02ee080078b0bd6f0802c0809c110039b880a0027c48000e,
  0x8004e13b1c9480280e775c006e0802f510034a8803c1f36f0001c042d080114171ed0004208244450003848020296dec00120800b99001b588250064f6804f4088b7830000a0809408c009b00001880206d0448003c19fa000054080017f08002cf058da900100360d8002028c0e8003408001990109b08032139c4c00300815eb700052c80420801c4500080880100801ba702200880b408704410000c0801e0800097341a9c802609ce1af000008800a08012d106951c8030091294900003c8002080959f007c40801208004190ed10c801606873000740800ae5003808800a02747400f0085dff500005482d009f2fdd00000c82ee12f8e8005003f0b800b80258480080080002508000a712f0990018b75fa8001807ae8800240803b7b001960804208c4e670000148022123768000e080169700f22c801e0800827154c4080240804ffd002998807c0805fbd003000800694d034004e,
  0x16034800840801a4d011030825608001250bd8dc82c033a60c004e080210d005a2880820865ba500012c8072467ac0001414b718001008001750c38e8804e02121c00184e0384016a0801327003de8805a74d1cc00220e59e0001e08013371092fc80560809da50014688024080019901c750802a08336a7000184801608005fb211f508024098418012c01d3d000e008028810d30d080720800d2d552b148034529eb400663c57d800b6080803f00167c8006080013708003d1012ac1012008000e3211f0082d003d1200138086dc87000050803a172b3c001808004d505e8fc800c0932ac00aa1740a00076080356500087c8042080103d014670801a0807663005e6480060804a5d0087508084080b82d0001a8804e02d9ec00400802ea300231c8090093e28300000c800c080026b0212dc80a2100001fcff270803c24bb680006080d3c000e081aaf10002b0802e28fac40020,
  0x35a298008e02897400086ce324001621dd10003c465bb800441c6ff0000a040854000e693c20003008007370058c0804e0801367016064804c0c4e24007e020df00014081a22d00020880123c790c0042166f40001e03b08400060809ded0002f880400a210800240800a7f0e03d0801808004456e790080a40800f47173ee8802808021490c5b38806873a4c8016e3f9c7c0114080049d003314836008005db00fca481d80800133014ab4807a464a7000580800125080041b018d81008a2feadc000625b06000060286a40066029e6800120805a2f003714801e081fd8002c194b70006470e61800120852e3d00006c80260462f8003c08002ef09b6e0807008001a3015240806c236838002a0800cf100350480200b39b4003608012d12d4a78800a0800ae7005e2c8006708918000891ba480060,
  0x30e6b8000e081ea57000c748040026b4400200800b8d00182c805e455af000146f7568006408390d90006c0800208010b141d94480ca1afe380084709ce00080082e0670005e0804608006d925baec813e5f4948002c3a814000b8080074501eb10802a0812e2f000b04808a0368b80014171ac0002e0800e5900cb1c80740809bc00180800dff14761480420266d8004005fdd801580d40d8038e09a1c400680834fed000124803a08196ab002508802a0801b3b002de480121e12c0000e0bb81e900000480241bd744006c080517901cccc8006032e78000409c69000a238fe8c0002081fd6b0001d880420804b590008b4802a08002dd080033500ca31004008001670445b0801e274bb400560700a80004080002b1663208068080009708002e706d851000619839402b617d76804aa2125a400aa1eae50001c08001a500bec88008,
  0x413498012408049970238b0832408003ad37bd68800e245c2c001e0801a7d166a908058080118d0e42a08030061380002c547468001c08017770022b0802c0585b80036194084005201e348000257ac1c0084080085d00db9480400800dd503261c801a09df2800240800abd0a4d80801e0801bef003bec80300801e4d05efe48010b0ddec000e49d9a801260800f170160fc813c08319030002f48038080238300bd8c80108f9db400a208000890f255080f80800151212aa08384080c65500219880dc08026c9019aa080b6080485b007154802e0800137080015117a6a900244c3cb00062174304001c0ed33c003208001013796f0800c019eb80010023868003c0db0c000c81355500004cf4db800060b2404001a03e318002e0805c51021f848026081278b0001c0807c039fd803d403c26000100800095098400809808003a9538bd08004,
  0x800c9100ab8880be080009d08001754256ad02f009bd440012055c4800524c29fc004ece497800121fb8640008085bfd3000184802208007510021f0804403cc58005224a23c005c02fc44000a0812e230001c880ea4f8bdc0020022f9c00460804307000ca880360406a402ea0800455b43db8803adb345c003608b37a30000188078080121d097bd8803e07bc5c0024080a49b000334803c08002393a6e34803c080220f003034802a3fc760002a080025108002e70432bd0172080010117e36880e64e6a6c0010080004308001b710edd5003c080895700279c81a41edfd400200952b9900001c801208037030778a8801801be7800d8080b6470001b880ee0800955005f94803e6dace0003a0800ae5927dbc81a60ed3a0004e076fdc002e0803f650427c8809eb57434004604c02000140b2648003408010730014d080740800a5707e388803a08037df06a22480fe,
  0x858f3d0001e8802a042cc40012080045d009130803462a1f800a8086ea4f0000d880240893527000090803c0800623012018800e40d20c001c08009e300396c801409315fd00001480160805b0f00333080060800f252dd644800c08514f10000b4802a111fa8000c08000c50d4c40806e08189cb00016c806c057d84001608000fb0163e0801e08001f712feac80445386f4008e08019ab1c8f008114199a88000e0209740010080068301217480847d4b0401b80804a39000784800a0800fbb0026d0808c01aae8001c2178c000685766700022a3ce3c005a080083f007308803c0803cbf00408080b00800a7f014120805e08175c011008057010137a482f8080024b0a57bc81ca0803929013f40800c02d0c8002a16f57c002e093b08b000018802c01a960001c21de780044205a20004208083530007fc801c02f9940012080065b012c0080080803dcf019f708054,
  0x36a5680058080174125039881401f36880288abe348000c080007f9a61208034080048b0bf62880720bddd4014a080035ba6bf008024adac48000e14d22c002892b764000c08006f1002bd48084080037106d89c801ac124b800048ba610000c08006c50020b88012080e8eb0008f480b408005d128a25c801e084abdb00009081040225b800b20859d4d00003c801222bd800056084699300004c80b4080023304f7ec807e23785000b208103db0002648018067cd4001208000b35127788008027608002a0812a6300139c803a0800c5f0016e080249c8c8800c203b06c04e498f274003008035dd01053c8038088fed90000f4801c0800059027ffc80420944400006093c5400060800fad43cf3880680197c80082020964001a0800191d2bae080040809f910064f880120801ce10a34648012080cab5008f708008205c40028296260c002a,
  0x8002bd08535880520805ffb000c2480b408021af003924802c0800c31007ec4802a080312704da808046080013352d85c80120812dd300099080147cd4980010080071f0023b880600802ec302ff588134080079d001ee080ae080038f0340b481140803d1900cc2c824a080166900388881d002b6e8002208048790092dc808008082810001f480a24f29e0001208001cf1dc1bc800c080026500736c801009815400542e2bac00061f09b000021499d4003a08003fb025728800208016250225c4803c080728f0003ac809608033ad037cd08028a6ad600012022f14004208006fd16bee8801e6d611c00185d4464006e08065c50011b080182f4580003008029650006e0809a079b8400740803d43003d5480ea080006d17fa1081da06b254007e36ea8000100802e1f051720802a0c0bc4000c08008270034ec8050227e6c008a0800ac1a4f2c0800a0800943055fd4801e3320d0005c,
  0x800a6700ba00801a0801c73001acc8210080b5a300043c82fa077d08000404f35000260801aa702ecdc80100800f4702af3c8038020d74000a150fc0003c2f4558003208007eb05a4e480760244680006080645d0012e480d80800b1504b26480360800293016110805a0815583000324805a080115f0141d8801ec696b40014041dec0006080848b008ff880100b7228016205ec8c004e0258a8001e080098500bd548056aa3d50002ebf91840050084524b000034800a0804c7f001c80800608db94004804dc64002acf28b00092353c0c0076080008b080010f64ab81001e08084cd00a05c808c0800455010b64805e22d610001a080022d23ed7480a0051f0c03926d1968001c080374500636080bc040c28000c01c93000368f82c4001e446258001c081d00300165080063a23e4007e3f03a8006c080002b532b30808c,
  0x806421001cc081c6080509f0022148024080003d080015b088285002a410fe80012382fd40138c82dac00c8080777100023c808808256010001448014264a9c020a080016709e27881a208319d5000054803801a764001001c1c4003c080221b00a08c80121d458800020801c2b002bac801e02f828003408006850a39b080660800dcd08571c804a080030132263080ca080007108006df0203dd00620820663000868801e0a960c0010080662900063c806c0801ea100fdec80322a44c00334a3264801880829b630009c880b808004637a00e8800c0a8840003c413688000c586f50008008011a1003e308016153144003026febc00322e324000723776740090080049d48901c801e0802a1d0005808072acf964001c1116240014081824700026c801e0800e8f0046008106098535f00000c80f80213a40180198d94001e3a88980004296f400060,
  0x2dae8001c080063d099b108014177b18001e09f3d47000014801c18e07c005c576fac00f41fc6a40050037874004c12cec4005a084a7eb00007881ce080007f01c734803e0949f000b80805827001da0805a08671b1000114802c080161b000f34802e257e68008c081e8ad0002e080c0080024b0087a0801e2df6a400040800d85004f2c800e148dc000060800cf1001564807c0800e590aeb34805602c57004ae546a2c0006080c8b70004688020082172700048880160800137080025901ef9d002ac804a8005a3650040056080006d02ef1880ee4d2c4400180800511076b8480f21561b80096b05c24000401ccec00060820a290009a8802408289ff000c3080360804f25000864801808002510197ac808401ef3c000e7f67b0001c0800d8b01381880140815967000d308006080082708944c80480800265008ee4809a080069d003360800e080742d009e8c80a2,
  0x8064f10122c880c00800287006e1880580800fb3009df8803628593c000608004b100d5c080620803419000a8480340822dc50002948116080044304c7f88028272da8005c0801d3500122080a80907f000e805154004be08184c3000134807208000f1034360802e080061f08610c800808044ab0006ac8064080686b00027c803880ad9c000401a184004e06ef28000c0318000002048d9c003a0800af30015788048398748000e099e14000a08048550043988006080162500de0c809008b08c016408140330001c4801c08016450e4f3c80240800b93698a3c800eb525c8003c760cc00060087f48f0001008082228ce400200800a1f0064b4801c08021dd00a3a4800606f288006e0800d010022f4811e08001f300a6e083c20803cdf0044548024080132d045af4803c082090f000734800a08000590800139047d7900240823a8b000fc080180804c1b00ec708018080009d01a0a082600e6320000c,
  0x81006f00084c80060514e000020800eb700bfa480168a5b50002a08011d101461c803602973000a408023290061e8802407d120036a084a4af00009c830221ba6801b60803cd100ccc480040801247011c7c80621d24b0000c8eb5f80024080006b080049304c31100122c138c004c08002ef0d0e2480368fdeb80096083dfc00660810ccd00069080720820d5900009c80120803f3d032c28800608069bb000f9c8066695730000208031ff0806bc801608001cf080060d00bac1003008406000f0082f81f000900801a0caae9f000004827c080783d001ffc807808001e70092b4801e0a695800a00800e75001cf880a808009f7002628807825d3b8000c080036d3fb85080060800c6d5171c4801e0800d2121ef58803608007cd74f48480720800101264168807201b75c00bc064d0c019c04c2e4012e08155b1000d2880d6464c1c000208198e9001a68801608069430016d4800c0800f6b012f248056,
  0x697c000400801d870101408060080019115b88080680811fdd00053080100805b250032d080322fec7c02260800347480420846a07a854000401c6bc000208006a104610080400800617104880809808000890d7050800408004bd03d398801206f354003c0ddba400300816b1f0000b4807201f2d800380800955002eb8802208002950246b480aa08e9fb9000020803a0830e410000fc801e08020c3002a9080423f093c000e038ab00030080a699000550800c0c731800120822a050004c48018080595700037c801c030894004404ae34001c080028104373480203c17d400a2110d3800065a082c028208006d9049e0881da08011590e41848240080109101cbc4801808002c50b8f0c8022b5a430001806f1200050657940000a080089f56e02c806208000ef0800107154bb9005a080062f004bdc801c19ca6400240800a750061ec80120800de50012f0806c0556680066,
  0x8008bdc21ea08038081a533001310821a0805c7d001854801803d0d400481261d401e608002a118033081a60774ec00ac0a0a4c001410c2ec006a08003cbba4f5080680711400006080031d00475480360803bf5035a28803008007e1003178808408017c90846a081a208029bf0040bc802608001f30117b080160800815a1a42c800cb5e0fc002c026eac007e080028702d5988006021d54007019d6f4003e081619f000250802e21d3740008080c9d900879481e6116888002e2a536400620800dc703c5a8801008026d500b17880060800ddb006504806c08011c5009dd4810a09d8e003000805c39003d6081f2080044919dc3c80280568ec0026080001f08001a35502210004080102500b448802a01cb84000e03c8c8009c08011a70b285080ea01bf8c003408060bf007044801209333d300003080025be8fc000a1051080036080404302363480600ccccc0026,
  0x8002f9013a3c802a369278001e0261ec002803672c000e0800f0b01e0d08102080084101a0bc801c71e29c0170080204d0014ec80d88b966c00584f305c002667da6800280800059045ee880a85179980020080e3290002f88028080296900c288817408143c30006f0802a08099cb00086480383a21f400403771cc001acaf91800ac085b37f000060825e0800e95001adc81280c8b34100000480280801a1700761480300807fed000954805002a5fc002a080364d003b30800613045c005408085eb001814800a033258006c08a7d8b0000308074080325905d33880b40a15c0005401c708004c08001f3051480803608000b384bacc80d40800151080017b01757d003003471400240801645000aac8016080037709fee8803e0d3ae400d20803c970060c8808e0847d61000174800808016e1000d3c804208e980d000058805408000e93086e0802e080006707df0480c27d51c00070,
  0x9b18830000108042508cac0024c69e4400b2080086901d160801e0800c2526318480140802ea300087480101d56ec0002080071303fea88030048e48003c0802ba302854080640bb45800d47acc90001c08003cb1b17e8833843d158008a082c13b000104803410f494006e034eb000480308c00004aa0148009624720c001a01a0d800180644f8009c1d07b0004208e5440040087c6750000848086080017f033e6080180801c73002510801208002d7028fb4808e8fba70001a19154c023e0800c0b03f540804201a094003808002690528bc8040080009702112c80246df4c4001408a2025000094800a01b9a800f0041dd800ea08000a7080030104ac95007208017d500c390808c0802519001bc881de08002e70088a4812016f73400240279e4000e066d580048080002f0b8f8880342cd3c000082522900012,
  0x463c800048144330008c080050902d1b8803a080281f0e95a4802008405410001f480ac0800a6f03f6e480445e22fc003a038d90002c08000c708001010170d900c0052448010208010fd06376c83a8035efc008e21fd6800840dd88000620e1064000a08014e301cf98800e0612440006d14e8000ac035f58001e080ca9f001bfc800618d1a00056080f8b70056e4801008005652fda8c800e080283102d448806008407e70000c8801c080015b00db00803c08126530008b8804808008c30ac5a880bc195680002208008bd51d20c8002088bf73000098801e0809d5500020c802e080001f080006d3476a1004a080189b000a9c80a804cdb4035808f07c00aa028c78008808004cd49f2d8813208000bf08000c7021ad500d413b8a400a6080085f08e650811a0800fb500120c80180808ad100d4dc804e01b1b0000801aa40010203c73c001e08003d11070008016080038b605acc8002,
  0x80018d05040c802a0800cb9002f28819e0802e370099cc81c8082118700132c812808b6c8f0000648034083e7e90004a480080803df301610c80400b7e040036080051b0316088002148bec00cc0800713041314805ad45df8018408039ef043ec0810a27ef9c002e0332d000143026d800100825caf0000788008087968000a082bf1f000174800e02210800b40f8560005a490f6401488df5f40090042f0c000e1107a00040082ed59000060805605da4c00840800b651bad3c80640808411000564809e01ec980054083935b000080809c080510b0023d8806a0802849058dac8266080102b001f5881b00801a7d0b42a880520800e8f051e3480140bb252f000004800c07937c000a080025106bb50803c080b08700040880cc509ac000063316a4001808002a507ddb480420800101080074b00df81006c08014cb00b80880b4080005308000890518410006b98e0c004a0801391007d208010,
  0x875c8c00300817239000814801c0800377080074f007ecd01b030dfbc004201a598003e083049300024480460800125080029500dc51002a080028705d41480420800b8955fe78805a14edc40098083c15100006481208cc8ac0096080124105b9b8800a0800bf500294c803c16cbcc0006080062b023130801407c4c8004e0b8cbed00000480600805387028354819e0811a1d00223081ce080632f0017ec833c082a6af000124803c0806641001c3c801c9483240030080067903435c800c080413500675c802a0800a6143b780800c104e08002408005810286e08030080003d08000ef066541002a08b061b0000b48078087039700003c8020080036d80a5e480825093e80048062d4800501ca398001008037df076bd8801e37e45c002016f504002401d714004603fb2800140341500070080108503b5b08036096411d00000c80360801c4f00cf18808c086660002a1190540052080008b0580f8801e,
  0x8163db00076880603c73c800543be8300026ae9dac00ee45544800c005ca480042080dd390003e48006077748006e1d1d4c00cc08331510005ec815a08030a309b9d0810e088b5400c6080e08f002268800c578bb0002c080022301af48807e0801d4b004e0480cc2c89240028080af8b000534801e093b28004a08010850773fc8076c16c68002c0da86001320800071057ddc828808100a3000214800c06a1bc001e027b7800180807fcd00063880180805a80016080027700b61c801208b1b0f000048808608071c300a87480483709cc00040800b29001c748042080f0bb000540805408185890015a8804a0a6dfc0094081a5ed00198c805408000e5010b0c807e08015250039a880e408032a7001ad08306028b2401020b946000361e7854004a08212650000e0802a0e58440084083a87300034c80ba046df0002a061ea40054,
  0x10000c525524c803608025ab0214e080500811fcf0002c08030080b53f000260802e1365cc002a08008e10b8830800e4984c400040d34f400180800dd30044c48066043fb00032081b87500065c80a01b7adc00540800607005124802408001f784e034800e06c9e0002205007c002a01e91800e4080100f4df880801216ab5c001e54dda000a40851b3b00033880040fcc9000420809f0500152480367709a00054107b08001e027774004e88086000200816e5b000620813808011450519d0821c737cf8024aa37064000208201ad0001a08010082a985000540800277de2c005e080065502d90080720609cc00062425500030080028300621080da02914400a2c74f38001c08009d9031380801e08034190031748072080e831000ea0805418e988007a5862f4000a0801d53002fd080620800955216fd4802a08005d50241588130,
  0x8062170014f4800c0844fdd00012c8090038214008003887c000c08001cd08006a1012dc500100813195000ce4800808d0703000034802e0823269000150800e0d69640034081962100102c802aa96278001e355b0c00061bc99000140302d8000a045054000e0801253031fe880064835bc00f4080115f0098ac801e02b3c8007e080181d000eac804204e58800a41184c000c4080a0b50003a8802c0800ad9084d6080487a7bf0002a0801c4502e96c8028080019934c0a4800c082f28b00036c80c60805d95001848806e088465500005c802808baca9000024806208041cb0592b8808e02f82c00da02bef8000408008c3560ac0804e08b8b400aa0800d8b0014b080a808000e52a7100853a080033d08af7c8004080148d001efc80300800185348e4c801202f400000222c5040004080d67b001d7c806e0a00e01000008801e085e7e70000348058080292301650c8024080082978c00c800c,
  0x80041901027c8006080052f00d208801645d74c0020080169f022fe480820819e9100127880aa52c034010608000b504d478806008003b9c4e9d88050085d1450001b8806c2bcdf000043e617804745c5c2001a608001b7008fa480a608120f5001608800e0880f590000ec8042aa41780012063f34002a08004d5038ef08040552e7000540800c91002a18800e0803f6700082480060802b7b0088a0802408002f9080059f00b829004c080004f080010d05e381000e080241900727c80a6100008b1d56c8801e080229f002cc4800e08003df038440807e01edac002804815c00a8cf05c4000c083314b00012c800804643c006017b8a4000a0f9e8800ea08115190009fc81460804297002a38816802c3d800180800047080006705216900f4080003d2dd6e0805609e1bc003c080268107134480780c842c002e08005270164d0804a3f64e400400802f81010ac4801201b82800c22849e402d4,
  0x830785000084801e265ab8002a05f724003c08001b708005fb00848500ba069078006808006f111f0788012080e24300023c802a482990010e0800ed1006f1c802e0c5418040803b65800922204b4000403090c001e0800035177300802a08004637f457480560803ee100a00080465271b40036032a4801765e9474017201e228008608005650081d4801e08023e300179080480800e1d00796080cc080038b02d8d88006a9b3440006080092308683080220822bf70009548044080042d023a2c801208025f7007e4080a094cc8000e60475cc016604edc8001808116ad0000d880620800bc3005f3c800410a0ac001208004c70b90588066507984003008000ef104bec833c08000c508002e703c29502ac08029d500122480680805ddd0003148004289c44000802cbdc002801dfc4000ec6a468003c08004a9007100801217849c0028085db3f0001d48014,
  0x5cb9f000060800c25001fac80902365dc002e082757d0000d8802003eaf8000a03276c001408091f90094fc80120803b030004e88004037ce0001e089c4a3000084803e026a3800222a513c0006080015bdb1f08804202a06c0002064b50003401dfe8004208002a107d58c80b60bed08011403f0b00048080004f08000a7054741005e08010f101a064801e020fb8001e08246790001bc8038080383501d77c8016080af99007bf084b808008bf1586008282696c2c00120a7b48003661607c00100800d85008fac802a0cd0f8006001d7a8000c0800665d882e08048083ed5b000450800208296b90007648042080013908003970295b9000408004d56d620080180800095174570807208000b5080060702193d00125792e8003008001a50554e880388428e8009408f9d7900003080140805c7501404880125da124008a0800df30344f08004132a98000601bfcc0054,
  0x8bafe8000e080238f000c4c8016085e36d000150803808003f1154280805ace96cc0076051660002a037d34000216128800100800191009a0880cc080010d12f150802a093b8d700000c806808003a1264614805ec64290006e08002e301bc1c803407e714004a5f9c08003c7dc7200046080b69b00063c80a401e404015012650c04b6080144d031f408012080079d00de14803c07981400300e7dc400360805e730028d8809a3dc25400029552e00016020fac0038080028d00eaac80220808eab0036c080f008000a34654e080062820cc001a080026903a8a08064080220f00325880060800cbb008dcc801222b76800480800151095bc88096080440b000b7c801863be440068022d54006608079b1000be0845a0803a670173c4824ed35670001237bd7c007e029f30004008025e1004590801a08079b7001e9480280a554f700000c800e,
  0x80017f080024b00a33100100dc5f0003c08000e516f3c8800819761800066db07400a0290c940024080159b001824800c0806c55004554806e02416000f0080354100290084da2e789c00220801aff01f128804a3279dc001608001190102a8817603116c002e82e300004e991aac0012038040000801e35000064fbd9c0004083d45700042c801a0800c9d02e91880b208001e707ca0480140819d65001f6c804c440c34001e080028d005b38802a0800fad0735b4808a0809203008fa08002080202d000c9480340c13d4005a0804d05000300802a080096b16b42c801e0801cb5003b7080500b6a1000820801b4f00372c81aa0ed378012e0813feb0001b4800609e30e500001080062106a4003c0809829000224805405ce6c002401fdcc001c0337ec000c080094321db84835a7608d8029608064f9011534800602486000727f78240022,
  0x80ebb7000250801c2312b800560ee7ec007808018850351bc8022081f75d0004c8800c08002091c3c80800e40d0ec009601acf800340808df500159080301e6c900002034e2c001c0815b470015848006024e88001e0af74c0060080026908004eb010f2d003c796cec007208095e9000990804e080586f004914804208005ad376650804a5f97bc001c47e08c00500323d400de028d78000a083506f0002f4804256ea10003c1ae4b8000627ab0c00e00802a8b00805482260800295536d60804ada498c002a0805f5700153880720a876c00280822471000594817c051b8401da3daa88001e080075100fd24802a2c6408003a080728f00215480aa033ac0000a081212b00084c809808005ad080075500293d005e080276d000840800e06923c0064081045d00315c80143c22b40088080042701aed4802a4e0ed0002a08012b900bab480b6,
  0x807439003300800208005d10180ec8030080024b0a2c7c800c08000e926bdbc801608007610030d880080800a990578c8806c03be9000f006895001080801241002d80806602341c005417aa94002a08000b5080016f036da9001c0800161016c80801a080015103fc44806a025a5800540820a950001b080d80800b15005460800c0800b2900367882e208003770c37bc828408034a507104480040d1c6400021f76b000360800a3d28313c803608009a9b79fc880f45fb230001e080121d2b77cc80240800ceb0200dc8018971c04002a080eb61000df880867d9bfc009a08001cf00d2d8802a08002411b315c8036080c2cf001008800e0c6b4db0000048046080008312c9c0803c207d68005027f1a8001208005d5017ad4800c081ca0b000164801008001af080037104487500e02179e40192076e68007e0802add000d34805809afbc00360802fc300a89080800cafd002ac080013708005ab00bd69007805e3e8012c,
  0x36c50007e04b0640028aa68ec002c0863adb0000c480041844ac001e0bc0b800180802273005ad8804e4c584c041008000a3062d04814401dee401862fa2a8000a106dc400420618f000840801a7b1ae69880440800b23006a40805808087c5001b90800601a1240008103444001c080235301b95480c815b8b4000c082377300133c806c144c7c00040637d4002c08020c50013ac805e08234c10007e080060f1df4007a08251830000a0802805ded0005a0805c2f00639c8044081d60b0007b4808402f0bc00040800011249b94805a05f49000440800af1161c08812403ab00010847355000420800aed04b4bc81b62a690003de09078c00204babbc003607d288004c02e80000560801669026a3480541196ec0006a6522000401e3720002408001c9188b98803e17795c002e,
  0x8018c10068ac8006031a88002012bb58003a0804c1b0012fc801e08060850016f880aa6e012c001665887800241fbff000480fa8c0000e019b4c00882d981c000e0800f29083848804091cfc8001808000b302be78805004d7f8004856f0a80022c63e7c000ebc4448006a0801af3002214800208108a7001220800467bbb80086292184000c080044fa78fdc828805a9dc042609448a100002880403bc508003c080aabf004620801a7e0fa4000c0802c5900164c801c08013ff148df4801e080050b4a4a20806c0bef38003c080006b08000a3bb1131005a23754c006009defc0008080085d0b2cac8058c4a5a4001e086e0ef0001e080260809d6100091480720804ed70006108010080a289002010803e08004fd072a4c8058080114702cc4c800c0801c9900e1b4802c0e0ec4000a080289f0298e080301c848000120790a40086,
  0xafcc8c001211aa08003238c87c00a815da6c00ca0b9af0001401d1c8001c08002330284d0803c080e37d00493880a4216c1000a8080076d06acc0803c0e1fc8054008000bf12e2488018080010d0a72b880160de864002a0800293016188807834e1c8003c022590004e081c463000fb480080800b47001d0c802a642ad0001608012310023c48006019b4800180814707003768800c08009553197d0804a023a5c00220271980024080f6530063308038076b2000a008003f53027608018062d300014149ca8001008001fd1e99a88012136944000c0800c315fe4dc802608345f5000160802e08005bf068694805c0804b25007db4803a0800a81003798803e1af7d400a0080074b0026ac810e08017c9262500802a69e16c000208c6547000068801208ca3db00007c80e406917c0090080006108001bb0d420505da08005ad016d88801a03466c0010,
  0x8006ad18eac0802637c6b4012c01bd6c0196080152b19a310802c080283f004f18800c091280002808000c10390308054086a73b0000a8811c08000950242308070834ff00048066ea0007808041bd000bd0800c10e768002c029c80005a144db40006080f5b1001c40807e0800e7100538480a8080319f0031e4829809d788700000c807a081170006008044a500131080480800eb109d10080a008002e30195c080261ef94c000c0800a1f017fcc803c10fc4c0048081027d000814802808005ad042c9c80360800b030027a880781574e8006608006fb03c654805a247bd8003e10ec4c008204d5380078080625f00166883bc0b6fc00066d241b4009a17a6c0005a9a05fc00420d97880018081f9db000c1880da48941c007608010e7036df8809608009e30ae81c80080801ec7012484809a080175d018a988038080275f013fb8800a0800067080010f0d75d50054,
  0x356370019a5e1c8c002a01a6780012159fbc002a08010b1482950806008004ffa6987080944651080036081374d0000e4807a08029ed00056880040b790000180827947000270802616e6bc001802d2fc002804e06c002408016db00495c805a0802ccf001ba880200800fe91734988010ca3ba80074080e7d7000ac0803605479400100804ee90111e4801215fe70013e08022a30693fc820008003f1005aac842a6f69c000b00a71e0007e0801c5505c9cc803008002b3007a8c80100dbe4c00140800e9501c5c4801e0800265072d0080240800083025c888058136518007804c788000208029a100b144800c1f790c00485a8a8c000408002e3049e0c8066029388000c01f08000080804177041b908022080095f005f34801a072da800b81bd5d800a80802a970691088116080129709a11481560800bc300d6a080be08011c50018548012,
  0x80448301aef8802008006d903a858800607f9f4006c0800f29016d7480700893dc002a080032b00705080020808e6900bf14805e0245d000325f32ac000a0800b1b008bc8800c08011ab034da0802c08019150045c8807e3e95cc005a646928000408011ef004c50800e08047bf001534804808003c7013f4c801c0800fbb0028748072080341b00f22880d83be06800a42455d0007e0800a210302bc800a021d800072080858700cdbc80260809b1d0005f080160353ac02b808001c108003b3015b7d033e080521f0261088040083c51d00010880120808b5d00b9dc803208001391a03b0801e0800137adc834801c78ac8c00560b55100090080148d33b950800a6dda9c00600800aab02becc8014080ceb7003acc800685a4080066080041928c324801c2478cc006608018e5017b0880a208001eb080021d05109d001e03c948008c0210800006111e6c0012a05e5000780868600388,
  0x8041b705992880b0080756b015988805a080266f001cf480068ecad8001c08000a7066ff0811a01ad9c001e08004070207608032ba22dc005208018a700112880b6160574001c080015108001cf049d35002a0806037001560800808710210000b08094d4f5f8001827e628000608ca73500003c809808000650ad2cc801208002c50bd3588084080f8ab0007f082be1b14fc035a08078ad00fc20800c78581800180b553b50000088018080ece9001b38800642f0bc0162052da8003a080009d08000f10f0385001413a984000a080240b0425b8800c5dfe7000060803ab7000b648066080045500c8288014c14e900052082af41000324801e0802b6f0027f08030080ab89007530801e0821713000b7c801e08022630039a8807808729fd00007880723831cc00080f0ebc007001c3ec005a03e0a0000617d7d400300801fe1000abc800e2da7c80336a09eec020e08009a30248108084,
  0x748640016080246b037248800e07ba4c000a27a6f8001408048e502d9d0806601f48c029e080661d00e8f8802a0801fa5168c0c801206153000c00218d000d208231530010bc843822ce2400380847d530000ec80180833cc700065c801e080002b13a3c0804c0803509000858800c863df000140bb918003414f88000080809631007850809ad5a4dc000e0800fad003e208006952a9c005a0ed1a000a008003df03bfa08018080028100b3d08020286810000c0d92b8001612f09c01e60800b9b5605e080682063b000120800bdd2a1eec80120abb0800283dabf800540801c73042c90801e08002930800397024685015808001e708004e1008865001008012df00176482120800d8b6289608126088c6ff00001c8204080d891006f4c8030c8b664001608019931057808072080092f217ee4800c097a040062a4e7c0009a2673b4003c08002ddd5cbac80f6,
  0x8110c500026880120ae1f4014208000a7080017b288e41044a081b4c000801a5540072080d177000a88807e08016551665ac8030093dfc000c08018df00274c802a0a04c2b000010803408d648000816e80800a808002e7007dc8802208016af084924800e01b658002408000b50bb400803a08032cb0214ec800c0800bb71d1cb480a4030cac00062b5aa0001008002690366008002080467f00040480240c45940046076a88009c0ef190003208136ab00368c802202f118000c08000352132708054544f680012080bf0b0001d4803e083f5450003f88046080b53f0003b4805447d2dc004a080004f0b38a0865e0803299005664802408009ef0bf124806e0801aad002ec0802e0801669000fcc801e2f2d2800066c753c004e045f0000780807f31012b7080d2078aec009208089c300d378801841c488002a0802d4d0508fc801812f644002e0800a6f3b20688002,
  0x80069d005af8800a08057b5015b4c8074200000b43c90c803429b07404160802b4b00f8d8830608000a708001f306b015004e08bb55b00005080900800cb307d2708006026df4005e080a3af004f08801e08036230170f4800608002e30a7b20800e080b4f700023c8010033c0c0048081b01f00039c806e0801345015a28801e0805a67016c1c805208003e50623e880241ba170004e02cafc007e0801763223458801e03621c000e08006d9009320800a080402500723c800c080152b11cb8c8050080e557004cf48004a93a6400389b82640066080008301b5f0800a08000e508001850345fd005c0315bc001c0801ead0012e487ce7d613000729e3b7400380808bfd004f24803608011f5098ef08004aad1c800505b8458000409f30000060800b11017d24800e08009ef001a4880249d81f000360613ac001c0813ccd000a1480440af78c000a1238d0003c08883430000a880140809ce30004708024,
  0x2ffbc0022140b80004a0817f4b00100c8024080143b018e3c81300803383063b7c80323f2da0000cb053d800960806f8f0120ac805208015d702c7d880325ad4140030080f0f70003ac816008d822900006c800608007510295f8804809c6a800c20800dff0036d483780ec23c005a0801b310191f0801c0800151139ae880180605e800ba0800d0300c9548026089858003c08046cf009fd0800c0800071028438801e040e5c001619e93000268d4b040070392514000c08542e1000084800608004270eb8c08030b07960002a1db71c01b26fe308027a01d3c4007e5ba898018c080006508001070afe61004e08021d700d9ec801a080010f08002e7038171002eb1bafc00504605dc00285272a400f20831327000520805a0800259252b2c80120816abf00057880721604fc0004082f4bf000684800604ff5000a802ac000032080026508002cf016b7d002a,
  0x9510c001e08000a7036eb880c208003cb032d2c80100806d7b00246c802a080074b035bb0801e0802fc30012fc8026080878f008968800c08016091f423080180803605006fa080180255100040294f900002080077300518c8030080cd310002a4800608645a9000040804008002a50276c082720801a2d001a2481ec08009e300184c82e20800257052040810822085000123ed424004608000c708000e302df01001e07f224005c0808a79000c7c8010d5630c002c22366c001015729c004845d40400322faf80008e0808eeb0010bc8006081af8d0004f8801409da743000010809a0a33d4002408b62c003202cc3000d2bf164c0070080a55b001554804825752c00600382bc0006879ed0014008186b3002150817808001bb79fe0082ee080035f02ca24803298e04000760800a85325af48002080003b080015d29c751004808010fd001340807008007db00afe080900d8840003e,
  0x6b42e0000a269124012008000c72b766480e6029d80002e080a3c700bfc4802008000f101237c806c096bbc010008005d5baf00c8488086174500002c8030035e9c000c080141b004684801e43dd280010080aea700ac08804e08003e5024da4800604fc8000380807b9b00631080160753e400120800f5b002940806208038dd01cc6c80060800685005cf0803001c01000100802c57004770803e1ba36400640801567207a7480025e8ce8002e0802e33094c44802a0800665005e388002080074f117ebc806c0802803070094803c0800761007a6c800ccd5b440078087e9b30000bc8070038b740006045e70003008001c908da50803eb27b54002a0800a7b09d60080600801db304ce4080340821dbb000168817608010af00130c856e080610f000630808c9716d8001c080050b50d3c0800651693c0096080136d001128800e0808639012074800c08018851961b480a02312040018,
  0x2648800a20800be15006d481c002034c0150080074b96de3c800c08ee54000e080002f0b2400802e0801d3f1303bc8012080085d003180802a04f59c00682db80c0058273b940048097efc003801a66c00160810d63000180808404a118023a081573d00011481160c61b8003c43eb2000480801bd104ead0802e080637100e4fc803002d90c005c0800e0900481c800a080089b03478880080845415000448803c080028d00fa40808e08011fb001374804a040df002380835ecd0002a0806008110d7000420806608002e308006bb00666d00500af9c4002208002510083d080fe6756ac00ea080046300bc60802ec73ee400ce08008590240f880c40857a0002608009c710e31480de0cce48017409aa7df000010808a038edc003a7814880002085f323000064808208039a1003de08012064f5c000c08cc43700003c801e080001d2314c8805a02556c004a,
  0xfa2300078080013303fde08030080007f24d0808002080004f08001fd0a416500047173e4006e081f29b0003b8804c080014b080017b032a010102080204d000edc80d21974d800f2a3eae4014e7606680194080783d002b10826e0dd8740014080456100224c8048080d27f00061480480959d0100001c806408036070039fc801e0801eef0028f88026080060d5d5c84800c0800a8504dedc801c0c203400bc08031c30045c4804007e87c001a080003b0db740800432b938006202a754007e080968f0034b8808e08011c3002094802a08045a3000948806602297400d8080011b0800287030f0d01d4080093500302482580800dd300110480f2080006b0800313156ad100ac08005e700df088012080107300227480a408050e30046e481020800e7d00152880d008018850009d880680800445004e0880360800a1f011e9c80960800e2703800080222bf53c0060080095f0204fc801a051b680108049528000a080037300f954802a02c3d0005c,
  0x8038e102c6f0800408003fb012fa8800808002e30076b880124c5784005e082bf69000228806e021874001c28713c0042084571f00042080680800d1315a3f0802e0803ec9002154803203e47001b40802803076488804e05c2a400e62e1a40005a08027350045f48142081a26f0008b88060770e9800329e7974008e6bca4801320804d2f00069c818217afa0004c39c0d80026080380b000574800c90662c0018044a740010060f54004a18ef8000060803199008d7c801e029e78000a1a511c001208002cf08002e301ce0100744365c80240da4c3802821542ac00c005ab84001c080fef500024c80480802a9700917480186225e400d808005b300c11480180800a390015fc803c080009d0194ac805c080d32b001dec810805ed2c00040261fc00c8080413b00796c800c09fa525000014801808003710201c480220802a2f0372788084,
  0x8006d30263d0808c07895800180803091001c28804c0800a7f003510807a250a4400120326a80024029ff0004c021b88006c080011908002f5018721003808031a900bad0806c697478004e038eb4008a0802a250029f8803c26d8300078080819b009bc08156080139f017854823e6b4ac800242566b0002c08023d5000d8880360839cc004847ffa401da080003b0e1e6880181635380018080122b07b7a8800a08008dd0ce0c480660302b8004208003470050dc80800535f400c4b9b6ec01c2082888f0000d88008080008b0260c8801c08038650089d0803008005290c15f0803e3a3cac003c0209a400588fd54c001a080ac1b000e48812c06b4200004035b08002a083b9770004ec80300235d40014082e16b0001e4804601d4f000240199f8004e080fd6f0014ac80fc080003d059a3c815c28b69c02cc0f4dec002a,
  0x8036e9010a30800c080c8a100065880a001d568015e7aad24049001f14c00080c079c005808242690002048018082349d000414800802650c0028307d34009e152210003c08289f900047880240646f000545aff58001e0415ac002808d832f0000548002039d780058292ed80020100002bdb0cb88016041cac003205d8c8009408007bb025e908098081c17b001e80804e6a947400c60b6818000c08006a30053c080642f005800a81af718001802cc58004e0823f93000294802cd7851400cc2b5a6401c208000ad9d21588040028ff803440583a000240800529006e08800a0e3f4c00300bd3b4004208007e100b2e082944a1a38000c402ae000327dcc74000403038400140801795030dac802e0805a850002d080444aacf800d808004cf0cc6e8800a6555b400ea,
  0x801931003420815808096e5000670808e0199d40198080f3c1005c04813208000c501c380801a080289f04a1ec80a06f5c4c00fe03fc1002bc08010c1050b08800c08010790052808062080017b080036d03191d000c08004492397f4801e01f65800161fb0b4001e8c0700003c09c708007a08001c901f0e480a808a10c007e1c773800282183b8001a68aa3c00427bdf40000a04a5ec000c0803925069a2c80ceab08f8000408044fb025d10807e06e64c006004992c0194309d1c002208fc8801820804d65025b7c821408052b103053480180801d9f001efc805a0808f3f005088801a5bc9e4000a028d70000c2b9938009c08aba0000e1f9934000a0801835112cb0801a0806d4f0006ac807e08bac000c4c41e6800182d7038005a080274d051924801a08000d308003df0173e1003608179590000d480040802a4000e,
  0x802ccb0697a080a008438e3000060800604c0ec006e08005bf0048988004080aa3b003e7080e6abdbd4003a3c5eb000209cd7b000a6080eaad000c3c811a080005308000c5041af100020907aeb000034804c401964001e06eb3800a4499b500142043d0401d611606002801a526000740800edb00d3b8804e111194001e01dea0002a4ddadc00961d042000660800bc3009a1c805871e5e4002603c71800066873dc0058080038b0da2a48006bf0c10004218732c0006152ac0002608180110001348042080008908001eb0deb51002e0803af3007b0c80021156900010080061f0885f080aa080019908003e500b745000408002f500b634802a072540001e01a7e4001a0b67b000161567440026080001f32fde8c00a08eb0c009608035b70014288050080854b0048f8803408010210032708002080023b009b6c801807cc3c00be,
  0xc43df8002202256c006c080215b0047dc804408021e501ae3c80300fc59c00b409089290000348024080055705f9a48102081c5910005c08094080011503c8e8844608011c301a4d482349a867c00040da4cc003e1dc1200040732a20000e080020950281c800a088c3dd0000308020022b700004b9ed8800c03d420800300800f5b001008800e0ff23c0058145b54003607e69000140c0fb80006080163d05a6048058143574000c080052900747c8036080380b012df880740803d7b00064080124e12c4004608000ad034d708020089257500005080040803fad0015a880b406de60002c0fb3f800d863df18056e3e4c9c001460f6a4002408014a108b754803c08302c001c08001a300e7fc80180c1b3c004849017c004e080098909b7008012cbfd5400e0047df4011e0800ed1002ee080080893300018,
  0x8000b308001fd0b2fa9004808003d1371428803c0800bb70024e08052080a74d000354800608001f700a4d08018171540002008077a700b7808064052938000e08018a70394b480666d3b700058080031357a1a08032080006d08000e304399d00a008046df0242c48018cfc1ec00f84763b40156080019144441080940801c13001518800208008f503bee48030082b0af0001f4804007a34c001208011a5042d8080060800c310106a480204f4c8c005892dffc00680270f40364080c93d00030c822a118178005a080033b0cf2a4805402431c001001d76c009c04e3cc001403a53400161873500006081336900045c80900803d4300057c8012080021d071340800c080154300c7c8800808011ab006248802818dff80002031fac0088b84094000c080348104f77c805002c90c00cc04b0940010420f54003602c208002624cefc003a0946380050,
  0xd02b0001e087ef3d0000a480189d0bec005408038ff029ef48052924c4800260800b8d2afa04801c0d230c003003b06400065b5d0800088b55c8007008001c9c14bc8800e0801db7001684801e0e9140002e2a11040030242364011008035e706c29c809608018e5003998822e1bf34c00d20a1468045408000bf118050802a08381a700008480240800be1003b04807a53ea800016080d06f0021b4803e080063d0038088004da3670000608525430001bc80560808065000578800a2c6c940002badc00002e0803a03005c4c801e080586f00622880189a24f80006ae567c0018080083f3fe0dc80443c9fc400340818b3f00009c8012080045d0800623008689006e08008e900c9a4804602d78000bc0804b25000d88807c08000c7080064d021271005008035770025f081c00800b99009150804e080199900351c80200b269c00780316dc0046080109d1db0c880f8,
  0xdd13801082dc388001608023c90070bc8012080105100286880360804b3b010d648038081f0d50005cc80220806859001398805001bed802580801b7302120880d80817d490002188004047bb00030080016708001c90a299100123e20d40006080266f00fcc0805408015cd002208835c08079d9000da080700b298000303178e0003e0809343000c4480540812815000c34803a08001c108001cd0251290006bc84940006080004f14e7d080cc08032d1034e48805c08198170000a080180c5810007c08007db064158800c0805d05001c2080320800067284114800a02b458000236c0dc00c0b029fc005818627c0060b595cc00de080183b0029b8808a1d4c6c00720426c000380fb750002e01a544000e081d4710007d88066ab35ec006620fa4003ac08001bb01e5e880ba087a53300002482dc0801eef04c464803e0800283054d40802e0802519002ebc800e0800dd3002d88800c,
  0x1d50c04de0f52f800086545f800ae0826db500005c8010154b3c000e08060d901606080340803941000e5880aa19465c010208003c72c97e0801608043a900041480182501f40054064d64001e1574a00066080010108001750eae65001a2edf60002223bd9400242a4374003209009930000508036080014b0cd1e480222b4100000e4081e4003421012c001a25884800ac03177001be4f576c018a6c4560006c0800251007e18801463ae2001a208014bd01a4548006083bd89000270803c89cd18004a04fc84006008008590b266c8022080cf5f0024008002080360700044c8058080dfc003e0275b000cc0803ec3001628809c080ee6300280080780804337000eb08096096b08b000014801208011e70e8840806008001990800337020f01006a0800bfb00b7fc800c7c857c009633a908002408000a702f160803e18482c0126,
  0x8007db03f4ec8500080018d019d24803c0849b7700007c803a08097870022b0803608000b323bdf4801408013df01613c804e3e50a0002a0839a2500004480222391180024080170f010d40802c08007b5003398804008076f10004f88060080804b009c78802a08986510000b4808c0800265159bcc801608006ad0050708002080288109af348022081f8ef0000d88078080096b133a888096080006b08000891d86bd0006080c6850004e080260800fbb00e3cc802e0774d80032282afc003c024ebc018c,
]

theorem S0 : RSFrame.seg 52065228000000 52065228997282 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404104500505115015154101541105415554501145515455554504555501555551555555555554554155555555555555154555555555554555555555555555555555545555555555555555555555555555555555555555555515555555554555555555555555555555555555555555555555555555545555555555555554555515555555555555555555555555555554554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065227991808 0x0 D0 8552 = true := by decide +kernel

theorem F : RSFrame.finOK 52065228000000 52065229000000 52065228997282 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404104500505115015154101541105415554501145515455554504555501555551555555555554554155555555555555154555555555554555555555555555555555545555555555555555555555555555555555555555555515555555554555555555555555555555555555555555555555555555545555555555555554555515555555555555555555555555555554554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065228 * 1000000 ≤ n → n < 52065229 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065228000000 52065227991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065228 <= b) (hhi : b < 52065229) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065228 52065229 RSData.cov b hb hlo hhi
