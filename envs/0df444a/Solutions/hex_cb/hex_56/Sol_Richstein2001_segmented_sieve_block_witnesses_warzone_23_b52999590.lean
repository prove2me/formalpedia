-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999590
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:24:29.944009+00:00
-- url     : https://prove2.me/submissions/633e994d-4213-4e93-b082-2b76f7864c38

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999590. Every even n in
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
  0x8018b9004954804e08001f300c028802e0894867000024801a080160f09827880186595d80118662208001e167e2c00560790d000280800d55010ce080680802e010253d080060f0f4c0022020e8000500851d0d0002208024080023b3d63e880068cadfc0004080f91d00041481c208001eb080025700ab01001a08005573e9b1c803a2ed3e80092084ae8d00003483e4083b63b0004c48418be9c44003e08001014c7d408018080079f002db0802208003a9008844806801e7040064081c23b0008c4802a080206502646080061eb70c00500606bc007c1bb79c004e0805107000420805c0800f0d0253a880123e923c001008029ed033024803808001a308001d3020a5d00220c33300024080156b0039d8804e080503500207c807e0c423000500803a79009770804c080115f005328803617ccf40054055404002a0800049274ef08014083b5430000688114bff0e0003c08e2c010000289618,
  0x800b1b03e6408026738b5c0058080062f03b13c806258f10000844a2e28000c0809cd90018a080462cd5ac0164041d44019208380d70003e8841806c378000e08001f7042ebc809c77e27400100846c370000548006031218000c1d48a0000c0801bd100e958800e0800757007cb48034210f840020154afc001e02b83800d20800ab5058b34806a3ac1d0001e080017b08002ab0555fd004808437350003fc805c148274013c0383ac00e00802d7108d2548048d4087c005ac0d210002e0807f15005c9480b408001bb08639480e00936c0f00001c80182435d40010160fa400140a9b440010126d440026080302308f8d880280800bfb001308802c31dc00001009b160011a7e4f8c01f208016eb0319688372080130d10c8cc812c080430f008fac800811557400460800bb726b6b080d4080041903423880160805eb70073bc805c,
  0x80c27b000138800c80c0d000120801f7500bcdc804802e6ec001808327bf00066c800c245b4400680800c955277d4801c0ad2d0700000c806603be8000800549800148080296f03a110827008004cdb4b370803c080efdb00058880b4080ef4d000150803cb2a448010a0800565b0f1bc8120343e34008e0815fcb000348801e49427400f2036548006a262554005404946400aa080079d003518800c08001cf0086c08004298ab80014d698b000069a1a44006c0800265014d4c823233ac08005008001d313f508800608079f300e254801e407720004008000ad0796e0812c451458040e08642a90000e480120800757014c5880b60804f490011a481c00800d21001af4800208003cb03321880060800f674081cc8006080276d0092c080ae080cff1000afc802a04beb0000a0b1e04000c08176ad000204800608018e50a46b88042044184008a080122b054cc080c0,
  0x231698001c080a603002fd080180819c1b0004e0802408207df00034880189dcbd800720801a6b0110f4802408073e500aecc8032a7f858001221290c012408a94ef00002480601b72cc0020080e81b000f04800608001f30d05e0800a08014b70054cc807a0803ad5000848800c08000431bac00801c08047bf005898800c08005293310b0802035c6b00058080002908000617c5541001229ec44005c08005cf03fff4800a080a5f70003f0802a0800ce539de84815208000ad0800167026d29001e02d874004204c1c800d67a06f400a808010c10d6bb48018080015d56466c81a008000c1080047f01a235021c067c3c02be07d21800ba0800a3d0a541c8046d9e4380002080153714981c8046085a0f100007880c2080075500574c8010080037340c02c815c08015cd0131f4803859cf8c001e080063d449f208010049d40009608002f51864ec800801a624007c02ba04004208062d7000378804808000590b8c688048,
  0x9b649c01dc4be86400240804031005a2c801cb067fc003e06364000a81a2af000100801537039570800c8268d800680b3c0b500000880880800cbb001d88818e08728c00de08031ff033e008124080017b75cb88821e08016e109eeb48006080002908004fd071a71005208039eb03a7f480b617ae600010024540001831f110001e086795100015c801208035dd0060f0803e0800c0b00c8e4806a1da420008c0a8c28002808003294b9fd8839022633800306a1328005c3562c0003408007e1002a4880240e10f000022539ac002403e4dc002214da80008a0800a97010374802036352c0042080023900d74880ac0f753000fc01e64800200800a7f4090b8804287dcb4000a080003b08001c1514c81007a080015b01b524806c084af030001048108b2c6c400ba080006708000bf0412d10700083175f00045080020cbe3c000a6866580008,
  0x2484002b405534800b208001756a472481085bc52401a402cacc04560801d9501605080320800edb00a7ec800a0801021276798803e080038f00a90c803001ac14000c0805a1f0002ec803608001df2d03f88004023e50002408004ff145ab88038229018005451d9f0001e0a03dc0048080112700e3e480360845b9f000038803c0800089162400803a08515e700006c8006080130d007c80801e08004b1bc53bc8002d460c0008a08010254fb82c8060080155f0dc144802834512c0182080173328e5d8801c06d4a000140810f75000e18804259baec00043a40ac002c50399c004c0801ab900138c809c761f640206bb39180288023f7801e40870e910000608158040b7000cc8e25680016080025900fcfc801a30b8a8002203d1040006080974300e08880020acd74001ca43ea40012080157f01408880320800e0900137c80b8,
  0x7d3b44021e083be87000428805801c75800c0031ea8011c01c3c000a2080274d0005b480b4060874003c080062f1cc064804608029f300069082342676d80054080b800036081c001000c54800808dd7170000648064026994000c080158f00144c807a08050450074f08006080392900233c803a0800469019830800280483c00361ff1c000121ab81c0030088784005a08000e30120e8801808002418d237880240805d65000370812618f79401207fd1d401726f13e001820e3f8c0498019f840046080081502e6e0806808179fb0001d0800c08007db0429c8800c02d1a000520800599dcbffc8014080074500218c80a6080052f4eabd8803008d3fc3000048803c024030004808001f3036ba0800cb43d98008a076ee40014d335ec000a08013d50016f8806e0c77a4001c08024a1002a9c800c080357b000dd480720808f4b0003a88054,
  0x8007c3001d64805c08004fd0f9b4480f4379d64023009e404007c0800481b06dfc827678d878035a080002b217c44807227054000125f130c00080800a9f2281ac8018080e45300097c804c080007105904c801e13f3f8000808011830037e88024080017b0fec5080120429ac004e9d11b00028080857b00096080a280655c01040807af9011714800a0804c00026098702500001480160454c800ce05447c030c08725410001b4800603f6e8001c964f50000c01d688001a080e4a90001f4802808003df007a9480140d19d401ce0804f8500043081e005fab001f6080021d09e48480540800bf500491480181554540006082f8f900006080e602398c009a08005b34343a08002082e139000134809c0804c6100521c80160801de1000978803c080015101b900801a090794d00002c80460a7f400002080ee0f0003d4803a685a28002a073b540048,
  0x802f090007b4803c0293b4004ed64e48009c080cf6100059080360800823143bac80840be023100000480180806c5f0002fc80100801dc507db74801a163118005208000c701c86c802a08001fd00b5208030081cce7000840807e409554000e02e3a8008a080c17b000f14802208015f700639080240800469012e58805c08002b300b4d080668632dc00583af3ec000c08002a119d874801aa80688005475a9a00010080bcab0030c0803201e2bc00b410002570077ec86360800b89003ae882020800a7f1de77c801208010930169208042080002f1a829c804a08000970325e880160819b23000d14802408001d3013074800808005570878cc800a01eb100002080092b00323c801c0800d21006384805a0812c530000c080028777ec000a02aaf8001e1000011080003b3505d50062080022d01f558803645334c009c07432c001802088400e208044a10266d0802a0818d7300012c807208001c90598c8804e,
  0x801ad5017160803208009a32e5644800a0800cc702aeb8800e09878c001c08047ed0146648048034d4c00c2080044338170080040805d79008bc8804204890c008c0802e37004954802e080004908001d344a90100260832cb90000d4801063038400062cb368003208092a100148480a006f15c036c08000df07bd2c821c0844bc300012c82dc17a15c0012080110b001068801411aa3000780c03a0003008008410333808006290b8400240802047152e9480ae0800edb087890803a08001076d782c8006235890000e128ee4001208008330040108054ad7128005a080ad0500173c8028082fff50000fc80148d1e14004008134470036cc800e080c487000ee0805a0835acb00005c80060803307001de080c4021a68000e08195850011cc80660800fd1083d10807245aae4001e5680d000360814863000ac4804682e1080014080148d008fb080340800fd35e693880cc0800b1500165080aa,
  0x8003a134441880f00800935003d0880127226940032a91c800046084071100003c801e081d177000348807a08003ad01a86480b203e3a0003208004b10c18f4801c111ec400fe08014752cb058807e03402400340805cf90035ac8098152f2c000a08060650011a0806c080122b00c288803604ba7400500804bf1003ea4807295a2f80294080092b017fb0838a35ca5c009606ebf00210092f523000010802e14868c000e0b3b18002e080103f006aec807a16afa800160ef58c000608001a301e9f08024080085303da588030080025f010cf8804e07847400020800dc7001e88801e025e1c0034080022d006bf4809608c759b000048809608011a100168c807e0b24d0000c21eb0800800800407005488806c08015110471a085d6086797900002c810c080042704ac048122080049d4bc2d8805e08087c700ae0c8008022aa400120806ef90197a88028081b121000168803c,
  0x41efd40068531dc4003a080972b0001e08002080026b1fa744805208054c5000b8880440474b0003a069b04008626fd10016c080020b08004cf0074890290180f08027009dca0b000008809a08001af08003f502121d0092086524500008080cc0800e57028ec8801c49791000440598e800403387a80008c2e68800589329b8002a085ee4003223e010004608006530057e4805a02d2d00104080042701718881740800551089e00801e3739340088083e44001e08032cf004188801a0801b410c7054801282b6200084080013d08001b701b9e9002e08023030007448012209f5801320296ac001e08001a500916880c80edd580022080259f02f5d4811a847830009604a22c002c08003a18f365c8328029ed4003e3d0060008a04e8fc000c08301d50001dc8036080959f002ae881860801f4b00284c809a08002b304795880ba08019db0037748036,
  0x3a950004e080b2630001bc803e0802309000868801c0802f4108a900806608032d100162c80e40800617a3b774803c080b435008394829619a1380024687b80008e080556f0016a4809c0a90c2900000c808c080df5b000cf485046a24dc004608001fdc7c3808084032808009206011c000a14c1c0000c28cdb8002a05fc7c00061b979800300801f510cc43880200f1108002a04873c0088080e75500017480020801073001540802801a4f0003608009eb4c2c248116702c08000601eb14002a0803ca700d6d8804008001bb080025f00d5a9007e0805705002634800201ee98006cc07e200136080580f000474849e029e68024c4c4460004409db51d000008800c0808f8d0008c080300800581adf420801876e3b00048080006b40d7e0801c224c5800241b0ea0006e05076400c008956630000dc809a08029230150308030123b100006,
  0x2a1e000200800c9d0492a0803409280800320800f252d96bc8066059d680046080c697001a948096049770007408003a917f6d882be0c55cc001e08017cb0031f080fc33a408004c080032b0a06e0802a08060230097bc802a0ce3b80072080049db27cc4802a041640000c0800dff0010c880240f9120000608005110054cc8038080014b08001af01bb0d0016080cea7006be8802a2390f40108069c54004808063050067d481e8080037700753480160800665bccf28801e0800017080009d393655002caa5e7c005e143d7800d408021af000910816608061c900471c80e6086d2803ae17668c015c0806ae10007fc800a080c365000f90800e284ecc002e0807d4d00b718802a08003590fe9ac801208005ad0064e0805608e5a4002208023530027f0801a033f34004208033ad0040d881541ff5900012080008b137dcc804ab553f8002808144730025c880f208069e30009ac800a,
  0x81f8a9001078802e0806d2701e8ac800208164c3000638803051b2d8000a042144000c0336cc0014320734000608055b10093688046a953b4000e12d43000240800557023608806608046cf00071c802a1a6c68000a17cbec001401ed1c0042264538004c089309d000030806c0805315008a78800c080cb87001ec080540801c9901e888802a08069b5001284805c141064002e08004e103a0b0803e08114df0002e4804008002690185f480b00f0dfc01a402086400de08002ab08002ef00845101000804fdb0330f0807808002cf0061208006080637d003b1c8074a8d5a40016135b40006085c20000540f4398003208b294036c081db790016c4802208272f3000588804208011d1001c7480184bab9c000204f46000a01eb2e00056080047f659d5c800cb8104400461f16d000120800b2901bfe4802c0800b2d0028e4803c0be094005e,
  0xddaaa80034082cef9000120802608407c002a0801655002240801808007cd003fd08036023f5c0016080020b06fa38803602d024003c0801d990c2bbc800608001df4837988006049df4006e080015dd6dda0807014fc4001d604eb44008208002bd05b230803008001151592d0803c080076d003a9880683ab0b800420800ad9005f8c800c0854da900029c80100800bfb008f1c80c240f6d80558080014b09ec788028082cf8001e08e3af500003c8054080991700180c80320aef20004c083caa300016880366c03840018873ec4003e080cb71004150801ca592280018dc88e80062093d8c90000148036080277702510880187b5248003c081e7790017308226083af97000624800e1b1028001c0c9bd0008a1c745400180872dc003c21b37c0008080059507010c80400800d13005364808601b1a800a208005db009ca481208bccb4061e,
  0x95c5800b008151b5002e88801808060bb0004b880e808004272cc178811408026dd09ee808020080a4630001c080060802fed00057480840234c4001e76ae30005208003b900b94c80620801de1000b18803aacf194003e1f0b080052372564042e0802b99000568801e080179f000afc801608224a5000db0803009525000443652b80012d118e4005208016e5014280809008014d50bac6080f0080914f000d80801401b178000a0985aa700000c8050081cc7500007c807e08002e3016cd880460800c5f00648c806208d2080034080010d3a1f10801e1d20a400260800b470c07e8804808d7ee5000028801608016f91977b48170080026500df0c82261fc980002c082079500158880040807721006420800c40e5e800300ce958003e06949c00645f445c000c08e9a67000024805609302a700002080ca080085d0327e48122643b38046c36ef1000060809cfd000234800e,
  0x800233115fe0805642d81c002a6713e000580800b8905c67080085f76a00006b23b5c003c08001cf16834c80220845d2d000108803e08112f900051480660d973000160800b6f0020dc800603a458002008038e303e168808209ab24007acee5e0002201f254000e0918800016d046c4001a6658a0002a08000c508002810602b5000601dcc000460805539014184800631c188003208001cd08004b100d4a500ba08000e50617b0801ebedee402340a4e54019e08256bd000310814208009238f235c82960800bc30a64c08016b7954c00380ea9ac0012080a723000200802a03c7940016080013705e680804e16dd84004449892c002e0801aab0030008026be9ad400160748c800720800d0100138c822a2c4af000241884280064080078d30bdc0803c08188ab0002b8802a08006a10c9d7480783d4c94017669eba80148,
  0x8015412719308010087c03900015080024d9be4004608015cd025da080360800d693288fc800e180000708000bf2c52f9000c08001990184c08012095fb4009c08441c500007c807808088fd0042ac80043ce69400b60801669000c80801c0800185014568802c0801e1300107080a608011a103729c8078081257d000d8c802c054b5c034608039eb000a5084a61d4b24005a0405100016057084000208001af05a020802401d858000c0800be10025c08046096482d00000c8008080001f126ed4c058080164f00c2648056081961b000308801c08011ab0017108024080007f0a40e880026ea67c0064c1c974000c04c05c0042151fe00050080f2ef0011c0800a2d9a8c00860802669001c60806c30491800a2cb0c24001008012b501500c801808001b772b73c81ce05479800d203684c00240800d8b0f396c8014393cbc010266d480004008003c70b370081a420ba8803cc,
  0x801b3b0012d880063095f400080802333000a24805a0800de51222b880b2080018d014ab4806802b4840004080022d037f44801a08002f9006008806c0800ed1038b108024080def50026788024080184d001940802408007371ccd98808401e010003009d2b0004074e890000ed207cc005408010b10510648052149fb8000e0800ae700deec804808006fd0165bc804008001018347d480681e20b4002e1353f0002608288d30005d4816e089b1b5000038808e08000b394d07c80b608196d30002208168080332500a7f081420470c400140545bc00cc031dcc0082080dabd0002b880560807925000c7c81ea0979f8013203f5ac00180800f59015f3c8006080134f135fd8800e08300e50002248022080124700211880c80804a450325a8802e0800d0303b85c812008005cb11d774806008137b90032ac805601ebb000544907980048064258003408007bb00ba3083180255600008,
  0x80007f8af9c0806c01edc8002609df86f00001480f00800305008c8c80840a6ea4000a0800dcd38316080de7de0d400140800fa1001d54802e080357d0005a08012080006708000f1197b75001e1a3700006e543c7c00221d83e000740803b0301adc8809c08007eb1510c0803a08001750108cc8042080006d242ad8801e08c8deb000084811a0802507007ff8810883e5d800ba0801343021cb4809eccd43805a008089fb0004b88028081cf91000798803c107790003e0800133012fac8012080062f0272b08004080008302bc08800814c91800763f35dc0042080022300b26880b40800071aa220080145a0268008a080f4db0022dc805208002870068a0809008000c108000c50213010006080040f0d49648014039514004e0803d1f007630806608019a300270480c40ae894013e08000a30176a0802a08529f700003c804a30c7d80010196c9806a8083263f0005e880180810003000228802008022f70188a88058,
  0xf94840028124a94000e0873b83000088803c080060d0c4160807805033000580801693122f40802401c008002c08002b308696080e40851aab0000c88396c953fc00b40a750c00400801c99053fc4804e080334702c088801e080006b09603c8072388188007e08001d316d0dc80fe10def00112080add500aa348296080207d02f440804008001250db6c080121d60f4000c07abbc0024b6547c002a08243370007c8802408020ed03ae60801e080030500c21c800e5764d8000c9a65100042081fefb0000dc8048080036da05434801e0800043080017f1bbae1005808004d5060270803208eba1b000014804e5827f0000a0800d4f04a0ac801e0800a3117b020800c08000c1080035f05854900da0bbe59b0000048004080045500878480124017a8000c0804273001830814c03a5c800d60809b27000aa4805005b38401600801f4b031524824218060801681c0b9800487aba480004,
  0x800fb300f898802208023290009b48032080074b03ee608058237e7000140825991000358801c024f900008040180002a0819cd30003d481360834e490003c0822a0cc3c40054807fc4001878b5dc00163dcd8800120a5b4c01140f222c000201cb38014245785402dc05a63c006e083e93900040080280806ebd0016b0801a0989cc002808008dd002bd48002080011b0892b8801e05d064000c02e654001008000959e979c800205db9000160522b4005a08000c501533080fe09a21c00be70e498007e08c88f1000054801808013ff02678481fa2d18e80150080cd49001ce882ce11805c004808002b300fce480260800277301120805408cdc80034cac71000266bf4d40052080f0d30001208108804270006e0800107bec55c8072080281f0024b080581577a0000801efb0004cb94dc8001a,
  0x80514700080880100805e0d0276788062080873500120480a2080013d023ff081fc7b86e8011c07970000de4cc15c013c08002f92558dc803c0842fb9000384801e66d1b80054080988100d3b080080800115051e208016bbc17c00420805eb7000c30804e080006708004450b3ba5003e023b180040080e819000798800608003cb004fec809e0cf79001ae1f8a44000e080558500ff08826a08012cd0237bc804608003c700d72880620a6cf400100f705c0060084fab300003c804e42a0f800200801b2313bfc88070329508002609cff40072087aa8004208000e9080011919ec050004055a9400aa421898031e1d5dec00fa0e10d802be3dad3c003808005030800779004d6d0004c5b4dc005a08004630618308012020934007e0801ef70268b0803608107cb00231c809e46dae8005408014b1171a4080d005bce0014c0800dff003e38803008004a9080050b0048b90030,
  0x8036230004ec8048080112701503c808a08003b941476880120f82bc0048080c1370040ec801408001eb1186cc80160cd590006612d68c003c02634c013e0800bdd0043b080243cfd38004808000a7155298804413ed10000c32c69801cc04b780001e01bd8c0002080195b057a408010084439b000060800c080008b048828800e08298490005a4805e0800d1307563080ce080648d002adc805808013190036cc80c6081b2a7001e78802c7c0700005a15ff7401ea0800d2d0ade68833e1f0174002e080f937000960804e080003d056ea48002315b0000c60800c25a6cbdc80dc01d1cc000602bd10005008038c90004d08004020e9800180800f5b0057488002bf639c002e0807cf700142880200802225078f98803408023350054f08044080269b0032d8800c082ecc9000250801208042610275a4802a01b2f801c0102438025403a990005408016db002e288048,
  0x81c0c3000280801c0803feb0004c88006080156b009a148024080142f237c9c804a080114702a460802e0be974007a0803f0b001570803a034c7401e863a5a4005e0262b0001408003e55493e880521ec00c001408006830111f480120a5fe8000608000d3080024b0dca2500360800133080064901e681001208148e700053c814e0411c0041603857c00a008051a102943c803608005cf002cb8808631bd9c00ac080487902e734813e17e3f8001420f0e000660a17bf5000014803008038c503cf7c8040092454009825320400060801607000a28801831d0180018080217d00146880100801a2f0a7028805a080138100ec648086080078b6b26e88028081a73b000198800208029ab00eaec802208015370db120802c0800fa3005ab882320a80fc00140f44d40076041a30009808007db0a5e6081800802ce3013de0817a99139c00245b8974034808003df030de4807204e770003a,
  0x8ade9300005480301ab8b40020063f1c0012a9ac1800fc080063d01af6084d4515b8801ec01b26000040410e8000608007cf017b74806e0816ec500299080643060d8000c0b50b000665d4a4c00428a6d80000e080006b080058103c14d00823a5f60006c83a708000209bc3c002e2b67b80014080005908001c104510100040ae2e80026080096b00f55c82380800f4d0923c4805c080010d04f00c80f053a4f400a80800427011b84805801a93402703e7534001a080259f00de50804c087b47900013880141100f000640800277080051700a30900360245940020080055707617480b8148cbc0026080015d5e406080a8115c1000125f420c0004080146f04f134802408003fb025b6c803c0f24b4017c0823b490012a4833a4b865801f208207af000ccc801e0973f800b63e059c008a08000c5017f08806608005b30168748006,
  0x80d4f5007dc880340800a6f91cf50802a662e2c000e080032b917a4080220807e79007e9c80b675a610009a0832e4f000264816e08001fd03e40083f8030070003009fd887000010804601a364000c0800fa71dfed4800e040610002808180670007e0802c0212f8007803410800240a5310033ad72fbc00181fc8840018080144d32d84c80200261c400a00bfc3400120801a3f000b58802c16e4400058080539f000a5080080968800018369490000a0800f29001dac801a0805d470025d880460807ef10015fc805003b134048a33da8802c4080309500e6408036080649301dea4801e0800511218598818608002f51ebeec807a0800481012b688054080035f0b431080240f9c380040080013701780880028047c4001c0801e8f1178f480020814d790002a8802a7116ec004619756800380800e2f00560880400802f0b0a1ad880120808e1f0058d4800c,
  0x8004c701501880e6481354005a080eabb00039880840802969000a70802e0ec75400060800371006df881160800a39010a9c801e0919a00030080015d030e80803a13515c0020080013336badc80120c0758004c080009d08000c70749d100cc0811e1b00073880203dfc48000c09d2e0003a16e3240068080489701b8fc805a0803701000788803a03bab4005c08005bf0030148010321f540176080beb1005e30804c0800167080027703eaa9007808001cdc2422885d208011813497fc801654d338002446f0b0000e0801b3700082c801e0438380078080109d016d18803a0802aeb00210c810416579c003c08067c100ad5c8022039ed000125ec764000808058b500a8d4804e05e70001720803ebd012a8c802c0694e4003419dc4c003202042800121638ec000a0804735001ec080262ea054028c20598c003c080172700417c800208d8abb0000208024,
  0x49e54001415cdac002e08000c106d9208348a5f870009008003a10390f08042080132d0a008c835018cea400280800059181a348032c0a528000c100003d03b600803404df88007a6fe51c00f008ab90d00004480060d6bc8000a080080f0025bc800e0801a87004be8803c3c59f0004e0c7050700000480244004cc00280c3b940002080a03f00039880280800859007c3880a20814243000864805608016d9129ec884d20841ac10000cc816e03eb38011408530c900015080fe08bfe0100004c803408006df002cc48030170c7c0042080455303f0a881080802e7f0248e8801e89af8400680c2554002a05eb5800600929780036080150b00313c80120810e800420aa98c00160800eef00958880120a32e40050094fa7f000034816e039d4803fc08082f9002f60810c5976d800840c018000081e56b0001608001c13a95fc8006,
  0x664ac400420660c00012087efbb00009c82c40800407090024815c08013d9001f448024141b6400680809037006c44801e080013704e6688036080245f00f68c8034080052701242c80960f4488001e080c6b900068480506a2fbc0064080033501c0a4800e0806a070003f8804215318400101bb46c003c0800d8738a93c80080800a6303c1b480548d9bbc0012a5ce90008e080003d04c8cc816a08096a10021a083d2042a84027c087d0401f60800685118cf880365b7b8c0018099fc1500000c8006080152b000b70801e176e44001402b7a400940804e5f001c148062080038faddfe0803c2c1fc8000a08005993d271480260800683006098800408002b32ae280803c0800ad900e20880080800115069898800c0fc1a00058287df000540821ae5000918800808003010213c88084080059f0046d0800a1c7934015208003d7022438802a080031d011f9c809a01a5b00006,
  0xe0ffc001c0800095018204809008c787f0000248014423a940024040ccc0022080051100dd588060080148d18f2b88050080cc0d000f28801608078970002f480f8080029500ff14805401f4cc00103557dc0002030c80007008052ab01872080e00a6a20002820307000380938b5f0000208022080a7b9000b34801e15f7e00068080052f035950864c0802b9700ac9881225323e400300285ec008e03574800260221e400126e8e58007606cd44007e02d4e000182e0d70002015f130003c080093546d3188004149f700024b4598800200881c9b00015880240800067080015d36abe1000a081f9d90001748018061a7c00200800425007cb4804cc71a3c00fc12bb2c005a02a2280048080221b0b1f188006458b5c004a05cb78004ebf428403dc0801885002cc48050679e2c005402f09c0004,
  0x468420000608011270013ec805a08008236ee920802c0800de500a1a8801c04011000060800683070d7c800ccc64ec000202cd88001603b9dc003c0a703400540536ac0336809c10011c08004ff08ca0880360800cfb00a1b4800a0801cf302a4f8807808000e30da418803e0838bf70006a480280b3e5c000e061f60002208b47c001e08034d304e0608050080062b0047c0804638759400b40822f2500006c81e08b52c400242bbd7400383050d4006c080606b0002a4803c32c6b4000a08026b300b9d0800605f00400543b9c4c000c08000e305634c801408005e712a3cc804608002e3023eb08008081a30f000da080248128180018080047f0047f8805408025cf001340804c0800293045348803e0800f4711e3c48016080020b48f180814a45438c0408068424019a080107b00d5b8805410a000000c025af800640db06001a6,
  0x800fb30012f4802878339c001e083ba4d0000d8801408e6b01000040804608009c7004944800e04ee98003c082892700026080a808009050ebeb0809a78e37c00ce082d905000280801c0800fbb00850880360800d133ed51c8006071b500074111a58003c85c3d0001804b7c00090041ce0002a080254b012244803a080015d0e842880e62199ec03fa11dac801da08062d500123c800e0800eb9059e88804c03c6300140251f900024085f105000028801c0e5410000e0804ea1007f0c801e08062a500569880580800829006888801e2a22a4000c08013df2055cc80242b8564001e5c9550002008031c7049070803a35e6bc005a0805a110058388002080ed110047cc80e812c33c00da08019311a5ea080fc080022d006f5882f4080020903058080480ddb3003ae0802e7f073ff4806007690c0088080037109195c805a116eb0007401a2480004,
  0x80041b12a9808002020644000a080055d147c788008080028d348898805205a534007e08120a9001098801a0328cc00364d88b8000625ce1c00421a60f8001208190cf00013c800c08092f300c2ec805e08003f100945081024facc4003e05daf00022080240500a2b480d20800827008e38807a2353ac01ae0801619017b38800e0800ac1a26e3c80a80801a7d0008cc848a25606800080fe1b800420246a4005a7c16b00046080279b004e9c80140802351017474802a0a2d7800120fbaac000a08025730014d0800c18a99800261f4f2c005e08005b36c0f30806082f53000060897b400081c87f4018662ce78001c099390004e122b44003606f2b800f0080038f08004ff006bb9000805075800120b95ac014e0c56b802040800e4b06ab9081bc0803bb9022a2881ec10f38000620684ec0024,
  0x80cb5300329480683fbda4002401f35400220801d3507bfa880021c44f4003c080038b00e72c8028042f54006208690fd000038804608000e504889481400bf17c000608069f7000f80800a08001df013764805623384001ce080011902fbdc848608c88870000288064126150007204848c004a8cf138003c0808d0d0001a0801804d270001c0805d3d0073c88054395eb0001208098050003e48008080089f002c2481ae08001fd2e3ec0806e0801609000b2c801608001516866e880262d40c4001608007ed01134081100806d4f00ef20801c0808fd5000b888020081d479000a18800408001af01986080180b26500066080078b18bc34801470b4ac00289580d4000e4c5250001008009f702097080081051a000246c9428000a0800b3f046b0c8020085816300015482aa080843b0018f084040811fcf003cc880469d86cc017a6798d800ba22f2b400ba,
  0x60799c001606d02000240d85b800500804e4f0011088016081476500096c80060800f4f018fc080145147d8007243181c006408021e50a110c800808008291ffd74808e24a740000c44df780012080f2bd0005ac801e0665280006080ecad00129c800c0fbacc00200ef51c000a08000f108004550461d10048080224f000cc0801ec05d54001e0800685005f8880fe08009fd01248480e8046104002c2aeefc001c081295b00135c80600414b408e44174e4002e0809fc7005e388020089d99100003880120eaf7400b4362b9400040873c6f00018c80060270d80090d89588001a1d95ac0004080023301d8ec800e042910000c020008001c0a8f60000e513cc4005808040a900099c804e39bb6800020815fe900049c801208049df00775080160db894002a149d9000120803eb90012848030081b0b90001748024,
  0x808a35000870807805cb2000360801709006624803051195c00060e6b08006808461050000b880fa01d0f4001a080028312c2b080d20dae64072a0800b93051ac8802066bf38000a249cfc005a0803a7902de7080b0080157d0628908072080300d00509c8042080db550001b8801802b7380012037d8c008802c874001a1bb810002808001b700ff6080180233d00032080591b0007348004080013d016df4807a080428301cf30802e0422ac0050144ed4004004704c0044080009708002690493b50076080280d067b608036080144d01a2a4806008002ab00cd148096080fc4100025880180eda380036a2102c0056081f523000940803670d63c00483017a400a008003130a5bf480020800119080038f06ac0104200801c3d02c5c0802440aac8045c080073715a0408058080b7d10084908018540ae0001ea558bc0044096529500001480180419840030,
  0x8008db003cd4803a080078d3511b080140805eb7000c88800610567c0070080119b009ccc804e0800427007320805a2cf1e40072050ec800d80802195111fa8800c0601800014080510d001f18804e118aa4002207696800bc08008f900370080360934b40010080032908004d50099fd001836d73400723983a0002c08069e3001fa8800c0800d8b1633908042080008908000e9338bb5001c081567700033c80420814491002d30805a0f8784001408724e700019c800a01fd400018080052f028fb0807208021dd007a34818e08004a9003070802a0802b6900199c82c80802e9300b30481ac0c4a6c004c08024df084eac802a2cc29800fe628afc02ac0428bc004008024d702b914805a080038b0091208012437c7c0012027d98005630e2e400d0080041b4de29c803008016930017348018081bddf00093c802c080253100461c804209b4d7d000020802203018c005c3680e4000a,
  0x87798f000080802a87af64002206eb9800420800859004d1c806e01f4c80022137844001409103400880800737003da480d20802285045df881e008c4277000078814414eaa0007e0cd08c002c180002b05ad7c80306f1514004e08005930e65f080ae08005b30f5c2c805e08001071ca11880562e906c0022080013d023cb88074080129701cd208196080403f00506482e20848e530004508002080f529000b54804808000df08001f70b4aad004808016cf00130480820f3ca8000e080014b00b6148004080132d00528c8074080059518b42c800608147e3000130807601f7c40008291ae4003c030cdc00220801ddb02fcb8802408003f50f91508008120e2000342484480014153f10002a0859f0f00004480b408035bd02299c805a17b46000160664740026080246b00e428804c08019ed03ef1081140800cf70a663880ce080a207000d84815c02a5b4053834b1140050,
  0x80657d0052ec8006086a4ef000030801e8405dc003008001c1008d9c805c080375d04b84480060801d3502c33081a201f38c05d8080063d002804800a17ae88007405db60001617478c0024080590300072c802c08005ab00d7a48058085959f00012c8066026838001e44e614001208004e1008ef88098c465c8000a5497ec00600807d4500d86c802408c3f31000024800e080103d00107080ba6aec5c0064141624004a086f6d3000100802e08168530000e4807408008f500b91480660803fcd0011f0800a0800acf002d6c8026080b2130005f0802211181c00b408008e94e6e048042080011b47c52080200525a000300800241071d408012084863b00013c80de05d7a001120800c5f004104845e0800cb51519008078080ca9d000250804808003fb0059808058a3aa30000220debc00641181dc002608001b163da38801c081d575000780800830ff50000a0802d1d0215dc806e,
  0x75fcc002c0805b3d01e23c8018174b8c005877e9bc003c10e47400020809161000d30801c069e8800bcce5ca00112080489b000cb481d608000e50e2ed08066080022302b5ec8024080085303ee7c80b80803383002124803c08016f7000c3c824e081f909000d188190080082900217880720801fe100659480ec0802507097d54801c0800c41060c6c80ce318d5800243deb00004008000a70b3b80803205fbe40022080021d0922c8801a0803b530013b4802201e720008c0800c830075988028080089b00352880a808044a1004b7881104cc498028808018850011f88102056ecc0034080b9cb00030c802a20da3800600803aeb007a28804a080050b04b30480300801e49000b2c80360800ed100ee8881f2081c54f00019c803a349a40000c36a9f8005a08a1d4002a0257a000146f2fa8000640b9ec000489c7e400120800623018b4080320b7ccc70000048010,
  0x1f2984000c0800199015294802c01c18c008e0aba68001e080060d04ceb48018080163300984c80060a122000023e0554002e08004090e580080860854c190000ac80700801835003c84800e262018011a0800527003c648292080329f000720805c08000a708000c7b4ed09001e09204e100001480460ef2e000b4080043f240e28803608024af0065c4809c1ebe14002c563f2c00a6080c31100069080c00b931002220c32ac003e0833ebd00005080c601e224004843bafc00120810d890001d0802408255730000f880421d405c0004080016f0fc9fc802c08001330857e48108a9e20c0106081e2630000a882300818805000428807c0805345002f70802a50b98c0048080e7050051b4807e0801a23001b90806808bc591000020805a08355ff00031c803c0800d8b06a31c802a64b46000540adb6590000088054aaff300024081be8f001828801008025970006488014080074f0176c080be,
  0x800815002198800402e9e00018199d700014100c7800de6f1634004e08473690000b08018177f80002a0805bf30039ec80580897ff1000084805c0800347031bbc80188b9b4400040cd89c0032081857d00077880100800eef0e383882cc0800025062c90c00a81fb940060088509700003c8180080187d08d09c845008024cd001d34805608002650f407080180802ce10245208142089aa2300003c804a08039950028a8801e080955f0007248028080083f01577480080800d794f7174801003dc14005c08000fb024b6c800c08b714000604be90000610d56c0058026c4c00120c1e3000020802263006bfc801c22770c00726950100012080011b08dcb48044080189d002134809624f42800c60492340048b3a1dc01e05d16dc0280080392f070bfc815208007270413c881aa080f2f90019f4827a05bcb0000e08000b5080032905432d00120b8d300016,
  0x24880001e0e65ac00e8080127d02c01c805406906c000233fab8008a087d6e70000ac802a035a2000120808c390043b4802a0801835003c288046080283f05c97c80500803d19000514802a0800e17124bb880463db024001208005f307d4d8802608341870000a48016031ec0007811e950008a0a2d2c008408b693900003c800e35e4d800241a18f0005808008f9010e60800e096534d00001c802e0803e33001b188032671a340036080052f05af8880e4023f5000460800223c0e52c80680c5b6c01780801d99169eb4820c1d3194003a0800d851d25d8808c0801ad50138a0803008009ef0107c080be08004eb00b4b48396080011b722f2881640802861001fd0800408001f710c93880480802cad00dcc8802c02f7a0000a080009508003590314c5002c930c14000a080002f121e6080de08069d300e22c800208913330000e0802e0803ee7004554800c080006508000970534e500080800d2b166c84811a,
  0x2cbec00bc25cdb40016bbc2a8002c0807dfb000bf080a638385c01022b0b000210080035f067020803c9e0ef80032098a29b000014802a080332b02e0d0800c037f18004283d8e4001e0800b291ec418806cbdf400000a0884257000024802a0801d89039af8812c08002e78ae940800208002330149fc85200c159c0038220c0400182c38e4002e080044506ae008026d62244005a0800d21040f008064080189d005748803e08010f309bc6c801201b998002a0804ab10236548054029f6c005a1a7328003c0806a9100335080580803a870204c0803808000e501fc908006792b54001206cb20002e08a50cb0000e48018080006b08002872282950006ba39d800a285c71c000c08012732f47ec801a0813c99001258809c2891c0020266138c003c11381405f4a7946c001a04f4f8000621ace400420801d3f097ce8800c,
  0x3890c00300804193006364802408075d100072480180801ab104b3ec802e1d56e000200800bcf0028a08066080166d000d3c802eaedba8002a0258b4002a08092d7003d50802608008bd023ec4811a050f9000d00800089101fd0806808002a500cd6083600b1f2003720811fb3001fcc80ac19656c006e08008050296c881e608001cd51800c80288f9e8c0024080059f02fe8c803638000038b9e68800618e964004e0801ac909ec10800c080371b001a8880440800e570058d0802a716084006c0de34c003a0a2b70007208009496efc04801e0802db5091a108050091b90f000010807621c7d4002a08000d3a5fcf08030080083301d0d0802a09749fd000024801e0800bb90057608038080edc5003c50800c01c1980016090b7c0038a43b8400840802f0b00c7048046080048100457881500801a2d004c0880320802c87069a0c813201f6000268982830004e0a5bc40024,
  0x8002ef04e3a4800c02730400c60800d130b36c880de0563a4016074dc0c003c08012cd00bc7c802601c9780006081a69f000784801e08e4c47000010801608008f511bee48014028dfc003c2a15d4006408006b90220ec800e340b80009a080135d02a0b480020800cf700845880460803ec903cce4804411f5ac00520804e85000a50808c08022e5000b18821a06c474014008232690001dc802208004493c1080801403ab5800060fa6e40016080d03d004560800e02e8dc00cc08012c107254480ba080040900a6288058080011b08001252b717900123c33cc0050080a7590003d480223828c000600800bcb053e80801e0ee05c0036023148006e0235f4038e052c2001944687d8008209748ef00000c81c81026cc00ba0806d0f008250805008000fb08001f301c3910004080085f004b18805001dd6800fa0806b1100ef1c802ccb750c001e0b36e00006,
  0x23c40003e08fe22b00004c8036025a18002808006112b6fc88090080b08700031880c00800ffb04f0088060236a180014080000b25d0008066083cd1300029c802e83bd58000602769c00120803bc30004f8801412d280006c020a58004e0430c400de08035a10009108202080139d0014ac8012080064101a598809805f6c8001008033d300142883c2080079d03f0c480b40800e5d04c31c80f68ffb0000ba0801e7100093480100ba414000c08254690000cc800208082fd00079080060267dc0064693f840062080107b022e68800a5f77d4006008002dd080050900bb5d00a8960b4c01c2037a700098902c600006080006547917c804008004d5013f448014080c0110091ac801cac9f4400202534d401120bd870027c92188800726a9b0c00140801c8d00092c8078080611b00877c806a080c0050009788006034a1c022a4f2b180006,
  0x806341002b20803291927c001639e5b0001208050fb000ce4800208059bd0014d8801656607c001e08002d7005400806008002591d5ec0800cd43bc8004e0802fa502db04800202ae7805ca0801b47015994819e08240d7000bf880224d177400020800dfd34bf10800608002510ebb048022019fe0001e219d4400060cb2c800540868b0000610f20c00180802f7d05ac9c801e12631800240a4970008c03dd38005808012370135188018099210d000018801408001eb010d50803a5b368c009608015b5003b1080d40803be1002e5880460527f400120800fbb00cfa88026080a597005f74801608000ad0302a08030080042501218080903503a00008132a90005e6c5d24004208008a50c34b08174080028d1644d88128080af2b0019d88070080159700e7188356080184d00457c82020806a3700ae78805c08016af00e330804608001cf080bec805a08017ff02c9708048,
  0x812f130002408078080f9110065708018080008b3740a0803c341178001aa2d3e40022021f300050242ef00042080dfa3000b8c804290ee58003031952800180624280028080475d023da88006197c94001e047be000326df85c00d61ce270001a0a8574001007107c000e0720200022080008b08001e7129f85003e0d6be0001075d50000260800c838e9b4c800c09c89c003a057d08001e2dad9400b408007370048848096080b63300508880f019945800ba2f8644000808027a700077c804e034be801665e587c00aa0801733011e58844808cc0cd0000188194082f0650000808024202258001c082b00003808343790001d08064078918006608004271a771480da0970a80066403e2c00c60817905000430802a1affcc0058081a99f001bcc802a080015d46ab68800c0d6f800030,
  0x2bbc580046035a5400242c85e4003c45d0bc00f20805d65000ce8800a08001c9037464802608291830002f880180804c1b0003c880540409f0001e0984dc00247494f4006a0802c9f0007f880503a88d800a2079fe40046080021d015eb8804226f13c01643d0ab4010008080a500209480aa0868ce10000c8828008004690772688230308e78006c08002f511ffb0806a080359906791480240805c77004e84800c0800e750081fc805a6c8fe8005ca554500030080033d0e3050801206c0d4014a082fce900011880ca01ac0400c00839091000084809e080bb27008fc88024080089b0467e08088b8a670001408022e11259d880dc08007cd001dd0801a01a66c001e3ee180003c08244030002f8800c0801aad0695b0801c08000f1045ee8800201acbc002e0807e55000228805070f7480064146790005a03b3c400b60875af70000508748,
  0xac6b000ce13c13c006408001f368c21480d2080d9730016c8801a1c9094002a20e3a000600804ea100452080180803e0f001e10800608006d900e2b4801e0810d35000698800a11958c001a565460007e08075bb0198ac801e03bd0800f008008e904a038803a04c7f400020803f5f011ad08034089e26d000018800c039ab0051208fe2400880849a2100006c800c2a330c0002083d95d000080802805e9b000260814a1d000604801e08010730203c8c08a391a1400525eb690000e08341c90001e4800413616400740bbf47d0000048042080025109c9a0801c08001f3021918801808148e70000d8802008000950800647030039001202207c001c080017f08002c501b24d0026187f1000660378d4005a080047f06abd0802a23bf9401902024c400c008001b708003a100ed0d0524080015b08001b109d01d014e072cd8006008019cf030a98808608006cd005f6c803c09db7c001e,
  0x8094630012b0829e07f86c0024082a02f00099c804ea88970001e0802149002124805a1e9ae0000608008ef351f6c801a0800185080028d009a61002a08396df0006bc803408038ff0222b480380804a89001b448004080045d19104c8074080402b0083cc8058080179500f894809890cf2c02a0ccb90c00880fb22c0024586c14008a88ada8000608037070008c4807408003ad02e0348022080051738d6c080fc08003e5333ee8801201df1c003c080a0ab00024c80140813f0700011c800c09946c0036cb3a800042080038b014f8c805a102c2801e402d18000080800de50035f08100080008b020310811c08006f71319488030261718000c080115f435dc0801c0241f8006805a42800be5b10340024080077900a884800e0802063159298802e0804f4900e22c80080804f2d003fbc805e08505a300003081aa054e0401ec0811d3b001f2c83fc08008c301f824803608000a704f8608018,
  0x15b8f4001c0800823724e8480060804601000420801a184aa40022204cd8002c9779f001980800581067160810212e98c00180296fc0028080035f005ae4800608093c7001dd08078080069d011e208006083bc0b0003cc804288df1000964b1af4003608a81f30000d880726d2dbc0048d508040096082641f000e888170080308500600881443a9bb0019026e1d001820813205000454805a1193a80022075d2c00200800e71004ba48024080008908001c107f865003408012310d4064803804a8cc00042cdd5c0060083997d00057c801e080079f0151508006080886100de0c80da2254f0010e02ba1400b202ffd000a808003b38449208006dc2c6c008c080026b6ec0548018026c2400ac79ebf400540642b400d2080118d00127881220429c400360800c0b093ab8802a08000ad094084801209658001b40afd880014,
  0x83761b00028880380a3f8800280800337080055d00a6090050c53038001e027c1c006026fc14000a080009d038388805a08046430005dc801e06ce58009e081319500010c807210f94800280801aab021a38803e06e324016c04097400482898e40488080404300b98c8340035634006e0800ed1230f18800c4ca15000640802a5f0005e8802c080135d0054d08010080033d004710800e2a813400160804a8700fac88072371fac001a4a53d0001e5d6fc4002a702680000c0800c770021c880400804d41004ed8806e50b4a4009a08001a300a1288044080266901bfd0800a5eeda4008a26c1a8014410000250d46a08006080026508005ab00c99d0176030938026e0a0e25f00000c804a0800abd0044c8861c0800e6b012300802601dca4000a08001991f8f60800208000b51a6ac4803cc77d1c00300821a910003ac800a0800a9f007e90804e2231640038,
  0x8006fd002344801008007cd10301480360802ce902fef88020029768004008648eb0000a880a47a09b0004c080088300d428800c080061f1e1860802605978c001e0258b800f008963800040810651000f90802608015d700b3ec803a080cd630001b08038056f00002e09cb1c00a21c2060003e02918c00120232c000580800025285ff0804a080230308629484680858cab0000bc80823d4238030c080e1b500303080060800e591efedc801e093bbb10000188054202c20003e080061f044fa4803a20e8f0000602739c005a7e4650000c08013ff0026e8801208031c300078c801a086ba4f00008080361a477c001008faa2100002480540803db5009cb4801a15464800902a750800840800cbb007f30801c08010c1023868800c080004334eae0801455b298007608013930bae7c80020802b13066e68801c0a0e90007203831c003c08037a30287c48006,
  0x4d01fc00780812a510004ec80300800115029e44802412cb4c00140813ddb0012a4803c8938cc00120800e71363820808e080051507b324801a0801d09000f50803407e6d8000636b094000e0fa1c0001c0803299001ab8802c080041b007a90805e08007455cf694810a512c60001c02de58006e081a59700205486ae080026516c3f0812c08023bf0f5558806a0800655019dc4800608001251d197880901b1c6800023f154c001e080032b01f1a8803a08002f55ea97c802008001510261ec80a008001af0330cc801e08027170b5158806e08001c9025634801c080568f01137c800208921000180311e00046077f940006080023905737880e4039d8000420801f3900b73c801a8de488002268ec2c001208000bf2db820800268daac00c60807f190005b0803a08001c108002e304c89d05dc19332c0278021004005a080f319002c0080100800683080760803c909b2800c2,
  0xdfe880010080017b08001a503b6e900380806647000e38818002a518008a01b944001c08ab09100003c81347963e400b80806695020a24801408143fb0004e480160802f4100def0803801e8c0000a080375d01a0f4806208002231693b8803408003d1267780809e080076100b4d4822c5f397c039e0800139548030803a56c2d4003608012fd0035d0804405fd98001c0800dfd004e308194080eb810001d8801208002e71d888c8018080e71f005354806c2a241c002e1ceae000fc165378013408024cd006a00808e08000b308002a1105055000808044bd039ff480060a8e180028671418004e0805aa1000354801e092b200006b057f4004a0800bf500290080ba08067310008b48522080477d00044882a008037070007b88064080016f013d408018059d90001a08064f1022a6c800441bd04000608013eb008da8801208fdb05000054800c080cbb9001d64805608229cd000460810e15ed5c0064,
  0x52f4800120801efd0025f480120800463012430802a0832da3000644800683f6b00016a35534001808008f9032784807e63ae4800620f4174002ad18e4000480a0750001e0d3bd4002a91076000062830fc000a080ab89008e80800e556eac02ce06dbd80138a2f13801e80800edb153bf8803a171dbc0014063ac4001808032f30009348018080065372bcec801608000a3046e60800e0822481000464801c03f144000c0802333004f5c80560800fa701277881f20800851093284807008006fb773bd48048081fa3900017480d405aff4001c08000e308003050121a501880804165010ab4801e08006490028b88060082e3a90005c8802a5b57cc0010080b8390003e4801408003a90568dc8006080969d00026080e2192a44000c02dbc4007833132c001a0920cf7000020801e080179b007c8480e8080001f0d33ec810803e4b40072065be00014,
  0x812ca100328080300800773002260801c080149f0726d8803608114dd000b4c803c0907963000054803e8b09880040080051bb973188140081a7f50020388154080253d0089a080020808d5f00062c8022082b35d0001c880a41d6b1000600810ccd002a10813008000f1010a70804a046024004c9eda5c001408049690069f480160801f0f004a1080781ea14002fc15e998003c08008a5005b308082083593b00018c804208000fb08001331433b90072080286101b89480300f19bc002008014b7004ce480060321680012d86c940096083157d00056880a6080ae4f00432c801e080020b0800233007ce10092898fb4000408009430089dc807270a970031255983c004ec6297000380807f33002060802a13478c008a080631d000d28816c080ced7000a20827c059b980168083f28007a0810b9b0000dc801208000c5024500802a080808f0003d4800a07a14800260566fc008408054c500175c8036,
  0x806a3d002b6c8478059bbc012808003130d621c80720ebbe8012a080062f002ae482e20805c2900a56080840b8f3800c867694800040805ffb01ed80802c08272e1000d7880280809d2d000f1880200800269026098801622da24000c08019a302d1d480140ad2c40054080035500745c80360801b37005828801c080050301e5a08020099e7a5000020807008007e103054080081ca3f0002409d758900000880182d2ac8004808040450006e880460941ac0008080f8c000608030a3004000802a0656bc000a080008308000c10d4aa901d00b454805322fd51c026ad48ec0003208003d10141bc802e0802dd30024008038099b4390000108042080067900260c80480802a6b00151c8010082fe4900027c800203ced800480805b01000868802408b5800060181f400024080022300c8c8801c084ac7d0000c0807808002f5563850800e3fd024001c4ce924003c08004459ecb2c8002,
  0x5e1a9c002a08000ad08001bb014f5900440819f510001d080660800c0b0638ec801e0c21f80018080013902112880ba08032c90073fc8010087724b0000b4803e0829363000068802a36adfc0004080069d27d68c802c0b2184009c0802ee705c0a480420800fd10791688010080c293004e48801e23a0b4003c08cdee900003c8032080048b0069a0807002ad80007e08365b30005ac8186b0ed28018c2ea6a0021c08003711dbe788234080db730015c080b40803d7502020882709085c8003e080094f00a274806a01ab08002a080043f02759480080d2dfc000c08007cf04a44c80600809b8d000d0480040800ef91215b48008128b1c005405636c001e08000530ddad0c018806540006608000b5080040f01b1ad00363dd168004e0802875000734801c47b6d4002ada87a0002a02a5ac001a08071c900c2388054187f70002405e5380064080094900906080265f908c003c,
  0x80044921ad408066080e38300045c811608063ef0002f8816013d29804e8065e18000a39414c000208001c90185608064080121d011508809e0800af300fc148024080092f2f4e5480d6217278002a0800f4d01cdf481081dd36c002c169c7c00602aa64c003c0819a3f0003f48028b383d4000e03d5c800485a58e8001c080061100d6808018080125f179d90810e08443750001bc8050080b1bf0012bc8060023efc00661d3d28008e099e613000024819a050a88005808000e9080014b12acc9002c08006f7049910827a06303c025e08008dd03a8008102084144011a0ee068001a03d9dc002816c524003008094130003b48014080652f000b6c801e082a089000380803623920c000c0802777040d548012080112d010b88801209b53c0072a59e30002e08012df054894802c3d58e4031618873002ae08c6cc001e0a3ef80016,
  0x37f030001608003470e92a480bc03490c006c1000059098a94803004412c0006080199304f778806ca07cf0001c08002d7064fc8858e9fe934001258aa48000214f14c002a02a560003008005d1005fc0808203723c003208084ef0004a8807e0803dc904e10480f608011a50e8090800a0800c830ee1dc801a1be108001c03b4900032081b6eb0000d48040080116f008d6c801a082287f0010588004782790000808000ad018ec080700b35e00102080037710b2c4804a0800b1b02edf880ba1754e400121a05d0015608003e50043e482260805d19004308802a0800c11003f3c827e3b139800ca08000ad0800295030bdd00140814f9500091c800a8e38a80174080009702db70804a05023c005e08005090a01a08062dbf5ec00160800e8f0a647080120800115041064806208003fd0058b880180801c55004558800a081474f00072c80021d80c000c408000ad9c8718803c,
  0x8051e3006a44814c0800a7550b2dc803019d9d4000c080e91700382480100808ba90068c4801209e92800788043d80006080041ba049f48554568f54006a080112d02fc40801408148f300012880720801d5d17144c801853f36c00ba08005fb3af1908022080059900750c8008080170f04612c801e0668000076362bec008c25e05c01ec066ea4003a0303f000480d0f20006816d510007608008c300504c8080047dec00de0800abdd3df08800a08351400020800611002d10802208003df1310ac801a323c08002808005ad003948806c0801e950217b080a259427c02d00800e6b12218480d808008dd00855c81920ac638004815eb38000e0811645001c94802a0802ce1024568800c08605350000e0802a0920cc700001c804c0800335009c5480323b46b0008235cf6400c279832801b409d620001e0802479004b3c802a08077f90005d08050,
  0x80042d005054803c08082310004b4805e080c7d50097b0801e080949700aecc800208016cf00bd70800608002394d501c80c080b1fc003c080137b001b148084088ea6f0000ac805a6961f0038a0d81e4010e084fbc10000a080de080618700128c805805ffdc00300456cc000609e5dc1000018806c2b90500060199590005608008dd0094dc80760803fad001638808c4684c0001c080085d096ac880140bbc6000940800ae50b93b88074082ed0000417eb78000e0801e8f0046548028043fd400480801afb0ba6548176080079f002ce083d808005ad008650800c42a9d8004608083b10003248068080044300536c805a268258006a062b5c0018080e08f00453c801808000950800107033265004e0800083080015129c689003605430c007e081ef670002d080360800dc9338994810a080001d080008b10b491012a081ba01000ffc801e080090500534080860810b8b00016c801008204fb000aa4812808003df0ba74c801c,
  0x800029079cc8803808035170004e8807e0add64000ab749f8003c0800209080078d00831100601932f000b60ce81c00300808b09001f54801c0800f7f0935c4800e080062f08f290800a06ebbc00240800139080038f00c1a5004a460a8000c6080048b03b2f48090080103d01760c86dece23e8016e736a14009008047ed00487c806a0c24a8006e08020270007f4801608005fb0030c080180800f95002a90800e0942740064046ac400361acc4000241d90280002cfced4002205ed1000180807159002a00802c4f8398002808275230005e88042077b5c008408005513efb5c800c07b84c00447f5274002201c4e800b40a1e8002e8080172706aa70805c0800493058688802808001f301399880140800aed0f66808174dab9d8003a08001c900b8ec83ba08c8500060080011b013fb0805a0801343070ddc80320806695000a28801608003d19f32948074,
  0x8020c5120a74804a0875187000158802e98aa8c004208000b320bbd880201468e8004234480c000a0c9b10001e067ecc000632e9f8001207fc8c00060807741000228804a10c58c00be0aa74805120800a610888c4836a0803901002af081083e1d2000325e7bb400160804eaf003930802a41996400060800269022110802c1992f800665c20f40054082492b000b14801e0804bb3030128802a1df27c000a9ab780004e0801a6917589c809208220ed000d40800a0805cdd00087c801404f184005ec14358009608042290013d48068080a03f0003a4801c08000fb5f7774801e0800fad381468807a0819913000134801e081544f001438802e08058ab002e8c80060801b9d0051c0808c8ec5b804060824fb50000cc839208022630061288114022550003ca403d8005a080138704df2c8058081e15d00171c80440802d070110448028a45e0c002a,
  0x1e597800166395f4001a058f48008e0802203001c74800c080f9cd00066c804e0808ab30024a880447a5a800054081a6b90017388090a38c8802c808067c10026e8803208006fd1ccc948034094000300000c80660813f030006308044080154100ad68801c08024cd03ce10800e081574500136c807e076a4801c60801b73109764830208013670d16f8809a0801ab90bca9c809c30f6cc0030080091d9dabbc80781d35d40056080008b02c840800a0242640074081052500104c804c080f79d0005dc8032041f78001c35f0d0001a06946400642825dc00263bf09800960800b7b0efd7480d008002ab080034700a53d025a35eb680424080006104f68080026a68f400460951e83000030800e0808c8900f5a4803604c3180034020100002401f8d8007802c718020c037ed000420802753007594803a080892d009978805c080187d0e7400801255237c0010,
  0x7f99000040800943006438809eb82d6400c01dc1d40082039b88000609270c001808007db02db1c8008086306b00012480160264f0007208028d90048b4802009e6ec500001481ae081c645000a50802c080184902e6d883480804043000d88829a08003f1422d2c8076080ab71000be880b40800b571cf8c0807802cc10007e03d254000e01fbe8001808115f900077880880803bcb007bd8801e6d488c002408142b50007ec801a081cd4d001040800a01c764006608075770003608012153eac003002403c0020095074003004664c001e9ec1800010084c7270000608024080031343eb5880628c5b8c002201a1f0003c080496d003e88803001f338009e087aac00a25048a802260801051061a9484b2080082900d47880e2080b015002e5c80145470340010080d979007bcc801e08004fd00d74080060844f0900003c801808043b500e5148026,
  0x800bb700d0c0803c08182e10020a881541ed020013a0b0f6c000a0801a03000be8802c1a8940002808001b700e4f08024082bf150000d880f8034e0800de0800e59003e0c815c083aeb500005c82680800e95004584823008018e50063bc807e6666080058022de800120626c400025fcfc000a0082baab000c0080425bfa9400361423b000080809355003700802812e850000e080082101830482080801273005d24804e080148d002568801a04ca5c000c0803c6503850480dc4521e400621c35a00034080144d002d78802a1d1324002ab5ab500042c9d95c003e0484300048080b1f1008a8080ee187fd406206cb0240028020634001e08003fb04f218800c4c884000082435b0000c04ead80042314974000408006a1086eec804849bc24006005b3ec000e08007ed00bf60801e06599c00ba,
  0x801dc5173ce88002080179f05b624802a04d450001803e7a0003686e4b4007608072ef000438804e0208d4009208e13804780800607123648803e081028300017c80a07bd6bc00081a6e240024590a2c0022080005904b900807208c5a4018808001af03b12c803027a75c004e08000b30901f0804e8e0b9400b4021cf40082080151f04e918811c0809c110003d0801c0800829d03068805a121f74000208004cf3dc0a0803405272800500800d13120c08805a02671c001062febc003c024d7400263083c0001002082000ec0781b8007ccd44f0009c08010fd0209b880482ff17801b60801ba713b56485540800293492074801c0860a61000114800208436cd000038801008000b30405d880080959f8005e0820ce30001ec806e08003df1fa170805a3b53c400160805323010650801808d420008c0bc5b80084,
  0x80d15d0005b8805c02e540009479cc68026403363000e40801e89041e988462031c2c00c027000c008c1e484c000c0d862c0010080064101bb348002080002f11c050800c0b3450b00000880e408001e7513e90800c0805453000658800a0800c890211d4809e0816e8001e0397fc00120d0138003008005c902fdf8801608003f100ca44800e080075700db2080360800c5f072604804208043f1014b308004080006d08001370a6489007a080f5c005e08acec50000188038080042d02f4b8806c165fb0000c33aa6805a0176c1800180802669001408804c0819a4d0004b0801808003df0d0320801e0804ed70077dc80260808a79000418811e08019a3001b8482760803a67000570801808000c50b328080021c7e940010100000b85320c800e0800cfb11a5c080548046080028083a18f00013880a2046d34001e408378003608006b90201548056319250005a080a309000334800a,
  0x3645c000e043a380044a7cfa54016808595403300807759001bdc80160801615016530806608735400023845c0008207c83c000603e490000825a1a00016080052f00c9cc800e08001c1579c388006d5094400d6084ac4d0001208030a536c0001e080060d0236648008080f4990013c4805208001070800223015991003c775f9800389752380004080074f181ce0804212b25c00360800d21003810807e18e694002a080041b008ca080723a554c0006491970006c078c18001a096b5f300001c807c080010101473c808451aaf400540801e4d00234c804e057960005ad5b8a400060802e0103ca20807a08001990a3a0c80045bb63c0032118340008a0a6ce4002808003730073d4801a03c5f80040156b58002033474800420802ab900260c802808007e10050dc800c08007f70038dc801a9d9bc80028,
  0x46dba40042080008b45f1b08060080094f2c3850803054471000360800595002dcc80505f1434004c73bf0c01320810f0d0031f8801408031ed0005e0801e318b24001e268a480168d155b8004608957d30000848122080023b2abe28822c08ecb0000c080006b0800565048a39002a3dce8400264b6b48002e0873b5f000054800c08000710dd5a480080415c4007c08000df05d45c81f4497d44044802f39400020803929000640800a0858d5f00003c8002082f3b7000088806c08002dd016d50803a080028d0067a4801a0800d870052e880c4080fd0d0041a0804a12b2dc0096081b9c5000ee08028080068301af708008094b80005808027c5000ff0805008077f300dbb080660bc339700000480823fcf6000120822aa7000a148036080201b0872708044081e661000268801210eeec0040080368f029364800608000bf09c4c8807808fe080014953f800052084ff4300009c804e,
  0xa1eb0003008006d3003390806204511c000a08118cf0002288020080163d000b18802a01fc1c000a0803541049710801e0819033001404809608007450a20488008080a8d7001748800a08020ed000ec4802a08008e9cce0d08030080103f1f3bf0806c6e82a8002a5c9d24000c085fa0d0000fc801a09eea5500000880160800329080035500a35d0032080017f0e2bf8801c0800071080010702b8f100960800409543d2c8014080011908004d50130950070080065b149394804e08026290febe08078b79510003608024a10d29fc800c080d0c10019ec801e01d7f0001808012fd00684080e60854ee100019c80640b31e400e6080364f0310a080d8046490007e067a840040030984004e080015b0110e8c0960800c83033b648042080032b7f9b18811008001c902bfe880161990a400300806449000294803601d190004e02549401ca080018d121e2083a2d57c1c001608004eb0064b0801a0804bdf028fcc801808022e100f4ac804c,
  0x1587b00030080038b290a70802a24628c007c0804e9500a3bc8002080276d00e420800c08006d30038a8803408001cf237ea08006080010f08001190ae2f500440814b1900021480222c392800420240e4003cb5ad0c010a197c6800540be79001c8080002f0d3c008126090950b00001c850e0800035d9ca28c06c08016d909e340802a1ce8c4002a34f0c8001808001510645a8807808025ab01e558801a0809ce300248c8030ccff7c00e20800cc76ef1608014a0347800360801d7114879c80280800eb902856c8002488ab800a608000c502f10c801408025430020bc802208004c700d8008014080ba5f0001e88046082e8950005c4803810f9dc0040163e6c003016bbac003e22e58000040801d5d156ee8811a0804087012ffc802a05187000440800a49004fd8800c5e0d50044a080690b00152c80de080364d000800811a35cfbc03660800511086300804c080170912e418800c,
  0x804e850005b48016033378001467d4e000061242bc007e0891de10000f88042080042d1505cc803c08000e508002dd09b9250022dcb1c8007408004c701577080129bb8940036044d20002808003b303495080442e9168000c0807e79004df0803471c29800140800cb9340420803608304790000ec828e080566b00a228851c01a0e00022106fa400780802bf3000624804e08004810a0110800c15ab780140080d01300030880d0495018001208000a3020bd480320aeb5000360804b250309048054ad5fc4004c08002a1185724806c080a26b002f7c800605928000240800cbb045cd8800e3792c400100806997004b2480380805f470002bc800c42db44004c096736f00000c803e081912d000320801c70525800fcd9503001d6bcaa0c01d808605e10000fc8264047fdc000608001a3080031305af01000c0b9ad800ec0800337186c10803c4948180024,
  0xbc2d64001408009fd0144dc803a0375f0000243504c002e080205f00675080200801db70414b0802a10fc3c0070080074f029cf4801418a0dc0028080db31004c74808c0cbbb400dc0c6054003008518ad00006c806e0801d7d001538800c080269b00c0e0803008001af2cd38081d80e37900152080152b004c4c81e00dbe7402ee042f700114cf8ba8009c037990001c080158319d568801e08000a7046524805a0f4e1800200cbc18004203dff40004080059303d7c4805a08017e900a45880c8315fc8002808000c708000e5038719001a08000830cfe2c803c0855e230000dc802808000b503959480620b1f38005208008ef2eeb7c80780801afb028cbc80a20851281000030820408012cd0065e8848c0801de1036cf0802a08001394495148014282ac400940861fc006c634a34003001aab4001a08000b508786080b80800a390130508036080010108005990274750008,
  0x8052c70092a0809208097f70003c482ca83ee2800ac080015b04377080240800d2100f618802a080035921ab84809e080c83f0016a88078a28e88008210bd8c02640806f40120080009708004c7017f350068b4aedc00245389dc0012310840009008c620004c080114500931880361f3c5c00083dac840016080189d0076e0801408018fd000db8804e082ede10003ac8028081cedd000ce4802c0800ffb002f9c814e080079d5920c880e008023090069f88070080041b004ba8803008ce9800625c902c005a081d69900032080b4080013d080031d016149000a0803e05001374802c0ff6ec016c4ae9d401d60801c810513688070080410b015c4880180805d5500109880082929e800700802975038088805a080004f080023b0300b5006c080c24d00405c808c29733400300800bcb00862483fa2fcc7000187f5060002a08000a70fabb4802c0804cfd006bcc81180800a930042b4802c04231400a0,
  0x8008dd114bdc802a08001c908002c502ccb9002a22b72c001e5cb2a8001a4feefc001e0800653cb184880040803f8b0004208032048734003a1abff8008408003297fc200815c0800371005c58828ea12eb4002c68290c007c08005e701fee4804408052090005148072080056500b2f080580800bdd1346408150482fa000de1a3cf401da080004708283080c610b8ac007e080239501156880a4080377502bba08006567b54007808007cd073f0480060ae48eb00000880280800a850145f8800e0881e0f0000a4802803e13c001a080009d423578803c081cb0003a085eb4002643c510001208039dd006e9c801e3cb6f00042cb95fc01360811fcf001da081b80800481009cb08078100007f6e900081da08000d3080047f01cbad006a0abca8001808006a319993880680801f9d0570388048082baf3000188809a0fdbe4003808723c001c1d9f4c003c0eba1c005a,
  0xddd39c0042080004f08002ef0410410018828870002408004eb0bb27880200800649008138814a08008511395ac80e8812f3402d608038530122e8839c080280300174081a00800259018800800a08003290462248020089c84100008c8048998f1400280801f0f0215dc805001b4ac003c081c80b0000c4801c08019cf00e40c800e6b4b20002e08001250608c4802a08001f779d550806e027004002403c70c003408d069f00003c8018080671f001d948074d4740c00281aebcc001e0802eb10016808026bf85d40060080715f002354809010826c00dc110c640020087b2c00a20820f5f000728821c0807e050003e082bc08011a700d8a88014080047f245e40808e09681c0042080017b026520802c086f6800240804bf700a000807808001333d04f0828e023c3c019e0f0748004260fbcc0010080d513004f748012080016100f15080148b1c78001027a0f80036,
  0x8183a10009cc802401bcb4020c1af56c00600800773017b0c805e0800af10193c8800201e974008208197bd0000f080300929d0003c0a7628002a0649740002920fc0003c080ae9b008398804c1163d0003c61edc8000c0a19a00036080f5350001748006690e88004835b8d800f83991a8006408002390131a08224496258005282cbfc004860468c005a0dd9d000a2665a24003606600001320216b40062049b28000a07a0c40002080001d080002b0c1b4100060800f29002c2480840df48c00a61288e0010eaee3ac026608100e1000aa88060987dd8001e08014331d9f6c803c14d47c002808006cd35fd9c80507c12240048080aa3b002b0c800c08016cf00103c80100548ac0060080032b05acfc800801ad64000a0a95a80020082d80b0000e880760802e9300bcc4803c,
  0x80098f037f80803206d774003a1415880042022b24003608000a712b74880121b52ec00ae080877f000b5880240802a830ac530800e0805deb00410c809a08f6a0000c158088001e8e58dc000e7a5690004e054d8401421eb85000c202f20c01bc080405d00199c80dc08001df25f5fc81f20801e0b06673880780802d890039a88014021f200066040ef4003407377c001808018c11d5734800e9db920008248db8400bc2033d400be08002f90e062881560801efd0ea21c81520815607000de8801e22027c002a084a3bf0000588016100010d0341c480440800977002834800608003f50098d88052a5ec0400020807fb5002ea080161c49340062080be7f0003d080ba0817b0f0002fc806a023928004e080078d14376c81ac03099400721f639003a81b2240000408092c500172880080800655079ef8803c03ff50002e,
  0x800373077754815e08040bd000578800a5d0e1c00020808a4f000200805a086c24007e049370004208434050001dc81fc1502040488080a76f001b2c80a6282d68000629c52c00260801ead009020801610000b31cb2ac800e080cb350019b88040c65bc8004201fcec000609ad2a7000018800e42bca400a20800b1b5e3cd8803a22c2cc0018a2465c006e080195b031438802a0801ee3049844802e080002b092a18804408052c9023c908022080c3ef000234801a0201c8001810d66800520728640078096696d00000c80f008000711b02048006080011b080031d0263b900540b2320000e0ca8c4001e0d2f8804b60800d3d0388e4819051fbf40008080087101c8c4806a08007ed0096d880149eb610008e08004d50f1f2c813808007b547f454826a7f4e50006208f5d6500004c800c080214100733c800a08001cd06d5608050902900001e080043f00c4048022,
  0x80137b002058804e0815871000e948018081f55f0006fc802a57df38000808000a774ff48806a0809e1700035481aa080004708004bd033ff1057c080001f0800265085ff9003c076380003609fe93700000c80120653100026171c940018080010f1e4954801c08267ef00099c804e08007eb17d120800cb2fdb8000e4c2a54004208017410339c8804608109b700120c80200808bf700d294800c02de1400420813a3f001b808072090208f00001c809a080035903f738802017a8680048038cc800ee141b1c019a34b688008208002510df3a480ae0928ac5000018836c188850006808016b502c0808030cbf860004e08000ad0800139018c0500be08044590323e8806c080a039000210801e080551b0026f4800234f850003a0801de1016104800e08006490ff2e080700801f750dcf808008082707d00017080ba08731c000c080041b003a0c816c43ce9c001a080b1a90005c8800408000ef05ee90803c080085901a8f88042,
  0x8da320010a395e1c0072080c9af003148825e03ac5400ac3c56f400080801f0f00370c802a0858a27000050804808371b9000560806a08000c5080028d0217d50006023b800036080022d06cbac8054080092301919480145b3cac004e08d1e09000028801839dbc8004608700c009e0fb71001ce08107e7000cd480f41d9a9c007808002bd008d0c801a08251a1000338802e0800029259914804e080036d1b207080060aa6db700000c8036158898001a08158b10025cc80940801fe1002b4480bc08077d5005f148294080038b04ea848016032d900030037410004801cc8000600803cf7046a4080cc08014bd193c0880120803aa5000654804a081c43b000590805e322284000c0800985012c3c802c08e79e300007480a818687400e40805fd500a60480220800b9b0eef68800e0800071080017f41ae1500220800c6101b43880600811f3900013880480800b570b0838805a080217d0506f480180816d8d0002348006,
  0x80002f1a9748800e08039b3012bcc805208018f505c05882fa080028d00750c852a0a7fb0009a0a34a5500000c80866afaf0002a03142c00280803ebd0009e4801a0274e8001e0801c1901b8b48034620514002a0806d0d003d20806e0761b4001e1a1218003c4653b000420803dcf00161c8022651ac800920806557000e9c8058080b7ef00039c80480800c4102664c805c0800241080059f00e4dd00160a644000140800fad00f1d8806a69300c002a080012500dbf0801e0a2de5500000c803208005fb0337d08048083e40b0002c084600801a2f056880806c157c9800022b5a64000608002653028e880d60890b0300002480ba01dbc8016a029ec400ee081ba0700025880c8080a3f1008bd88078080092500642880040839d0d00054080ae04faf4004a0818a4900169080460c1bb40062080011907a30080400d1b800030411420002001f8e0001e08362c01a2,
  0x809c97003474819e3c9a08006e0802a55001ffc806a080258d071f58808c4a797000d8080aa57004a8081ea03ef4c00ba08001a30237a8802a080027701317c800205fce0001808003a9052870800c08000d30494a8801c0800b5d0ad220805608002570085e480100804333018eac817c081c24f0000dc805e0d3620004419704800640801e71077610807e0c1fec000208270a7000af08460080005308002bd0b4e11003608006adc4793480300804e190381fc80240ad314900000c8032080022300cef880f6407f2402ac03eec400403fb70c006008fec8f000024800e08646f300014880a8028118003040cbb80022080169f00f60c80660800883027108804a08008bf9e2cc4800a0428d000ea0894a8700002480b60801723025d30802ea35714000e08003df3828588046b5209c009e08353bf00065080160818e03001494802c58ec0400041115dc00068b82e800240d3d70003c,
  0x80157f001c00802215015c000c080155f00324c806e0801835003388802808011ef002568826c87c52000d80f785002b0b70510000208006cd6d06dc8052054048003c7afb50005c6ddcc800040801af311655080140811c5d00017880040800281006d80801e0800a6f00366c80e605e2e8004e09062d700001480460845d0006225309400640800fbb0012b4800603061800060c34ec0080205aa401d80804fd9006324832c04ffe4019688543800d8049f0802c008002934e9e08800c080042500cc10800c10001070132f8803c0802f450057a0800a75a854003c0800241013794800860845c001e080d45f005d988046080326f0367a48066080904100075080a80800be901176080264cd62c0048082773700085c80ca08003cb035a308128080365301c060811e08012b52513c4800894d41c000c14e814003a0635b800b00802597005b7880fa,
  0x8046d303f0c08044080e1b50006c88048080363b030db88052083f239000054806c080011b04824c800e0809b770032b0803c0299a800b20807c67000354803c080002b080006510ee35002a09f6d80036080012504bcfc803caae854001a082a6ad000070807c08001610697c8801a0352f4009a080b54b00063080689f45a000660801ea1006de4824409bf26300000c80fe87457000520800827096fb4805a08031b1000ac8853408190c10012f080320aa5f40102cae2480004a573e0000e0806785001bdc8024ca6244006477414400080eb964001c080001317037c800203eac800103eeed80032080cd250075c4802815cdd40020080162508a764819882ae54035e08005651c55e880028c08c4001608023c9001cc8806e1f0bec001e0802d9d0b0a2080062eff04003a08080d70007e0804a0e80b40016043320009c080010104f5d8811a0809deb000bdc801a,
  0x8000ef73dbec806c08199a50019bc800617c598000608014cb04473c809603b100009eb387cc00340800e950fcc24803608000f10527708032080d4c000608001cf01f1808072033274004608991000120800f17002034804e08000a30584d0803c0819e67001e7880480800eb7001de880800813a170003e88054091c185000020800a0801d2303432c80960839667000060801e080059319bc6c80360837987000288800c08018c7011b20804e3c65dc009808d36a50000148036085a33d000038823408028c10617008006083d25300005c8024080086901ab9480640801f91000fb48018830cc4001208cc18b000090804208000bf06b22c81921ce378000c082950003019d61000500800bf501d4708174080d891000bd88430162408001493dea000940804b6d000498c01e37e4bc003808007f700a214805406c07c002e0803f3b00085880c8019ee800846d655001065201940012,
  0x4108bc00505570a4000a05a5e80024080035f0feb5080c07ae23000840800551073a58806008021b3042a68823c08013f3062f9083183f7f60005e6419c400320824995000d008088080119b01abb08012080142f1a3034801e08131ed000c90801e0288b40074082960b0000a4805e080035b04ae50803e0826c1b000dc4800a2d47a00042080187f0448a48002080015b080016100c4a9001208046810012ac80280800f47004ac480a48f4a7c0154080051b0cc7d4825e021c78009e08053fb001a3c806a0915a8005008009353379b8801008054c500ff78800c08006410517508012080008908004b10543e500b60800061080010d606701006c01f3d8001c0804dc900093080900803ae10538b0803e080015ba593a4801c0329f400d20801319036e288020080b659005198802e080166d01c8cc8050080028d01870480f00808d4100033483ae02fe000060080238f03794080ae0437e402fa080063d2be130803a1166640030,
  0x8016ed2565ec802a019e8800220800e8f0020f480181d607c001e5a2928003e080050308006d90052e502e2d353980082080cd6700036c81580b27cc003a0822225000ff0801808004a30350408078080058157507080a47c3d0801c801fad801363c420c000e08059ed003850808804a820002c0b7ed800340800acf06b3a0801e080004951a28480980800b51001ccc80bed15c08006e0f0bd4001608012fd00477080ce0800d1332fb04809408069d3008a2480d20800a31001848800c0564f00068239120004e4dd46400e404f7cc01240800049080013704aff5014c05b06c00dc0858ced00011481e802dae4001c080606b0005dc805a080009568cbf88050020a0800dc08027e3064050807a082243300009480123198680016083c640012080038b0c30788054083167500054080a4243fc8011a080c72d0070e481b67dc7f8009c0802b7b00fee0800a,
  0x41ac24006808014cb000e3c805a0d2590005401e24801fc0800e6b0011d080660d4214005c08025cf038bb480061ba120001651957c004408030a3015e3c801204376800180802ee7000908806610da0402ce08135370006f082b8080977f00b340800209774c7000014805e2c7600004ab86084000a080025908007c300631900140816add000bf0807c0800a3d04d598803802a36800100800c91004758806061a23803ce06060400240849a4000c3fef14004208106390002d8802a0f436c00220f6510001415f2180010080001f4a9598801e080021d6bed4c811608005d5004360803608049690458b4803a08093e5001a408030310fe00014080058f011c68806a0a1cf40008080009702546c811a45932001a2080328d000a2c80260ddd10004e08012d101e554803408002f58f05d4802a043f68006008040db0003788156093255f00003c80f8,
  0x81dd37000ff482680800cf108bfd4824e020ff0036a080c88d00026480321e320800340803fad00af5080260804945000ddc8070080067903a67480b40801edd051b1c802c33f74c003a08136bd00261080069dc3a4001a08f0937000010803a031be4000c0261b40026080b45b0062a880420800a81006f3480700800b6540f34480c65c878800680cf118000633065c00100f3cfc00440800757146104860401d334004e080001310b300805c08006fb002018803c080151f003310801c080aac5004a888020033938005a08db5f900007c8094084d78f000384804a09df7cd0000088004080793f0002a0800e05f8f4007002ee6c000e0805a7f00d85880360800d3f3ef344801e0803bc3005f608006058f6c000c08004635db024801e08005e7045ec080280809d5b00285080e60444bc00c002431c00a20800f31311ea0800a0800a9903de54801208008290022c8802608051c10086248004,
  0x80035f0437c4804ea6372800320805c2901835c8006cba398004c5a537000e640441c000a186ff000660801c8d001aac800c4a0c1c0030024354008a02b908007a6eab14002e9162d80014c6a300005e01c3440030348d5c000c0800869024ffc80629ee32803340cb52004e608166a500072c800e0800241074c38801e0802275025d9c802e07da60001808047290011108018080103d00d440809e0378ac0054ce12bc0030a26d24002403121400040800f7f0298bc80080815d45000154808e0afe000020350bc0007e08003c70049ac80ae0805a13009d2880180f242800421799e4005e36df98001a0804135039434804008347b7000264806e887eb800545d344000464a2e9c006e080026510d60880960814e75000cac80b2081574500205880a408007d3166b80806408b5a6b000018800e,
  0xdb888001a22e8240006080406700084880162f3f94001ed22eb0002405a5b8001aa0c07c004c0378fc00264960f0005e0dd19c001208000c708002a104f29100120808447000ef4803203357803c00b9df8002e08003fb08005b300417d00304b6804007a0802ea5007cb880ba080042d03ba7482761ee99800a210c2a400100801223003aec80e606aef800220805a01004b6c803c08000b303db54800c08007610d608c80122d1bf0005c032f38002206b67c000c0628a4001e08001cf03c1e0804e08010e70013bc8042020340000608053ab00182480fe63f1a80036cfd36c001e080de29004f3080180378e000466b3034005a0800923013aa0802a0800151011874805408015f7000b948074080235900c884877408001990989bc80ba540620003c0acb4c3000008800c5f5e100058033660005a0e62d4000c,
  0x2d6d94001008ab31900005480360a09200006080042d01e4bc803808142bb000554800653fe58003c0573a000040803afd017da880800811525000478806a08262930000fc82ea152d7002440804fa900037880902987e8000216a594001c080276d00383480020805a3b0016a8805a0813969000794804e1a2468014e121b54008a05ce6800f2084d03b00031c802408159cb0007dc800c53ebd4003c080551b000a648070080009d027d8c80aa04d97800120ff53c0076d3c0c8007e0e8a0400380868891000104805208023510057d8800208009e30c24948024080121d000d0c805a08034f100200880de08010c900126480a008008270188f4802a0800aab6669488054080004908000a304518101e00800641004bc082181faa10000a074e4404f208000b37aa288802008002d708004450055b9001c021de000320816fa90001048070074b7400080800acf00b89c800c08003ad00de74802e,
  0x4bf7c01b6080e83d0007e880422875b4003c090db400220800463006f78802408033b9000b10801e100003d1c88f4805499234c003e09324ed00001080460f138c001444c39c007c080028703330c800cb865b40002081170d0006e8806083e138006602c524007008007e11b41048042080052f10d1a880180806f5300c228801202f79c00840334740030080060d0682a480660801bf7009cf080240801a2f000d38805c084c319000050822ea27294004608001bb8a85f88338066da801540810c3d00045080ec18000111a9b78800c08019ab09ac40800a75b304004808058df011844800608716cb000030803e080855100049c807209373002b0a262d00002080075700b974802e0800251080028702e3b1004408000b508001c9022a690018080729b006f58800a0801df9007ee4801e08005117e5598800808d74110000288022080100300d2e4803c08013af0a890c803614b7d000207197b000a2,
  0x2651400549aaacc0012080e423000168800808012971d813880361000029a9b9dc803a0800bf554fdf8805095c1f800040800eb9028470801e2fcfdc00240376a4001808004630c2f04800e08005cb08636080461960bc005a1da8a0003c08039eb0090a8805c0876ae7000050800a0801a9301aacc80260807c6700911080340803143000ca8813417780002b20305ec020e0806f0d0040808072080021d041394816a13fee8016208018eb0037e480061c17b801660804a5d003c0c8048080103d0efb8c802a027978006606708c003014487c000628eff0002c08010bb00af888084080138b0026308010080356500be50803e08432d90002a4802a0805209000440800a08332ad00057c8038080b4170036c4803a2b8b2800140800f591797a080040756d800560826beb0005fc80404236cc003e0809fc10013f0804013c05000c0080144510a6d0812208006b9276eec85f4,
  0x80016108005bf01e71d00484fdc6c001c7a9cac024c0807b5f005ebc826c676c34000c080038f010c84801c089ff400900251dc001e080094d17c4f08026080051503c67c80283c14dc0044117ebc011e026850006c4c9ff8002008322f10002c8801e08025bd0df93c81200804f85001e4c812c0804b430004848256084c687000438800c080039705748080200805e69000ac0811e08a575500003c802601f778005e0800ce51c557c804408020fb03f8a480ac406c5c00480377c4009208000bf2b13a880f0399f68005a08010af00274c80ca0800c5f003240803024afe001ec0990a8007e0bfd3c001808005771cc92c8044086a2eb00008c800c1cc40c001e08014b122f900800a0814add0002dc804806ef4c0006111570002c03729800303fae8801e00c3db805facf2ddc0006053ba8002208009f500aa04803e02a7180022,
  0x800ad900bd1c80f02bf22c001008017d5123444801824ecf400263a2640023a0800e4b596d5c829e08119a5003570802c0804fdb00b008801c080026b0e4a8080200800301009d40800a04f35c004e4a70300080136910009408002873ca30880182db628002a082c3c9000c0c800608001df01d9e8802c0820047000380805e4f9b54001ed191a8006808001f316f9e8801c0e6280000c0800f5954afc881520802e1f00ba0481740808bfd003434822801b154001008037010126248068210e24002e1800005cb73c080980804d65000850802e0801c4f07faf480140800ffb00245c800a08100070001c880c808296b9000328800431f260001e129354005caa09cc00f006832c016c02d69c00aa081a5f70000e0804601acdc00360800d03048ac88048dc24c800ae08011d7001bfc815e01aec00022553134000c0896f3d00002480123e91c00026,
  0xa7d100030080092f0061d080340800ceb0098b8802a0801c450b309480867ae5280004080069d10e1208042084c7d1000204807408000b50e8a8c802e0812ea5001068802a084859b0000fc83d4128354006608e81ab000010803a1029b401d623ce100030080da770011308012080384b033b84802eb13e70002c040b68000a3c483c00d21d87400014bdb468025c08004c72f7de0808401c158000e08010390013ac80900801147036184803a081042100025880021e74ec0016083fb95000498806c05baa0004e080003508000830c7fed01ac082f01100031c824a065088002608016a9001cdc800a0800c31001cf8802a08003b31189a4808a4ef330002a0800b8d0bbe9c801a2c8918000c0aab30001008009f5b46b10808c086b63b0001d8803653c08400a86ad54c00582d075c0096080050b01512080680964ccb00001080100940cfb00003080980833fad0001408282,
  0x8021350012fc808c080004f2118448324081304500019c82b80803517044df480b20d473000180808717002280806601d304001e044328002408010a5002850802631297c00040800c9d00330c802627fbf0000a0800869067d0480f21711a8003a15bcc4002a08025bd0043b0801e0dbcb40032052010004c569dd8001814d528003c1416f0001a019f54008801fcec006236ce6800d005c328005c08000bf02b8b0800c6375f800a60804cf1001cd4802c0b9a04048414b11c004e08106070005108036019eb4004808002650089ac8008081c30300119c805a6a4ed000a61e2c94001a62aad001324a7be400b8087b07900015c804e4906800042353b7400e008bf940024080243d0c176c802208001f30290d080780b37c00030080707900b9a08026082cc0b000164806408009ef0bed4c82de,
  0x80002b05b600800c026908003a19ffec003808001610820ac803003e1a4022608214750000a88102c95e8c000e04b87800244fbb90003c080cd97003458803a0803e0f0127bc8014048b240016080036d014cd08108080085f064c2080960e8f2c001e0694f8005018a86801500823035000488802208001cd695b748102036450002409ab18000c2babb0007a043624000608012fd08933080420801f3900d9c4809c080132d04e8a4806608848e7000148858c08080e7006ed080a80800a63002b20802c08010af01002880040800e2f4eb700800c13fc6800084a10e80018084c5a10000b8802e02d144009608008050077a0801a91a534025c80c2d4007a9815c0001c1b7188001e01bbc4005008008ef00bf84804608094a50002a0800203ae1c000c850834000c080204d00568c8076080580003e020c0c0010,
  0x57d9800081a0c18001e0802f6f00056c80060501800040080015108003cb00ba010006835e240002080284900091080b4080044926f4f880e802edb801d4080187d00d4d080800803a6d000f7081680805f6300d7c080ac08001f7080020b00dea9006c0800b11002af080541a04d8003c080a5c5002bb0802613a72c000c054e540006c57c80000402881800b60800fa7001fc481360806f8f001e60830208004c131e6bc80360ab83000700800f4308c19080080801445046f4080189b4b3000300836b6500037081c008c17d100003080ea0803ac00441df4d4005242ec7000200800595034b508040860490010408001cf05285880b8080ef710028f8802a08002d702dccc804408120d7004534809631ea10006c08058df009a88814808058d3000d68804823d048005a0800a7b002b5c80140dfa0c0018bfc7c40036081735700068080f608053e90002ec800a080156503d08082c0,
  0x802b3d0b2908804e080007f28fc74802c08d1c3500002c8012080aeb9002350804e03e174002208633830000308020056b9000120802c7700127c802a08187390004288072080044900eb6c80ba08002e3194a8080e459268800160f92c4008c2f94040006ab83f80040cb155800380801bd70277b8819e0800065080011519366d022e0804483001a60830408003b33daa48801e09213c001408008dd0162dc8004024534003202d788000a08762fb000054809004c0ec00300800ce501a7fc802622958800180a7498006a0804a8700a164803e06d588010e080463d000424809ac53448004e08037a9017ba4815c082f26d00021c80140806c2b00599c80360800607002d7082e21749740024080281f0083d4809a0800ad90096908084080010f080013d144439001a08003f1005654803a0801693013c8080320bea6c01cc0801e0101d4b482722302a0000a117474001e080223100ba30803c,
  0x8fc2b700003c807808626030001a480b40400ec015e080043f04adf8801608290d700018c80ce12b5f0005e080299b01706480660802c2f01a268803c05be9001c803ffc000f208003c708005990052b50118080189d00705c82f0080003b0ab3f48004080637d010c2c800e0805fd5007528800a080a301003384808a080001108002811de201002c5b79d801540800fe9050d0080d80800cb33462f08020b35430005a3c87bc00424f4338004601a66400a42bed0c003c0805ced004064809c0800529473b24800c347c54000a0800e4b00994880086fd7a800d2080c065008d5c802a0800f6b0201208034080b64700bad881284620c8002a2c5e5c0076080326b003828818c20ac9002ac091fb73000018801e0800053049cec801a08001bb034df880040b6ac000c28feb4c00461d6f1000300869fc50000f080867d737400460800fd9024df8800e0801ff300197c801e03f26000ac,
  0xed8c8003c08000c7621010818a604b9c01aa5d748800440811ef3000260801e08004d506d8348006b91c580094080016f080038f0280b1003c024be8029a0800233052be48084080036d0d79c4805c6605cc004808a53c70000a480360800d79005738804804dd28005a08011e7001fcc803a203250001a03d21c006a08000976aace88270080084100727880f80a6858000a0804a7d00132c80200800b89001d14801842781c000c08daaa10000148016080da9f000390859c2be3f8000c01d920003408007c342b478801a0800da31e48a4802808e164001a3af24000220f81e4005c08261b9000dac801808008ef00f12480824e5850009c080018508662880440226d00046926f4c004aae91700096651fdc003008002b317cce4800a087c71b0000f0807a08103270004ac815ca19c4400960802fc3005528800c99c2e0001c080025f0403f8801e,
  0x801d5d00294c82900800ac11ce214800408005d104e1a4801a09087800120800cb924a4248030091f3c00584ee4e4002408023030009e4803c080005908004cd046c5d00061f45c8003c348a50009e0c6434001e0815a0d0001a880400800f6b05ec0880084f71f8001627c71400300855aab00003c8044084d75f0000748036080079d0938f8803008008c30089f882bc080dbc70002d08014039f5800a813cfa8001619fbcc00441d4574002a57c650003408005bf0076c8814697036c00ea028048023a08070e50021dc80e408017d5003854802808005570500dc8030080035588586480060cfc30007208006ad21d8fc800608012230042608030080100300a980804207b27c008405885401620800455645ab081a00803c01000730813645d29c003c7d355c0026080469d041840800608002390bed9c803c97699c0022080c8cf0016688054baaa700044,
  0x80015d00f12c80440800f6b007c1c805430cd04001c0800e6b001fa4803c080157f1ab65c800e026ab0002e0801bd901fa04810e080635f00322880800800de72c4398806408000a703c750803e3e3fb4000a03f6600018066510001207431c004e7dac30001408ba47900002880dc080236304443081700e549002d40805f5d00526883d40804aef00076080060806c97000614803439a224000c0801c4b002de480e6080892d0003f8800a6a3aac004208002932fe0b08090080963b0009308048084ff570000c080180800fa3005b508002cd4c540018080750700f494805808001b77a5dc48012081178b0020588050b3ce78005808063d9000e2880a4ca055000d0083c8f90002d0800248e06c0052080044305cce8803624a7f4000208005c900bab8801e083f03b00008c801e0454c0003a0393fc0086082e2f100034083542c106800b808021970006d880ba6634bc01f8,
  0x2f2ac003006ad5c002e0800641008a78801a01c1d4002408008231b35b4800a085c80d000258803226b04c011805b02c0048a03134001e93fb580006afe8c4007e48bf40009008010790358208006080baa1004e2480120852ccf0002108026d10704003c32008c003008005270032fc8048080017f96e9fc824c23610403b80800067483b7c801807e4bc01220575c0006c60bc48002a080013d0462dc806a10000a70f65408014b4c0080004086b471000090801408029c3010f588082080169326d59480ec0858a401a208052a5013728800c08040a900339080301e1f50000e36740c000c15716c001c0804f6700246c803c0800ffb0140f4808002b69c005a087208002899ce8800504c844800e408000bf04738083ae0800e3500aa1480d008008ef57107481940804c7f0003dc802a02729800047c5c00002a,
  0xf3890000408147650006a8802404d1c0003c0800593058bd8804e048534004808007d39b0514803c080020b08002870116ad01ec0432540008080107b00cbfc869cb2250c000c5d5134004e03c650000c0361e80028080f8a100217880363775140024158a0c0014080134505f6b480784b15d4007601dc10001a0881d6d00004480060806f650016f08018111ec000100cee2000180800abd0016b0801408003cb036b48807801b4a8009a10fbb400020843a6b0003a080280800119bf0490804a081e3ad000de4800a04a3b8003e080045d0805fc800409a7dc00121a6400001202952c0030095453100000c80542750ac005c0807fb5000d0480f42a645c00ba08001d3009fc080500523600226080041902e4ac819a080325d07df20829808000f10221d080b60800d8d0045c48078022e5c003c4ad184005208040f90090788002,
  0x7eaec002a0800655a79c88801808000e9080017f05e8d90074099e8dd00001080780800b7b9f31608006080009d04874c801206629000422e7d8c00c61807a000fa08003f503846c80c608006a300546080300800da3008d00801e0d75440002dac8c00034080011b36faf8800696bdfc000e01d69000100812dd3000450808c026eb8004c0b5b60000e08024290307e4807e080042500f1a880b2081e2f5000b64806008009a900302482f00802fb308521483ccc561dc01e0083cc3b0003948046066420000808b28e90000508078080976f000320803a08000f101284c803608129d3000480801e080305900078c8038096fc40004039744005608131390002608004aa2068003e036db40046080067f0047d0803c080017b017d78807408008f5348eb0800a08aa81300003c80440808f8d00dabc80dc080023b08002590618e5001a080083300b8b880060804e3d007e0480b80a393ff00000c809e080215900c3b08030,
  0x55d48005408074a70004f080040806c2b01c4b88096075fcc00020458a8000a021f0c009051e46c0026096ec8000a02b2e4001e1c6f68000c0dc8f0003017e1d0001a0518bc00fc02d49c00660800c73703498806c10000112685408264cc0f680490080025109ac68807208011d100939c810808004cd73023c802027400c00460800ed104abc880320b6e54001cb09574000608e4617000030808628023400480802b31001144803608001e70637d8800608322ed0000dc801208032750029088034080001f338f10803cdb058800e02c234800dc079b6000901071c00002080725500503c801c1e10bc000208025810d430080287f3050000201b254001e0802dc5000a7080120627dc004e080b7550003108060096491b00001080720d0b1c0682080021d03eb688056083aa4006c183f740004,
  0x80003b28ca408006051cfc002a01dfa0004e08c94c001e080022d009858800c0818659000930804408000e9010b58802a0803d6f00e374802a0803c530011c080400c1740003e7d5f3c003c8a37340066080122b12ee008034155448000e084a7df0000bc8456080a7150030b080400802fc3009450803808044a1022660805e0801e4d000dec811005a79c028845112400de0de488004009ceb800248bec90007e07cc2c00180210b4004e0559080024b167e000360800287037944800898de7400548e5374004208002f50c68688016082e285000054805a080786100037880068d252c00601e7b9c00560809a570029e08022080036d1ac4848078080a7d70031bc80a85e683c003812d1ec001602ea400398afb310000c084f073000038803c46a98001de0803b710006548174080037700492c807a61b7e800d8,
  0x80023305b8dc800c9926bc001c03c5f40020082b64002e41af000032521494001e0802231027e20803a20fc64001403349c00720800b47001f60800608015d71014dc800c0800565080095f002a4500120800241088118802a08001250800347028a1500220800bf5036c00800602f274002c56fc1400880804847014dfc800eb4dc70002808000ad034aa083000806d61002d608296853d8c000401bf24005c08001af3c36c4808a01c2e000f60806ef300ae5c80b2019e90001e09843c004e08043b500afc8803e0800fe900718c802a08029050b5538800608006a304a3bc800408001b1040404805003bb5400780bcc29500000480a0042f3c01d6081948f00041880180806983001618802208017cb002c64804208025b1001b60802a12915c00a809f3b400c0087e5ed00003c80a2080036d31ae0884225f42cc00360804771003938802e08039dd003d2c80081ba1cc002e,
  0x8fbb1c001c12bfc4004408009d900179c8078080832d00130c80ca2800003080006b4cb3f1001448be580064080016103dfe0802c8747a80028054e5800064af04c001e08037450011d080fc683b68047a0283a400540800e3b01c5548006080004f033ff08036081be870008dc804402d62c0004080c3d1001adc808608004b15a1378819c05091001c22635a4003208005fb004a38803c080198100c8f08036080007f080013d01c2f5000a02499000185c0280001a080cfa9006cdc800606f7c0000408000a709eb0880c20803f0d001de4809c078d6c005a080a9d90063e880300d4f1800127ff7ec00de081dfe1000428807e08011c3002ac4803c0812671001eec80f430d8fc010e08000a301a2b0803c01a62800240308d0001e71e974001a111a600010080468b022740833231d78c01002eac4c01bc45591c02f079273c000c,
  0x5b4c4004a08073e70013488006083dc330000f48018022c0c001c1bf24c010ecc625800620801aad0121dc80240da074000a080105100e02880240800083d441808012020a240002080f941000f2880160299c4006633ace0005a805bb400c808603170002148064080032b017724803c04e7ec00cc080634100135c80980801b2300e9fc807c0ed0b400561f24d0003a479964007a5da8b800e41229c000b408002d7006278808e0801f01000ec480903060b403ba037248001405ab00003c179488000c08055c90115d080047cb3a80042464574001e37bb58002008322e1000998800c656a10001c080011900f0a8801e0800a49b9c0f48110080009704e8ec82acca8824005e081acfb0014e8800c08108f500057080420801e0b1920e480180800a390904748068d7f62400480804f2501106c801e9e96c00156,
  0x356f2000be08015430011c4804808000290b20d480080893ad300001c804c2b589400427c06c8006c07a010000626004c0042048300002a109b84001e1944900008080222b0019a0800a204f54000c08004c1489294802608005991d0a388022080d04b0007d480300800f59001adc806e223e58002a3742840094bd9ef4019208006835f5698842e080d7d1000c0482bc08832c0024472494000208005e7013918806c08046390102708048029e40001e080033703c664802e0801df90d7ef8803604ca4c0014080151f27cb5c80240c85e3f0000048024085d33d00022c803a08000e308000e5018db100060804409000aec80140805e0d008eb48040080363100462c80060800ac100f510801e0800fd1067e9c802c080548f0004ac801e08037f300b480807054bca0002644b214004879cdfc0010080082901854c81169c3608020a0a0744019e6c2998050e,
  0x25e388003c180000b1506d0802a080127145a60480960992031000010801c062ef800440800a211657f080240adb9bf000008804c080003d13cb3080e60800fd9008df48030065b54002808650d70000fc8002227f90030408000c5014e68809608000a7038214801e080052f7d26e0817a080033b69c1d480620f146800964097bc00460803dcf000ed082dc034968002c0805beb02d26080420a9a24000c080396b067fc480060801e0b000d2880b4029ad0002a081916b0017d4801c134bd4000c1ddbac002c0bd2cb300000480600804db300422c802808093a7007c74800c1d31e400500801cc9013dcc801202dcf8004007f6080068081cec7000278801008024cd0f5538803c0b100000c80643f000420800ed1484fcc803c0803565010acc802208003fb007b9080ba080183b00486c83f2029b5800485a8ca800de0805b97007a8c839601d020001e0801583018f1c8042,
  0xab3b400260800b03a867b8804e080e61b000d4c802204ee88051e082d48b00070c8078080074f0b0e4c804c080013d015a44802a3add60004a08043b50053bc804208017b3001838803c0445700040036210001e08009890272ac8018073f5c006e0813bd1002b18804c0b2d70000608010bb082adc8036588558004e08002bd3e52fc8060080245f002e8c817c0a6c54018633a46800780804879001c18802a0969cbd000014805e8d997800ba080070903447c82c62bd2e8000408021d70455d08080081d70b000c5080a808008cb0033408070174ae000063763a4000208031ed000b90805803bfa0012607abec0024080139d0b90f4801a08000f10edae8801cb7702000aa0800409008114805a0810a4100021880100803fbf041778808483b17002e8055620009205a53c003a3be3f8006e01ac2c005a08000ef01211880240efb300024,
  0x80dbeb0003f080020805e69002c74801e0808189005d70808a08032f9002b7c800a16d7780066080b7c1007b84807208070570178988030087be8003008006d900f7f8805416da90000808001a507e520802e08019791824e4803c0806d0f01313480720d6b48000808007270546c880580801ddb003888804208006a102427c805602f738015c080da050001c081aa080028d00c8e4805a028af801e4117ff002de6ed34c0094080f8270039e4806e3cb450003408005d10159d8802a16d6dc003c08001850800679013465001e0800e1d040bc08024080010d10786880120800137080048100b88d003608c4f510000188042081ff6f000a5c805a02a0f0000e01a23c000a3d7100000c0e29f8004e081bc370008c4808c0817f83001114802408005db021c348048080a6bb00024480be08005fb02ca6082c04912a00004097b180014162730003c080002b08002cf0eceb900c0124fa80016359c1c00b4,
  0x80170910e024808a45eca000081b69b000100ee1d00012080606500992480020898880006080016100fadc808e15b5e0006008002ab080030500ada1000e04f1a4004608001074d4048809c080003d080005912ab01011004d12003be08003ad047e5c832015202c0016080bafd00043881100815dff000368803a021534000c08000c5cfdc14801e08047e1001650800208011f500289c801e08086e9000f1080220b9ed400565ec0a00090080944f00034080880564900030080035b0092108002085e4c003005ddb4001e0a9730001c720fd8003608003c72761748036ba8160000685a25c004e175e78005c092a92d000040805a081b9b90001e4813e0802717005b30800c080a76f0005d88094d0a01005d218d2f4021a0806085006798805a080016f00f4ec804a0b07b0001208055670014848010081512700087c8006080214900792080060800d3d00567c8012,
  0x807aa501560080360802b6f0005c48002080374f022af08022240bac009061a94c00020804409002578804c13c590018036b790001e0384e400447720e4004203b1b8001e158fd4000a0836eb30002888042080010d08f51480140821c4f0003c4800608024fb005140807008041150011a080260801cb70dd504800c08078d90028e48010080317f011e7480d808017d5003b7c801a4e56d8001e0850f590000648046080003b3a20f080541b7698004435090007260800ed500119c81ce0800125011f38800417c490000e0803109050c5c801c0526d40018080169700564c80260807a27001e40807008026650029a08042062124001404ca540004089cdfd000024806c080d44b0009fc803c08024d700237c801208007bb019fc88032080079f024e1480720cd39000405e7af0005410e738002408002570800989006a81006008004a91c0740805481e9e8004808002930513d8802a,
  0x8001eb080026501d601000c0e3c18006a03237c00de338f88004e8bde14000e081ebe10009e0801c0806cb30027d8808c0bf270001c080127910a62880560800ce30044bc800a24b838007e0817b93002ae48098099ecc017e1c2f90002c4eeb280042164834000a08002ef01ca40801e19758c0018080c64f00015c807e04ffc801fa03c35c02625cefe0030c0800bfb0084a880480f01f800500802cb7000f888010080283100100880022d1b94008a08002d76d6ae080480801163005c308076080026b045a8c80d40807939000f64803608031db0019908058227be0002016dae000a8080003d04c030804c01e468001e0809949003dbc8072137c28005a1d08140032136300006c3bd968001278c3d400041a8e9c011470008c010ab288c0046e0800d790404e480720800a6700d00080dc08025070082388024,
  0x8418cd0002cc805a441700001e43ec04004606c018001e095e74002008083cb002164801c080063d04d7848008080102b00f6f48036080202904e2a88024081400b00064080121fe52c000c76e65c000c080d74d00022c83900801da50007b480b40800c2500e44c8022080269b004fe0810e085cc170002ac8254080c4cf001244831c08005c90146048020046004001010fa4c000208013450062c0801c7ee35800780c5538003ca8d2600006088aa9900002480122820f000140606e8001212587c00340810aff00192c80320801a890ee8888046405c240048093f0c00f00801bbf00806480300804ab100042c807a032018013c0813ad70013b08198020e200032081930300020c8010122634000e080ae59000740800c3f9b48004013ffc80194080e98300010080c0066f8002580800bb70c62f08138083da000280250b00008,
  0x800b57005dd8801208043eb00353480540853c0b00020480245a7ecc00840d7bd40002621a18004e080025100edac801e08019ed03ce80804e0803631027254813804601c009c0b754406c6d3745000821d670c00d8073cd400480671c4003002b07400480fdd7c003201bf58002208280f900006c8014024f4c004e08009ef078b50800607c184002e08003d1730d88803608002a121077480206229c4000a0806be1005f2880140800959036740800408004fd0762d880141758d00010080170f00b6d080320806689004394805402377c014a41bb1000b4081b6a300033883d00dcde8021208566570000648036d46a38004208002c503ebfc802805544c0210080006d058d1c80d4082588b0010cc80940805e8500e6f4802acc7fe0001452352800340868e1f0001b0803c8b0cc800020c7a895000004801c0800101017bd48014,
  0x802755005f408014066fe8002a049d54001c0802f810050ac8056048a6000880800337006f90802a08338b90002f4803e64a30000be04203c005409ae54002c08051e30006c4804e100004727495880f40800125876c0080ec08006df012cc881fc5bab50002a283b9c0032080107300efd880ca0800eb163633c800c080009701ef84800e138f70009c3ad0d800100806c7d016b4880841ce8d0002a08093e500144c80441ecfd4001c08006ad00a17c80082c7b840024de127c00780800c91009c7480dc2ebda401280a03ac001e456190001608002650557f4802607aa08001c08000ad080030108820100b60977d40414080227502f03c816e0800e35015d10801c14fb08001808081590139f880660800065047454803201b2a800060845ecb00010480e808034370006e480120641b800300800ce5064a58806603a8cc00020800ddb36d3b88028,
  0x1a44700018da0920000c06c86800229fb094002602396800100806ff70012a8800c08004c7004ec0800e0800c9d004d8c808808006850ac404800e08005bf246c98800602be4400160be2c00012080309500083480aa033ba8000c08067ab00ff10809c03d3a800542a22f0001c0234d8005433bb5000da56d24403f401bd44006e080d2a3004bb8805a080033b0077cc800608005d5944288802208000ef08001eb018e1d04c40809a7f0045148022081e2410001c8803e01e424005808031db00d044805408027c1005f94806008024cd01883480240807a9f01650c80063708c0000815c290002a08006fb77bd0c801e08005ab142ee0801c0806e95006708801ea5bd3c0042080007fc808c88030024d68004e0865da300003c802a03cdf8001e3ed6fc003e083d4b1000260806c080329f03afb88192080035500b76480f6080008308000e91237490054080044f022c3081a8,
  0x28414001608008ad927048800c080035520a87080780825417000180800c085f06f000228800e1fddd4003418485400ae01ac2800240802c93025bc08044044ed8007004c51802940801c09007cb0810808002cf0424e0808a08005150493ec82a804ef8c000c0805fd50016ac8024081005d000adc805a05183800180612b8001008013810016f8813801a718022e08005cf3ff0fc800e0800acf5b7dd0805e04a01c001e058e18003e71490400040800a57002394802608116db0001e8806028ec88001e02b18400363002c000163267b4009c080002508000951f16ad03d209343800d2080036d009924800e08011c3002e58800c100001f254060801008042d300dd40801ed20b7c008c08000f1080013339ae2d00840803e8700046c803008092bf001c0c801e1aa388001281b24c007e0807a69000a1881c608128dd0001ec82fccac954000c6d5a0c001e,
  0x8064210002b8803c0800a99287e20803c10fea80050080009d080878809012f3c800420800c83001da48012080007105a08080be9a7c7c00ba080f3190001b0820008007e100e6f0806c0802f270005d88042093f1c500002c800a0808bd50019208006080075101296c81a40800dbd00c06c805a020b98031a06e3440042080013302ed60801608001df00d2e48050086d30100004c8046029448002a73352400080800259080026b02497d00100219fc00020801a2300208080d208084250006f4809608001cd01b35080c00800455022550806684e8b4000402a00c001e1000011ad4660c09676bda4000208071db000cd0804e087e5d500005c804ca4ab7c00cc08000c5c1551c810a02285001de0800ef9043b2480d4081ea4500040480ba295ce800e44a6ed0016e040eec0132073af0001c080d355000ee880240803f9101c5f0804408012b50056a88024037a600066080085908f8548030,
  0x811221002b64800a080018d23ffb8807a080a0b50008fc8072020f20005a08026150409dc801808127070001dc807026e83c00141a377c00280ea024006c080092f01245c80e6081fb0b000880803c62e25805a408a2e4b0000c0800c16eb280056080307906c944800408001b1200de4800e08015c104a8888034080e819002850801e3249fc003e09848800e80cf018006245e3e401b0be9384002208001fd00ee80805a08040df00192c8002080011b022b28805205124c004208056e70004e080320b90e400721cbd18000a08018d101a0ac806608070ab014fe8801e05febc001a0ddc48001e023474007008006a104e9fc80260a56e003ba0809cd70010c4806a029b08005a0f3624000cc5c9f4000c3a784400784e567c0042585c00006e08001df0185ec80ee0800c61001308824830f1b800423c5e64002e,
  0x11cb38001a884b7c001e08000650587c8819c92b8c0001402286800240806053000a90808408049e70258288012128264001608006a1016c3880bc02e1000084d657180462080f6050033bc80ca080035f00756081f441a47800045025f000141c8178001e0802ea3000754802205f388003008005d100598880446ec0600004080065b01009880060801a23000c3c80680809887000274808208009f7068bf88050057b380010306be8006e0805f77007a8480ac13598400a2877e00002408005f31fe1988014434cb0000601cc340024094db7b000014804e187b2000160800097080023b0b47bd0014b0476c0048147d1c0190080312100063c840808002234d42048038223db4003408afe4000808001151e52e4808a0802f45006bb0827001fed00066aa60d4005e93517800360811be100042c8006080249b03c5708032,
  0x56d964006c8ac7c4013c192cfc03c208852f100014083ea080a6f70005248012086b6e7000028800a776d0c004848357c001a08037ab07be508028245ca0002c4f0d38000c02249000e23f3c0c002a055308000c08043e1000480800e080b659000164800408000c56a28c4801a08002ef1653b8802808011050028f880b08affb8001807bad8002a08486f5000064807cdd20740012038d48001e01d0ac0024b04d44003601afe80024080184914dba0801808020fb03e9d0806208054110021d480940602c4007208022b70bcee0801a080067f013d5c8016080031309dbc0801e08059ff01721480cc0803e0f000a2c801802dccc000e08093dd00086081f008239c50000c08264080078d00412882fc080025103f880801c089deaf000018800601c1f400560b71f000600806caf0046f080225210c4004e080790100fb70806608002f51968b4801e,
  0x40a7000b0080059f6a11108018083802f00038080180804bf1005830804608bcfb90000848008078064006408d000300003c80de086812f000210802606557c000a3d7610002a09939bd00000c80560801f4900197080240800fd100b968801c0800377080043f00cf9100120801a510d6524800809dab400240804045000464804e0801af3002c7880b208033b9000564801208051cb0251d0805c0802bf3002f088054082d4c300007082561a682c06900800463005bd4800608000c12d14b8803c08107fb0003008050088d1a50000208060115fa0002e0d1394000811552c002a7bbba000d2082983f000154800c01caa4003a02eb30000eb45aec0004d38a5c000e13e4900042059ce400100fa2cc005a032868000801e1e8001c08003ad131910805a24e2bc009608006550b2c50808c024338009608010c1081e0c80460805293013560803e08190670004348048,
  0x800b0300801c801e4b406800060808f1d00783c800e0800493020d40807c7f2918000c08002ddad36d0801201fefc00780801ebb1586ac8038a39b040010476cc400621baa7800ae0800d8b03103c804e0f983000640805bf300bdd880a809d574b000018814a08002f900c414808608066b50014a881720803c650416948062080028d0262f0858e0801723000b9c811e0814347001a288006081958500009c8012081a005000768804e0800265ae4f5c801205527800560811a4d000b1480120cf0b800845f26d0001808003139233e0802402e2c8006030e0f800a20d54dc0052080010108001eb039451002608205bd0000f4800a08008c3002a90803c6cc9a800121f9f14003c08005a7966144802629a430004c080008919a058813e08000610800305042a45000809ba3e7000014801c020a3c00d20802a6b003e70819e0772bc0056080080500528881f807466804540817527000ff08030,
  0x58d54001cba528c001e0800b1b0061508042080132d000e9480240802735000dd4803208001191d83a08018083a2a70002908088023be00026080429d005cfc80340803161000564805a08007e103a368800e08066eb0005d48010080026b0e2a0482060800c0b0025f081f0039a5000740b3c680016082643d00060c803c08051f700aee485a808000d302374480520816e7300123080064d4da4000e026258001c080b9dd000e10808c0e2fb80018082425f00006880180800623007598806a080009d54a73480060800281027b28800c080011b080013d017f41001a0752fc00600916e4000a08048ef016488804e0803d330051b48002080094f0800a6f0018090096a7fc4400105bdb1400440a8c7c01260db2a80016080102500794480c207ef28009a06855c069895a7cc009408312eb00057c8036410df0001a7caa1c00480bf75c004e5efcf0009c0804f25001688800a,
  0x8005156fd470832c8203d80322081484f000d74802c0baa1c00460800059067410801a0808447006a34804ccc9ffc001808007570ad66480c60800f47013ab880980474f800ee798cfc006c08011ab1c60ec80cc0801f4b001d1c80428660280020b1af480024080102502d56080420832f9f0000d48024088ddb10001048034080246b000ccc804404075400720ac0c0000a085646d0002348050080059501402c8006080007106dd80802a0800f0d00252481a4da5c7c03c0088d03500002c80940816e070001a4808a35a108000603a68c000e0c2200001820eab000520800eed009bc481d608004ff02458080406429000020080004f04a240804e740e7c001e080346d06a3e880dc0d29f0007e6149f4001408003f100e6d4802e08000e50285f080440f608800420800ad9002a8c806408052c7000b94801a069c08000a0802629001284804e13d9e8007a,
  0x8011ab009670809c08001f708002230186c9001603471c011403a7c4001e080013900c408805a080082700abfc802a01fc200026080234500d10c856a08109c90029c080a6759a2c00140800611029234801e910eb0000c143f78001008002770169f880720805683000f6c800616f908000650a66c000608004073725d080080804fdb00f2c080240801349275578801c0809319001140812e03059c004c08004cd06c87c804e0801a17196f5080183c15000048037cb002a2080007130d0dc80060805ad30018e080400800b2d0384608036051e4c00b601bdb801020f56b4018408000291f449c804a080448300b70881b47dc1c0013e0801bd1000cb4808c80ee9400100800e1d0aa724805404c524003817704400400806845000bc480564cf078005459852000180802033000a7080e20e451c00240801b3700c05480180800c5b03cd44806e16bd280034,
  0xb11bf1000008806408003fd00f0308074dde47800060808dd3003df480040800137041e448026037be8006a06af44001e085aeb90001c8801a39eb24005408789f5000074802a040c1800b8d907b800f6080004908000c108f0ad00720800bc3b1ee0880560806d7b001edc8112101bc8018e0816f51000164802a335d58007208002e3ae21ac802815b07c001a08023ef0027e080180802d710038f080ae03673c003a1ab26000183855300032067c240040c4c1ac00140cb60c02160212d8022e021214007808022e10035fc80221250b8001208001df00fef4c01e0832f1b000138806008003e5153bb880200801a7d068308800a080038f0111fc8002141b50004608016e500c2f4806608001cf08003cb018e8901322da53c003208047050003708076080035b11b83c803608133d3000918804e08005c90286a4803c08000431ea08c80bc0801e4900492480f608023d50e3f008168,
  0x802add051948802008a90e50000c88018245348009c08029ed08a020801e080032b080052900f60500163ae49800620805d0b00026c803006916400ae0438f8001240c4b4006c08018710311d4804008206ff00018c803008051e30058d4802a08250b10000d8802408008691f6500800c080cd67001f68801e384b0403c80874b730001c480460664500528081b5ef0000c08018160890003e3c6c04003a08329990002a0800c0801f7b00460880060800a6358113c800c080022d043a64800803613c0034033804002008005d1030bb4801c0beee400840800257174c0c801808a48bb0000e4803e0cd3c0001e04228400365c1878000a4fe45c008c080026900f394803a1583280038036de8002a01b92c002a08003b3027ee0812a0800a9f00ce7c805a08533bf0002588002098bc4008208017f300f9f083e0053ad000640819db9000108813e08654590000fc801a,
  0x80002f08000a70f5bd1007c080079f033b288002080457f001324804628000038ab8f8800c1043d00056080296f002ac4806408455b30001d4806006833400621767580010116538016808412b50002e880d2466d94008609f42800ee08007c9004e0c8188075fd40096080014b08001d3075281001e3ab6f4002a6b5c9000420800565013a7480544ace24001812027400160800c7354da58808a0d3c44009c08036590015b4800608008e901c2f08030ab00f00018080005905598080080543d0028e01c154038e08000f11f9ab88276080264b01c974804e13fcb0007e08008410039b480c8080ba5500016c8022059760006008042890004e0801e2c931c00680871185000044802a080006d080008b04e941007e0258dc003a0264f00020080007f0800829020d51000acc5a9c00c801bae40018077a640004108dec001859ca2400060277980078,
  0xc2d1e8003407989000740824f29000188805a57ea4c00840801d5301ce94801e0800d6900299080de080fd6d00025c80ac040b0c009c08003fd7862ac8014477cdc02700c6dc47000004826a08020630294f8801c0802135004a10803608034f1080e74802619b90800100b73a8000c080146b0041a0805a08278a500029480cc0661bc0030080fed7003dec80260957aad000028801c080cf89000510800e136b1c00f0080390101e6948160080184d00152480961816f8000e1a621c0040100002bbca57c804e0802dc504b87080260d6ab401c203554000643926b8002c0807c8b013ea08214091b0870000188402080701f00288c800e01d2a8000408000e3080010763f87100029b404c0018080181d2510bc8046080c3010021f0801a080088301a3ec8004080059503fd74800e0800b150266088046043dc4009608005650303008054080008319f998808c230e4000dc04f818005c,
  0x80c4d3000600825a98dd34019008019db02b6ec80020800a97002a9880169bf004000e080005915eb60800408001f3031b488062044b4c00782679ec00540728ec001c8f5644002a0800fd901bed0800e080883d00103c8010080509f003a14808c2c0c74004c081234100210c818008003ad006354804403b444010c08002cf1218e48386080151f06491880600801db30074388028080032904f878801a03fa54002e08000e50453a8806c0800d030109e081080800fa1008190827e0800b8d002c24801e08ee289000028804608008050032648026049040000c0800581044048800c1f4510002a04b4340022083712d000048802a08002e30080348192080ac4f00498080d40800443004048834608000df6135fc806c08052b1001734806c080008308001c90ed1ed004ab109980012080061728bb448004d0914c0054080044500a734800e08001610135e88048081ecdd000cb8805e188b8c013208086410019988038,
  0x8001af0800313009a81003c703368006617396400e6560090013808000d3137f0080d8130cf0001608002ef0800355010b6d00480800949271a9480440801933001cfc805e09825000061a8e84002c038d6400240840ba300026c806406c96c00023e6e7802ee0800449212aec801007f6bc0054584a54008409a4c40014080193100af84801c0805fd50013bc811a0800d3f88513880cc076800006e0320cc0016be5ca8014a01e30c005a100001f093d5081b0079f5001ca0802f7d00bb1c801803af1c000a0800f59004c98800e01a2640022d86bb800921e3904007008679ed00003c800e02d80800e20b3e5c004a08dfa0001c03dcc800260803af3003c1480781df9840036080007f834f40800a08aab370000548452571a4800ae0e3b940004087c2cd000024807206f9c000060802a1d0026dc805a,
  0x827bdb0002f0800a0800679099d44803c080263b02352c801e08003df0a25b88024080019900a2c080380800511017d1080a008012b937e5d080300e373000320817fdd000454809407254c005a0825c7b0000f082884adba002fa080327708b3bc80481ab88400020800c830035a88054100022d0d003080600801eef007e108184080032b0b5d28803008010af14b158803209649c000c0802e9700304c8010080139f00e6ac802a080023b7836d8802c080125300e2c0801008042c50097e08032080d5c700017c822e290d2000f00f8c8000404d5e00000c0808f650033a8803808028df0024b88064080061700d2f0807a1c13fc03360474b001f208924d300002c8016846b40005401c2d8000608016c307ad9c801808020ef0007ec80b608000c7019a50807c080673100049880d2d7adec000608066eb000258806e1ccbf40016081a12300024080060807669010164800208d5c61000050802a11503c002e,
  0x8001613ed9f0802c7926b80024080415900121080f40800359008f5887ac49ed90002e0801279005e1480060800067080012513db6900180801b3b007368800e32e6f400120800233010b5880463b9f340054038c4c005608005b30079188030d262d8003484099000200810cff004450805a0ff3dc005808004eb10f194800c020e44000c08071f5000d8c803602fa90000e463e04002a0a0120002808001af014df080240802923087d988030779e68000208010930283ac80ac08075070002648024080ffa7000144823c080058f1b77a4839c0800de74ea3c482a608008bf1f6768804608175f9002c34809608401fb0000908012080107904b7448032080011508001a3105659005e0800c7701017c80060803ae104470080020815f9b000d3c80ca0c04c80006081d3cf00038480080354d4000c03fb740192080006102d170809c0af3a2500000880703386280078080008b080017543ab99003c366c300020,
  0x39210007208123df001b0c811cc3406c0234081631f00023c806008007730086fc804805f35c00e80800c0708d1d4801a3c1718002e08009a300573c826c08029e300245c8102be61c0006008005fb02ea8080f4080036d6d43888008083f55d0002a8800a767f64000e08001a30092d8804653e0740030070d1c003c317d0c00480802921023e2c80080801c13000c3480764cbbe8000c08005151d62b080600800139015e70803e08058f100b9148058123ec404f236108000b05839a0009408009430b5668810a080095500b35c801c0803119003744804459da6c0028081948f000ec481860836de7000258801e099b4c00022560a8000c08127b7001ab0801e146044014e0803037001c3880360800313017f4c8060093766f00000c80020800bcb00aa78800c022db0001e08118270023cc80640800c11270b048092080b8b7000568801808321b5000058801c0800e3b0bf0408108,
  0x801cc9055b608042100006b1a8a34801208020e305ff8882b208002830ea6e4829a0800685032b2080601118a0006e08001c100e624800408001bb1bb9ac801810000a353bc748008a9301c007c12ebbc002608067810021588012d7215c00461e1c98003608024c501e69c80123c6438000276d8dc00060671d800c60921fa500001c8060095046100002c83d20800d55005c3880880815b410000d8800e080034708003d100650d00420836275000338809008230b1000ad8804e080151f007f6c80d20821517000578800c07c85002a6100003d8e9004801e080017b08001f702a329000408003a11e5e8080300805323000420804807f59000ae0802f090014f480680c90ef50000048010081f98b0001ec8024080025f00b40c803608077f3000330804208286930001748006080002b080003dbaea010054080c9110003d88012080139d01ead480200801639010b5c801c089afc0062d8d588007cab750000728b083c0042080006506bf288024,
  0x9489c001212ea180024d1b2000014149eb80010102b58000808047ed008378804c0815ce500075080a204a22c005408122c900024c8038081cc3300166c808a0e3060004008025cf0ece20800c08007ed04db3880060801843001a04802c08008ef048374808a25ab10004808000b506bf00816e073a140486080ff4d005ae882e02ab5f8004e08035bf04065c800c044c4c007208000c506dd40801aa5e8c4005e080475d00a47080248b6e18000608ae89f0000b4800e0802b6906c320801c0801181007098802a5790b40018687ef400ec021e9c001804033400a008009ef0018b4807446f36c0096080201d00fa8880122977fc0016080fbc3000b2880380a3fe80012338c5c00100804eb502265c801409eb840022b9326800560800a850aa29c80180841f1100004c8004080074b00561c808c8601c402d005a8a4002e,
  0x28fac4004408027c501479480180804c990003948042137d100034083f3d90002b8808c4951d00120080224b0063108216081bbd500091c829a02e27000301330900384082c9410004488010080024b2ee858804e0713ac00121ecfa8002c7eddb0003a082a8450000e4806c080e557000ce4805c08245b10000a4802e080b213000150802a080029300f7bc800c0801d7b0b5704801e1d3f280044080040f004240804008002f5005f4080180864673000030806602db7c000e097598006a080161501a25c802a28c500001a081b67d001ad4805a0800f4302edf880285761c8006043c9380030080085307d7488060640ea8000654a6ec002609d99e1000010801c01d62801caa1e7cc00ba08003df00b0f081d4b7c5480148085c1a9000258801808000c708004fd03b1a900187b1a58001e05e76400681aeb8c004806b25404c0080263505c2748018,
  0x8016af013a64800e080a207007138800a0800a31003d8c803802602c0028080011932dd74802408008e901b774804e080160702fbb0806608023630963fc80a40803191000f94805e91ee40023a080006b06bd0c8072080548f00e118800c034590001a0800f170cef2c801c082f36300060c80cedc5ff800f640a61401b608024c5046a3080f6080026500f31480a6083664f000078800e02ce2400060d6b50002808004b1256d40806608030a900159c806c0800c61001be48062080093500a7c88046c7c7dc00020852c930002a88040491d1800264a48e401d208005db018e2883420800e57002ebc82600b04140172680790016206eb14004e08015411eced0801a082c143000b1480061f88900006292fac0016080178d003078806210e17c00400801a211b6b1c8014069824001004c89c00180801d950046ec802c35eb4c00180803c0100628c80480822b8900007c801c,
  0xad3eb0018608010c1004a34805c09b4a390000148012080b70d000838803408004fd027420800e080115900534480125f0f2000100b6f40005c080075500386880407514e80074080658d016c60807808029e9047b308004114df8000e0833fbb0002a4801008006fb532aac801e0203700044080040f880a4880885fa2b8003808015910018b8808279563c000e09cb361000008801801e8080114128650004c0800c9100952880c6c30edc006241dfe802100804e91000a4882fa0800599004894805208045490328b0808c7f982800525c247c0078,
]

theorem S0 : RSFrame.seg 52999590000000 52999590997756 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010510004104414014510504504504114554541555415555555155555555145515545555555555154555515555155551555555551555155145555555145554555555555555555555555515154555555555555555555555155555555555555155515555555555555555555555545555555555555555555555555555555555555155555545555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555155555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999589991808 0x0 D0 7627 = true := by decide +kernel

theorem F : RSFrame.finOK 52999590000000 52999591000000 52999590997756 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010510004104414014510504504504114554541555415555555155555555145515545555555555154555515555155551555555551555155145555555145554555555555555555555555515154555555555555555555555155555555555555155515555555555555555555555545555555555555555555555555555555555555155555545555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555155555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999590 * 1000000 ≤ n → n < 52999591 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999590000000 52999589991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999590 <= b) (hhi : b < 52999591) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999590 52999591 RSData.cov b hb hlo hhi
