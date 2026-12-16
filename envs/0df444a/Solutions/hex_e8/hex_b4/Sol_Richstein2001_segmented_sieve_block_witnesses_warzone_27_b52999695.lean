-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_27_b52999695
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:38:55.332627+00:00
-- url     : https://prove2.me/submissions/ee20ce5b-1d6e-44bf-9c6a-6b61dbbc7dfb

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999695. Every even n in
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
  0x240f0005a080174100939c800808040a3000d848082080061f00b478804a061154001008063430007448018080032b2ecdc4803801ed84003408006530e163c802a080033b00cf488014075fb0000a36f6fc006208000a701e09880300802abb01529880180579e800f008004495d83188024082522f0000a0804e0800ad90026a4802e08003a900be98809c0800b89182e50800267765c077e13a970017c08000ef08002ef0545d9001e24e35c000c1bcae400de0804aef000658802808012530d0578803609e705b00000c80180801ac9001dac8008080db3b00215c800c17edd40010022e2400064f7118003294becc001c108c6c000610000133d1a00800608009230018cc802c0801efd00186480280800bb70056c4800c080285106f144801816374c005a022d700038080c0d9000fa0800c0a1883900000880a208157d30000d4800a0686d0012208097a5005ffc805e08018d700363095fc,
  0x800b930899f880461114d4000c0810fa300033c8026080b88500995880280800821046518801e6ce484001202776800360800ab506ab0c80360800043080015134a221007a08079c900076c805e0817ba3000990801408026ef051028802208e54dd000024800c080eb6f0014dc8002080011b00fb48801c08001eb043e90802c0800f7f418a08834cc60f0000020800d8d07376c87324d49f8000a0804e7900d344800c08033790010148006080006d031ce0800c846dc800568d158c002208004cd01c1b880b483b05000022561d40006080275f00ece08028083d9b50000f0800208043f9007694800c08000c1080015d03e3d5006008001bb008714801c0800959018774800e53e16000420802cb700f284802a02fa08001c76d2b0002a5aaf14003c0bb22400bc14947400ae1ad17003160801e6d00bb8c83ea080033d17661081fa1d877400640801d8700ec0480800800abd89c23c801e1922980004,
  0x80002b05fc6081f6308f3400562d24b8003008016ed0315c88052080071307e234804a579e30007c02674800a2080049d00e6dc807801af7c003026472c0108bb365c003e08011c50021288004022890005a0800a3d0659ac80780d860c0002100008302181880780393c80564080a1ed001bd0809a0801db7001bb48044068a5c0010100002930bebc800c0636b400180b184c001a08000df0377a880641eb6d00072080005303ae0c800e08001f7009df0800a5af6fc0054325f7400125997f0003609210c0062c811c0001c045b28002a0793d4004e080092302aeb880f808001336405b8809c0800727115db0803a0803c97005bbc804e2a66600018080ce7b000630800e8dd774005a08002950b846081000800f4f004da085b4080637f019f5880220809947003aec80b00fb87c009001c834004808020fb008df48066,
  0x885b4d00004c804c080941300ea3c8002083448300055080d20800277041b7c808a069c680010080163900ff18801803f0a8007ad6676c000a2c7180005408012b5133668820c080d2a30077c082861ae65c00fe30f78800660808c99001f5480120803ee1000f088022080062f012774800808094450014b480120800713005ef080100807b770113d0808008000f108006ad0101510010080bc77008190801499a3a80048159b1800300872b1b0001a880040801025084630802408015bb00934880500802011052b388064872dc00038a06730007808023090189e0801c080187707c878809c08006df0cf450800c08167f90001688014081b569001310800a084560100003c803c02592c001e13c3380032080041903c62c803c95de54008a08005ad0e1ae8849c080374500144080b0c87e200006080059f3ab8bc801609eaa80002080144503babc8004080014b080019903603d008610c3d0001c15c5e8005c,
  0x80023900cde0800c080051b341958805c0801583004250805a08006c5019fc48016093570006c08007db1a5308802608000430a3a0c80227703880044081c6210007008034810e880026a1517401181b2064006c080096b00a7948012080067f00c6608086089680f00001c808e854658003c080009d05f58080bc0800dc70019e881ec08002ef00cef08348081eea70000e08004080a5dd000198806e0b333c0042104fd8006a08002bd2016248174655f1401ca1c1498001208002e3007b44800462a1bc00260800137030890805a1ba724000a0dd568000e080103901ffe48028080035f0b226c80060890caf0000f080540802573000f488078080107901255880ae0407ac001404454c00060800293056408800a4d517c003c08007b50c4014804e1b162000b0080028708004a3014f810034264af80020534638006a0801f9902de048090a123bc00c6819d680296,
  0x80135711752c8018080206901bdc4803a0800641ad601080020814ce7000914801c0459fc00480800059040674800c08002395ac18c8006696540000c584a78000608003a109f30c80480800107294b04803c0693fc000c0801b650075cc8012aee778001e08024dd004bb4804e0802051001500800c0801fd300a66880142a56c000a0080050953fe80801808493e700045080540834825000108803e080048b35fd7c801e3240b000700807b35000930805a080181d00267c82606cf82c037859d9d40016080009505b680800c20ee48006c0a9bf0001217448c001e0332d0002417aa08004a09742c000402037c007e0802c0900ed90800c08009851be298800c08000433d8960801e0800e3b0065348044a47194001608036070009f0800608005bf004e548006080006d021f7880b008002c5007a08804608004cd01dc048066c47ee0001e12be140012546f000030,
  0xaffbcc001e080068501a0408012080021d08002f900b4fd0018040c140032080139f148988800a096c93f00000c822408039dd00123480d00216fc02401175dc009c080f2330010a4804a091066f0000408018080030503ac708004080107b3f205880020b80340030c7c7ec001c3de5dc00500f18c401ae040bf001d02eaf50001008001c15e00b0806608c90370000248042080092f01872081f4080195100c65880660800abd557b3480d6348600008008009eb016100801c0802f410008e8802adbcf3c006e080044501bde88006081890d0005d4803c08009f711cfbc8096081ff0d000278809c080496d003b30826a2ba02c003a08002933afea880541c464000546c2268003c0800e210029a08054041c88008a08002a10ca29c803615a4880036073a4c00c20a0576b000008853a0827bab0000dc80360a5ea8003009deb430000088088080004f080015d9ac939002402e2f0000e,
  0x820e4001608009055015408050080922f000320804608002411867bc800e084a36f00006880120905cef00001c80340800151080036d00e3c500800210f4001008007373ba3fc806e0850d0002a02fc74001202bc4800102a8f8800308f6838002008003732868e88018a7af68000a26d264001a1358c0003608b610d00004c8114330704000687d660005a4e6a9c05941aca2c0022080009702e380806e3dad44006c0800a21da05fc812608046df026a8081620350a40066030a70000a0b14a4001e0802197002b20805408072b3003018807e080003d04b30c802a0805da90020b8800c046a10000e08002f50a93248022080007f0ff630803008001cd080062b0086110012031a3400660800dc9001c2080200335600010031080006819b730002807686000c60d23fc00300805261028464805aac11c0001e08da9510000248084,
  0x299f2c000608036050262f080480802b2700ab20802e080133702517c813808012b5000ec4836603f6d800c00800a5700f6a88014077ae0006a080183500690c80ae0800713080076100351100260e1d34000c080617901d8c480600800d2b38b534801e02d430003c0a391a1000008804608001af025ee4800e02d1d0001008047390368108050080001709f1d0834e0bfd7c0078026d5c00aebc66f8000657007c003a080112d044358808a0800025112bb4802a08005d508d2a08008252d30001208022b70008ec8006038f2000100819eeb0003c0822408002e30682d881e40e27d002787f51400040102b4000180801069019dd080660a63d4001815e82c000681b148003608676c000606ee500024079d88004808028c1002fb8811a0531e4003608ce7a1000048800c080010d068880812c0801b47000e88805008824d700002880280800de70017e88026,
  0x84de790001b88018082e04b0006f88004081ede10006f080843bbfc8001801f5d80056080062b003854800c05e94c00640800017080037312c75d0002082a2c5000148807835361801aa5f4a24006421e5bc00082a30bc00520e63e800261af1a40088080017f058f4480604273a400360802ae3000c00800e0e087c00645806a4001a080020b01aca8814a0803121003e0c8024166a5c00040802f5101ceb4803008000830c68c48030080da7d00378c802008038b700389c8046047e3802ee0b5f7402a0080064d02dabc80aa0329180330789448000a1f70ac0020d96b9400ac080467f00a47c802c15aaec004809f95c000a080049d42bd00805038306000341a3958001e72c63c006c080249b00120c800e0806e7b000ab8801c0805a7f001e30806008000a708002810c36f1000e04cd84008401ec7c00420633080036,
  0x21130001ce080099b00ea5c83de055018003a01a22c0014080320907363c801e0800a9f25c5708012025814006608068450080608030083799f000280804078f3000030080003b786a20804841f0100054aec528000ca48170004e403efc000e0876f80016080012500c87c8036080496900060080140310e8000c0809a570017c0804008004ff02c04080300800d810047a0807814c1900030080254b014370808a0800bdd008f64800608019ed1122f08026080bc0300019c80d0c3549c002042a454007608002ef023c5880480811ff9000288803c3d4970003c080062b02d198808c14ffc0005208022db003c9c80d20800a9303a0088032092b9c003acb04600030080018502ea40810838d0900134466fe80064080009508c4008546030f9c000c62c7b400122e729800440800f31001bd08028080015b080052901c3e1002608034ff0005748066,
  0xff60000ec21f848001e080082902fe6c804e08115090001f080580800565c9afe0800c040ed800660822e83000084800608003d10af0508030080175d14883080f608c634001e340ed803001222680002080009d08633c80240800cbb007fe4801608001510bceb0807a0c8a04001c0a4304007404495c001008005fb009c6c80720807d1b00097882d0be5108025a1878c4001e08008e104e72880300800c8902b6e880100460f8000e0511b400242ede1c007208002cf008ec0801e0bfaf09000004800cdd9e4c0016080184300144080500221e0001608005bf00bf4c801a0800761039440803a0808a6d01452c805008111eb0013ac8016080008b028c808008081a0fb0003b0802a01ad74003a02c6b80002080e70500196480460bc59800122976cc00240f4cd4000608001bb019e608036081be9900036c80960807b8b000b28806e0800c2f003fdc8396,
  0x80055102b5c081c202fd3c035017acbc00d60926fcd0000308014082cb01000ba88024021c80008208003d1080094d0047dd000e0800eef233c60808a080230902a74c800408001cf0b5d0480260adfa27000008804e0694240036dc7ed0000a0895d1d000054800608011f5150450803608094b500548480380800425021d048036081833d000338800a026ab4001a0801369007e40804008077c5012540802c0c5ba80060451be800220809d3d00054c80920802dc5002b408414025228002a26d96400220ba480001a08c3d4000403539400420800107c2b8c0802ab38cbc010208fef8003223083400580a21b1900000c801e080048ba18b48825205f90401e21187b0003613a0e40004081dad700018c8006080309100bcd0802c080071f072028802addfc14015c400bac02ec57e34c01100800fd90f00c48016080063d032748800ed6c5440046,
  0x53c3200456d12edc018601e98800a802fb2800886b2008002608ded85000044801c08004c7224a84801e083dd9f000078801410a360004008c914500006080066dee1c0036033be8001a10447400f409a56c00a80800ad9010d94802a0800709025de8804e0800b5700f5c4801408042f1000454802e297528002c092cbc900001080460319a4001208c28000022ed5e40078080138b015afc80d00819841000654823408aa65f000054803009429a30000248014080055d0bafd4805a0b8c28002408003a100a60080f40560e8045227a0cc00de080235101d3a8802808041ef02adc8802a200000790d6bc800608004eb00844880920e4e14000408149a7000bdc806e08049e7004d00804207e2540006080246b01ecd0802a323884000a3d0db80032080100f07c964804c080c5db000d8c802c092024003a080016f02bd40801e70e1bc03a2,
  0x8003e50d4d8481860c25e0007892bef0002a0800737006b1c802a03ec5800560801b310640c480d22e9088002408018d10262d0802212c894002a0803c29007f08819815cac8020a9fdfbc00482d29640008080103f085444801e08001a300eb78803c295400005a041014012a530b98008c08010870bdc20801e084760f0000bc8010027f3c002408029bf082f148134035884025209081510000108190080016f01b510817c0351980012ceea8c000c04d03c008402bc840004080443f00270c800608465b50000c08024080025f08002ab00ade900ea080691700e25c806c0a87fbf00000c801a08001e7080023307f089009a186204009608000ef08002570d7749007e01d784005a0c21480164759140004014214000c2035bfc004e08014cb000fa0802808000c702751080a4087c6850000988042080d50b000794800a59f790003c049db8008c,
  0x803e090021e0806008009fd029920809c0c78c800f4080015d0800595020401000210859c004008191e100024c80a8080040f13c7f480ec07035400a0a0d10c001e06de7800780800a3d131088808c080067f01fcd0800408000d30170b8803216767400120802c57029a40809408004fd00cd08806608062dd000b7c836007bc0c008004c49c0006081551100068080700f1c200030080071302b2c0802a0f8fac006805626c008a4429e8004c08000ef3328b082540514e800640279000146080edf7001694803005c5dc00d2b289b0000605dcac0022080429d00bb20803e128edc001679627800201604f8005808169030002e8804805fce800e609c724006048e89c01ce08000d304db9081e02b11700052080a97f0034a4803209f0c8001c08004c1020cd080240803db50270188074039c20005a25d7140040,
  0x801945180b18805a1c1d1400540260a4001009084c010e1ff350000c6a55b80086c67ccc002eabeeb0001208011f5063c24801e08010bb00927080604a4db0002c080024b0c476880420819ba30002d4815c07da34010601b0f000420800355042b1c800809aa2c00ac06bbd4001e080006b41a61880a20800e2101d19c80120801df90032a080027b12c4002e0e154000240800833006fd88008080016101e508801008000bf2cb06880740811b31000160803a0800407080051b0095ad000c02f484001aac562001240804db1000dc8809c192a2000de080155f1b347485300853f5900003481241ef65400120816b7d0001f88036080b9990001d480020804c93012a288012080f7ff00241c8028087185700015c81f20964b0019a0801ddb07d21c8004444c0c004208017f3010d10800205c4ec002e1618b00032091b9a500001c8006080e71f000d408030,
  0x8328310000a4800a1cde080062080f17b00127c80ca040f5000ec499828002a0805d79003fa481682f494c027c080966500cebc800a080753d001968800c080d1c300069080de080c15b00147c8020029974005803ab54007acf4f70001e1d4d4c003a08003e5017b2080507800002ccd000c00c08011fb0208d8802e4f770c00141021c400ee1d122801ec9de9f0002c08a54930000388082080164f0072548300080149916497c828208786f500015080c20800101080017b010925003c08011a5007174801e08022a30058a8802a0bac34000a2638b000140800097050078805a01d54c003a08008e9ccc2a080ea0e76fc00c8080eedf00016c804c2a7eb4005a070050000208a99400346c83f4002058ba3c001e1bcab8000a08009ad581bec80380ca5bc003c0b561c00700800d2b01808481d6b34440043e069704001e,
  0x9dd70003208028bb02bb0480c408002871c812c8056080157f0045888070091338700004881700679a8001c01dbe00078bf57d0001eac11fc0072afb99000480800be100b1008050081e22900106080360801c8d04adc481aa08004bd06ac6080dc08d11170000488008203c68001e0ba994002e080230b0066c0802a0800905ceb1ac800c08b1d3d000054809e0852c803285dfac800e0080002f080006710a5790058080017508002570227b9000803f47800220a9644001e080010701a9b8805c0800059085e7081de080089f553efc815c1d1d5c00c214dce800460800f31066d5c80d852c2cc00e60801f9d00e83080121c04b4001e2f059000460809167006e4c802c0c3ffed000004809495af240008080e401004924802a08015671aa2c08004029e680038082996f00039880b8080daf5003198837e6ca59c0018080330706a4c4800808008530061e480485712440048,
  0x802d6502a3d48096d4757800c40801727000e1080c8080043f08cd20803a0872f2f0000cc811c08031c30011ec80e80801cb5000ccc804a74323000f60821e2900016480ae08017232126f884440800bcb0e68c0800a3b9b74001209055c500001880cc092a30007e08a23650000248002080004308002690a28f1002208f3cfd0000248090080743f000d1481a023f8b40096080059505f260805e080d8a10002c48060067b3c002401c41c001843b14400ce05ba90001606678c0092024ac0003c08002572eefb8800c0800a81017cf08016214f2c004e0facf8001201f974000c1312bc000c080015b02bbe4802a08009eb5fc04080600cf300004e080014b06d584807408007d30c3c7480ba08083a70021e881061ea37400067bbeb0001a02324c001c080585502486480260800397084878804e0815b330000ac802202e488001204dd3c00300e540400d2,
  0x80184311d854804c080015d08001af00bd0d0050db2eac007011484c0098bf4724007e05474800340800b990e4750801408005f3004538802a08091ed002d1c804624c37800b00844ea900003880962330540078420fd4000608106c90034c0800a09476a100000c80068710e0001e0800f5356c7b4809e111b480016080007f0233ac800cba7a0400300800a310157d4802c08596c5000034804661e9600054080668b01eeb8882e1be21400b608021b513bfd0802e0814a1d000bf4800e0800f470039388010080049d0d7d4880140a3250007008032e900117080068bd7b400380821445000b2480543f43ac00161e99c000141d3738000c080003b050800801c080f7cf0003488014080001f08001f70bf72100040801633002dd8801408014e704ced0802e080006b047bbc806e9d9a68000a6e984400140369d40016080027738f1f08050080e1e500673080241847f80042,
  0x805723011c64801a080051b005b18808e027ef4001a5128e8001e080147110870c802a0473d8008a01bd24002a0803bb701202080540a18aaf0000088018080277f01f8f8802408008410cf5008028080109121045080ec30fef800400804d1b01cb4881ca01ce1401f6080155f0470e881f408225890003108030026690000c21d598004c0802f7d052260805a08007790c61ec8032705b4800a008002a522bca8805408015cd2c1060801a22748c00ee2eb0f0006e0fd1b4002e037f68008a0809c490006e480b60816b3b000818818014b778000a240b640078080267b0007a48006021c480018082449f00013880060801acf00e19c801a0250a80046080b3cb005ab4803c0205bc006c080659300a83c804808013bb02baac800208034bb00c80880160c8b5c03485961240446382a600024378208001e593a04001e087b72b0000e08012,
  0x51f8f0000601ecc4002e2f18b800b617899c000a0809c1100f9788152080a0ab001acc825608001c13acd588066080079d276834821e2db8d001ec0573f8027008004a9161468805e080763f005bd480321444a8001e40703c002e042600000e0800f4300d654808e07f66800060801931029f7c800e08174890001a08010083b80000ca3bbe800120812cbf0001a4800c06c2f400020803517000ce880d808035e7010838802208001b72697548068082c0a70000ec807cdde584004e082757d0002d0804e0801cb709e07c80a2af965000fcbe636800600b1018078c080091d141ae080123bb46400563f9770000a08020c5001ca480080801079001d8c80ba080fceb0000f88004080004f080064905d6f1003808001a508003df022ac1003681e6bc006a08017ff2070008032c0859400660800b651841b0802207bdbc000e08032a7037790805408029690012088016,
  0x80b131002ac0808c08014cb007bc88018080f4630013e8804608002f5006174802a08005171c8b58802c0800685c92ec0809633a04c004c0800dc9002e2c844a0800a7b0a8fd88038087f2530000b880721e0e8c004c080013913b9b4801408007db00416c804209119000281000035d98780803e1dca5c00060800ce5015c58800408001b7080024100e2b1003008002f901a4f080f2121f840132044c18012408007370f0f00804403c238002231a61c00500800223080059501186d012409e06400180800649024f0c803c08003ad08003fb006bc5003c019fbc00504fbbd40006035680002408077a700a4d880161a6a2401160800e354584e08106040d04016a5c1400021c0800cfb0017c880d8080aae90002f8807623f994001e0802911002c70808c0800335005638805204248c00ea0535e000b4080da770002e8803c08008ad161b80800e14be7c00348785d4001871e374000e,
  0x80cd93007540c04c132228001a4e74cc001e08021fb00509880420746e4000a02d96000140800c5f092798805e0822da5000ad48026083c05b0001d080640802a1d000a38805cc4fed00040080004708000b3605731000c0217c8001231053c00f008003730172ec800c34f0bc000208013d530a168803a0814707000474801210000530e6ee080481389900072087bdc00362184c0000608030a300215480180800af10b2e3c80ce08c1c45000098802408090c10074e081d8081a16b0003f082b80800859003780821c080260b0ad98882b8749d78001e0805c0b01c8e4801a080009d025418801205b3cc002808067c1008424800e0805761003028802a080997d00c5248004080682d00ff8480140801c99062d1c805aac8a600052080072700873c8090303c3c00080807ec000c0812ce500010c801202e01000242125d8004808063e900aca88016080023b1633ec838c2cf4d4009a,
  0x80094f1f7c4c800c080138b3f4dac801a08052ff031268803c0800d87071d40807c3d8ac800180897a29000018801a0807ead0001fc803a18c1b00056084255700040c805408028bd000f3480607511d4011aaf09d80252080664700173c801c0816ba90005c4800808001b1db615480b2080030102aa68802a02fea4001208004e1006ba0804a081205f001064804e1a7070008a0805dc10183ac820a080007f080016f0ddd39001808041cb01aed88216bddde401c60801b05017fa08050080006708000c14caf81002808b4d0001208007e102afe4800808011630625b4802e0801ab1003c608030080d8230009c0803c080e36900382880500800aab00159880761e882c008a9134e8000608065e300a494815008007c309e5d4802c083701b0005fc8028a8b0ac00120802ecd04dcd08014080132d002fc8801c080009508000fb10f77100d23571a400324ed2e800280806a910026e8806e0801127349d24804e8f2e8006f6080130d02de74802a,
  0x8003b3225634800416610400060817ef90008b880e006c3c8001e0800065080015b04a5e50006c488500054081cf4b0000988012080204d001b44803408029ab000c8480f20b38c4d000008815a08020690ecb44801223f52000020801237157d5480160800c5f0231f080080fabe005340801505000d7882f43f8bf0001608002e7052314802a0a6f50002a080025100de3c8024080064900371480c008000610729e480021b4f7000127de61c007e0800d2d01b1d0807008021d7003cf0809e05ba14002208cb37b00009080807abcf000523d73c40032038288002e3a91040006180a80003c08000c505161880680b1267300000880340805e2d008d9080120805ed90012cc800c290c34005408005ad0324e48092080dd390004d880e836a2a804da4fe0e4001819db5c00147975540004080329f015c3c803808001670ede448082080409103d830801a0800d1f0018dc801c,
  0xb080bc003608031030036c0801239da6400120841f80054080006b0c7b90801e21cbc4012c08011ef2add4c816a891cf802e091b6a80020081d003000188801e0bbf455000004802808011fb064b6c8038c17ddc0082080093500f018825a082ad3300017c8280080ba5f000834801811bac4006c79a1fc0032155a58005802050800325c4a54001c72cf84000e080078dd5f220808401f268001c2573a0001408042070154a8801c080010f015cc0801801e3f00012080010d02c34c801208017cb2a280880200b0db2f000008804208010e7019964800667c8580022063a8c00f208006d30ee1b0807c0a984800f8080eb8006c0911dc9000050812008000e3188a1081f60801a23014c94808008023f903958c80a60800aa9165138812c0caa4001260953e4500000c825808011590059f4800c08164e70001a480260802add0008e080060803f5f0076dc8054,
  0x80062b03716080060785bc004030624c009202d0b000ee08003d100c54c80b40f2964022228e91802180801349005f38830c08001cd00c32080600cb7a0008e080015d3eb4dc80500839e1100007c803428bd2c00080802e5b0011d4807608002653de000801808009775fec50801a0ceaf400129327880010191328000608020ed00b78480482ed6ac0006029250003e169d740028a2b304005c0b8b277000004814a1630d804f80802627000b7880043e8f20000c0802cb309f858806e1cf78c0040b607cc00600bcebc0012080002f080011906dea9002a0258b4002a08003290281a0804e080008308000ef0b0e15000e0c0988003a09972c009c080055700746481a0368c3c008a059708001c0429f00054080062b2d706880140800c9d00bf20801008008dd0030c080500800ed500262080120965d4001808014e300f5848010,
  0x9634ff00000c83200804d8d02a9bc80d8080139300424c802808000590de00c805008012b50103fc800608007cf00cd6081e67e8f740012afa810008401f92800220804ce102703c803803d504010213d8d0005e0bb8e400663e6d48001805812800240210f0001808113ad0012008024021b280036208c74000c0867b050001a480261ff1d8000408011470017a0802008016b5000c20806a52e1bc0368cb9efc015c0828def000a6482dc561a34004e080011531321080400d7c10013a0801c330e821c80223e7468001a08004ff0633a480047f1454000608f3b81000030802008001c1080032900ccb1001c0818235000108805051bc48004c074c40002c784b5800a00840fed00040880603e1fd8004a01c054003461a3640008080051101825c80be080009527ab60802c0806139011a68801c080183b19eab080bc4c4458003c,
  0x8001370800161014849002808006110174a880540800125080023b041e81004a02824c011e0801c2d10401080ba10e4ec005007284400720820a5b000818803003bd6800520817d49000774823004d3fc0054183f3400420229a8005e0803413002dcc8006482be000c22196f4000c0804b8500049c807c0a3be400060802c9f013ec0802a094314007a42ae58001c44acc0003c051858036803ed88006a67922400d446f874014208b09d100001880540800c5b0045f080a40801d5d0e4b488076080d25900021c820609bc4ab00001080360593fc00a8080010d08dcd48052080024b9971d0801aad4d84007e08002f9012c80803c0800515098fc8800401ec000014097dc800642c9970000205675c00040b091c00680be8c4008208001b7057cf080b6080737f00436c801c08001a3016cd480ba303318008a2545bc021c,
  0x2f93400d43d0d24007642bbe0023a0800907019ddc810e080007108da50801408065f3012758802a11173c003006d4a400063192b800f62e0bbc00520802975009b5880e4086c7310000f08096090988500003c8066080483d020b3880f21716ec001c06d17c007a0326d8016608007f701245c817c32e25c002466b3b4000a98482800322e57cc001808003ad79467480245d93ec0048082f3c001c04496401740a66bc006613bf900080080050b091910804e026b64000c08000b306638c80400807057009edc804a03e6f80048a0d4f80004c82830008012bed0002a08006c5045ee4807803a60c02741433ac01aa095ba3100003080480833e930001e080140800e210d2fc880a20802c77000bbc81fe0804061023c68801c08001cf080022d00bb81003c08002930523c8805a08001cd008dcc80440d180c002a,
  0x80005308003fd0521d1004408053db0045f880f0259b68001e08070c300419c80240806f7d000a7c80063056480012080529d00046c8052020a900014084e431000248801c080794b00273080261221a4004008039b3000c24802c080e80f000314800408000a7296f3480d808077a70028ec8060080014b7da53480e6080536300dc18806045035802440800a31409200812009dd40017608013ff002074801608001a508001b70701b90018084b1510001f8807401f7b0003647687c0070082bfd500030c802c2d7fc4004608198e500036080361b0654002a0807027017520811c074b8801140816cbb00064080d0ad3820002c0a5fb8009408004fd0079e0801e16fd640062080599f002b6080728e0aec00c40e07fc000e08002a5031dc881de0802c4100dd04824814fa7c0012080100f008be8804671223c003c03f57c000c2f3d3c003008052a5016104801e0801bd1153ed0807e,
  0x800ffd00ceb0800c080085100c96880180800de501746880600eabc8003408002e7044400806618c38400081ee6cc000c04b83c00060800d0f003700802808000bf04a3d0808c08004cf02f828803c080baaf001360801808004fd1512d0800429f118003eca097c002a0801c7300b4f8802a08105d900013c80060c5878001c0800313007c8080780802543002010810e56a4ec013a030e0005560800a1fd600bc814602cfc8005a0807e79003dac801207abf0002a08028ed020aec803008019b5071d1c806001b94c00166b3730000e08003f101ceec8010080004741a1a4804404a9a40046080283d00330080a21aed3400260801d95001390800a07e7bc004a5166f800160801849000d8c80427e6a08005a0b4a8c0084080052f05640c80ec02a76c00a20801da7008840805e5efc4402c408374e30000fc800602bdd0005408016b500337884bc,
  0x8011150054ec80120815fd30027f880a635d6b4000e05d2e00078080e0d5000130801e5a821c006408e5bd100002480208a9e54005a08005c96cc98880cc080009702c620802e92895c07f22974e0001a080358d000514800c080036d00ef548010265a64001408035bf03c98c8042080006b080018536ced9004c08080e100609080e40813a990006a8800e9b216c003c096612100001c8082b7b8b0001a08001e708002cf00cfdd001830b66c003a0800d3d0dad1880f0344fb800182f1a68001208052c30029648024127a1c00840309e4007801d84400783f4a1c000808062a50237ec804808005a70d46d4801c080038f00cbc4801e027540007a0803c8901b88c805a08003134c5748807c06ada005be080033716fa348072022140006e07d50c006008013810ef4748072af70c0001e0803c0d02c0bc80b848bc4c0050086d3b1000044802a081bdc10001a08018,
  0x80a4c30003b480ba56a25800181142b8000c08000e9080016f013531005a0803aa500cd44807807b9fc02943a9c8c00140800fd100163c858801c28c005a08024df015568803c08196750000a080c0080220f00a4208024470e58001608002390bfa54804a080310300af48801803a798001001db68001201c2e400300747fc002c0caf3c0004590c1c003e08001b1970748802a0801169002adc80460802a8b002ad880c84db7f8002808037f700493880060801da7023cc4801a2b1a58001c080eabb000cf0806208024b5003bec81740805e130259c48304080495503c714860208001eb06ecc8808808385cd0004c8801808013bb1ccc98801e8f4174001a080457f000a588004080589700300080060800f535268b480020824cc10002308072080d8f500014c801816f8ec001610e870003c209298003c2a8dc0002c024938001808002330614a8805208000676a7fac8014,
  0x8003df0e52cc8018080383300aa3480a808065fb009abc802a0803995002688803808004c100629880228599440042207510006ec56c3c00040805fbd0006e480141f3d840024080254300071c801e100006b1590a0803a080023b03150c800c50d8f400020802e0700e350803401ff3800061d32ec001808001670efbbc801e08000ef0722708042080943f00819c80020227f8003a22bb040030021e4c001e0800d2d09ab18802c01c000000c05d5a8007c061f50003272aedc00be080505300d23080de8d9f3c03d408003050e539480ea0801d7d125068805808002a500cb28802a09a4c4007404027c0154594cb4007a08083b900bad080e20806f8300240c806e08072fd01caf080ba08007130c418c80b811409c001a0800b51390bc880240812e7700055080640807897001d88800e02482c00120800b8914c7e8800c0f40700012081f7e100019480a0,
  0x3087c0001e080aa3900021c801e91b2e8006e54ff4c001c0a1e8fd00000c807a09ac40000cd39d78005807aaa8001201c11c001a080085d010f60803a66cf6c00bc34d21c005a080079d00aa00803008bd94900002080226232bc004226d94800860673c405bc0823a470007bc8264819474002a0606d8004408039b304ea90802e4fc104002a081600004e6b2fd4002a07305000540d86d800306f1de8002008010af016c188004641dc00054083f30b00037880200800371009db8801c08000a306cc608038080052705d8b08018080c22f0002008046082b6c00380829ef30009a480420818fd700088080240800287a41c08801e08006171173bc808a5df128008401cde00034065238008a096384000c080615500033c8080076804070208023ef001fd88072084d5b50001ac802210000177a1ea08012,
  0x8012cd000d4480320fd7d800820800d13003c84800689920800680c146800160800b65037944808c190d8c00880800b1101ded4809e3fe708001e0803ed7034eec802208014b7008d48801e01f79401e07b9f0c00140d204c0226080025900805880060800139016f14800e049850009c04c0e8009c10bd6005a40800059080033b09a249000c03a980003202240c0072081ed85000c68802e08021350070bc8008080026b080041b00ea15001608059ff0005a0805a0a71fc0020081e3a90000c48006be5520009021ab80000a080006d080024b0399fd00264cf360001e08226bd00015480361c2d28005e0800cb914ea64814608001df01a0b0800a40abd400360807be9005670807808001b70af5c081d643c8c4008408025310010cc800a21b8f800184cb1f8009c0801d41004bf0849a0800d010015c48046081624f000150800e08019ab001f64801e08078350036f8801c,
  0x5b16ac00084e704c004604b91800140819d870002b0809a02145c005c167c44002e02b368000208005ab44d68c807e379a980192080281302cac48148082736b0002ac809603ca38005408001c98a600080500386e0003a08003cb3853748618023b2c0026080696b0031f0800408001510ee308801a0802b6d07bde4805e0ca3f8005a050484003e023908002e0806a93003e1c80500810dc50004c4805a08058a90049e88018080089b004e88805e0801a2300267c8050051074000a0a006800661b04a4001408014b10062d480ae0c441800a00800f4f0bdf4880a42bb3200054080c03b000718808880d0d8004208016a91aebb480b00801cf9164b9484d808015d7005a3c82425c3890004c080034708007130077290006080011503f534805c081190b000374800a08006b90190e0802645766c0064080005908001b11775dd001806c0e4001a0244780016,
  0x80972b000a5c802a127e60006c080cee70002b8802408001f3059a008008051970000c080aa4d0035d880580214c8005008016a9012e4880100800313303b288278080044f005a288730080008b0b6d788008080094913d6688036106da4000a080039702c028800c8ef29000780800c25006a808006080006514b0a48036430fc800183e6cb800501acc08000c0801f490015e080d0081d72b000d808014080755f015e488018081d95100114880120801dc50008d4801c0d14b400480deef4006c081ddd3000144806008003a908dc5480300801a05005bd48074080739f008f24813808006552afddc81180817ae50001a4800e057aa00064080183b00178880f00800239a85e6880a40806719001d5083ba080492b000344809408000fb762294814a080048b0ac0808044081a6bf0009b88004059130003c196e18009e0231a400b408025070010cc80040802bbd015c5480420801565007878802a09145510000248030,
  0x803209039504800c080269f00d9bc80c8081f8ef00008c85ac04c7a4022608000c12140e08002720c94003a197b6800c046ba980014b6b4c0000a075744001e03c99000080800ce5016fa080464f79ac000c0800f171e360c810e858420000e08004cf00f944802e080040f0790c88018080098506b2c8800c1456e000bc92928800420800d3d0043b4800a3233d0002c26f5a8001e120e1400ac27d9a4000ec91b38011202256c003245d840000a08624970001ec805c01e064024c6f40cc018c02642c05080800c5f75375c800c081ed81000114807208000bf023a48800e0aa5f4005208006651bd338800808004c112132880664e2bdc00060800d8509ddf0803a080513500042c800c074b440062080285d000a4080ac08001250800287039559011c0862a0b0000b080060802f4d00c4f4800a0348f0002c0800dcd0168b88022,
  0x248a400160801a350eca18802c08e8faf000040801801b410001608006830048e480720800d87015c008006091104000c08012df208074800208007c300eac8801c080021d21f5a0801e05d30c00300804d05006f54802c1fbaf40058082076b00057c801a0800305050b78802a078dfc005208001250129f082ba09b2cdd0000148028273d14004e0894c63000030801a0f87d4009c05891c00360801d4100bcd882e897c94803cc023d70005e0803a2b00951c801408174c5000a0c802807044c000e0806a370030e080040b03e800020309ec001c054d14001a90603800603db68800220804bbb004e9c801a3933b000580800a610a9c808006080dfab005034800c080009508004d501bf6d001e0d5660000e04c064003a080004f0432f080120b40b40050080d8230076ac800a0804ded013c688012c2bfa4001e08026350165188072080078d0191348024,
  0xc2f0c001008006172b9c8c8020080177b05fb54802808009e30cc024803e431068009c080024b0154c080060887e3900010c80240800c410a19b4801e03e350002a8c3c0c0028086f1c005c085821d00002c80120a2e6ef000010802e0800611004dc480680806e0300b17c81000a971c01e00f2c04046a0800b150089b08034080028100ac08818039f858003658a8d4000202e3d8000c022700003c08b099900003880100d2858001808335d7000048802a097614002c06634400de48daf000120fe384004802e234000a0deeb80050080a53b00138880300ce5a80018127ec8001e57a124006c0801a8700134c803c0802fe70030ac800a3532980018121e18003c05c070004219e89401c40f30ec046627e448021e0a416400a8da4b740016022b00003c08011c50be9388062,
  0x216e08005e0297cc006e05eb700010692370003c0805a85000b888270080015d6576188014172a3006a0080046905a1b08044024fe800062aeaac001802951c0028091ac40026080039701c93080dcbe2828003052e8e800480805fcf000bb8800e08005f3017be480060801633001040801208003a9ce41fc80187fae6c001e0819b3d00083080240e83b8001603bfc4005408064f1000a2c807e0816780126081bb950000fc803608001eb00b760805c100001d0cd078806618e0e40048062044001c10563c00d40800cb50022ac821a06b4780578080cf8900261880340803e4100282080389f5150000ca871f8000a517efc00300840b1100003c804447a41c0042080a3e10002c88040081c2170014e882000cb6380016080119b19587c80120802e0702e9c8804e344c640048094004500003c802608041ab00f1308036,
  0x8b84f900001482140801edd0084548048085b0ed00006c83b6082f5e1000080806a08009a91281e480781b7074003ea964c000ba08018710c275c801608001a506f36080080801b830d6f7080484033000018080017b4c745080100821aff00087080140806601000668805a08003d749f5d48036b0bd98001208051df0188d4800c0800ed105eb44801c080007f01d0948026080312d006bf880160d09ec008a0800083023208802c0800fbb1304308006081a5af00035c800c0808eeb00a144806405421c003c492b34015c080933b00189c83ae0260b8036e13c43c001c08001f30918b480020800053d20280805e1709f400140bd4773000004811208010910041e8805a033534001e818ef8000c1b495000441b33b800660fe254000c02d664002a080351d01f4b08018080044501d18080360802a2f015d0c805208002a508007c90054f100140a01f8001c0809af30082b08062080d2650009c48072,
  0x1391e800740804177000460804808180af0002f080dc8fa288002008015650068a8802406c9d0003a6c1374001e080002f08005c907fce10042080155f02ea4c800e08003b919d500804808000fb0ffaf08078080189b000c8082ca0806dcd01913c84aa05d4280054081f675001250807808001a327cb00801008000ef080025909c421000608732c5000024803c0a74fc006008018b916fcec806605c3d000140801c4f0fb87880100822769000d688020081cd930002a8802802c178005a08010c90014dc80140a909c001267c7c80136080ff8f002e14800c080074f01eb04801e0800f072f9bf88080080169300281880420545a4001c759b34003c0835b730000e48012081af9b0001e080c808026270cedb0800408002cf4860788042080014b0d0aac8020080008901ffdc8106026058000611295c003c35307c005013eaac003019c3840022080166f031710800c0806f530120a8801819bfd801e2,
  0x8017cb000d9480d89d6e3400400285cc0066080c8810002d080087002e0023e07203c004e026a48022e62d1a4007e08271a90005708006083e2f90000b4803c0800d3f02b9bc800808042d3049e048018080361100214480ee082d5950000f0805019609000660803463000a2480480801ac91486fc8100b99c0403c23c58100048054e0000e20803109001824806613daf0005a07eef400148d20b4000608060bb0020388024173d40001c08001b103df08805a057dec0002080485500089080243d97a80028535818005a0802197057f6c8020080010f04c724800c082ffa70000ac80ae0811ec90007f082140825741000258815838fe88006008006a301d9488142080294700132c8084080089f0124a481be081b487000230801c080033700a60880fc08005e73b4480804a540d4c005e08000c108001150828310066080397d0189fc8068c2d4ac003c08008ad153f8c800a,
  0x8ea0a300002082740eb51800080800b6521c118807c066390001e080483d03e0f4814a096060008aafb4bc00ec03cdb40018249e5c008402806c000a0800c31001ed880140810337003a0080189392b00034081ba51000ac8803e08172070006dc811e0802231000ab0803808030a9011cc0801008005d12c7ea080322ca22c005e08023bf007500801a0805f5701b1ac80a00800425030e1c82280802eb1007be48258080113914bee483fe1b15500010080119b005190802c0800c5f024a78803601a974000667ff60002408059ed005d98804604e62400085456cc006a0815e030001f8805a2897c4009e2eadf800060808d0d00b60c800c080067faa1f7c804608004d508008db0037c9001808514df00031880148a13f0001808038dd002ec0802801bdb0002486fb08003203335c00362b4c78004230f40c002208003fd0173d0801408003ad05a8f8801e,
  0x8001b7080044900c265009e0802ff500098880fc0629b00348085e0c700004080de08853c3000044802880fd0c001806006c0024080024100678c80ae275460001e0866fd70000fc800c0803cb501494c803c080007102727c800808002810d0a2c80340902b9500003c8026022b70013c10fb48001208004ff009c8480200383fc003a080028700cf0080080802c4104b55080e404088800a091810802785c6c7800821459ec00861ca82800583b230800e408008710df2f08258de06c0025a0822c150003bc8028080051715d1ac800c04d004002c08011ab00df048072084edb7000058802a370954002e0805fd5017868805008024f7002738801c0800529006c6080380cb470003a0800f250075fc802404587c001a02ea80000609051e70000148036081ff19000188806008009eba28ca88046a0fdac0044080227f000a54813608005ad12f348816a08221c00ea,
  0x800de70236ac80147b872c0112080092319d31081f4080051b2a6da884480871ecd0000a880060b028c002608001df0b4b2080100800fbb448740809608370c7000594802001b404005a080023903bba0803008004430826c080243e9408001209fae4000a0800445007d408006c8034c00c8080619d001dfc8046080173300448881be01a32c0036038ed0000c3650d8001e02b46c000a81904800cc080017b00b7908120084265f0001508038080015d20830080040817f21000ee8806c3737a0002a08012b91602e48026101a80000a0800cb900945c806620f5e00030080148d007440800c08008533380b880420a764c00d8082977300008481340800d010f94b48060080134314438c805e080131900363081380800fa1073fe080ba08002a1093c9c8072080285b001e4880240800059055500808008000b308003290af601000a9c59f4008c15e15c013202b270004208004d508005570035d50034,
  0x8077a70002b4803a080094303a7588014080028d0172d0805a08238670001e4804210be3800243dbd700022057cfc005c16c114002a08004ff00e320803c080006d080018d0409a9001022e498002c066590004c080aa5d009e88800e080457f000ea4802867a31c00a80800d030f290480a40801583021bfc84f6082df65000138800808030bf0009c8837208df91300004c801e0825cd900044880180800f4d20ed08802e11da4400140806901004904802408000c7080064901ee2500160800b2922e8d0807e8f76b400182e7d84000808686c0064180000d2ae7848030080029305af6c802009cc54f00001480120661580006020e4c00120805aef00053880600806e93000ab8806008000e506f86880100813199000348801e083bc170000b4804e08001750425a08002084626500015480be08179b90005a0800c0800167010e18805c06803000ae085a7690001e4804808004cf748dbc80280c482400441385fc0028,
  0x40194003017a4bc004e0de4f8003c0205e000060812815000b4c80441d2a44008a03a0e8000409ac50003808079ab00140080de08526790001dc80820a92c0009c0548b8003cd0a670004208178bb00252c801ad31558007808003fd0800599009269002808003772a18188030080009508004190258d90086082b5490006bc81c0080055d007ddc82960833407000380805808041b7002c10800207df0c0052338d48004208000670800133023fdd00480b9a24001a0800b9306a96080220800277005a548020080557900049480240800a57002b0c802a080186705ffc0800a8829b4003c080de6d00537c80b4880df4010a080443b000788805e46944c01e22dab08004270858c000c0802e0d000c74804e080017500fa00804008000c12d1380803008207f5000120807e0801db3001224817408001af04fe0c83f2041348004615c264003c08000433ab54c80902e9eb40014,
  0x2dd72800020828bcd000124805806b2ec00fc0b0b8c01aa080115f001d288296080dc990042a481ba0438d8011408005bf02ad8081ce080275300210c800e066d880006957644000a01c728000e0802ab9036a84801e0f31d000600801709025b7080300c07300010080028d64b7508008096800004208121d9001024808e080177b0010e080300800373077a00802a16d67c007803087c00a2813318001a760ea40054080bf5f003d9c80880801367020ff4807e8180700038080972b000460802a08000df08005a701b91d053e0801acf0086d0804e0804121012f6c800c13656c00242bc80c008620fcf8006a0802a010060cc82e40800dff736c0c80a8080067959f08c800686e3300042080281f000a64800c051e24003a08002a53186c0800c0e05c800300801db7003048802c080d62d000110800a47222400803af634001c39885c0048,
  0x8003130fcc6880a81293b800429e4fec011801e4a4001a02ee1000b808001b108003b30335a10162080080502b95c8404afc4cc00c00817a1300019c801608041ab0005e88054393240000208000a7080012501b47d001c0800ce32b4e8c802404eedc0006100013d013fb08044080c12b001378802a080681700ae7480040800b8d03b09480ea3a453800480247980098085e56b000268801c03b100000e08082cf000524801208095b10007408030338ba00012a39aa4001e0368000004079b78005a08013f3000d8c806208001df00ed80813608013c30053ac856c087150300002c82aa080001d08002c5153589004402a86000102ccdc00038083d10003a860a540014085226b0000ac801808001670800223041ecd002e1ced08000e0801567003be48030080ccd10040c4800408016db00681c80380801b65004894804e09f3e800420800cbb00dcc480281212b4005a08000f10353108024,
  0x802abb002fe8801e080004703570c800c083c2ff0000fc805408011c502133c803e9487c0002a384f74000a080957500c138806041ac780020b25ae8001c72cd2000680748d0001019b1b0000e08136330006d4810c5909340036250b30008c08006a103a9b882088172a800260ef6fc010e248f000058112830002603a9ac0066080013d013fd88034080d7cb000150801a08264a900093482081f748400489aceb4008c08bceed000064801c0801f0100884480960848fbf00018082120800175069c4c8006080c437000290803a171f8400c61b0d5000c8081be2d000140840616326c0002080478900cc7080062b355c002e3ac8a80012b30ea400260800c774e356880160801517014a0c801208000ad08000b308a6d90068082fab50005388036080630d00f7dc80e808004cf00d2b4811a0eb0f8000208017270055fc801208000ad08000ef0330a1000c,
  0x80078d0664ec807408194e900014c8028080fe1d0000fc8012136a8800061549bc00fc08047e1000a1480665f332800d40801f510e618080120e18cc002a0808df500a8b887bc451d50002e08023830393b48032080031307ab708012080c685000134802806c5640002080011b51db28800c0803b5902cd408012c4228c003a08011ab013ed8800c08009ad009c9080800801105006d9080a2029edc00cc9b55c4000a1345e00026080955f00e66c802e0908b8003608036050008dc804803432c001233d008002617f804004608043a5002d0080020be1fc000608075b500ea70801008000e5016b30801e081673f0000fc800608259870008e8805a08122ab002cc4803e082e139000098800a880d7c004802517c001208009d91bdcb08020080158f1709b0800a0809df10086f4833204f9d801180d66980380111fc8006a08062fb01752c8032080576d000cb0801c,
  0x81d219000510803e0800c7300355c803a1356c0000c0801bf700c55880140800af30110808018080587b006190802827f900002c0800b570d058880b4075a400006080204d11675c801808c34b100001c807282472003840808bbb0084988012080059f25ef7c805403e50c0046080000d134f408050080add10006a0802e080008302be6c81221dd580003408035a1007158803852238800480800a939812c88016080d0cd000504805608215350001c08004093ffcd000018808c08015b5001d2080f604e7ac03ca1d05200024080065b00292880182a50e800060801ab1001e6c80320804819002e48802e085626300003c800e080011500d940802e16e5f4008a08007ed075330806605c01c001e08010fd0bb7888044080090701804080640800b6f05cbf880e03759e8004620a6b400bc09d684013608007450080e88062080c8d50015bc80ca01b3f0000e0808acd000b748036080a05b002b58800a,
  0x1be9cc001c080156b008b74805a22f3800090080eb6f0013e0806815b95001ec0edc38001c08001cf080024b017581042e080a3a5001724802208025730953a080ded6f82400420800ce50067208018080277700ff30802408005cf09b3e8800e0804de103fa9c801c3736a4005a080007108005e70370e10006080238f00a68c806827679c00c608132410000c880663ce33c00a0080539f00042c805c18164c001c080177715b6648026158bf000183f10400162a6fc94002403bf8c004c080284903a32c800808002ddb30fd4805e037c50006c7c0e48003008008230029e88002080186708f2dc80840805bc90162d480160d1d6000c8080003b04f7308030080395b05b510801c0801025014a78807222206c005472c2f4017c081a951000c5c8142080215901275081800de2d001680800137925260836c080003b080003d059e99000204501c000c0800aed5ba1048004080d655002e44805a,
  0x1ad848033c231610010c051b5800120fbab4000208028d90018b0801e18859400040823a4300050480180802a4f009b3480188e3374007408008ef002d2c809ca23ee4027063a36402be080015b0842b0815608049e1000a0480280800de5101fc4801e1c3308000c4f42e000420804c7f02ee3c803003bf04005c081be17000244803a080001d09a4d08048100003b5cb980801e08d8fd900003c8008748a3c011e0801a05002208801a080062f252c0480160801b5511b6f8805008001859570e880e40800f6b1c2d7080dc0800eb7006978802acbf6040042019f20000e080ce650024c4807008002d708004c100872500a44181d4011e08019490e5fe082c40800eed011a7880a808000c10bf658800e080ca37001e94802e34701000020800d2b00bb3c801c0801ba71b9234802c1a389c011426e454025c092ca5d000024800e0802cdb0005c0801e0800eef01c18480540800c110016848078,
  0x7c8d04001008012b3002e7480140800d8115fbb4800625e6d0008e08129dd000bc481100800a8b034f4c80bece5c6801946dc87004420800935001c2c802c2964640208ad570400240808b91000a2c80140800a3d1e0a1c802208000710570f0802408004e102a7988020049e0800460804f91034e5480bc0810b2500025c800c1284dc0046080013d0b54a080020c6a7c001613c3500012027a4400a8080015d00ac44802c080792b011834801c08039b3006444802603a52000823c821400aa080080f00246882aa8d906c03de0802f0501d0b880740801c4f007bd0804805618000b2097a77f0000248002080c55f002648803003cd28000403c27000242a4cf800de0848dc0044083d9f900013480480263540040080107300440480120807925000e70800202c32c002402b3f4003014ec84005203d860001e0801e6d062c64800e,
  0x79ba00008a0801a030819dc801e057d70002408025f7002768804675e22c01f411a50c01bc08009ad006b0c837601d130001454312800d60807f79000da4808008003df0080fc8030080d9430005fc80820800a21029f5880aa0273d4002e080b48b000678806cdb813000440839e21000118803401c4a0005c0802653001eb8801e0835ae900030480064e1f6000160800a6f0196d4805a16c80000600801ea10a7640802a087f3c003c0800f0b0484a4802c080229d01901c80424811d8000c08002a100568080583ddb50006824d400005e18714c01b20800a9f8d436084f8039c70005812f3c000420f8bd4003e080fa25000dc080dc0801d350019c8800208002d721379c80060804a2301b458802218c2f4001a0800c7702e60080100804d810134a0801e32f094004208040df000d20802a6d17b400142cdde400520802807018000800e,
  0x58849000be0d80fc02f0073724002408001391214fc80120803c4300582880a00dd7d8003c080025f00f6f0823015e09001180220e0012e0866185000064807c0800f47000ef480a4080030101ddec80100b8194006e088e3450000e880040dcbc0000c08003c70ce83880b43a41c0004a02b144000a08083dd001c68804a04b6ec00240800191a88f5c80102ac5c4003e0803ae50007a080940802cb70067988014080431f020e9080ee0800595c5fb14803e08a7e790000c8826277379c048208019b10011b0800408021f105f478801a31c69c00400800cc726cdb4803e08007d30098f880120800be902d13c804208002ab8dcfd08072088e97f00013480d80801b4f08506c816c080dae9002f7c802a0804cf3000ff0800c081048000828cbe80028d804c8006808059e3007f28800a029c04003c0f2fac0044080060718c3448042080040f8f549080be2e82c4001a,
  0x823fec0122080153d001d80817821b61000722926a4003c0801349016e3c80060800a750383e88078095971f00001881aa068cac001a08002a1048530800a080aa9500021c802c144b5c00c408002bd0080348228080055700705c800205217801626680cc001e324ef800e808001b79c8538808c080c997000280800c080151f05bc58800c0801115009e50803c0803d6f006f98800401f650002408001df308b988044080175d068e00810e08002510d7cec83ae08da48005807f1b800068b874400140800dfd36dc54803c025bf400400801cb70032048048080041906a8b4803c064944035605a32801060881dbd00003c80f0080138b002274800208001e7663338802408b69f3000040801608000df01c3a4805023215c0066080112d000db880700969bf500001880a872adb800247b0c90002c10000c13250a8800a080544100690c80204894840036257fa80054,
  0x81d84b000854801008000b3080065301ffed0014934d14008a080024b06ad98809c059aa000420802dc7041f5c80720800c0b0018e88064080bcff0005708018080d9f7002f4080142198380082080076d0103a4803808522a70000f4802e08002b3017bf8800e080263f001634802e08117ef004710807e0489cc00441a73dc0064053f7c001402ebec001808004190441f480820546a8003c10aaf003e626069c02fa4ad61001380800335006200802e08008a5044d54801813c9ec0014020fb400043a599c009c080013d0254948024125a0c00300283bc0066080cde500151880201909b8004c0800be1024b408014a926b800220801bbf1d1b9480c80438f4006c3eb8f4000a118ed80026a6510c000a16de080048080009708e87880144130c0000c08015432d275880160317ac003c2680140042080134f03d68080de,
  0x800e2700366c803e5495000042057bd400044ed254007808db4cd000024800608007cf017ef880ae080254f03ec7c8012080529d006078801443f390000c0803607002ae880240804fff000370801e16f42c003a08000675e32c0806e01c0c40178207c9c002c094634006015364c006408000896f9f6c8306080042511b57883e005cd2800700801997000a38800c04f7d000383f8ea0006408001b108004ff01abf9003c080031d63b0a0800804fc30001e05761400340902f40030d4cb4400320807dbd000598802a6e1374000c0801f010019e48042d9298800160800a81002f94805ac69cd80012065e2c0002086b42b00005081ea080b381000294802c09aad40072a596e0001808017b3007c90801203f0ac00282fbd04001e080025f19e9c080441b96c8008e17c0dc0374d6f6c401780800d012d909c8008,
  0x5f0884036a26fec80050052528001c08009fd1d6ee08008080077300ea10802a081b6cb0000c483ae0800c73002660814e1994c4000c0801591001be48044082c9150002ec802e080088312dde8801208ec2c004e679a5800120801835001aac80502c50b400ca0800e4b002fd0807a080089f25af5c8028080d7450082ec802a02eb7800622920540028237c3c003019080c00cc05eaac00140801639001dbc806a9cb8500054080c07d000468800e080184d001994800c080064901ce4480120808351000310801008006c50139508008080060d0865a08094080024b1007e8823c023840059208000c1ceb46480d40832549000154800a08007bb18a1a0801e0800b5d19691480180800fb3006714807408ca28b00008c803a0803b39001e488138080139d006f188020019fa80010a68648002c08036e3009a708042080c047008414802208011d700f0188008080c3ad0001b880163dccec0078,
  0x8008ad01297c804001b174005408000490618e4c00c0801df50041ac80680830c8b00004c802822d7b4000c08001f7038b44810208002570292f881dc081980b000100801c08a67f30000488012186ce4004a5c31d0001208121b100092c8010145bfc00060845bdd0000c080540812db5000d38802c0808d910001c080f0077e600058081ed630000f0812c7f54680002028304001208004d5b79df0808a080139d00650c8042080094900495880e208010b10032dc82ba25c96000cc080011901926880300801bc5055d98824420bb6000c609ca2df00000c800e08030a300d5c8802e83edf40014235a9c001e313928001808036ad00b558805a821d14008a196400004008004450a998080b4393108004e33f7bc0182082913700027880060802dc50048c480220710b80002080018d493c0c80160fda880038080e46d001b88802e08032cb01ad0c8038083c8950000dc8078,
  0x18b858000a080c3d10009b4800c059f6400260801979037240801608001e70e46fc803608006410043c8803808012d114fa0880905ec5f8000c08004690de080803a8722bc0024ac02e40030082fec000c080228700d644808a0516780020072c08001c080452b0147c0800c080033700646880b408041210077408128080023b0b79d0811890e340043249595400f808caab300004c807e08007090055d080d8080085f160fc0809a08995d7000024800c998f7c00501c9d8c001608001f352d4188096080138111526c802008013df0025848010bcdc84000c08000b5014fac80420ac3800002075d6400b808000e3042624803c0800fa71e543c801a283a20005e06e97c00120800c2f018780801a0802d3b0124cc805e0837bcd00033080740800829002a388082633bdc00c2089a789000020805204647c00f80803ffd00118c80ba192ec804f008003a900a5a88002,
  0x7ad09400401a463c013211ae7000ba04932c004e0802a65002340802008000470800233043d0100b803c51000120428dc007408028c104fb44808e080087106fe28802c03097000100577b0000208004ff0031ac801e0a30100012081aef3000e24803c0800407a161ac80a008008c33bd8dc822a080385301768082ceb0f124011008000e508001cd095bf50022114780001808054d1002310803e080427d00c4e48024080eaeb0007e480a20802f830116a880300801021011f08801e08017f501976c803c0dcd84002208122b3000270809e2f4a9c010c0800ed53e448c8032166b3800ac080001f089fa0806e0c238c001081c45c002a080006d02a3f080180800989048a208038074db0000a05472c004e2301c0018804c2700340080004f27ced0818e04a25400460806863008868806808e1ccd000058803601dd8c0072122dc801de0804813001374807a,
  0x82cbdb0000b885464b561400de1d0d80020854cdb00012028164004a08051230016d88010094218000608006bb002c1c8026529240004c0800359006ac88020084c88004e08040f700917c800608542f30000408030080003b043be0802a067de40064080150b0020ac800e08ff08004c080246702667080302dee500012069a1400a20941b8003c0801ddb0e45d0818808016eb04f34080220222b4002a064ed800260a2a54002e0802ab90420008018080022d02f97084a6080d96f00088c8018080544900331c80a60802f290163088074023860016c04cd58014008001c108003f101422900100800ae5002898804e14a5f400240810445001f1480148acfac001692c070000e19d4f4004608001cd011b3880180804b650034c880b60801f99004b648064050334000e0808dad010778826a5b29f4028c5af60c0012639d980002,
  0x8c5bc00020800b4700adb080360846f610000a4801e08054c5004328802806eda800cc0800617157f8080389ed8300022d365b4000808019330f20e4800c0bc924004c08002bd0126cc802408001610800233025aad00300808d8500045c802a0801bc50075f0803c0844d910000a880120a6a1bd00000c800c093595300000c80b408ce8c000e0802e9d0031a8807008003cb3b4e58803608009f700294c804404375c018c02378c05041fa60c0016080c8030003788056080028303703c8046048a80010e28bcfc001208000df499a40800c0e3328008a08039bf0015e4801e7756f80066080047f2109e4807a0801607094dc8800613502c007c0803c1104d9dc80242f4c3c00140c8e7c000a06f5d0002a0e3814000e34c96000040804b1f006228800c08001391f9500802a16914c0074080181d1de834806408011a10093cc80208b47dc00720515080108,
  0x80030100c390817001cff00046081c11d000174818e080bf6b003ae8800aa7fc4c001254b010003208018f500098c806001cb040234110be4045c0724c40010080810d002d3c8054081b2d5001c748018080064d3aa9f48060cf1c44000e037ad800ae0800b110332cc800a08011590664088012177c6c002c1b5d340012080b82d000e68801606f0fc00180800d0f02fed4800201d4e800460801c2700092480029922780094081f3e50000f0800e0800f95001e7480e208001c901aa90808c080012508002650105690058081ab8b000378800631d40c00061056300066098b09f00000c8032082b9b5000700802e08075bb004c5c8024080708d0009fc80300807b710052a4804ec372600066062ae4004e080224b03121880a808071f500625880fcd4eef001b808001a56ea64086fcbc6fa800100800443013cf8802604e43400300800e8f0018c4802892e80c000c,
  0x800a670407c8803403b73000240801d09001d88807a9cb52400306304fc003608035e70132e88004086f1370000c0805a080387d00f96c80aa089ceef000088804008009890991088006080005302ed6480cc080045d446bec803c08009eb2255f4804208032b3022e18813a080489b001c6c81a208002810772e08138023070004408003710c3de8803c084f9d5000190802a1e2f24010e0812b69001f0080462ccae4005c0801d7b003d9482a6061db0003408001850131e8803c0b3cd00036b35e54002a08000c70e6cd0802a0abe99100000c8044608bdc002a38fe60002e0835dfb00006c806812d5c4003a080008b076200806c08032800320813d1500018481f60800ffb0062e8829c0803775036c208090104380001e0800337080044f00617d004208023a70ced4080540800e17016a7880303914f800160b9c7c00960800c890019e0802a4579ec00181906ec0036080c5a7003a5080c0,
  0x8517df000050803c08019c70049e88052078084019a277280012c045d88005a0c5b4c00120801ebb002170805841d060001808e2f000da01b4f4005e0800125034e00802408227a7000ca8806e386f440058081bec30009fc81e00800b150054e4828e08000c108003a1065011018608060ad00b28c803807543c001008042890057b48008ada44c0042083f0b9000260802213479c002608150a3000370808e2f6eec001a08001c10307c08004033918036253fe24005208001cf01b3f08030aa9850000c5d919800808a7d1800420802e0d03e8ac801c08004074162a4800201d258005408001f305f8d0807208001eb00947c808a08030790516f880120ce224005e095e08007a080011b782984803c1cd344002808076f10016a4818e0800f6b0253c0822e38bdb4005a1a8e7000540df198001c080514902fcd0802001de30006c,
  0x61ddc00441535a400042e4bbc001207c5d8000201f66400780800c8333d9b480880e5914000c080017b01dd6c80300b8ecc003608000a70168c080080d3db0009a0820aa900036c82d6080023907b930802c08231d30000888010161598000c08000c708005bf01d1c100200d9b80008a1c7d74000c032aec0024401ce4008a5784e8005e08002ef14ffac8014045dcc014a08003b906008080663124e4036a080139d022fe0809008003c7082440801e41b1dc000208002ef015880806408006f13050888006108bdc0008080aa4700991c80900800a3d001a14803c08009a9035fbc801c080022d00747c8036080229d006c6080361faa3c027608002b323374880ce0803a2700090480a69bdde00110080020b05c000800608006230b03448028080004f10b714802a0800d8b0020d080360f3cfc0038192f94007808010030c85b4804608003d71affb88014,
  0x802f5701dc908016080235900534c806e0800649014e58809c4139b0005a060b3c00ca0a0de8021e0276740084b5adac00220805683000360801e0803f0b000bdc808c08005db0aa75c800a080016708001f70b9659004806178800020803b2300877480d00800065080009d02385d000c300f9c0048083669d0000e48024081b025000564800c0800d0300258c801e26724000200800de7104b00813c7367e802840800e2f00b3808280021d8000125f2bcc000808009ef00a834800a08002830165a8801e2c919c00020a31343000008811808000c10c0e88811608011a5356f9c811a08030c7015ed881a23dc05c0012080007107aa008068080009708000f10273b10012023fb40012232138000c0800f950226f080400862c03000090806808bad2b00008080280812f97002c70813808000e308003b30288c1002a02bf1402ea0801a0500794882980812761000798801a70396c00480900297000014805839d8b4000c,
  0x3c92c0006080298f0121a88060054ef8003a08019a917db34805a0743a0003e080521b0017e4822e08042c500341880820a9554900000c84da080cfa900027080380800fd10321e0814415e9a800b808022b70389e88036080ff71000414800c080055100348c80420de120004a0871d610000d4803a5d4f980002080031d05c174801240dd70001008006fd003ff0801a0819dab00037c801c673c440134080025f02d6a4804e08075250040a080d8080d597000530800a08011c3000cfc800e083f661000040803441b518003c080016708001a50187e10008066050004c6bc1a8004e10001371d4954803e51abe00090080275f08648084a260d14c001a3a63580040084861d0000d880240800eb9044340806808038e3006650810c525ca80012728184001408001150198348004080009701e54c80260a9a65b00000880dcd0bc0000b6d7f23c0100080004973a0648012080098f0c1d708020,
  0x1d760007e0800a31002d6c8092080a4f300028080480801c81005b30800a08002e30ce1fc80200810015002924803a10bfd8003808012b900c2f880be084361f00005480ce01a120018a08377510004d4813a0ed8d8001608003b35818ec80440801843001abc801c0e50ec005a080051b173a188138080325900ca38810e0371dc00840809f730004d48026823dd8009408004c101a130804a0917cc00180809cf1001a7480ae080472f01039080a81f3600037008010a511bb60808651e75c000a67da0000124b8b2c00487f1d9c000e080329f05a2508052080048bc27b1c808c08006bb007d14803005794402622111d0016a080017b022f9c806c0800e9b00703c80040807c31000264806608011050049508054034098005c0800a7f48c290801c6acff8001e08004e1003a8c80665fdcf000b6082e02b0000bc801c403d640020088975f000044803a0204180002,
  0xb7f0a0001c08002870123d8807e080622101143c804201ed38001e08054190369248114118d3400800800cf72575dc801e2000d8004c080305b068a30801408002f90144e8803a4e8544000208095b900521080580801511013f2080060f975c004808005f340284c800c02517c00de08014a1003d50801408027c50ef1988196080cf6d000474814a0803a27000708832c08039fb015670828019edb0005c0800565211e88801e083a19500023c80180802b4f0075748022344328000c0800053032790804ed540a400320803749002470801612f8ac001e084a7410000a8804408011e725e74080f60803a1500145c80421afa70003a08001330c52d4804e0808baf0021c0808c01c9a800640811cdb000d208014080061103720881802af448038e08003f500507c800608000d3080026b021b11003208001a302a29c80120805b01016888806403edc0007a05ff14022e44d73000160835a7300021c8012,
  0x98dd20008a61b414002a080004304c8d880080ac98800463a746c003c034584001e0800cfb00fdc8800601fdf4005a080044f004c0880081b72f8008e080028d0b98bc808a101c580014080107901c3c08010293460000c080023909d1e8801e7cf4ac0036080b7c1000360806c027b58002408003d100c840829608700b100017c8090086fc6d0001dc84606a50fc003c03e9dc006c0800c95035ff4802a080005903441080120801f97009954802608141d3000460803410f038005c100006d061c00804c08001cd017d18802612f56c00180494a4001608146f50000c0805408002ab0099a8801e08000c10992ac803e0803925002da080520990589000024803c0800685004e2480920800b1108d820801008000fb00e70082360bf9b400c0ac5d54019808036ad03aebc82280acc7c01b6470338001202138c002893dbb4009012e844007a,
  0xc4b7c001808456f7000044800608067c1008350805808002391837e080ce03f29c00367438d8000c0442c0001e945134003a03891000aa02101c075608003ad1a0810809012feb0002e08065b900434480140801a2f0024f48028080064d092d9c800808bd7f70000348010087899b0000fc80060bdba000a41c6f2800960832cf900059c80220817e7f000b5880720804dd703231c804e0ae858006c082e3df0007b08066080074f06048c8012080838f005b20801808007550028b080120802681002184803023a354000e0e9bd000062b766c00161c0728001208030e502ca54804a0800989001ba0822e0805aa1000334809a2156d000444b0f38002e0804205008a6c8006054660003c3a6c9800800801393272f98831e1edf3400e44e6454006008004bd04373c801c080016f00e5a4801e029b500044020eb8001629ae94004e,
  0x8001cd080046300cc3100440801fbb00bed8810c080010f080022d0906f1004e0a63a4001404b93400060800359062920801208007e11dc7c480340821d9700015c80500819f4f0002a48004080020b048ccc805408002830e637c809e01a518005e01ad3c03963a60e001c2093e73300000c81aa082f8990001c88006082f809000624801a080253101fa18802808000c702c808808c0536600030080041b3586c0807808000fb08002ab013391001e04d77c0028083aaf3000054802c0662e40042080cd97000608801030de18012228f6e40072b9a86000220a09dcb00000c800208016bd1f6f88805a0800acf06aba480243afb4c0036080065b0553f080c6087496300019483f408003b90559d483800802c35003d7c81de0ec34000cc08007370423a8800c080119b00cc908008157b80001c08068c501aec8804a082a1e7000374803c0794bc00040d84ec00420229500024080068308518880020801619012934800c,
  0x80161301b40c801c087c6a30000b480027f652800be0800dff000ffc80060801bbf00e190801808006fd078c0080260a1b203000014818a16bc60017008001cf1a954081420805f9901758c8104030ea400120672b000480800151080048100da810010080d0e7003de080300800161030000809c081437b0006a880800804553000b98840c0800827098550806608064c70008ac802c767bdc0018111eec000c0801849048c4c801208005db1782e0801636540c004e08061cd0006d880780801459001c3880cea41f1c00ee08025010017108014238be8002e0807f3d00c5648174047e14003e4f13a800660216ac00221c1fe8004a0a6d6c001c08000e3013d1c81860b6b20003208012b504f8bc81481234ec01da080281b001cf883c8080c365007f58800c0801a1701217080280800ce502bf808048c1cef0000815dfa00048553970001e0d048c00300467840052,
  0xa5bcc0018080224f00082c826a080018d00e20084e021cdc00022080c22100057c803275f8d8003c0516a000460b850c007e0800095080018d05e4e9003608015110270848024023e74005a39837000120801aa701326c80740808cf3000fac80420800c779579a0801601dacc0084080050b757e9cc0e6080025f0663e0801cc2ccb800480800373044c88801a6a7a5c00460245b80014492050000c95e1a800a60d263c001e0800a7f001a70807408190f7000f58801881bc18003403efd0004899f3c000e40c2f8801740fb79000de080064d33509484fe0800a1f001848801a0871d910000448016a9a538000e02a15400120577b800480800943010e888006035ad4009608021730defd080344018c800620f8a3400120801675003aa080340814a4f002c88803208078970001f4807814873c00ae0803d37004af8808a,
  0x91a9e4000a080092326c4908018080169301d040805c0826fd5000d788030207f28008408c9c6d000020802423976800361e613c00b202d4980006080cf3b00033c805608005110a70b08004aaffb8005c0800ffb015b308016022944005a0273900084080048b0220988018080041b9f7de8801a081228d00038c80101d23ec008c08004c70b2624805e0800355095310842037e330047631b20c001276e080003a081b70d0002dc800c0801433001be48018612fe40024080143b005c94802a0565c800aa08016150077cc80a80803ba701714c80286bf9f400080eb2c4000c06e5b400160800115bcaae0803208018c700149c801e08009f5083240802e11bcd400420c0720001e086b43d0001bc800808039ef03d0e4802a08015f719bc40804208b74150000648040080025914c9dc80c60260d00008499c6000582e3050004a03a964006c,
  0x1267f8004496f0e0006c98e92800224dd2ac0134080051101663c800a0800bc3a1d8e88080080158f166f488058733e48002c080096b300b80806c080067f19a84881060ab69c03ae081bfb50000c080120836f6d00066c800c0bd4a4001422d10400040810e4001808475570000e480207ae5640006061c880040080010d333c78817a0801115005ed481e61fb2b8013808002690065b8807246a87400080800b3f00d8bc80460949adf000018803e0821e0b0001e4801e081b91f0018d0813e09dab9900001c8042111dd000060cd78c00600801e1703721c803c087bb9f0000648030080094d0b6eb48018afa32400dc05133c0008080266f022bdc812a2f9e8001c40a115800fa080247f0f9d4480120f8d60001a0801e89004d748036080116f04f6c0801e07136c02520801b310df8a0838ed15c5c00b608005950180b880dc083bf87000120800e,
  0x801e0704d7ac80220800aa9188298801808009490076088048080b983000888802604bd04001001f0bc011a08018372201288242080963b00057480cc08149b10018948070080003d1f67ac8080cd784c00580812ab700065480861c5260005408b1080036066a3c001608214d3000660803608002dd0091a480a2080004308002e327c9f140180800d812c8e00801827b85000500812d2d0003d080060564d4005e08000c702e63880c008003df019488801208002392d7f74803c0848a8700026481ce14ae1000020df10c003404e114002c081bee7000be480280c35340024060e4c00323fdd50004219c60c0046080079f04aa608126763e84042e080026926c648807c327cc0000c1046b80012242d6c001a1676b000407c14f0002a312f5400b60a71a35000010800c1df648013c50370000e0084df3900004080d8080161901289080f4,
  0x1aea402188c1d1c020208005d5084bb880240800617008e50802408004ff053ef8805c4912f003660d10cc015c100006131d74c803015cbb4000c08032e90092a48004a63e6c0012d68ca8002008002e729a1b8804c0800b1b052e90800c080042d00ad8880260817e430002bc8046080001d08000ad0e2681403c1f47a80050081babd000118809601b0bc019e08001d361180080a608084cd0006cc816204e27000cc2ecd2800140b599000160800f0d013ca4802a080614b002b5080120815079000384801e0800a7b137c70800c0a0d58001a605a64009a08024f5000b1081d605041c021c01a9ec00c408002090070d48126036018009208001c90391cc8112205410002624c214000c0498ac002802828400140362840016086e44f00019880300801697003eb8803840acd8006004458801d20804bcb000744812208009ef0c1bb080ea,
  0x3d9bc40046080024100a2c08006080052f00ecf4800c08001a52151fc801a0801ef7006aa88004080ea43002fa0804e01d04c006e72d648015cbdef9002861a21640242082e9a90005e08010080011ba8a080802a08027d100f4ec80020472880006139d740006070cd0002803954000d2083d3550004a4807862c0f4003004d0f40008094d540030080016181a814802a0344180046080147501136480088d0a3c003408002b34a5a4c80121f73a002fa02ebe401ec0218dc01ce2d34c8012808019fd000cf8803c080024105f9b0803a01c2e4000e0800653004220801e04712c0060080c88f0001e480040274a4007407adc4002409002d100001c808a01d6a8003c2f726000e40800a3100aa78803c2685e0008e5bf29c006e12a1a8003a1c85f4002c08007c3009eec804c1d8bfc006c,
  0x80729501ce6080da0831e2b00008c80fc080035f0058b48012081f12d0001908064085167f00025880126aee9400241106dc010803ec1c003208007370137088042768c74004e080080f00d5b8805a4f682c003008233400220800eb900cff08018080153d0d7940801e0800cb56182dc802a1628d0006657c75c0024418224002a08018a7016c38801e080197922a574817644cde002980800a85008df0821232272c002e080277f008a30801a080003d0577c4800a029a1800480801c2b0456d8808c0b9900013c08182b70023e8819208005170038f480e008035b700210480b2080023b0cb040804208000b30d9b24801a0808d9b0001d880120802717025bdc8006b17ec80036291f1400a008050d50064a480964000800032081b5150000c48136bd2010001e2c2d04021e9d9df801804628680006081363f00064c807e086e4bb00019080640800035080094f0530e9000e,
  0x804a7d007ccc800c08058a3002264804c08d0cc001e080051104d2b0808c01f658000a0800c5b01197c80780a125c002a05a4e0004e1fa52c004482469c002e0800061a0896080b413df880056080c2cf00085c816c082250d00045c83da0ce680011a4217fc0136100320007a080fbc50004f4804c06903c00bc0d2ebc002e0801aff0073808026065ce400060800fa70112a8801608001eba09e8480200800949002c1480100801bd100366c807e06d32000900ba78000064007dc00060802e6f0019c88018369438005615539c00c06fe65c002a0818c2b00027880280803f0b0008b8806c080041b01cb9080ec106688002a12e3b400280802f090127148048080635f01eccc80480f9fe4005066248c00f00800bdd002144809c080151116db7c8406080008b080046301d1f101c40800b15be1a38800608a014700005c800608005d1025c708058,
  0x8033730037c08040248dc0001e08012bf0afc8c80320800859006f2080300db7400058080fbb1000ab080ce0f66ac007e05a20804120817ba3000b3480380803f67000ae48016080005314395880080851071000038800a08003352622cc80780802a010aaea480380b11c4001c038c040002080127d004e2880040b95b00054088488015e03085c004608068d701920080f6082b88300060c81aa029640009e5e2c8c00120801bd9001ae080ae08035d5001424804c08005a7004254810427a4fc001e0488c8001e0800a7b28f654800408005150396cc801463be1c004c07a3dc00960d9878015802495803fa01e33c010a9eac4000360800cf105b24c811808000c50fda9480840800b03b7d674803cc5b77c01340802d61000dc4806c83c76400ee9be2d8002408000350800095059941001a080a3e70080fc800c08fb8400300c7754000c,
  0xfcbf40018080563900d0a4800608002870b84b8800e08556f3000094800c3ffdcc007c0805b190006e480140e378c000408031090005ac80e60808477000e20811208129c700093c833e080013700b9808354231b380006080110b007e7c805a080017f080025900ed09000a080352d000474802a082307500009080145b52c8003a127d340054081b6e9001c8c801a028078001625a82c0032088058d000038802e87114c000608006f743614080380800f59047590800a080033763b6f4802a08427fd000138800608062db001c74805c08010b100dda480a819646c00c0082106d00044c807c08f94c700005482360b6030001c0807ed300277880240800e8f00fab0802608005a7357c14817e2deb6801700824965000cc8800c437b70002e0358a4003008005815cbf148060020ba400140800c8300289c804e93ca70023202aedc01dc08003553a5944801c09533400560801279008d508018,
  0x802581002de480ba080132d000f6080f0a06b0000541ac8f8001478d310001805240000580800b6f1072508014b629480018653ff8001c08008411076408066089af5500009c800603dc980012622af4000e084aecd0003088042365b7c003631145800100800fd100d998807246c8e4006e085567b0000f881540800fa10032d0800c2c96b80210080247f06df68801a244f94012c08bf93900002c802a08016750385b880300800c6d0019e880545993b0000a080269b03b2d48494080095540b4fc800a08000ef370d40801a07fae4001e08bb97500005080220801c8102a66c80ec0802965004984801e09ef980028101238005c080010d43b370802e080274d00fda4800e038ff800585847d8012e08000e50b2c94809450cd3c003e081093d0000f880121135dc00ac1fe20401c4082b1ad0003a4804c08002231d568c803c08002d72bd2d48018,
  0x80afa300339080080a9a200028080394d04d8b0805413c8780030080026b1ec28880126c204c003632b4b8006608074b901749c802408125db0014dc807801f55400a40801b55001244809004037c002a01e2a8028e13145c00ae083392f0007c081740800f6b0021e8802208014990b17a4801208000c1045ff08006080055d002d84802a859710000e080823100056c8168081069f00267482986709ec00540801997016a648078308754001a080403f00c5d8802e05e7ac007e080003ddbd17080302a79500086081e57500021480481526e4001c08228b90000cc803c0698f4004408809ab00017c80dc0800e590032dc8050080b1a9001d9c8016024198000c08070c300d38080244ed518003e01eb5c001c08007cd01c14c80120733e000200800b51055d208012022e9400660800515012e308270045d70049624e8440146080188f0031a88022,
  0x3bcf3000124fa77c00280803f5f0038f4806e080008b080035509e0c100188737d0001e247e5c002403e7ec00585012c4004854746401ec0805cbd001d3481b803f87400160b6f88004ad5d9f4051001e99400940de78c0020088f9e1000044804c6db30c000c3da67c001208067e50069788008438d280054550630000609268c0022080004f11c160803008002ab055c80805c08001c11a5868802e080006d025824802ad272d8009e1a59cc009641c7d000666f020c00a017fa84003c409494001e080ef270000f080120859f1b00015c801a0803d75019d088024448f900052080608500573c803028466400965366a000481eb9d000664af94c00a808307ab00008481e20dbf7000300924fbd00001080463af13400a80869a9f00003c84a608273f50001b88096411be40046,
  0x80078d0290e88062080096b0065d480280ccfb4001e080b3e30005e8804408028db00668080640837093000348800e06dff400a622ffb0003e11cfd4000a080f5950024c08002081b2570000d48018d86ebc0036080479903842080060803325005e54800a0801bc5003000803208034970010e4805e0b38e0002609e690b000014801208002417fef108066a6fcfc00f40e598c001e08000a7026b8080920e499400121dc93800240801565248450801808005990158c0801e0dfe7400ba0800a7f0029b0804c080071f0027d880624e68fc0036cebb5801fe08010bb040bc482bc1fa7cc030208141c500017080580801615049f20803c35c5c8000808021c7009d7880b401ce1000a2080050b06f89c80be8d18f000541ce9780038443d38004022603800ae080283f000d14805a08017770ec05880500813e6d000158805e08007cf1e43148044082f0f500008c802a,
  0x85da4c000c5a526c0022080006508001a50496810006080043f00c06c80080805a130021f4807008056b1001e3c806e08083b9008e588018080036d359138800a06510c001e0811e2b0002288126080751f003744803c0ce1b4001e08022ed022c98800c08001e70087f08054019f08001a080cf79000c9480300804a0f000554800ab81f40001e084f4210000e4809cc7134c011401c3a401f805fa9c013431f7fc015a08000c707c9c8803c080377f001f20819e078e640156c99a68006e080571301e824802808026c302c1e48044080112700cc648010080057700bd84802c08736370000c4804208680f50000f8801e42178400280802d4301c74c804808026830236f480f0080007f08000970ba5050012ddda08005608087bb001b7c80360800727044330800c0800fb5002008803401d130002a1c080c001a7fc85800180b654800300803b5f001078802802f17804f208002e70134dc82d6,
  0xb7f1400160a8768001a08010f1003b74800a6e95b00096080d2e9001b6c8020081c5290005bc807608a33b7000078801e08072fd0004ec800e08000f108002ab0190c1008815c75002780c67400084080217300f3388060080e4af0060b8800408001cd0194d080682ee2200046c2e08c039e0800dab00b0f8821a0812a010004bc815003525c004a08028490c22d0801221d2ac000a0800251049188803c9180c0004408013932244b880820800ffb03a1ac80fc08001dfd75cbc808c08017e1001a2c8012080010704a000800c3b409800220bc27400500be13f7000004802408073570006048034080011b32ac5480500815dff0004fc80120261b0009a895e0c00c6a343d00020080083f0039708010d7a2d0006808044bd0288e0871208010c104cecc801807c44c001406134c00100310d4003208009f707aa208004080006702bf68805c080003508ec60803a08002510888b480c8,
  0x800c91008dd4804c0800083022efc8044386e640010080009503360c80063bcc7000020800b47595e0481020800043892178801c0801583020610802c033f98002e57f27c007e08001c9066840800801bd30000aacf23c001a0224780136035c04032c6475e4000c080427d0077d48016081402f000720818241853400a0080092f00594c811cab2e3c000a0804f07006f30801208013270190bc80121b0eb80014080043f2c6d2080a8080038f054170803406d03800f008000e902479880987a04c8000c0800025080021d434781000601c69c000a57a62000a4b1a86800041a47b0004a09f4e402a0081bbc0058a28e8c00622a339800e8080236b1242a8838c080023b0cfb2080c008004cf1677a0804608015b501f23c808420ed640032080456103f9b8800476faa000b608007c90f2fe48018080136911365c802e08044530013388002,
  0x5d51000bc0800ad906ae28808408002695b3f3080fa086ceed0000248032080838f009928818c028cc000ba08007790140ec80a608002dd08d900800208079b10141d4801c55e4d40050080127100a3848192080030515530080789f1ed00102080eec1000104805e080008908000df2b01d1006e0819f2500072480a808d6fdb00002c801008155290000e480f635fe9800600800d2b082cf880021657fc0010080e61b0048cc8042080366100585080244ce348002069f0b8003c091b700064112d28016a080022d0c33dc835a044c20006402b398004208006b96bdd1480423009900024080202d016b48804e08001372a2514801a5dec080028080f46300019880f8039f8800588e0c3800020b47540024080224f0557b4802e08008f5003f60805a01ed440032362348027a0801741238554802c20471c007008002ab080035f00d2e5000e73238000040586c8003e,
  0xbbf59801d80803cdf0008e8807808002ab0a7238800229f3d4000a080bbb1001170801a0b43440010080b49d0023f482045386bc004a9772600004105918012810be4801f01223e800a80200e8001a08033a300077c8042082bba300032080760800f0d062784800208250d9000230816c0800e27002808807208066c5002fac80504fff640036080b65700071882c43cc260005ace15e400400866c40030080240b01767c80120800067080007f380659000c09ad700020019f900136080046900e88c8008084c9250002fc808a0800617048f80803408003a900a81880240802e7906f5108020080008928d4d0801e0803c4f0011e4807c16ecb4008c063bec004604d2980006092ff4001208003590048d88006080079d0050f4800608003b92f2290805409f13630000188276d21a3401c80800aab1334048084267d7400320800223043d6080fc266c78001c,
  0x9dfdc002208007d304b4c88002063b24008a08007f701f030800a3e157c000608003a91aac308038080c1ff000b80809a1b40bc00ec080ac1500415c80040800679006e1c802a045fd8014028b0b8005e0e4e34016eae7e0001d6436f8400a011673c00aa4d0e4001660800c5b0345fc806801b9bc002a08001bb0800295074bf1003601f80400241397ec00301d4844014a080013d07e78880880810f75000198804202bf140024080017b1833b4818e100ab000540801f39023998810608291550002dc80060803b1b00b6d0807205abc40014080be25002f8c803a084fd63000150803008025b10422708068025dc0019008029d70334e08044081d8e5001ac880284510f8022408007e13f0980806408009a9080778801208016b50013bc800e664d9800e44f19b000365bbb3c0046080115f0044b8816208022910017dc802a08005e7002b2081ac,
  0x801f75003fbc80280b84c4001e0801d4b0241e0801e081e8dd00039c808c08034a50015c4801c0871a0b0001a48026081395d0001588096080a9eb0053148004234534002a0803ec3001bc0803c08196f30015a88006223fbc017a080041b0204d880cc08028c1005010802a080017b02577c86e666edb0001c080130d00b5088024b4d7100018100002975d020803e03541c002a08000e3080062f016271005a01de1c00fc1564e4000a0800aab0018f0803008f0d0002a081351d00087c80682eca440022021108003e5c675c000a081f7ab000828800e0fdaec000c053c1400220e3e80002c08000a306e7e8801e08004eb00cdf480109a5804005408011fb0040d4802a08003ad11a5d0801e2bdc34007a0802e2500062081861e474401a222f47000626dbc64022c08043a50030cc81b8080f3670048d481b4080576d00120c80c00b3dcc00260a60900012,
  0x8000ef44beb480ce5ef0b8018a08015433688bc84ce08000c5034818801a080f42b000274801608033470324d8800e02acf400280806a7500213c800e10baf00046083b74d0000e4801a60edb00096082085100007c801208063710047c080c60804fcf009c2c800c0804207012734801002160c000c080031d0f2ea48050617d94005e107e68001205cb2c005693c398000c01b7600138080118d0097d080061f22a4002208005ad0154e0800688e6e4000275229000180801c810fe8a0801e1d6774001e0b77b800182e980800360800517002eb48042080050b0037a8801e08005cf00695c803608048ef011b608276038e7c053408024b50441148010080329900b96480aa08002410f372880a86f30c80114113f60002408009a30094e8804608002dd0282e4802abed56800140806ceb0002b080580804847014be0801e08d14e900003c802c05363c0030,
  0xdda180026080b57900074c800408022ed02724c809e0800061080078b026229001c0801a111118d080b0080006b080049d04e411015c09ed94f000008801616dc4c004a0ad5880258080087104a8e880786611a8002408003d7007d90801c637db80030065928004e024bac0006092df0002608002811309f4800c9c987401540910465000024804e01a68800480800883001c38809c080017f062160802a11adec001e69b1f000140802e0d00135880fc16039000c420b638026c0800de500929082b20813267000334811a110d8801240801567014a90800808089d1001160800c080c9b50007288004080016700ad4080ba1542b400560a1360000a042a2c00120f5358002408008bf00fea08012080e80f000234803818f00400520800d0f0064c8803c080179b00375081b2080130d000f9480880800c07001c5c80962593b000320801a7d03730c803008002bd82159c8004,
  0x8059b101922483f60803d8503cba080060ccabc000e5ea3c80028080312d0048d880c689798400320827d25000208803008006f7004438800c08001fd06a180805e0823bcf000aa480086820e4004208007370cb150804215056c00ae28e1d0003c21119800041f18b0003c0a39c800200803a03072bd8810c0843787000300815caa3598018e0ab4c4005a085853b0000e880040277b0003e08126710002a480120b25b000e4039d78005249ae8c0002080dbaf000ca0803608614ad000044800a08003df9dfb60805a03281400980801a93058cb4814a08008c3001ec882b008001b700b08880fe08402c0016c1bae0001808034d30014d0802a08002933c506480b4080dd570008ac801808002e300e01c806003aee4000e0800c110016b880d808004fd008cc880160801591007a7c80d80803be301b0b480e008004698d216482be080066503062080182ebfb000ac,
  0x23a510005c0815cb9000cb8801e080284900410c80120800815137618800c08001f3014ba0807623c8a40024436bb4006ebcf990006601c1ec00120800851006a60802e086d54009c0802fa500099c80200801c191654fc80f00800985606cd48214cb27f4047a08144e9001ef080ea08002ef00818480fe08004550c1d00800a6addb4004a020a2800480800af1082a0880120823de50000ac80160800f315b2f78801a094c47d000014802a2038d0001008dd500056082faef00022c8012602e000016b848d400360321780014100001d080004f2cffc1002848c9f0012208010930108dc8072080072710c808801208009fd00b554800a080003b08001613b99d1000c1496b8001e17e884002a024618010a14d6c401ea08000f14e570080028722e400ba08027e305ed1880a6138474010a080b249005f788016403704002408043b5005f04803e580e080076,
  0x48c0b00066080715f012a1c80c40800a63033eac8266080357b028d30800a0800c9500243c800231f65800780805855000548817808032a70061f8806208ea2400360802b4f02c1f8802803de48002027b1380022080366d00521480020803325002b708016080018d01f67480080800b9300eccc800a080025f0eda80804808247a9000090816a08008410045dc82b834439c0166080004908001a30aa2210042080359900489c8012085019d0000a88014080005303a9108060080199700cdd08142080ad530002948026030c8000a60920a85000024802c080069d0070c4800c0837f5d0006a480285690dc004808030df00642c806001ccec0018241df4000c13bfcc0062050638000c119b00034c080b1a900085881140801597001d40801e389a840026080df370034b882a40800c1117f31082b8080189b003f0080260801e7102819c801e831988004e314d2c004e0808dd30127c0805e081bc61000204805a,
  0x80187f001cb880d603ce9401741321ec006008035810005dc808408001af08002c500af5d000608015490ecdc0801e0426b4005646f14800062cc504001c0dee34010408003050550f4805407bf1401fe0804751000568826408072cb0018a08024080017542a388801e082b9810004c48082080191b00e80880b40a893000a4145768002401aea002a6596aa400c002f0bc00040801ee30375548054080025906621c801e058e48000c0800f4300b8b080180800f0705c2e080120807121000534803c0801f91037f74804254c3000018452970003c0801d9903e02880062e770c00480b9514000835ac4c00068700e000bebcd03c0056082942b000578806402fc1001b6080038f00474c81be08029bf00e8488196087464700003c805422a7e4001a080004312b9c080160801039163b0c800801a824000c18c604010602d0600038,
  0x800dc9004aa083f20800d01003c4c80c6081021700023080b411a698002808167d7003048804e0800833396a4480840800dfd3a58f4801453e4cc000a0800125283cc8802008030910005a880240806bbd01a230802e08086d70015fc80360804577004908802007fc8800120c227c5000004800a0804dfb0010b080180801fd300522080b0141a00000408613850000488246080392500552c81b80800b4703877480ae0801f8500a5e0801614f604007a08005bf018080800a080058f02ebb480d20ace4800020290e40018081673900032c809008038d7004f948046080056533f0a880b0081c591000598804c08035b7000750802c0372b80052230b2c000c0813c7900023480260800e4b02891084bc01f8580088080e4c70044b8801e210fe4000208098f50060b8801615579c001e080008903b7608024080c101006f48800e15aa3c001e080161501bdc0802e0801183000eac802a081d50f0000f0808a0837b7300005480aa,
  0x800f7f005f90803a080235304a54480061a74b000720800eef5c274c802a0800557ba3dc8809c080009708000b309bdc10030080758b0008a08020080abf50062208040080058f127fe0802c07f5e800281b6f780038080422300047882382d7818004808009550283c880740c2920002aa12a2c015a08000170e4be88054dac07001d4080028d018ee883000802089000b58802a0930e4000801bc14001e0802b3d000658801819fad8003c025d8001ae1de98c001e5a20e8003208003a901766c800c0808a5f00ba5c80104f6d34000c08016930a983c808c08071fb000994802a0803fe900d3e8803608020fb000d24806608010933411b0802a02e1ec002a0803637001c7880180271b800422f6adc001e081e355000508801e2fe4ec021c080efb300023c801c0801cc900483c80120800259054b288002317d7c002e083be2b0000488042ba053401143b829c00de,
  0x804513008ebc846408b47a9000044801808c263900001c801001b354000e01d60800046eef20000c081e761000f48801e080889300f1bc80060800551006180801ea50e4c000e0220e8003c0800e2703f5308024094036f00002880780222680034061a70000c0800709003678803802ed380028483438000ed6460c00c410046400cc080e35f0009cc83ec4cf8940046024a98000ed8cf640024080170910b0d4813c6b6364036e080006d05c7a0803479a988009008000c7421428802a728ae40020083ef8100018480422a4b400004080b3f90003d88030080f079000f7880200e8298004c077400002a315894001208000f1029d788020080121f0cd028808a4716040060080102b050aac823a08020a1014b008004027c78005c100000bb6c74080300801609260ae0803c080283f00b2b880480801ee3160918803c080042d0335e08018,
  0x802065017e8c80a450875401140458ec029a09b2a8006c027590005208016a901df4c801e1439d0006c1cc3f8001808178c9000be880145b92a0006608de740276305eb8027008007e10044c8800a1f3a94000608a1f8006014caa8003241c06c000a083b3f900069080509b9e70001e0804b0703e33c800c16fc8400580800a490a8444801e5464b000860b5c1c001cc0eb2c0066080049d3dcf808012083e9d70000cc802a08000ef080010f2be3490006963f0c00a208006cd0c9be880060818c970005f4803c080083f001b3c80141bb56c00ba0a9167d0000088166d8d284001a080183506363880640814f95000ab0805a080022d080035900840d0066082aec3000690801e3bac5400180800755145b3c80360805d790049c8808c03f6e000100801039084b4080120492cc003c148194012e080108009c08003b904b05080fa,
  0x8004c102d5008040bb8180005008025f70062e08022053cac00149d31b4007001b6840014071e1c003a1bb328003c080294704d280802c081c901000808800c3fab50003a080b0cb0007ec8038080022377c18c807c05f73c0066080008301cd5880500a7fd8001805e5f8019008001390498a880de0e793c0068081802b00028c81e608014d5034c60805a0bccb402a608006cd84c6208240080771b00b6e081320803dbb009704800459895c0060080060706255c803c50733c002a08072e3001038805662b904003408005270a2d148012080121d003210802408001250a2ca880127da39c000c080010d08001d305bd7d006c071d9c0074055c24000a35c448003e082bef500017c81f622f0500222082be1f0001748038080059906a1cc800a0809c7f000d388024080163316b2a0803caee1d8007a1058d400280800107024834802659b9d800d6,
  0x8003df07c9388032080052714c414800c01f25c000a080001d08000e50a7f59003c6c0de0000c08000f1026178801a0d07d400420811e15000e90805a0800ceb0027a4801e080246b00362080300843777000040801c0804f190039a880086061880036080035b023a4c8106080226700c18083d21f047c05640800d79455c94801e08008dd02e698802a0800acf054504803c08393df000084801e08083ed002130800606857400089075d4000608000c501b658800a0802fdd002ba480680296fc000cd6117c001c0803455001674800e29562800300800089028e88805a08005650767b480360804e910003b880900802d43035b28801841be6800120805387001d748048084759900004c833403108c0380463abc00ac081f7e100012c80500805aef00215c805801e3cc011048a0e40004081c7350006e480740805b49005474801e08118130001b8800a080018d080083300c3b5002613f418000408000b52ab1f08008,
  0x84508f0000748034084e6a300006c80ce08013ed0e9f9880e4080618b007de0800a2cb29c000e5c0650000a06aefc002a0813eef003738801a08d0933000014864208dbf0000c08000970997e8800a08005cf0033e48030080103d063abc807801b99c00023e7d7000a808012372553408084080420500a04880280805683000be880120cd4ac005a08034f100ac50800c080179b009af880720876bb90000e480b6100798009a08025d9030dbc803214db500004080e14300028880500809d010014988034092b800050080030100e560804eadc5e4013c0981b400900511a4056404bef4000c0800593047c34800208058f1000e9880520c0bf4003c080035f006f3c801a5d7898003c0802d6505d700808a080027700946c809c082b53b0002ec80720669d000520846e3700021c805c11a8840106080060d2fdc488068a823f8003cae7520000a1ab73400d2,
  0x80013308a23480240801115005634816eacd268031e0847e0300039c80660804c57000ba080060805f770040ec802a08001e700e58080240800d0f610458808c14c060009608000d307377480884e98040056080188001e08012310b831c805a08045af004a388054081443b001fa0806c3b7aa8004805fc4800180d790800181e9208001e08007c30095548078082857f00007c807e08008cb0022d080049515e8010a080357d04bd7c802a990d40003a08022b700216c802408022730050c480e608007ed002ea88132081f511000adc8544080142f064d648002976c88009a0a785c004208037c9011df08072080fd190029ac800e08001e718faf080520800151979bcc80480abd5c006c0800a850a4664804e080199900d518800e080fc410002ec8006080014b04f1c080900395e0002a01f88c00361babe0002ebbebc4004412946401240ab834001e08011391976888026,
  0x18d6f8009e08005d1086c2c80165cb320006c080125f056748810208000c501853480e658601800dc0802d9d000540815e083c00b000134839a205cb00098177e2000e803081002300801ff3000ef0800a085fe9300024c801405a5cc004031caac0002083922d00005080482336e0000a080327b003eac8002cf51f800240800925039bc08016080052f00a344800c0801dd70158048018080f7bb0001d4803e080044301f8b08064080035f0174a8800c01b0f0006c080177703fc788026082b1690000748072502a3802ce13392c02120800dd503126881a208011ab218e2c800605d01800060811a3b00012c80026fcc8800660805b87001dbc81b4a4f2a40224081bd9d00106480160800779002760803c7279c8002c080aa710071b0804208005031f6a44804e48e0b0004c080172702c118803608003293b346c8020080b417003e6c802a080591b00bae88030078d480016,
  0x8001c12b7c80800408ef66b00001880aad4c1ec00963cd268003c051080000a088e2670000548092028a78003c08011c3002cb080340810e7f0001388020065738000608f5a35000014801808aefc00120800b5d39173880700801d9f000a08801208005954ab70482b4084360100004c80a83c07dc01fe02e2b000101746300018176dc0004208013d5001b54800601b690007e080297500b70c80540808dd301026c800e07c610004c080cd310064388086086612700002c804c080205f176eec80da08121db00128082be080094f2045e4803c21b084009c0fa8d4001c08098050086f4800e0800f0727a900801e0807d8d000214801201ac20005408000f108002b30801c9000a08001fd080047f0217d50006080b111000258810848e8c8001835ca18000c0dea80004808000ad02775080120800397044a84800cbc34840042082865700021080020802be703a69c803408051f5001b84801e,
  0x805beb00522c80260801edd006568800a438bf40030080025908006f700a045008408000fb080021d0115bd0008ae17b400100801e2b0065c480360800265006ab080fe13e0ec022c106efc06800800d2b03be04801c322c740002080109100aea08010080fb750009c0802c028ad80058026a48000e0ba4c81000004802e198840003c1bdc08006c1c9a700018087c5e90000c0802a7f913400560e72c0005401c2b8001e08001e700bbcc80064d53f0002a0e639c007002df0c00140df594002e0801549000bb88186080044301d6dc8066080251900fe40800cad4d08001e0809cbf004f8c800808038d5010834801e08023f30a1b60802a10b7f4007e05fd70003009cd34d00001080b408098b1001178804861a1e8012a080ac57000264828e08007ed697518800808001df0497c88018080238300392880420800cb900355c8166080bd41000498820a03708c0032,
  0x8007c907c398800e0822df90003048046512580005c08025e10113f88036b4c37c00b4080189b044e9c827a080080f48ab0081161a032400dc0803001009c5482b4c73c54005a0800581206f0080e20800a9f0058a480380b326c0022050658000614ef5c00120800209d64358806025237800b45bc530000208028310c7e34804e08009350164b080ba0800a7b001a0c8004080009d0bc3dc801e066a38001a1143bc000408312ad00027c801e2c8020002405f4780038080325d00a2f88058080136722231880d8036018002c0806e0300065080de09846d90000148066122a6801b408002e7125a008002080025f33101c80225255280024080079d001ef080ea080f233002a5483b608003fb01295082ca0c1bdc008408001d3c247b4803a065760003e8aceec002292d66000260847f2f000134802808108d9004a348012136320002608014990016c48040,
  0x80022d0138e8807059f2680032d2c8140012063f2000160800de716f38c801e0800059080007f5d77590012084036f00006c809008032ad02229c80080801079003854822e0a25b3500000880060807f3d0036a4806407608c000e8142e800ae08056170075dc802e0800dab0941a080188c0c70007819f080001208000ef0ad91c8054080032900ca14803049332c002008084f100916c805e080010f059a78802a08006a30e2a04802a6b6850000c195af8002c036bc0007804e5b00016409df4000c0bb884001e08013270140d080de0800469004e9c837a0f7d6001020855c3900002c835208c61a5000048801a68642c00040800065080011b037b85007402a0ec00340803e8700675c803c080006711727c805468988c0006400ec00020080015d04868080c608003fb0039bc801c08057af0113048054ac1a9c007408026ef001a44800c288cdc002808010c100201c804e,
  0x8000a708003ad05615902a002fe880118084d65300013880200801a2f03c9e880540800d030ee4b0800a100003d442434800e081580004208085b7007784807008000ad0368948080080220f0d2efc80060968f00046081d0750000cc80420800a67210c0080ea080fe4d0032c480e608015490c5020813c02a91801b002101800302c5b7801740800565004bc081820802cad0005d4804808007db0b804c80a2082d03100026881180811fc9000888800c0801e250008a0804a1c9fb400040810f5b004df4810408021b502507c8010080028d080035b006ef5000e0801b83108dc08094080019912b44880fe19b5b400280813f03001d04803806807400040801ec5000c2480bc0801afb013b2c810208002ab0169b8801c0800e170c28e0807405283800a80800bc30016e88028128aa8004408040b7010bd08040081c53b001470806c1955880078081bd790000d8827e6bee14045008d631f00004c800a08069b50072a8804e09a884001a,
  0x80026901175480f84ede8c000c081707700047c801c096d5c001801ab5c002c0835d5f00013c802a241cd80022080115900c9fc80b40f1c8c00320801df900b9d8800608058bd00044c80480801d3f0068b48120022cf4004e08065fb002660803c12575801540802ddf02808080b4080b8d50004f881fe0800419c1f86c82460800dd30110d0821c08002870dfae8802a535a7c0038081d6330000bc804c095ccd100000c804439028c001e038b1800e8d1f2080008080468d000ff88076080061f02079c8014080004707f904805a08014590037f0802a69a094006c08acdb100008c800a0804e9b039210800801f4c00024d141b8000652c31c008e03873000140800af303beb88012491074001e080008308000a30b09790070080c9d900286880aa04dffc00960dc80800160806aa30047c4803808007610d663c80ac799a3401e00805341038f1c80b4080259300165c8062,
  0xa1ff800222080433900a1fc8588089125900007c800408009f5029364800c0800cf700981c803608026cb00e1608024080020b010d888054b57af000120e26d40006618480001a070b2c002404072c0028c90a2c004e08002bd61a178805c08015f7000aa0806603581c00940800b5100201c800e0804aed009cb0806a080010f05a74480503d230400f0080469d01796c805819998c02f408044bd000fe4801863f1a4003258cf30001008000df0800409012091058a76907c000c08000fb02f144801c08005d500ba0c802a0872bc50000a8801e15e4e4002c0818ad9000a34800c0804115038414804608004430a9740808c0800c5b07da28800c0821b75000070800a080105113dff480a208004d5081648800e08079400365d8110002e03f6b400320805003000310815081f310002e041e740018080153d032784804224aa40017c080025700cf0880e8145338041a,
  0x145fb800043a911000240e36280030028698000205146c00220808c5300cde080ec0826a550000f8801203af64005808b22070000b4803e080ab8001c0d72800086075d54002e13a6280096080a511000474801801c35c00240aa514000e080085f001bc88028aced6800240806c7d0003c0805a14d084003041829c00600800593002a3c804408006df0044cc80e4083acdb0006f4826a0823d1f00092880220818a2b00276c80b410db44017c01bd2400700407ac000608011c50ec5688144041a30026608069bb00b86480d210000a32f3a40801609feac004a080095901b880802808001850ae27080500a3abc9000010801008020ef0870f0801408097cd0002a880160816235001344807e080426104c920800208000470800095434375001e08001eb00cb208016080348b00114c811408016192aec7c80200854523000154802208000bf02abb8801a0801ff303cdfc802a,
  0x79704801240801b4f002400832a72a44c01ac03f64c006c06823c002e0803533003ea0802408000ad0888d8801806a5a80006029f7c009e08016c3089aa0803cd3c49800183c88480046080022d00d7ac803209e111b000008801c7334d0002a7f1cc40182080161b08b8b8806a06ff84001425614401b608003df0575b0803c0812c71000748815004d948004c080015b06aaa0803002bec00024af5678000c080023b5a4560807249734c001e08001eb08784080360801675006474800208008c3148cf0802a0800b6f0a630480ac0a3014003008000df08002770ffc9d000637366800320f493c0042080a9fd0079f0806a04257c00ea14f658009e08000e501138481ea080043f00463882d80800ac11cdc488258973f88000c08006a1007ea08010080074f00558080725e13640026b85d30012c0804045023488802a082b17b00089c8066,
  0x14ed300058080010d04f4a0800e0806e930004dc807e0804bcb007d688042023594005e3fa2d80002039134001e0acbe800d00804a45033498806608016db03aaac810e0800049bca84080200800139013180804c08008c30e6658800c080071301b7b0809e48a424001602050800c20688340208106a6400e00810ed9003bbc817e080b7d1000ca8815c0800c731b7da080740800223074c08823e0dcc8c011a080247f018948805c08009e3c9a7b0801008005c905e4d0800c0e57b8001408007cd002d50805a080023b3ff3a48028080161300db9c80320808f59000cf8807c080160f03a650802c2bf6b80088080bb1f0011b8805408002090800251053041004202420400260342d000062e3234003c0800abd0211fc80a608009f502442080b40802fb3002ec88104b66ab0006008002b31678d0814e08010e700ca2c8062083fdf30001f0803a0819cd30008ac804e08008dd009f00804a080281f0267f48012,
  0x705e60031c08001c14140188024084a0ed000060801a080017f01778c80940725dc00060818cdf000b58801808001f30079c8805c0903d00058080018d284b2080246c406800621f624400940804283002634820004eb3c017208017a50031f8800c024b10005608023ef038464801211b0600048038090005808126530001208002080033d25df3c80b80478a4000e054130007c104ce800da080b3090093bc80cc080943f002dc483a808bce3d00001480ae08029d5036220802e08046e50125ac800c083597d0000cc806608005092fe320804e0a00f0f00000c811a080024b018390801e24ec4c003c5129c400380392740036081f145000100801c01fae8005c3c9bb0003c08003554f57288042080028706a144806602a3b8004608003d7012d8c8050083eda7000164808e080010119560081320803c8900164480b608000ef24a75084300800cb50530d0817c032ba80024,
  0x1919ac00660801c4b018f6080081148f00022081172f0001bc802408030d1002c34802c4b034c001e080268300097080128474d4002a16c70800060800035080043f061355000c08179e1000244807610ccf80032629d94009607eb7800042bf5900006047e74005008018f50c1894804808002652e4294803408147e30005ac80660800be10095a080263a882c006a080ae9b00024083ec0805fe70002d880340801565001380801208002f906ec34802a0802363002958802601afe40042080143b039ce8803c548140006a0ac26c03980804e9b0057d4807208fd380024080157f0cbbf0802e100dc4001208107510026d08048125e80006217be2c00e808f3f400aa095ee9100002880fa08006bb092874800c04b9540008037b2c002a5101780030080018d00b1588070022ae8000c080b2b700b8508014074b2800104947d800d4,
  0x88afb3000020801c1af0280006065eec000e0804561000f80806a0801ab11bd83c802408007b5001d94820608b07d3000088800607963c0016c35820005a08025ab0d299c800e090292f000010801e08011ef00275c805808001a55a984c8060348ccc00063690a800ea059094012608731050000d8846a08006d9cf4aec801205488000b208042dd0003b4808614777000160849c3f00039c800e084e78002e05336400360820bab00030080741258480028207be8001e080580f00c504808608014cb00188080f4c6efe8006ebf47dc0016a6869000140801b91013e6880240d98a000780802b6d003890800408007db027618802c08001c101fab0818008002651e31f0800a08011453f2cf480420804bbb005ef880d2079e54002408001b70a1c7c832a02d0480018080089b019d88805608040f700047c82c2082647f000528802008000e308001cd0c0bf9035a08301a90003d4801c,
  0x1ad300005a08007ed1b17c4800608001cf033cc0805a83bb84008c053b24000c0805c51000934809408000bf02f6ac801208000610800151057db100540800e210022c8801208003d11cc71c8044080099b01271c805e0814c8100030080ba0800eb129202c801e0803cf10127b0803203dffc002808008a54107b4810e0809e27008880800cd3060801ee0805f77000cf482f2080029304a868804237fd1c00cec3336801c60807e7900084c801a3ea0f8004e08002b30066148006042be0005a101b4c002808010fd00ad94800e0b2f000022080097100ab24806608001c1017d30808c0800bdd2c8e3880040800b237f4970800e08008ad00476c804cb0f6ac002a100000db5b288801252d3dc00d808001a3080040f014e8d006008005c9007e5480660800cbb004ba88050080059f01382880761e819c000e02524001e65663b4049c080005908000c104194d00a208003d1196968813408011a73475108012081131700160c8006,
  0x803079005ad88008080015d13fcb8808408001cf01c720801c080468b018768804a0801f97056d2c815a080017f01c3e080180800c0b001cb0806c0800abd017e3880a8080280304b1688494080654b006be080a2082e56500092c808817b34401940602240006931c280082080073707344c81922b1fd0000c080051500445880143fd870000632b6e4001cc430a400500ad53c006a080152b02cb0880d808004c12a57d880aa144ac4005476a5c40046080483d000540801a080003d08000bf03cd0d0012080d5f5000db880101b6828005a0805d470003548128080052900f26c8540080047f1af864802e9367c8004444056000040806ae10010f8802a080004908003df05d925000e27da780022c69a5c003803421c0390ba7e44003a0800175010920800c08445090001688078081f95100007880180642d80012080518f005e5c8032273c20003a08169490000b4802c5f5c0c000a,
  0x815ea700014c803c367db400fcae98540016b479b0002a17a6cc002c059794007808204eb0001dc81f008197830003b480383923bc03784bf70c0048080188f13b71c81fe08003350383d8810658725c0096046e9000060808ca700c174802c0801cf9001e1c80160800359014ac080060845f53000474802a0ef160000608005d1922374805c033e14000a0800337b83d28806c08001f3007d10805a0800377026f7c8050098132700001c80524120f8002c08000c10de160804656837400440800773014204804c3d50fc009608005cf00478880560a778c029a09f8a80066080010f0109e480a008023f300105c8030080151f005e7480120d2318002c08004a902efc0801008009a90035a080141114b8000408764ff00009080083a372000cc0288b8001e0283cc0040080008b0800551058a7d00060800035083d008024495a9800b40837a210000f0800c,
  0x80025f00b64081b60844c450000e482be028818002c0800397041600805a2671b40028bf3ebc002008005b30a09c480340342cc00240260940006048000003203fd4c003a084ecc500004880a8080077907627880360801583070be48008a0925c0060991fcc000608028db0127d0804e0800071029654800633e9780052156954046a022330001808047830005c084a40801df509b698806c0800f174dcf608064081f83b0000788048046338000209668c0022830580002a08001390fb61c801409a1c31000014800c4b559c0028155cdc0026080025f078d708094387be800320803623000dc4805208000c5080026b019321002a0825039000114803206930800105e1148000c2bb150006e080b70d00b2fc803410e024000608000a7388aa0800203c7e400160a4f70002a0800fd10190a4801401c81c002e0473880026,
  0x81d003000a3c800a02a738003608000e51fd55c801e3271b0001808042910003608066081a6d70008348012095af000060835fe70002ac820672ae08011e1acb1400d40859dd90001548040080063d004284801208019a300d530811ac49fa4000e080058f13f54080400800fe9002640801a1b7c8400180804d1b005ac4801c084ce1700003c801410e58c0036160150004e5a2654017208034c90012f083f208000a308002ab1150f5004e080615500695080340806c19003a0880560800097080035f036d05011a08000a701f0b8817a4b23ec000a080160712f240800208001af416414804008002f90b69ac806e0267e0002202304c005608028d9003290801c082eafb0007c8801e02de9400301fe99c00080238f4000c08633d10000648022080033704d4f080428b419c00080800cfb002354802208002bd008118804e08003a1060b1c804a032e48004c08005db03129080c0177f900228,
  0x554bc00be08069170028f8800859af58014247586c001e08010f101171880080800107c7a708801605daa400e0065c2c01120320e8001293f9cc02ca08000f10a272080560803ee102a1ac804e5c7778006a09456c005408013c300555c80322300a800100352980060080001f16e1088096080076d4284848020055da400640801c4b04e15c80200800265038ac4801208047bf005440801e0b70c400760801e250178688404099f1e7000010800a0d6c14007415e4dc004c0800119058d04806208045a3016d0880407d6358002602eacc0036281000040e081b9bb00010c8024080017508405c802e45bac00008080176309d0708010a38e100084083d3d50001688054080042568436080ce0803b9f0410148004085de6b00017480120325f800300800455010428800e2c928400d208016970014f8815a084e38300003c834a08012470142708012,
  0x7ae240003a080db3b006d2c818c568f14010e080008b03c408824e847bec003c084b2830002a480065d5c98004c080017502436080d2080457f004074805008041f30003d4801805866c0018aba3b40034080435700899480d208104890000f0805008524e1000050804e061da40084080245f0161fc803c08009a30a45c48012346090002419cb68017808008f520fe68800c087fd99000180802008161d7001dc0802e430cec00800879dbd00004c80a608002a510c0c8801a08009f5002fbc801c080642b0081848038064a6c001c08003d71771ec801208000c108002c5041821004a0810453005c5c809a6b5f3800ae08008539e5af483c26cfb480024084df0000a8f58cc001e0802795010fe0802a04470c002608023bf0a5280808207632c00c60802f4b072b10802020ca100018080005904058080120350bc000606b590001008014cb003b70813466e25800a2,
  0x28500000e08009eb02f8c4807e15a01800783429e80124080010d01d6d0818e134df4000a01e780003c2431c800cc852510008003581000ca08203a1000cb4806e0800af300880082562d977402b2ac15b0001208001cf0c92ac804a02a0b800120235240006080901700249880be8c46540002b1eba8000c08025cf05e090800c0a05a95000008801008004cf012a9880660800c07037b9c800208001df04f7f880180803bf50007d8803403b1f000321adfec005e0802027000b108270080ac4500363083a47e3cb8004e08003f505efdc80660e38a0000a081331f0003fc831e0d1fd0007208096fb0054548050080371b0014bc80065f134000240800c41013c28800606dd6c00780802ecd01453c80040800133080065b00f5c5004a0813c93000160801e0807f13000cdc80340802a4f0015cc807208021a1026aa8802c196880001808001eb009d708048,
  0x2f4d04004808028bd003a648010080045d06de0c80180801079003d5c800607f710005c086dcdf000038800a04125c00200800e21019114804205848000660800049080051b0359d5006c08ce1dd0000148090092995f00001c800a0803f3d01a1d880ba080035b021534802a08000c70e7d20801216bd2c0002080015100f3c88214116130006e01f36c011e6799680372023afc003e7013980046082c77300077480cc992874000208004a307fb7080a812cfe0001e08008db004a4480281101b4006608009850145c880c008002511f81688014a013e0002a0324d401660a4e800008720fb0003c192698019c081540900024081ca0830f23000064800c17ccd4001e034868003c91256000340801bd9144e5880080804eaf000ad8806c0800bb7478e70803a08168fd000114801a070df8008a2b1d5c00a60806d7b002f888068258838001c,
  0x8096350001c8804e0800d857e9ce48044080267b0022cc8036028ef8008241e9a40008053d7c0058099d14021e0800d2100192882ac0803e4100bd50841408003a1881d3880ac4efed0001225bc540018080116f31505480c009f285100000c801246fe480032081dacb000a04803a0802a5f000960802a080122b00c4bc8024834984001e0d82b80036d7145c001e0800371005ca080260ca274000c0bf98400960386f0002403689800460802e0700194480201754e4002a0801ee3001be880e2080028d0058bc804a080295d00eff08006167b0c001008009f700c2648060030264000c0b9f1c001e3870f0000c0801faf01cc08848e4bd3f4042608009ad01d1d08024ce71180004080031d08880080380804a6b0100d080ac0224e8000c171360005c04ee9800f408000e507128080180f9030002408005ab17f5c88086,
  0x8037450140c0806c0806e95001a68818a0a974c008a080079d01f5c0803e33830c002808002230176f4804408002b301348c804c0804c330145a480242d1e540014080348b0007b480b2080048b00ba0080600cfb40000e0800d55246f2c80ca08008f50243f08272080277f008b24825008001e7033b7c800675ea0000666ad934004e08039fb06d908805008051790018c88004d7b47000420312e400427d4078001a020a44000401c5b40006080035f01e960802c1629c8004e0804f75003cc4805a0805213000308802a080092b0064fc8030080292102d814801e042ae800121db7e40102100002f284020860604063c00b81575b40024080c3ad0025bc800c08001cf2fee548048080812f000444801208024b50074108014172748000a875f34003208000970800359020831003a08003d18380ec8086080585b008990806a0800a8508648480020728480094080010f080014b145411000c,
  0x804483003f80800c08024bb0c50c880220807321011a9c800608009d900c1f8802608096a1005b0c8012148ef8003408000b313b0c0804808362990001508114080033d371ce8807a0801fb5001b2c80760862df7000078804a0800b7b00194c804208006413b7e50801e0800443004f4c8052128250007808031c70006c0833e080191b21bf8c8222080008b080055d033801031208051490025248046071df0001e0802881003abc80060808a41000438806648828c001401e2a40010141f9c001801ed2c008c08001fd19a50480820803103012ee8804408003a10258a0800a05e34400120809eb3009be880b60800ed10099d48016080038b00927080740803ae10203988010080003b080064904ad49003608196f70014ac800c06651c0068259ebc01da03a3c001babf41a4012c080017f0b1684806203e4b000400800ce50470d0802008000ad208b50806417e9c800120800b1b08b2b4802406dc740038080768b0025f480c6,
  0x90c3fc00801b08b4001e07201000125571c4002e080008b01f9b080689b9c00000c084d2800540800277009bc0806c04c1680024b775e000540a73a8000ab0eeb4003c0832d5500008480626157d800300ae7fff00000883f40800b571026608044081b6a3000218801e0802e1f0291ac8006081074700187080061b9a5400361644980024080128f0eb0f0802298613c0050081066d002284800a0800fd3004b1880428a6a740012167a90004802472005cc04b658000a08005cf061f7480680d1f6c000408003b300d464807e079f2000aa0800f070a8a6c809c096694001c048bdc008a08000c70336a88066080834d0015248024d656fc01441a5d64000808097a5000884800ac833b800980800709002c68803c0b1fe0002808000ef0219f0802663430400520800511030ae08032687f34001e,
  0x805527002d008018080928d0003908012d30404061a0801f0f02628880dc0e91c00224080872f00753880a263c7640024080009505cddc8004557064001a201bb000128030b4001864ad7c0010080094002440259400321b29b000940801cc900a9f880c8081883b000cc8803a0800f290b1954800e19ce88000416824000321370bc000a086b00f0000a8800c6a99b000780477c000d202dfb400125b2468003c080403f0073808096080092b06489c805c5d1e3404907950e401aa080e94b002fb8803208003370077a4801eac286800a808003a102a898803a0807efb002f94802a0803941001b90801408113db000128804214a7540004080045d00c54c80ce0801393007ca0802423ba3800060802a9700a30c800c0804ac50032a4804c08013370065dc801818627c014a080112702d6a88042080f4db0001d483182a9fcc000c,
  0x3e0d000c00801a69005670807808001996c6cc080d80802e370830d0803c02de2800a208003c7738534802a75ab000038080ca9f005c9080180800b5d062d20801208005d1850124808a044bb8001e727a84002808000b522d6dc806ed676c0003c0289180034080040700f960804411c2a80048080042703ddd8801e4e7064003c01e53c01ce0920f8010e0cb90d7000004804e08001151b1fc084da0800959004b5c801c1f101c000208001390733f0803a187f2c003606b79000ba0800dbd00209480bc0685840028152e14002408011ef182454809c080060d00c0e480120801951000b708068b35cc000120801df90d32d480960800abd34b9d080160803c970043148030080326b01737c80b6963fb80012080020b01bb5c80042ce7f400120800751067ba8800277b6dc00f6080006b62ebe8803a53766c0014081f7bf000094807220dcc8001c,
  0x80059f00cc6c800c5daca400ba0b6c10009e08128e300016480ba3e8880015a0803ffd008dcc827e080022369c7f08180082f27b00097080d80805761017360802a080026b7e74bc805808005ab0042b4800e08039bb061700801e17ab14000604b298004608008adb68fec8066029d60000c0914f8f000018801a743ad40040087db7b0000cc808408017e1000c3c81d4080af6d007f8c8074082293d000eb4803403161400c602b7b80018896508003804316800540800e71162440821455963802180800649005d98801c08005db24b310802c0802f5100d3a8804e080349d00071c803a1a5f38002a100037102f904804e367ff8008c067040005a11e364003c83dd2400ba080427d00056080122a76e40052030ac80038080108503c1b88234086016900008081d20800c61015c8480de08020b90bd4e080de08008f92aa05c8050193a14000406a3140246,
  0x8063ef0113ac802608012b501270080160a713c004205ddb000320806e3b000a94800a08023d50047888002080f2bf000154803a087189100012080b408000d32763a880180ae558009c080c81d00723080c0080622100a23080180803be10044a08012238194000804926400c608001fd17e0608004d9e0d800088d3d580028296b980048068e68002a30e5d40032080042715497082b60802e39007eb4815e026c4802e008000df01b5b8819808010a53d7dd880500e7668001009a578004208006f139a3ec8024080374f00bd24800203b188000c055bd0009c1e0208000c08013eb0e1c20801c0802cad04873880260bcf74002a080154112f9588018080001f0800029cd48d9001008000bf096ac8805c0800eb1492680804e08000e5ab51bc800c14aa7c0006238b4000521421ac001e080125317b560800222fb7c004c025be401280807d45000284801c,
  0x8000a308008e9019f15002a08002e3145020803e0800d3f00220c806c0c430c00100507b40018ac1664000c08006fb01f3a4836c2283b400300800a9900e46c800e80c930003c0af4adf000008802a0823f9300028c80ba0801b83000b9080160800347006bf48044190294001e080005923c4e0801201f3fc000a0801e49041418801485b5800028080059f62dd5080920800493501f5c804e0802d89003b50800608001f302a58480ca080085f0b17b08162080f8d700216c801408021e90996f4807808853690000348060082c5fd000b54803614b53800040276c0005c02ab98000c0827e27000bb0806a3fa134005009254c003c073bdc0042081e84b000080801c08d258003c99f2d000260ce914004e0b1327d000008801008040a301429880360f6ffc00320801da501a7c8820481bab00288088b75d00002082aa0805e07003894805039c14c00ae0800a1f101d708022,
  0x6203400185fe44c003c044cac000608008590025808048080028302fd3080121d8b0c000c08001bb061e6c80620800b93266290800a03c83400900a971c001a0a62e80058080138b01e198802c08005cf009f80800a17469c00080801499008174801208009d9007f188042884f0c004c3db9cc000202f40800242c8c900006080031d26b454800608593a7000028800a0301ec003e1e942800300836f350004888028080e2bb001e78802008096d1000238805838e758008465538000507f2e6000600800949001be0821c08127850006988180141c68001213b2bc008402af5c005a081116d0026d88058080009708000e50208c9001e3cd8cc001e08000c508001151be2210036ce95d400060234d8005c1198d001c0080007f815970801e08001d3158664833660ebf8002008525bb000068801c08024c500201080084646000046,
  0x8013bb0e1054800809b4391000014805a9a7ba800960800049080029307df3d0066080097100692080100800133a172408078080254b00093080380800bb702c3e0801e080166d003bb4802408071630034e4801c4e894c00ea8dc99000121ccf14001e04a970004808000df268620802a0474e4008c0802719006d7c81c60801b730008288096233334006e08006073d16e082ca024a94025608003df00b22080480800c9d00b2b0805608001bb08002690209d5000a16119000180520e000140c5ea8002a0800511384ecc80a62152c80002235a0c00660800e570087b8807e0872953000064807008015b5093144802a08c130d000048804e08212cf000234802a048c7800180b6ef8000e39303400060229d00040575790001401ef98003008004bd01f65880940800373123c60877c96d808001c0800869149c1080382f26c000d20521140016340710001e,
  0x50a3800b2ae28ec000c0800a61003bac8008080059544a6c48004a053cc0050080013d21301c80221a1660008ca148c8000a03a2e4030e90251801b667ba54009c0803f67000c6480ee957c7800480f88f80030588d08006e117b0c00a0080007f02994c822e080127114aff0802a080227f0017f4802047d6c40024080095f0173a4808415f254001632dae0001202382c00260801b3703de5080280800493d8efa0801878bd30000808014710010a080de306064004632d01800089944980046080206300726c808c024b8c001243db40009409b748002a08317a500056480360997cd700001881c840003801040800dbd006a40801e0802fc3000dfc81b00802ff50013fc84bc081bb51000c048004257f6400780825d65000cb4801e242f88004a0a83ec002a37175000100800371008bb0802a,
  0xc25b3c003008027c100066c8024084339d0000548072080069d008820809608002770c566481d60e3a2801741e06e00282054bfc004c0513cc001a03b0f000040800d1300238880600800bb924847880143affa0002408015970016588036080ff2b00041c804e035ab000662a541c007e03284800580800043080004926551900b00804d6503bb18806a418e6c004e08092ab005c88801e279c6c001e0801e6d0fb610800c080040f0182b8804808008417f57f8806c860b5000300800737002f10812c0802eeb010908801a04a0e40022062d60001e028ecc001401df5c0016080031318b190802a08012370215f4802a173fe8001e05307c005008026d50051ac8088080009d080038b0a3df5008a08058ab004c988018082a1850000d8801226df54004803f4a400a808017230ed7ec808a0800fa749c7a0800edc50440016535998024c24b7c00014,
  0x804937001a04806204a5e80016088f64d00003c801808030d102ae64803c701e74013a08ae5002682191e00260080d91b0048e080940804f910007088036080007103c36c800608008ad3b7180802c041e18002208ae8ef00008480060800295726408801a5cf42c002a084c361000070800604ee5c002808473f90000cc803e08ede8900002881120801a2d1663748114080a213001be4808c0806df70003d480b40807b3b00035c8198080cbd500055c802809a6a4000e08114dd000110804e0800859002fe481da8fe64002e23bb1fc007606081000b6824cb4002847e41c001a2ab7e00046098b6dd00000c803608726df0000a880aa084cdbd00007480340802681000804800607dbe0000808003b351eb708004080325d00ebf8806008007552a53588042080375d002cdc800808050d502f054801e17280800761073f40090080019908002dd00dcbd00320800b150b33c8800a0843aa50001448024,
  0x802cb300055883aa0857d2700004480280830c3d000054803803ccac0042081ce8900076080900805c75003b80802a08145bd00373c8252080703900060880180800e711851f8805e081155500018c8048080066500791481280781cc006c08022090433ac8060083753d0002ec801009095ad00003c8078080def10003fc805411e134001808011d10070d4803208098b90002c8801608003fd41832c80140265340064,
]

theorem S0 : RSFrame.seg 52999695000000 52999695997600 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114104500010454550055404555144514515544155155555555551515145145105145451545555115144115545145541555555155155145545545544155545555515055155545505145555505555555555155155554115155155554151144555545145555155115155545545545545154555555145545555555544545155455555555145555155555155555555555555555545555455515545555545155555555545555555555555555155555555541555555555155155555555555155555555555545155555545555555555555555555555555545555555555555555555555555555555555155555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999694991808 0x0 D0 7666 = true := by decide +kernel

theorem F : RSFrame.finOK 52999695000000 52999696000000 52999695997600 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114104500010454550055404555144514515544155155555555551515145145105145451545555115144115545145541555555155155145545545544155545555515055155545505145555505555555555155155554115155155554151144555545145555155115155545545545545154555555145545555555544545155455555555145555155555155555555555555555545555455515545555545155555555545555555555555555155555555541555555555155155555555555155555555555545155555545555555555555555555555555545555555555555555555555555555555555155555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999695 * 1000000 ≤ n → n < 52999696 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999695000000 52999694991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999695 <= b) (hhi : b < 52999696) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999695 52999696 RSData.cov b hb hlo hhi
