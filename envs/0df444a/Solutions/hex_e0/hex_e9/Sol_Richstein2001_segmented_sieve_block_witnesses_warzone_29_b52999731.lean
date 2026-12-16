-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999731
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:44:01.238738+00:00
-- url     : https://prove2.me/submissions/53d010cd-ae7b-4ede-a795-ed86fbdc1884

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999731. Every even n in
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
  0x802239004c6880686907d8003616d9cc002e080013d076440803c0804b6d0304c88018080259d0331c8805008024af0337b8801e1f4cfc0048180000dd2e254801606a500006c08002513857e8806c2a71d0000e0804067003c2c800c080023300679c80880802f0b0049d4803608005998783a0801e507b4c002c0800805004444804628e780007417a1480004080b5d500621080e608000bf080018d0179ed004821e95400e80800347080080f0064a502ea0ff6d0006a0808777004fa4810401a94400a863e5dc03e823e9ec003e087718000a0e157c0006034c380002c78ac400283841740026080046900cc88801e0801d89018434803608005fb0408108018080037107d480800a080e32700108c801848d1340024080062f0b6f048042ccad10001808001a300e9408020625c00003408007d3347e3880800f99e800460800a6f01854c802c08003290247dc961e,
  0x8015832c17cc80300800e6b1fa8fc80dc48ef1c00480800c6102355c807e08001010847b080aa2cac7c0004712644042e080279b001e888030082fb97000a18801e24a60c004c0ea7ec00323578000046a391c4002408021e512f204800610000590943e080300801d3f096540800226b2a4003601cfd0004e080a625000464806c0911ca7000014814a394ec802640800dc9018680801222612c003415443400120801a7d008610809e36f92c001008005170bd15c808a080003508000e507992101a601b01403581e927c00260801597010178802e53e0ec0060dc9344005408026350041c4800e0b598800345f93d0003e080074f4626a480a00802593001c1480240c7c5c007e080006d0800107033e7100a808008a5043380800823d25000163ce0dc007a059110012007cf9000700229b0008c84a5e800540803a5b031910864c,
  0x1843e000bcd51378007861b308046c0800347178c20803298ca74004031d844003608002bd01ef30802a08001a301a3c48026080517101cd50807e049c94007c080d5b90005c4820c02cd7c001c080031d09e2148008118ae400220805d41007308802a0814f4d00282c803808000d30800443021a0d000a08000350800119367e0100080d5670006602ee14003c0800665004e34800a22891800620f3fa400a0054954000c0cc90c00500807361004664804808000c7025b8c806403b7e400385fdbb4002e0cb56800360bd1ec038a08038d502980880d808048590155b8818e0806bff003d9c80820800115033648803e0806b5901282c800c146bb4000c080ac8b00039482fe0802afb0bc34080320800065114d9c800408004b1dcbd44804213ab50001408661d30000c8805208004bd049f148066080003d0800a7b03a4890062081292f0017bc801201f2700040080010d031050806e,
  0x383eb8007e1dd5ec001004dc04002608007cf48c4d0804808a3baf000040803a0804e91007a3480a208235130001f880262147cc003445a83c01940801ca50591a480e206eef8003808000ef4b8f9880360800b2d00529c815c081231f0009ac862a080064d00d70080480800c41001490804c083dbf1000198806608000d3080076d018a75000e08185690001f0800a08023c91213a4804403f7ac0046080071f3f8aa8801e07adfc0006080009d08000b50916810006080148d0b939480241e567c000c0967ec7000024801e4eb058000203f7c4001c08002c5080083f00660d00020801ce1007868807278655c004001ad3c00aa08001e7008ce08082090ec40006088ad21000030803c0800119022bd8801e01c29c0038080033b06b804802e080963b001ef0801408093a7001bf8805829bf380098080052f05f39880040cfcc000600800191025f80801e0800233080030501a00500780a6914002ac8c1000030,
  0x3ac9b800100cd5d800140804c210038b0800608001f308003c7008625008a08032b30237b08004080007f080011b05d799006c0fc210003e0d207c003c0804e0b00068c80460800611013b9081b8080062b14a580812c02bd08060c3b6410014208009550411e48012b1c948004e0800f0d002de480240b832c0024c1f7dc002c4447fc000a08b3089000030809e080047f027734800606359800280c79c8005c080010d32a280800c08105670001588078083784f00030880d0080079f2b8c48808008002330800445013a490046080a0b7000c9c800265e168004608029d5000e4c83d4080043f00bf54802208010af001290848c290208001808014b107b8e88006080501d0011f48002081fe85000488805208193f1000e7c8024080220f00069c802408276ad000b64803608002c59e58488002089314001e080083f047e28804e08005770dba1c80283b862c00360800b8d007ec080500801b9d01786080a208065c50061048012,
  0x31bc90000608009d907f3d48098080403f002864801e080e3230011a884f64a2b6c0048305754008c080a26b002bcc808808007b5007d04802c0801b91000df4800a2219b80066080006d926f7c801211c74800a20857a57000054828e080069d1249f8803c0825e4100054080200855f39000280804809538c500001080060746ec00600b32b400249d9d74004e7648c0004608036d1028cec8032021df0003408010a50f72d8804808016d3000cd8804e081b72d000654805a080a247000168802c080016100f790802e080087126f19c81ee080993b000b988748285858009008072e30010988024238f80000c0800fd301aec880200801efd0029d8801e08104e70001c4800608091f9011f60802a0800eb905f26c801c080109d050c048038080028318193c806463254400380814d7900026c80160800a75001c80805008886c3000020801602e0bc003c080071f00728480a80800833188e8c800208036590067d88018,
  0x84401500004880e408002f501c770809e0802ff505cbfc802a08005b317f56080ee14bd4c000217b400004250f2c4009c0803029027dac80220800175087600802c08016690019b8800c0801885007db0803c080b201000f88804606852c00500318f400d8177c44001894c1140006080045504e20080302b29a0005e0802875001cbc803056dd44001408000b510a2ac80181e7034002e0287d000020ef1ec002a01da68002e08000f1056acc802a08002c5024408804e080004903267c80840800b4700267c80ce03e848002e080015b00d26c80860800043123160854a080073700207c80260797c00016080092323adec80060206b800b008001a5099e488180ba95f80126080217300160c801c0830f400307313040054216ce4002404ffd40050ac418c002a021ca000180806fa3001eb08028a480e000440800293039e388064,
  0x8296ed0002f0801869536000286e2bf0002a07ddfc00120801ecb01c578808c0800287080083f00818100600809e8f00f7408054080032b031fe88004028cb00012c962c4000e1fc2d000462bdfc4008a0800c7700831080421e006c003c080286102d804802c0800827721f1c80122b1ee800b208135590037bc80c00813ed30000b481bc02cab4020608024d7003fb0800c0802867003e78805e1b6b34020a08013190242e881d409a2c0006008049e10015008092081c4270000dc8030088f11900009480460800257086eb080980800097123f40803a08bd307000024802008029f3084c74807c083d84f00039c801408035ef0019fc800a08045050007688038094947d000028801e080071fc4db3c80720801607002ac88042099b745000014801c04665c0078080276b023274806822508c001c080069d1d63ac81e806056c008e08a228002c08081bb00d0d082020801b2f1611fc81c20800a1f00166881c8,
  0x838c950004c080244a79c80022080083301bb04803c0801127004b9c8038081d9dd0002e480041a6a840024080003d08000b5083f7d001212cb58000204fb64001c6fef1c006608001f3008070801217c31c003c632fc4000c07bd2c00480802443066564804e0802813000c308062041b4c020413fd2c0226081cec7001458800608005f30039e480300fef0400900806fd300051c810e080059f014a9080bc0800815099fe8819817ad58003408047350122a0802ca938e80082080a63d00069c805008032cb0025cc80d82668e4000a08000a30db060802a0800581372a2c8056228aa0004657747c0078032c7c000623bf0800440825fb10004d0802a405284007603ea90001a08013bb0034ac80220800a93013ea880320ddb0c003a080653f003840804a9600a400940800c4115c45c804408001e717ae4480340800097033c24809e08350dd0000c886e4,
  0xaf6f90000a080132706f504800e08024dd043460801c667a580008080020913d008803602e3ac00460c52e0001a08000e522bba4801c16bf3c001a08c30df000040806a0afd34005c056d6403a825a14c0082052020005c0800bdd004b2880462c8cec002c5499140006082ab1d0002f88022054a140240080358f00bbbc835a082f86f0000c0801e0f411c000608078a1001a58801e0846e40030b6dc840044096adc003616fec8000408037c9000c608018088834b000150806601a4e400ae021a68000e0800d8d005ef480160800185188dc0805a0800da32531648032080cd3d00041880600802345016738801e08c59cf000014804808065f30002cc80120c23a8001208000df16cc9480420966051000010827605df4c01540800fa3009e7c81709f226403a80819dd7000a8481080696ac00b40d4a3400280826b6d000d448002,
  0x8003d703a41c808614eb98001808c648001843ef58003408001af08009a3009961004e1c07ac006c1bf51c015208818e3000068826e0e1ce40020ccea8c001e3cddf00010a6aaf0005602c6840040036144018c6b6fdc02ee0801087006ab08060176f10007a0e9294002801bec400a208163f1001bd880142142800042081c5df00008c80720802d61007d9880400845f37000108801409c0a77000010807898ea8000d8043250005e43ed1402cc5ff69c0012080041904631880a80800e9500a7088072080109d2b7a5c8094537e6400c8200c3c003a0801039001c98806e01f7fc003002717c00407ebc94004e080030101a22080a231265400746faa0c000a663c6000060800a214b374480bc0d35bc00fc0cbe179000004826208006bb0039608024080094303397880da0801b410270a4802a,
  0x16fe20003c080006182a3c880542537c00028393ed00002080640300026c801e0844f0f00019080906c60700024080067f002a08800a08000e9010194806c1e615c0002278dc8003c08017c90198208048b6c1b0001c0800af30ee27880aa0802ec300067c80a2080025902c300801c3a270800200787b800e20ba72c003e08048550006b8818a9275dc01760813f6d0001288064073680011c286e5800240828729000d008006c93ab4001012e6ac003008005db118074803808047c302c2648022842dc0005408017f31477c8802008028df02f9c881e4081b8a700015083d80802eb705fb208030080006b080059903ed01000808030b9002750801e0858cf10000a48006021448003cb32850001c0800407005418800c08014b7002ca080300800665010c80801a4238b400460800dff01a340805643462c00181c327c00f60801c13001b9881440800cfb79a750817e,
  0x806ebf002ecc804608009d9006108804a1bea8c000408240190008c4802a080aed10054d8806c0282c0003e080023b4354548004080329f00ed9c805442b8740086229ad805700d44980040101cb80048080001f1086788012080020b039c84805008017e9010dbc801034ded4001804524c00060806079010a88801a080078b1e2b8481b6080080f21add881ec0801a5100320080220368340060080011b330aa4808c111d7c00720800257007100801008007f743eea0800c3af2a80006080fe8f0054b480a4a27d9c008a01aae00016089de400120800a6f001d10807807152000a4080023900a3d8809a098c34006025638c005601b8c80012080819b00092c80520863dc90000f0811c024da801ae0809b770085a481ac0409c4003409e5a4001a026098013604b3fc0342080a4930001f88012085d4c00080800bcb0021ac8072,
  0xa69c0001609d459b00000c804ea242d8004e11d564008c044b4c005425f23401808ed83c043009422e300003c817a08008dd057c18803808012fd01c9b8803008183b3001e0880060800685004724805e2663100044080013308001fd02ba990016080020b054fe4800c080079d00309c809c080047f0114548002032a08000c0801115016a50801c080f65b003948807825a2c800200fb048004208005110fe61480820805b0f00b220803e096454000c0807c1b0007c4802808005170263dc80121ccb4800080806f530010b8802a14f85400122000005ccb89080d208be24300008c803a7a3658004a089b27f00004480a61a6988010a082c6f900096484fc719364013a082bf37000bc880540cf730006a080021d01209c81020814cff00094880200b58b4f000008801208365f900005c806a0801cb7018720804a080116f1b02d480fa0800c890567d8801208033eb036bdc8030024c240020,
  0x24b7480038183e68000408000a79464a0807e080183b000b0480900804b0b008c9480120800c5b4f0c2080440800655003b3880760800ef9016ca4800c080de590010a4801e0800b9b11f418800e54c48400460800a7535ac30854e0803ba702689c800c0807895000eb4807c6d9d940074041f5400180a1b7c000c0f8a5c0064479424000e2f4a1000422bcc6c001219db280034023fa0003c0800ed50016f880bcde2350001657d4c4009e08b831f00008880a653f70c01ee0800119020860800653faf4001c39153c004e080289706fcc08030080188503252081323689dc005a080049d005ce8811c6a1830019c0800557019758800208000b323b81480d8080097700217480600b97dc00b257528001e20807d9f001b7c806a0800059080014b0572890014391840001c165978003e8ae4f4003a080685d00049880020803a1f012584802a,
  0x8b4d0003c03277800440802593002a70804608008bd1b87cc806608028c1012fa8801a0cae2c009609206800d008011450015d881a00adb9cb000008803016c138011a0807bfd000bb48022080e177004020802a08001df07b69c8086c6eec000ee08526130000fc805004527400be08016150a4a78803809e89ff00000880d8081399f000c38802208003b9246dd4804a0800b930ad270807e13091c0084098c9c000c0c5c4402aacbc2e0000608cf8db00003c801e08000e30f57a8808c3800002b75fc0c06402848800860783f401de0817573000db080060818ce3000204807a09bff0001e080bb9d0018ec822e082c81900018880660800233007094800a08018d100e8f88050080098500dc7880040800059080026b031f5100b4054378003c04bf300026a3a4340046080006527847880a80c7d5800020a6e2c00f008008c303a814820e08004070800751005b9900ce0801357009cec800a,
  0xe471c001801a09c003408035b70176c48026b6ce2800c4080040f0da760820c046cb800100fa278001a0867ae70000dc802a4e1360004e08099cd01000480a24b35800006080033b06aa148016080083f5e9458816210140c007255f9e00212080f2ff001934806a02bf6801402323d8020e08003fb006fcc801e080002508002ab0a8751004a05b73c002450f974001c332a24001e080ba5300048080b00800e3503f620800408143e10038888018401838007e2bf8fc00180800d2b004f5c80240844ce900023480600800c0b0160d480ce0812ccb0002a88064168870009e7011dc01260be8c8006c081d6f3000230801c08000d3144e28803c0800a9f43164080aa12b8ac00ac080619d00038480d4083e6bf0004ac8006a55020000c06e2a8001c16ed50005008926bd00011083e45317e80172080359900144c80120800d0f0287a08048,
  0x131be4007c05b5b400f20803029001630822807fa6004a406b28800400693d8006e080075704a39c819e080026500ca00806a080363500c474800e080574d000490801608002830b7e94800c08032990018cc806208026f5014a28800a0800e3500387c803c034c740002080293f002a9880280800bfb0b779880260803c5b00adfc801c0800cc70e29bc800608000e9911cb88060080021d094818802a080a0f1008334802420d6fc000208219790001b880400801a3f03d3c8806c0800ec300162080060f38dc001a08010bb008960833a309c240666080467f015d208018080016f0233d08024116808000e0803af30010b48006715f40003c0808e63000508800608018d100098c804e0801d1b000b608058c9ccf0002cd2f698001c189c600042081fc030011c48050083134001e5df40000420801087003bbc801e056240001e08a46b10000c480062854d800168c763c0020,
  0x8010c9000ea8805408009e3037660800c0fb51800040800dc900f9c0803815dab0005e8a4e8403e40800a49005a3c8012297888001a0800737002a74803c79c8dc0004040794007a7fdf0000160801b3b003774800c08002cfc95fac801448c1c4004008000a3015e048002a71890001808006a300f62080180d0850000c08826b700002880c0120928002e022f14003819cf64000a08008270059e8809e4b745c000a08008530022c880c87fd638008a17526400dc0802c2f006b1c82c00c043c015adb3fa8025203344400a40801df9002e0c8042bb8518000a78600c000e02a0c8000c046820007c0800469080098500379900080801855000bf88024095bd00022080434f05430c80120801f0f0044e8804a37b4f4004647f23800a808003fd071aa88030080006b08000bf1c4b99004e08000ad09d17c802408015b500195c8014,
  0x22bcb0002e0d7b8c013208009550019b0801a0d5494004608000ad023550800e2a007c001e031b08004e083fe40030d8b594000c08004eb39af34804e08001f70578c88040080015167999880ba1fdb1400fc4b339c000808b6aa7000014806c080050317a45481c8378794007606301800260802f83006be4803c13027c0018080238f00790c8064b35b9c001a08007510a0d48800a08063c101782c805c11eba40132080d8e90003c8838803349801880801c990425c880305177480094201cf000c8080064702e900802811a990002a08033d300063c80020801a350009e880044e28b000de080001d08001c16e06050096178518005a2b14fc0012080015114be30801e6a65b4001e08087cb0011b880aa1a294c000c0800c73005fb4800c08002393932b4801e6f3848004204037c009008004070aa69c821a080006708000830a488102fc,
  0x8021850047b881520803551002e9c800a815730001a08017d50039a48022080033502fe988038c1da08003008009ad01755881b40800f0b001260803c0921780018080051b6357a88014d494b000160800259052b54805a085155300021080860800e1d0bea24802802019c0036027a6800ce08006d3279d4c81bc5c41640238933f3c004e0803581000e28800e0994fc006c0817b310003d4805a0800c9d001d6081060353dc00ce080055100bc78816c0816f6f00102080980abfb000100801e6d033bd08008080006d02c900805208010791d90ac803208087b3002b4880be0800209041b2c806208546d3000098808208002c501fb54807a05e24000280e9d90001e08c6d0100003c800c8e98b4008408002dd191934801807806c0006d2856800c262c9bc0208080184d032034828208000250a7940806608011450d56cc802008142a900082480420800a3d040f10801c080277f00685880a4,
  0x298b4000a12bfd000500b957004d40800a3915bb788046082bc210008dc80840261240012080399501005080fe04ecf40028080e83700036c8032080017f045160803a08008e9015dec804a0801c810220a880787034f800e20800133646f2c800e0e6968002208024410111e4806e0803f670079e8800408000472064608012086d54f0000b4800e01af2000b209623400060802fab074f7080663ecb14000203122000fc142898010096958802e201c224017c32627c02fa128888002a0802c410c4a24800a042ab00020080064d0800709003b91004008005f3080069d00261100024b0c1c0016080098f0022e0801e02fc7c00a2b59c2000069683f4003608944800ae08095b1009834803c0886e69000024805c9d529c0034392dcc00081c618c006c475ccc00640800ec3054e0480421aa7800092080064100508c81ea,
  0x3a508400860800071550610801caab1b8008425d5b000080801471283d608010085e8250000c0800e17d23c00420801a2d0538a080220809631008514804288fff8003c2f9ee000c008017f30041a0802a080264b00e9f4800c08046df0314f480560804429014078806c8b6b7000100800be900603080060800d2b006b1c808a056730008c085f53f0000b8803409a650009805120000886709b000b417faa80270061338001a081c4fb0001ac860008a62530000ac8018080035f05194c8004080016f012c9c801a01db180054080025f08003df0171e10028080422301c830801a080156b003af4800a2192b8002018d82800b40801f97006220801608024a100084c80140dca24001c0800347023f648012038df0002a0800da300e04c802004ddd4002468717c003c521bac008808002a101077c80260ab940010203dcfc01e46620dc0008,
  0xd1f474001e080534b0006b0813608153b90012b480560eb858002408080cb000410801e080075511c59c802809f5c4000e02a988002e0b3f4c0026082900030c07acc80450080c49100350881980834d35000758804624113400360804ecd001f20800808008e109c1908052080033b00521480422d8b38002031f7a8000a08034c9006354802401fd940002080434f011f08800a08001cd080062f00f295001408097c300224c80d2080166f011be88034080385f04c200803c0800b291e5238804494d900005e0802867009ec480600801d8900b5a4805a08098c9001590802a08002e30628748048080006b05aa74804208006fd0fee9880440816a41000560814e664bb4010a026a50016e080008306fc0480463576a800382396c8002208016db0b1114801808000d3d8d3ec80600238740350080f0e300049482c429a20c002208000df08001af0cef59001a021f5c001c02b1dc0048,
  0x20d14005a08000d3080068301388100300800c11004b20802a08004b1076e1c819e08406b70000b0803a40ad84003e08008334c876080401223a0000c08002f50190c8800c02e6b0001485fec8004e0802d4d013f4c80822dbec80002080108700187c80100634bc00a403c81402140278f403e608002e700ede8809408005fb23ffa080d4c3b488006c08144130019a080d60222fc005008062d7007f54804e081a6e700171880060800b6f004f0480e80862b2b00003c8086080109312c7f080045e3cc8001a080eabb000284802808093dd0011f480aa0800a1f044630800408ea32f000018800c0802197003570800c086d5f70000a8802a08024dd000ccc80740698d400ee083e0bd00006083742b95280166047e14000c0251f4008a080009d03a5c0802a080121d000f8480bc0800125266c54803ccb221c004e08023dd042020802a0800151312194807c08016e500c20481440803a5b0009848050,
  0x811fdd000eb880660800d1f4cc8fc8126104f100050b75d10007808ea6000e8521070006608292f900018c8080081f29b00062c800a4e50700066044e740002079c60006c0801b730115488078190ef800a808000df02c948801e0801e0700c5bc80580fc7bc00c2366c6800fc0800fa1000ee081de04fc4401161defe80148080091d034ae8807408001df08002ef01514100ba080067900445c8030084a7d900019480069291a000102f454000fc69af38003008051e300160880121194cc000208014450035c080365a0b0c002e08050ef036c188036080348b035ba4818e0800edb08f29081ae080007f1f57a4801a0801e49085f608040080042d8aeca08014d0bfb800ac0802c69000ae0821208077810087bc827a126d3800240804ce7017280807e19bc0c005a0f55500014080051702cb28800408000e50bb320802c08017631bdc1881000801d7d063be8810a,
  0x1bd78007cc15150002408016d3001ab880480427f8004e0800ddb02583c802a0f35b800300800fb5016e18806e62b27c003c08018b3074dc4800408036ad006714800829b834001202af080040080462504ad488006756c3c001e01db50001808015d7004980806208005b3024cc48012081b761000898803008005812f1628801607ae2c007802423400d40800d2b1c62c482bc217ee400f83f86e401ea178f6800f80a784800b4080286704ec20821408002411028b8802c08e786b000020800a674d54001a08042f1001298800c0800cb3511f00800c11dc38000408001bb08002a103402100961422b4007401dbac0010080019901c854801208008f501c248803e09a7ca7000014801c04cbcc00320225d0006a080062f085c5c8014085f317000034800408056ad001f5c809608016e100d8c08084080e8db000618820c15d8a0024413483800a8,
  0x7a70c003c0e796c005a08017ff056628807208068d700900c804208000c105c040803c08008412b7fe880c201d71c009a0810da5000630810a21417400a0033384006808002e30a7e1c803a2a91f8003208007e100ab0481682a7bdc018a0800611bb03b081340514b800c4080013908001670147c1003e0c004400340800647daf1b480e4080201d0d8cfc809e0800ed101f05880d808005bf0088d880ea0800c2500a8ec805e05d468000c080148d0ed18080621a8a5400243adce4000a080c5750007e0800608151550006b48030ba6fb4007e080514900136880900802969000d38802008001e7026d3880422f53640004080521300975c801a031718019c19c3e0008c01afa804442eb5000058080055d01a2b080300800ab510725080262c66fc003405aa8c00360803a1300c6908042063dbc002a0ce6b8007e080082300230480660aacd00104,
  0x7b69e4002408000b508000e5016b250096082dc9b0000a8805408006530e7fc08038032e30002a064ba400e44f5b2c00100a9648f00000c80620807a05000470804646563c007811220c010208001eb35aed083f008025bd0146708230080a76b001b70802a0802195002c9c8030080041bbbe1ac801e3ceea00018045cd0000608057e50081448070080913d00a4c4802a05c3d0009e2a19e400b208030d700a2f0800284295c0040080038b092a9c801e1c1730002603df9c00640803a2b015d44800c080503502028c818e2e8ae801c2080844f00a2ac804208087f7003b80800c08fc0cd00002880e8022248004208db98b000024801a080007fa6852080b20800829912eac802401ff44008408008bd821cac81762108c0009008005b31a8a2082e809c48e700001080060771bc000a56f01000d40801565089a58800a4e887400360806929001f38801e08025e100a3ec803c,
  0x542d0010a01daa400e208000130c7f38800c0472e00038080a79300239080780803b9b002240802855ae50000608017771845cc803c07ef6c009e0800b89003f508006080045500a0cc8090080146f127324801e08625804480800371005d18802a080c7c100099c80cc08002e70aefe481dc080c8030002bc8048021a7c001058413c001e080aa710007c8803c0d9ef001680800191016fe0804209e673d00000c803208863cf00012881480800b7b00604880d40e0a4000d01cc0e00008030f70003002dd900004084cc550002b8801a080e9b9000274800a0a39200014080d28b000788802e1ea3140006080049d010ef0800c080887b000dc8808a084ef7100003c805a2436f003e056ae30021c03a718008e0803ae5009b7c80fe08000b3040b2080064b9604004c0826581000474806e083b9410000a0801c091d649000048807203414c005c06d2c40058,
  0x80050300ca50804a08002c530fd348006080003d0f7190805402d62800040800fef01aee0800808003ad0334f08090080af9f000a1081020dda74008803ffb401c8080020b053d3c801408013ff000cc480042ec26c0014114794002a080074b03ce60800c4d3df8003008005b3004628802a25ab4c038ebe0c38004408019db02251080d00800a1f07e2d0805c080623b001c4880962df6a40034287d84000804b76c00a2080d321001ab0800c0fc2c80078082162f000088802445be6000820911f5900003c800c08076210002ac8062080022d080032901f1810054026338001e6ad65c001067c2e4003208003d1068ee8805a2e3894001849e4c400b8aecf840038080229106a31c8006080074f0c762880300802a97003538803c1b679000520800ac10662c4824803418c00e2082e343000438802c0802c9f001c6081360802a250050f480e6080696b005338816c,
  0x8019ab00f4208048080179501f1d080720e5ddc009608005bf512100800e08009a9003c44800408000e50195848024301dac0020083b35700035c80520800a6f3666f0809e081b3b300049c818a062d60046808024df044550828208006a300359480540802b4f0055d4801408fdd400480800cc711c7f4801834b3740036080018d0807d080361f699c0012080161b00190080121fe2ec000a08000ad45bb08801888c518000206abac00226cd41000147b8678002808004e1149d488096704ebc01ce0c5df00012095554b00000c805608012df0ecd40806008006c5038680803c080881b008f488012258214001809aa2c000c09286c0030080c9e30003ec8034080017f05bb0c800ed6e848000c0800463137860807208003731bdf4c80ba069208000a0800265503afc82c00ac054001e0810be50014d8814808069e3002ef881ec0800191013c50803c08061e10060d880b4,
  0x8002090ceca080cc01bfd8000671546400200801357000fdc807608000650a287080840803cb500caf8804e02a7440042076ba800e4080035f1aade080da08041bf0179e48012d5b8d800224a90dc00143708a4008a0800071d03c488352080316105be3c820626271802440800869027b1080c01851f000020800aed0c106c801e2a55f0001008068170005d08048677460004a17b57c000608001df012e8080540802da1002938801c08001f30159608012080813b00021c800c0803ea10068648008acc18c00124634b00024080475d0017188072cc65d4002a17345000be0800aab075c9c80a80808a6d004974808c05b72c00fa08024bb001698852a08001bb01aeb48012083cbcf0000e0803c0f9ed800720808fad0001b4826408341c90003448018080199900d97c8004080943f0063fc800214ec0000106a69e000680803eef01705080900a350450000108028,
  0x80062f00380c829402fdc400a00800cf701a1cc802a083e5510001e0804e0800e8f00734480906977f4002610000290577d88016238bfc01160800a1f0049c0801e08001c93bec3c812a56475000200803ae50473b080301005100036081eb5d0000bc807608004459575b8803c080045505d84080500800c732a0b2081060806b5f011de4800c08009ad1054d4801e08008a5940a4080085a1a50002808120a9000120803e8fdf3401120800b893da1c0800e025ad400780c1e7c900000481ce081c92d0005188042077024021c080061f00440c83960810aff00013080fc080023300aca8800a08051cb0004ec800c0f41f4003c08cc11300006c801a0b7b2000340812371001608802a040af4001e08000710271088030026688000262d674003404cd34000e0802029078700807808007cf056e3080be0d00bc001a08073f3009b608010080042d021fc08008080442300305080040804ccd0026888024,
  0xb2a7c0002080009708001753ff52101120802eeb01362c80ae080490d01f6e0803802cb90006a080049d003d2c800e08adbc100008080300826017000b208016c13854000e0809073009898804608041bd001ee480c87147b4019c02e98c01d60800f3105b4788066080e98f00021480061898000018074a7000341eec8800b408029ed035a0081a001d7400210093e649000020803c09d9c47000008805e06713400320ae828d0000088006100003dc3b60c8046be917000660800cfb03339c8012080089f21d08081dc080005304df9880044281c0002c08011d7005458806a08007131955f48006081673f001398803c08026dd0010508006080006d339ce4805c0ead640124461604004e08005ab07f6c8801204115400320910a000b205aef4003e080005382a000808208332ab00012c801e1ded400008080d2bf0003d08016080174129f964800e019eb8021008030b903756880f6,
  0x1cd31c00c86b04d400420a04925000008801c08002e73a65c0802a080077300408c80c81d8b1c0042529388007c08000e308af6084c40802aeb000ba88234032a10001608000c11cdbbc800e082b9070003b880e20800a9316ab5c80020800d870177e080280803bff05919080080b4c80000408000c74ba1588012080101f00bd0c8030080113900ba5480840aaae4100000c808c0800a2100f32c80b4080cd5700013481fe3bb9d0002a43f6c4002e0800511005dc0803008010f10137a0800c08c1180036080526100129c800e080501d01d0c0800404b468006c0aafa0002c080082915eab8806408012c10048c0801a080185500580c802820e64400720800dc701924880540805cc900111081920809f8900846c801203b98800840803e1d005460800c080025fd07b98809c08cb27b000030815e0c9034001608002230d7f2880980800df3003e1880de0452ec011e080008b02580080080f28100046,
  0x8005cb006f80802e08023c50041ac801808008f50768fc800203a610005e080003b080038b051a5d00744ca20c0054080159701b9c4803a0861681000090807a081c9c70000ac82ca08005db555b7880de3b6884006608533a70000e08046080001f2cd234c05002834c007e080bf0b0001488048036e980058081861f000138800c08076b5005be08018a01250003c0802eb10015a880925a2224000c08009a901231c808e020160003008254150000c08006080036d00be74807a0800f7f0071c081f60800745004eb4802a10b000026a080017f00a854833e09385c30000108028d311600012100a04003608939a3000030803608000fb080015104533d00020802f6f086f60803a0806cb30063e480740330bc01f808001012f22ac80460800985029ad8804a022874004803b4bc004e08008ef002ba8800608003b908004cf005405001808032400581e74f400860671f0000408020b901f0c880180800419080092f0043c90006,
  0x88748005406a00000ba5435e404d84c980c015206d8b800060800a310019e4805a0801459001e8880720801b7f00718c80a60808eaf001968804208333df0008348036026508001a0a4f9c001c08001f300c9e4801e4d6cd000201ba670004008088cf002070808613177402bc40274400060800dff0245a080144f18b8001e041e5400100800c3101ae8c800e080efdb003bc0805e06342c003808078bf001114809a080163d003f60801e0ddd8400363465a8009813434801360801ec5001a34847a4c3308000e0801d95000d3c80041f2bf4003208014b7070f60800c07721800040cac80008008004eb035f808012080828100035c800c153e6c004808006f70bdeb480ba06dc4000b20800d55001bb4807e08000a3018ae080126c53ac014c080c45500027481c0080285d008c94801a08011a10016f080704eb1f00008,
  0x8004630ec598802a0800065080015d02333500cc08013eb261594824c08000890800607046135002ab851b0004a080031d06b30c80e803adf400c602f160000c08273a9000438840a0345a4006a080246b001860802c081ae800ee01effc0006080443f0055e0800e080760300057480060804e8500bb888016083eabb00012c809e1dbd30003608005810304f4802a081e31d00085080220228fc000c080026b01656c806e0a59880034080433701b690803019a190002a080b43500036c804e08013f9244e60806e3cd00c0352baf7200360080cf9d002e2080440801b91013748800a08070ed01b83480140800bcf165554801e02bfa00084733538000a0665dc00540804ab10007a48036111c9000240801391005f888002097964001c27d3d4000202bd6800640800581054060801e080d5f5000a1480a4080b98d0059448018081dd0500011c80785959e40024325b440006,
  0x80021d080048100e391002808003a101c44080382c98d0000a080067911442c802c08019a30008bc8046080004f096a08800808014d500cd2880e801f2d8001a080280d02bfe4800c08053450002bc803c57d474000a080206902b7a08048045c3000022b4a64001c0800827015d2c804e08010790e66b8803c08040df00dd4080aa08013913dba94805e0800cf100165080140a2fcb7000008801c06cbd0003e080061102987c80f6478538001213b14c00c4080006548dca4803005fe44022ecf210000d4159d18022208272e30000d4801e0804db301b17884f82049c800120820e5500113c8004041b8c00840800a7b25acdc803608308cb0000a8801a080110b0d633480280a53cf700000c80080811da10005a48028057174002a080006705409080243f397800480800269032e088008080fc6d0004d88028929028007a044f44002a087f6c9000070808208270590000e4801a0800fe9002af88058,
  0x6807c000201fbd000160800c116d3e84803e082ff7d000218802e0801697001b6c82660804b0d010a00808a02c26c003a035868002a080045504218c8092081f89100110080d8080b7c100025081320c9004001608004c703a2c0800201dd6400a808004a90121cc80a03f51fc004e2fc0100044032c48000a0801cf911e104800608016ed00808880909b83c8009208000d326a8ec81186763d4003c080022d010e248006a51b300032080049308004eb004dbd01fc080134f0028bc8104080a321000a1c816e0394f003e808f927d000060803c080011b04c188801a08028df0031c480540803bff007a2c801c64f614005a473ca00032081719d0007fc801208041e702de38803a352ddc003c07ed1400420802ccb0023e88014085bf370000808006080d6c30027748030387e5c009c025694002e0e8080005c0808cad0136b880640804bdd004500815618047407e2,
  0x9d53000aa08081b3007ae480340847dc1000444806208006f70066d080900440300096080bdbb0006ac802e0f214800a413ac80001e3b4244004608000bf01dc8880d26419ac001a080094f03926080185f0bf00004080089ba55238800e0801421000bb480060d178000520800527003444806e08004bd387200800c0803bb70206a8801001dfe80002080df090001cc800c0801dd700db5c801e7894f0013e0800a8b1b263c805801d87405b816ab14009801bcdc001099582c005a5fa2d000fe0806d6100e3ec814a0800335080033701a5c1021a0a6d8b300000c802a080519702779880240ae510002a1544940014b000d40024042cec000ca8c604003008278db0000a4800c019fb4002a209f78003a0cf42c00a808008ad0118d4800c6827ac003608000df0800137085381008008002b301648081500e6de003ee16fa4c0018,
  0xe5fdc007e1a7ac0003a08001c10144e4806608014cb002580800e508a8c00066adfd8003c0801a7d08eee0803c08003fb0077d8801e318134003608edf77000040803008007d3183fa080122a3604002808003971037048014095d440022080032b103c80809008063c10011a0808c0c5d6800dc08106c7000c9080c0085822b0000f081080801aa7001200831e0800f0703e31c80ba0800209012c90803c533f2800782669b801280801307003c9882d495bbf0002c374d68000608032c9001424805a0f7598000608044510031cc807208052c30031588060b57b280024028820003021448000b8080023b080026b016d11000811e400002208045530074c4804208000292007d8805a0800017a481ac80320807e7d006d60800c167348001e0807703011c4480ac089905f0000848008080184310d7dc80c60800d3d5c5dc88052080236b04d49c82a008004bd19b714824c0852b1300015c81b6,
  0x8001c90084648006a2411800240800ffb011750802802b6800032609a1c0042243e480046080b2d3003ffc80680806b2d0205c480182cefdc00400abd40d00000c801208002870165a8803008124070001c880181e91f8009605f9dc002024de1c016e080151f000eb080de08007cd06dc94802a5b40800018088c0c50000d08052081089d000dd48030a8d8cc005011770c001008023dd018774802c0803335050efc80be01e8280048080019135185880440801b23000ca0800a212f9400ae035970010a7db4fc00220800c6d00c85880268d10e4001c037cd4000c036f24012010000ad19e5048252094175b0000188200157a08002e084e2d500003c8066080738d001110801e08ad213000024800c080007f0605348056d69570016c0815aa5000e2881da0dd4cc000201ac2000120800239016564803c081dcb700066480163ee7e8000e,
  0x89f49f0000a080780818e210005f080540e5ec8002838ec3800121916ac0062080016f09f3d08070080da1d005df08008080050b0a2b208066081a0a100160c806406d0d4005c04b454004603b838002608001fdc45b74826204ad78015219319c00362c0fa8004008059e90186a880747a7700001c080830b016f98804e36090c02a80800cfb00538483000803d9100144480820800b51004f08802408003b9006a50800e046984000c08001a5008c148012080166f0022288054080119b137d7080600800049062f5080420601c4003c08fac6d00001c806408012b302c7fc806008318dd0008348134080098f0542148004080064d00348c80300802ff505445c801201e4f8002c08037c90034008136094fe9d0000248174080276b000d2c803008007db00561c8014080038f0211ac801026e7ac000e080074f021158803c0801655012c7080420800fa70010ac810008011d7060f6c85b40801e011327c48030,
  0x801543001694803a08334000b0080076d7bf920801e02b76c001e08006473e27d8803699a1b400660216b00028080002f07512080020802aeb02a5b480340816fff00072c804a0243e0002208000c503a9d48078082ca8f000234803c058be400d80813e8b00197480420800c6112fa80805401a6e8000c0eb8c00012080022301d784801a080d1d5000248800604d77400400802923002c64800608013070efd308018080358101332080060330cc000c162e9400480801273098ebc8018081eef90008f4803608001cf080038f03a7d1010e4b9bf400ec08003130076f48048096027d00001480400800a810a34ac8036080214107bd20819a0800607015f3480d808166bd00145c800a02e698001e0800355005f3480a80996cc03500243740108081933f000cd4800a08058b50006d88024080018d0f825080f208013eb0411bc80166927c000060800c9d107ebc81fe0800f6b007d2880200814927001d18806c,
  0x588f00004808000d308001b7239011007a08006a101f0ac801c2c5434003c0801393393d5c801e92f8b00012080061f00eebc805441d9fc000239dcc000285430f00078080152b0d0f80803203520c01009d5ef400f2080157f0a4638805291ad54009608005150355c88102091b3c00e61b383803900800fd1001a0880100803121008b388008081ffc1000358809c09d630001008000354e0ed0810201d7fc0104080022d014cd480901fcf940084080491f019bec800a02af78003c01af7000380286400046a324ec003008000c7017d6c80aa3ac480001610188c008a06204000840845ac100025880440c6df0000a05843400321317b8004c059b2000680845c7f0003b0801621daf40050086c9a90000dc8084065654001008001fd036fb4818cb9954402e4080d891001f24822261901801c2,
  0x85bebf00016480600800ef917d4b4800a080357100868880480800e87129c48801a080548f00962c802808040eb00932480380788e40010281cac005408227b90002f48030084ce400a808004cd00783c800e080078d001e108120ae7b7000480257e0001e08003c7011bc4803ac06810002402269802e40802db3049ee0860608210dd000604801c221094007a216268000408000b50ddfa0802c0800599016108800a08016a900504c802c05e234005808002833acf14803e090f5cb00001080424ff96c003408043bd0014dc800c0800ae50241d480c00c9da40014054b7400460800f170055988012080118d0057b480060808f3f00f738805c0801ee30028f08076081d18500054c80203a54e40016082998004249ab4400600f563400064fa538007a6286ac0046080033b17cf588006080029304065c804808001334f4ebc804809114ab000024802a5f2c080054,
  0x8004eb0d34a8801c08001258ab3d0803208463450002bc864c029dfc000c0800d2d00db84800e08339610001c080220800805057da4804e08000ad2bd5e0801258d33400a208007450160f88008080010709da1880281e6d6800d87dbe48009e17c54c00340804f9101464c803c1695e4002c0656fc00400812f5b00054c802001b484001e083d4bf0000e8803608006a301af0c801007f80c006e0790d0001e52099c0036080ff1d000818806653ef1c0028475734000c0b2074003e04be0800400803c6b010f0880021b93ec009a080206513f800809e0769b404020816699002b40839ca51a080100080311900088880060a416c00500802507066824800411bd1c0006145b780014308420005e080005902bbe4803c06194400782a4bfc002005e89400540dfb94000a424080000604f59c002c,
  0x9dd0c033c02c77c04c80801b9d018cc480125b79000024080006d08000ef819e190006064ccc004608018770043208024080022d08003fb0156a90008080440b00dd38800408000bf0f1140802a0630cc004e0800ad9082d108020081dd3d001490801208000e349897480a02ccb14002a61c1e80012060a7400062e0cf8002a08a695d00003c800c08547eb0000e4808a12b178000e08006f10ec384804201db78012c080016703fbb080a2081ac5d0000d4854c0803c530049e4802208101330002108026083e63f000064805a0801bd105c710803a01a6ac000c08016f9213e6480367f66c80056080048b00332c806c01cde400040801bf700a8cc801e080f605000510800c080188f0010f8806c0800083053d60800c098ad8004e480354000c1052c400800800ce300979c804634b3a80120080004308001df228af9003e0804717000a0c803008000a708002a501bc4d00160b91c0000602ac6c0086,
  0x1ceea0015635ed64012008014e70a8f9c801e0f7638000e10816c00160800679105ed0800e0ae5d40066081c055000a78800a0800af301c674800e0f1e58001e03073400360e99900042080e903004bd4801e0800049860b3080ae087afe10000ac805e080018d264e588044126830003008008e9011e1081b008002e33c45b082dc081244f0004e880064877740022080164f007638800c0801a2f01c950801e0800de700573c82241f9c0c0070081799f0007ec824270d5d8002e5f6d3c000601d160006c0800641cd60f880a2080397d000bdc802c08004eb09b7348024081e2d10000ac80880ea7a400a208009fd002550802a0803e1d022584803270164800224514ac001408059f3010c9c804608004c704b8a0806ea328e4005e08006470620b8802a0209dc003201d69000400e4810000c0800cfb002058802608011450013f480e80284c40098,
  0x9551c800369a01fc006c0529fc00a2080468b00563080a60801981000bf481341048cc0154b6519401a00800481026ca48058080011526256c803208001330f7400804e0e42b4002208020b9000ea080140b8c88001001df88001460fc700082082f1d30001a4800c080485500069c853a082d2a50001e0805408006cd0059b8806202695c00520801ea101b1b08014080716300095880240aa6e0000c080ae8f000ef8801e08082df000ac4801001c7ac006009597c000808001a3025784806a080005308001d30b323901920802ba900657c81da0812121000150805029803000540dea280006057014004208021e9054358802a080018503897480482eef2c007e0800067080006b8ba309000c080011b171c2082f80801763000ab081340813b2900147881a208003b9059f7c800c080357b00459c804a0800a3962163880646f741000180800a2111ef2080020800a7b00161c8040809e44019e,
  0x9d70f4004208012231278c080360801145446bec808a367440000c080602f003d08800e084a34002827fad4005a0800e71018348801408079d900fee0803401f0680026064a9c0016080021d78a5008012050fc4001e08001eb01d9a0800c08001390a237880020800305038944801e2d6db8008e080c7e100951c815808002e329105c80900800a67001684813208293d100095880780330c8001008000b5017928807e0705e402a602082003ce7148ec009c0cdcf4005e0801e95001a108020080e58b003170801e08005db10c1448010129d140002747cd00016080025700b5748030080013708006ad00ef7d003e89bfd8000601cb4c000a080036d03d5188072080063d680ea480540ca52401b208378ad00036880ac05c40000140801c2700db98802e0806341001dc480440800f25147614802a19a6e00028080a379001ef0803008004fd0810308050082068d000310800c,
  0x8008ad21bc3480ec2755640022080010d0108f080141147280100080917b00ea7880600cb8f80014519f800012086ceed00011c803c756514006401c9a400fc08091bb0001bc85ea2dfa30006a080001f08f16c80140806bff0026748024080008b38444c800c080015127603480240808b0d006014809c080632f003434801c179e8c00060812641001710800208008830bbe2c807008000e502dabc8062080351d0339c88004080002f05ad8080960800d85003b648042080051701a31080302cfcd0002a147f6c0098070054000a080109303145880020858b350000bc802807662c00ceb80538007805ed08001c12e340000208069f700058c800c517d6c0184a041b400140806d3101f25c805e08df883000018801a080db8f00017c81363429480158132058025e11635404380f7954003a0800869008148801404a260000a0242f40024,
  0xa1514029a08000a708004e103085900063bf24400140ed22c001e083f8f3000268818a0c21cc03de0806863015e88811c0807e610080f0800a08038b70005348008793a7400461ce12000860804819015134803c080223109028c80760800a750092708056080d7ad00098c801e01fe58002e4a7ec40006089760000e085bf7b00007c806c01f3540006210be0000608080cb00031c801e080023902061880fa66ee74008a080006d08001390e55f1005c08008150026188094082993b00009083ea087a51500011480120800409015fa8833e07436c00760801a5104f830805a08023c5003174803e5ea4e000100806b4100ba00801a0bb19c004254ff88012ab79c6c00ae08007f7001cf88020080ac15004058800a073c8c005608801800960800dab0d16b480185f3314004603c1b000080c8f600084ca7f48002e0823f090004ec803c0d1b8c000c,
  0x80a0790002ec8154d2a5540060080011901154486fc6ce424003e080009d08000ad033b090078062098001c086cf41000060801e0800161136704802c08002e70098cc80963c30e0003a31a4fc000e05a0700010c54f9000200a70f1d000010804c08636c1000138805a0bcf7c00240808dc5008e5c800608001f7422610800e080855d000574801e039868000a08054b30002f480c80801c811b53ec801008022db00173480080803e65006db4800608000fb08001070c4b39002279cd4c00320c893000340800b5100223882660802e85003bd480a003f42c020c0e187404f2833f00005e0800083d75be4800c08000e505a3fc8014476d64003a0801b3100099080060801885001314802c08008a5016084802808df3c000e092d799000040802408007db00c17880227f9b84001e904a58001ebdd4340024c32a84000e0b6cc8002e08042c5014f0480d40802047000eec80ac,
  0x802ea501fbfc8006137670010808000b502bf808002080010f080017f0ad445010c4d5e3c00c008005cb003ffc80022afb6000f05e9900000c3de7d8003a08010a50207cc803e0283a800123dc0f4006c082748700049c803a0805b0f001bd8801408059ff000da08040975d20001e08052db0005948038337b5c000a0800449038e20802a08001c10445d480480abbdc0318a239b4022eb52d50020008000a308ccf0803c0637a8029227057c00ec080364d000efc80100800df3001a64800808000a3022dfcc0160800a8b0199e0800808029030007f0801601c734009e2006c8000618864400526637f8000e0801ba700182c8006494710003008f100700001080280800b6f011d6080f00801ad7030f00804a04c514006a192c48001e0800883008ea4805a312168002408001e70982e080080804445000350803cb023a8004e05f35c00cc,
  0x80004308001853024fd00140802c350b1e9c804c15471c001208001cf042f00801aa805bc004001e1ec019e2da29002580804c2d0007208074080260f010d1880181af828000608005cb7d168c800a080038f097b78802a08002aba8771c800eda6068002e59397c000e09195a300004080ae01a0ec005e085f6a500013880b608003b3028c3c80d608013f901485083f6083a4590000848026080244300e8a8803c08004cd0cfb20800a08268330003fc802008daaf100004c80100d593c000c082dd3300038480328298d000160802eeb04d874802a080cf4d0018908080c3e5f0015c080ee7300476880a80803173001a488048a039a8000a08005cf01460480720800b47006f60806003fde001160c34840004080018538b7ac80480806493001dac807435da0400e803ad94047656c218001217153c00120800e35369610809a10e0e4000e0802c2f0067a080360da7d4004c,
  0x803ec800d208012d1001a048066033138007808ede8009c08000c1097350804a080222b00712c8012080038f3e424880ee0801a23002de48254081197500016c801e344be80004080a12900657080384ef260000a01fc14008603f94000e2445bcc0402052878001e080004f0800709031255000205e8880024080015d08002590bb391007217d164004615600000800801d950e2900806c06af48002e11e6a40054030e7c01260802777004008802a08001e708003d7032f35002613e8a8008e080019901f59c802c17b2740088080bbdb0016a4800ecfe308001808044a10058d880120800577005294806c080005923e80480ba06fa880012089150100005c804208019a302e670809cba1ef8008a7cd8cc008e0ccbe800320802ccb000f748030038f9c004e0800641005168814a0800fe9043f6c82c487230c007004b8ac004e0800c318680b08006,
  0x1b83d8048c01f19002220c950e9000004805842ee1400320800b99001be8801208003fd6a697c802a02ae00000a080022d037fec801e08011a10058b0807809ffc000142ede78001c08079010010e08072024474005408003cb2e5e9480360804a8700f7c88006293d3c000c7b8e14001808006f701e954801a0800ffb0a50a080041bfc48001209140cb000024803008003d112a1c48012080026500abf0807a0800fa7025f1c80580aa70c000c03591c00e495904c007208008f90097088044080896300adc0804e0cbedc003c080aa8100016c80960805c0901a20080a04d25c0008c0843beb0002188024244220005858e5700012b1a0440030c95b5c000e08104ad0006108088165900002a080007f27252c808a08000e94c3398805c08001cf2de060821609b87d900001c80100804f25032d84800c080006d2a6564801a88647800106385980060,
  0x21980001c080014b080042700eb39009c148e9000680322c001801c144000640b37d8000c0800aab133920810e165d7400182ec92c009c080795d01788c800608001af18cbd0800c0803e65020dd8853c08000df080016f01dd41000c0a6ae2700000880821305b40038085a5e300008c800403e8bc002c1f69ac00160801247036c188014cdff0000180803f370447708082080288104920c803c080023b12cf6c820c080074f005cb48004080042d086eec801a08159cb00010080400873f13000180801408003a10127488010080417b0018a882ea080051b00bbb4800a6a5a50004e464ea40074a031bc0006c4a3c000243a4828000a080005308003550670d50098299dec0030080582b00364c8040080015d00ed9c801e0803bd70033d8800604fe84002608010e71083408052080d1590001a4802030743c001c1150bc0096069348007208021f50010ec802c038c8c01aa,
  0x7b0e18003033ab08003a0802fd1002c64802008003ad009fec804e080028702009881b403396001d608004090068e480dc0800185059f94842e0882f4f00002080420803929027664803cb2648400d00cbd3c00140434bc004608007ed0f4cb0803608147c7000144802a0759f00038081772b000820806c5e6d6800480800f0b065b588034165ab0000c08000e50229c8805602392400361f5620001208012bf007754800a04f008003007d118006cac60b0007e0813b790002648090034e24014c03faac002a0812907001918807801c3280246080232700a1fc84380279040042053e58008e08000590618e4803005ad5c00f2080143b0e6428800a080a3db0011dc800809b12c00224b6b10004a34b604002208003c701b978806206bcec000a08044bd023a008078080229f000e10805404cc080042080490300c60c8032,
  0x662e1c0028468dec002408019ab0010d4801e01b9d8003208011ab00119c802208023c9022410801205d87c000e08070c301715081663e8f2c025a080015100ac9080722e5a0c0004ae83c4006208005fb0350208294080772d0032c8801c08035bf058e00800608008ef0149dc801e080013d01108880302eb228009c080266501eae0808c23631800a607b77400cc081ef250018b48018080263f00450c800223c5f00024080586f00354881121aea04013e2a6fd800320828caf000c6480161011d800500800a210080d880180376480016383844004408006c5035adc801e08044f9002938804c0e86e0018e01ed24035e080623b0171a88008080263b093cb8806a08f4c15000024802a1189b0008008041b70004d080ac15e6b80048c141d800b405bd4000500812eb3003fe0806008bee0001e080004f1b550c80102879940026,
  0x80224f007e8480aa0b5d78d000008811e08e7dc003e0339a0008e080006b0dcfbc802a080357b000b70809c08016a900232881b2baafdc0204061bac0102080d5fb0001488018080059944fa88805a08029a700221c80761ae6680152111adc017e0c1f980002051ca4003c08ef3c001608006f1216a50800608000bf162dbc80660802afb028bd88006080013d479a9c8006080d939000e40802614ef7c003434346400a80930bfd00000c81a00cd97c01bc08016f701d60c801008052ff00800480860803941000c98802e22bc5400660800233020df08068080060d009f20807208556d900021481ce38126002caa6a3a4002e08422590002d0801e08c424000c0800bb93b0d24803208405b90000e8803a0803995002f9480de0803e0500f3a880060800335043a64801e080025704cd40802a3f4cec00780d1484003c0800269005eec802604cee8000a08225730000e4802c,
  0x801c3d009c948024bbdb3400d6080191b0dadf0803608056e70011ac80240806bbf00066c80200866ddb00008c803c0802221001a5480b808edc400140801d230073cc82a4080189d013b3c804a080055d010b708040080003d0b3e50807a08021b5031bdc854a080010d08003c70100c9005a05bb240008080228508002480300807907005474804e08b350f000088803c08008cb0a0bb0806a16ad540006080210d005cd08002877cb4001c02fa6c00120803f3b04e870801808000b3094c808002080a4ad008bac802e08053f50023a082600e89a001e6080105100f27480241611c4000459148c005a08023b10034b0803c7e2d4800300e8bd800de02cbec005603b830021a0803bd1019074806e02f84000d808073df0039b0803a7496ac0096080010d0800409018871003c08022db05242880420681e4000c0800029279bc4802c08003f101c5948072080085d002360802a0800335483d848012535d48005e,
  0xa0c5f8030a080a47500135c80480800175080018d027ccd001808008bd0059ac801408005654a4814804c08000e5273abc804e0800d01031908802a081566100099c803e080442301d248803a0800f9504905c80140801e8f0036ec80ca092c03100001880aa083a8e9000074826a07e0e001020871f3b00002c800a080016f040d288066356b14003e01b340001c0801087006f1880781f0428005a0937ec002c09584a900001c81da063698006a0803d37002004806eba4f5800180895e5d000038800a22230c0084082126b000e4c8020048ee400dc080061705471480c60800e8f08b5d88084081be99000f3080b02691b000460840b4d00015c801a040190000a0812b3b003144801a080047f00719880f405d0000684080201b007488802a080364d003954800608000d3080011506df39000e10b034006c0617d400420249e0000c01d308001208daea500005c80c0080ace700373c80181c57c40018,
  0x80016735eac08058080006708000e507b751001408092ab00b9c8804602e20c00e008031c70005bc806c2e4284003c08139db002f84800c6ecf8c001c08009d907a6f4801a080385701a318801e0a74d4000a080061700b32880540f23d00048c12240006c0932b80008080010d027e48804604ef84015e186d70007608023270025d480ae0803c65004ea8800c43e1b000d2123dbc0026080096b0efbc080fa080033b0340a4837208388390000488026080acf7007dd4809607b97000460558cc00fc080008909492c801a100001108001391b61d90030080eedf000538803c0802e3f0008e0806420da980014b1cad0033603ec9c000a5bf9500026081c26d0000d480160814add0009d8800208080c9005fe480169bc928003c14ec5000300809715003ab08026080044500d8a4801208011c5007100804c02dfd80284738560002408009d90035188076083945d00006c80da,
  0x6a20800547dd3b0001e02389400300800115080025f032fb50004080006503ef04801a04b1b800c6080018500c0d4802e0804bb300051080240803ee705a168804408006856c88a08006604d9c00b405c4ac0012053738005207a6dc0060080014b08001eb00dd7d002c08081c002e16e270008c0810a0f000208802a08005e7d78244801c080003504c89c8032080c3d30005788012080c49900398c802803e5ec023c0802cff0010f4827a0800871001d28827c05fcd0018e080050300433c803608003b300ec78808208024fb00090c803ea8b2a8002e080926b00120c8054080022312d67480420800053030c008002080051b62a13c806408541b100005480140801da500aafc803c08132b5001e44801e0f0818005208092c50004148014081f6570000a4803c1327dc006a080009509f240813e01d814001801d88c003e3af2f802620d6b6c022a0801105001c0081060803599000a8c825a,
  0x8ad68000e080004312800c80040800d5500c2648002080085901c390801808002dd068680808a0634e400b401e914004812281c003c04b64408160801727005ed080601400f00034080040780fb0880480800d8100c01880320a70d4006a08001af00f960803e097cdc000a54f450000c6de6180030080187d0fca68801408018710e64d080d0080035f15eeb08020083935b000070801008004450048f0802424d4b8002425f9e000505d0980003a20724c00361378e000120813f49001cd480020802f09001b38808408006830b075080227a7d14000c406e9c010808003fd021dbc806c0800097036fcc80ba0800a81524b9880900800d8d00d96881c20800fe90018e4834804a4540210080049d00a3d480440296ec00361cc97000282a37e000921271b4000c080010d03bd94803c08074b700067c802a08000ad080035f01f829004e08005d50204f48012,
  0x8001cf01aa7c801c02af24005613bb30002408039a1008138802a8cdf940094139494003e59fa5000940839dd3000078802007f598012c080040f0198d080a6080002f08001bb3db39d01100806ec00c0080064900fe5c801c0801fd30008ac800c043344002608009712329b88064080a6c9000b40803619aafc001808007eb03b964808c106fb400600801085009d24805e08083dd000e7080842223d80044080078d001e80809617bebc003c088656100010c8034081d4ad00120c86fc08025d9027ef480905f660400144f648400060804561001708807231ff64003a0800833014af0800208001b700e26c800c080049304a89c804e087e0bb000058803a019f8c00840296f400262b2910002a10806400120913a35000028802a080125f432f0480b2080121f00276080120805d41000a448036139350005608001a501f0b480520407400054081cd830017588060,
  0x800d1f009a10802a025bec00520800f0b00439881140806c770112b0817c1da3080226080560b02e55480205bb02c000608002511d40a0802e08014e72c934c80964b1308000608007bb3a61dc804408003f50077bc80243272b40222039c8800040802ba30a4a308030253ad0002a08001eb00bed48008081699700220480c40802a250a3eb4800e027b08001208028d9004e5c812009182c0048080071300422c8066080366101a9a88016082283b00057c801a080004f8a8798805e293ab400e4ba6b6400920ded4001308065e00084080351d00289883d22749a40044085bec02c80800c1100336c80120331f8002c08327e3000560801001b300000e080392f00202480300359ec003adb9cf0001e681384005c083761b0000ac801e08007790051a080102f844000b60800083039634800a08011ef38d9c08050677320002808002dd182e50806e,
  0x8baf83000050801e4b26fc0370080cc8b00012c809e2e4cc801ba080554f02673c80180800cfb6a3464801e08004a90120d8806808000433b6f4880060499ac009a08030d100238880480801357154fc8800e080521f004e0480ae0805f33000b80802215576c0006188c7000740835f2d00029880360cfc64000c05b61c0174080122302db74802e0800397b0e680800c080074b001f6884280274d800040b0af001260802e93038a0c820a0670b00050080011b00e2d080240805d6700737880cc0831b310008f0801c0817849000468801e08004b11b9f0c80329a3ec8004c2195400006098dc6d00000c801a2b9a80002ab205c40034080082902811c8026093fc800580895f801920801ebb0025ec800208e579300002080b40801d4b011458801801eb48001e08015bb018b9c802208009ef0746e8823001dbe8001202a184001c0814f8f00077480381d69bc0006,
  0x807255007524800c83cdcc01560800107051df881740804e0b000ae0846438cb580040080bb1f001278809e08002ab01f34c801e1593200048080c367002e3080480800a1f00d280800a32a75c0012080061708007db0029290012080024b2f9acc80300800f170053f480320800b650084a08010081a3570009c083d404f4680022db23ac0002125570000a08fd98100003c802c6933d4001c08051cb0006fc802a0814513000318800e08008ef00410c80c010d4d4001e0801bef05fc8080160a4f85900000c80081241d4002a0801aff096dd080465d9234001403053c003008324e30001048012039c9800281df5f801760801e4d000de480e20651d800561ccc4c01c0330dd4022e081cb23000870800807822000102fbb000006080085303b0c4802c4539bc006c16f4b4000c0805b97000b448046080061f75852080540802ff90a8dc8807a3a7794005a,
  0x8051710007bc80320c84880058044f280020d51c18008e4abcd401320800805006c188006081708700132c800808073030002b4806c08001bb2758e4800a08002331d3d0080260800d03001574803408073e70059c48012080240b00ac3880060802afb000e3480440807dd50039f480060800aa90014d88100080332507c698803c0802b970ba87080540551e80038080026508003f5008dc9001e2c28f4001e0800e75157a80810e6e056c04b00800d55007e1c81680e31a40072080575f001bb080160858cc00260a7588005e05421c0012080358f03eb98805c8eda40001e10000657ef22480d2080977f00076080760800a6110269c804e080f6eb000138802a100013701cf5c8014311104001c0803f7900345c802a9620d0001415cd180082080009d0191f4802a080019101125080560801dc5000acc8010088e24001823502c00720801877001cb080e40800ceb0018d8800c37b0300042,
  0x278cc0004080561500084c80122d465000263ec98c003c081b8330007ac80a0a9b354011a1df44800200800071080010d02b719000c1fde4000180245f0000c08093d7002198807868ee08006c0800c0b0022908084080a2af0023c8817208004fd04331480140800337009fc48048080007f03692c8046080023b019e0080203733c0013e4c5ca402ec0c9d7403240845df700015c801426b35400300e5b7c005808002c50272f48062401968005e2abd9c001a07a608002201f7f4004e080103f002aa880180fcb88001e081e2bf0002dc800808149e1001e04804e0800259080026b047a4100228c217c00920800fef44f9088016234ffc012e08007c902f8d0809a0801a4d016944814c08171130020bc80b21178a00032080065b00311c800c080220f033af482e608018a701f0f881043a6c7001a208009c701638c81e8053a1c00340a9ca4003c,
  0x22437c004461b53c002208011fb00a158803c03e430001408a7f33000088802e080008308001a30fbb8d00a208066c500cdc880c018118800382e6658001e08001b1172da48036babe10000654478400060801f490a8758803c02ce400204153f38039c0669800252080443b0011248052080130d0ea588808a0979ca700000c800c080010f01539c800c08004a30098348002058f30016e08000b308002d7106b3500280211ec0030080050332478c804a080075700dc30802e032cc4002c0b8402f0000048010080024127dbe4801808000d32346548030137b44006647e560006c05d228008c2c14100022043dac008c17abd4002e08023590289388012abc6e40024089c99d0000548324d5540c010e791928003201e6dc00c40c8a9c010890170401680801a8700221480fe042aa0000a0a34c400a8aa3d540080,
  0x576234001808069df002f7c8002080025703d630803c08019fd000a78801c080883d000de0802c03927800ca083569f00006c8012080143b00225082e40800dab15de08800c4608b00010b24a3000360804b13001254824e0947d802ac0800bf5004550804c0810b2f00346880320eab74004c1a7bc400020801e9501770880c003083800044561500042080006d0b78948038084c56700006480280801105051edc803e0806d7301b770802e0803c0d0281c4800203985000760800cb50066248042159840005a0813b8b000a44800e0805cf9000a9080161279ec00a809099c002c0800397bcc74c81382b6c6c00360226c000a25bba6c0016a7d81000a8080020b03a200803c06745800546853200486148dc401748f14ec0026080035f005060809408005d116fd28802a080063d14813481342a6c8c00300803059001fac802a08001f70bb468800a,
  0xb3e7c802fa08075a70019e480de0565d8006c05c4d0000608031090011b480040806c6500144c803003c3fc003c0800cbb00515480260808a19000218802e08015bb00153c808a0805d0b000498800c0ed6f0006008003f50eec50803208000e508002dd03f28d01f2080247d002ba881b40d8660003808613bb00023080b2094306300000c815e067ff0004c398178006008007519c20e8800c1cf920008c0801eef00284881907169b800b403fb40017a08001e704a7cc803602e3200018080dfc3000810801406aa9800720509e400845ea2c400121609d8000cd938e000542c8978045c16bd00019e087473100002c8034074ff4000e0810e89001340804c08c882b0000788036080671f00c3cc800897af9c00ba0208a8005e1e402c018e08212770000a080700f060000240801b3b01bb28801a08018eb0a313c8046080079d004338805a,
  0x80026b12d11c8096092d600002080c59f001b2c803a080457d000528802c3dd870020e98e11c006cd40e44000608004d5202d108042116a0c000c0802fb300b73c803e06a6d8009040a52800600f7fd8000a080187700ebec80bc0dba9400d2030dd801c008005bf01330882c00800985001da8818ace8b54000e407e48001208005b30aa5dc800a054d800084020d1800b408036bb04e6f080241d884800020803e0f04db84802a74f930009c08012d10ccfb8800a7ead7c00541780bc005c08078e500cc8c807e0806c0500f2f880180835c830006c8807e2000007308edc805221b83800560801ab900bd8c802808015291cf3bc800c3524c4002a048b10000801a6800022080145900294c804ea2c4e0001e0772ec0032080a463004d00801208045050100548076080045db9e77080b6080205f0021d481429156000134,
  0x869718001208bc14003edd8888005807a988003c08033a1003a5080380858c9d000220802a09425e5000014801c0257dc005608120a9000e18800a080bbf90002ac80b00803847000cbc800a08002ef0862e0806810dd700030cba910000608000e3080026906b5cd0004080024109ef4c8020a4a3a4001ca7850c00020806ddb011ce08028080003b080007f0c771140180800577083be0804808095e900933080440285f8002808040b70004688006080abd70001bc80b0080044980940480401158cc008a4bea4802ee080069d00b55c867a061a08001818d4a800180801c4b0009c8807e08024af07474c802e08010790296d0802a0800305013a048012084aa4d000168801e0beb540026838a300010057e70006e020b3c00360d0ac8006603d0cc00180805f35012184800461ee34002a6fe91000320801cb700231480582ed544001808069c1000abc8030,
  0x2fa394002242b9e8001a088586700001c8028080118d34af048056085ff7b0000388060080da9f001dd88072080b56f0009f4805a080152b14b9d0802806576004a653f8b40028106674002408001fd00d32c80200cba64001e08000c5080030102fb410010048de00006080254f000b6480380801c9907a4f481b608004bd009fe882a40800599008310803008001cf00a2f080300854fc10000f0800e028184006008005c90b4e9c808eb95518003208023630c71d480102c0ae400020801c45037eb08004080045d08005cb005b99008604622c0040375ef400260849c1f00005080a20800c3100178c8046080094d13530080321a4f04006a08011c5002448805408005810062a0800c080ac63004278803004f6f8000c20241000e67ad8e40096080098904847880e208425d50003fc8104080065b007f1c80f001fc0c05e808ca2c000a7ad67800060800ddb1f78d4802a08023c9014f288108,
  0x80085d090e6c80124d786800060deb14001008002412bd0ac801408028bb006de4807e0802ee7002a0881c21f967c03b808006f1081bc4802608000e308005db024dd9004034e498009207de4c000c08000c5080011b09aad500103e61b4000e6a5250000c60d568002e08000b314bc5c808408013c300183c808c0805c8700a84c80060800e3b038890800a080607900195c80060b643000424e906c00440ba2ec006008007b5044bf480d2040f0001480810903000270801208006d301acac800e60b870001c08103f9000b588008080008b08000b503054900ee513b940006080004f0800443052e01001a089053b000104800a0848ff7000348802a08004cf110bbc806c159fb4036608019ab00564083ba223164001a1a4fc800a8030e48003c4774f0001608022670667ec800e0800cb3007b6880100805579000bb880020827f310007c48030080097185c1cc8004082c4bf0003b480420810079002058809e,
  0x113f34002c14de8c007e780a400114785578003a08697b500018c80200c7024004029a12c00440812aff001abc831203302801860804bdd0003dc8054020d04003a0abdb0001808010c1049620801403312800e486dc500060c6d930001e5a7cf40004d9d3c4001e0802be70016b0800208e040b00001c8010035cdc005c083be2b000344802e0815e210011b8803cccf900008408006fb03874880f8080f6dd00387880be08246dd0000fc804821438c003c7d580c0480080116f0052a481f20802e3900ae60800c4157b800980c7c280030089202100006880127a515c0084080006b155b0c8088082da0900009c8186080202d0263d0808c5a3bf8000608019150009d48060080023b00698c803c08001a308005d5008ffd0030083756d0002ec80420800943074bf0806a080009508001c102259d002a08acf090000a880a80800c8308ce388002dcbc1c000c,
  0xcff30002c06509800180829c470000588016080572301d7cc80620b69e5f0000088054080b40b0005308052080033d00e7848044203fcc002808f34c007e24a668000c08250630001e08002080080f01a7648046c3dad00014142e28000c08191170001d0801c08000e99a82e8802608013eb0413fc815c080285b00245c80226d935000080de58000580f6a50003608008510d187480c6083203b000078800c080f40009e03fa3400280804b85000bf4800c08000e5050bd4805a327ee800620801f49000adc80760807ef1000fd8802c01b2e000120edd3c004608009d90683d082fa0989eab00000c81ec29406c002c080022d0817ac805a0816cc1000838819020c38800c0218bf8003e08016390022648052042d080042027f9c004a04360000300a8e60002a022da40060080cedd00242c80460800017080002f5b6801000c28b558002a,
  0x80547101bf2080d2080368f017fcc803a3e545800c6da7ec4005008000ef03aafc80d20825885000118800a08009ad00c864802c26f2cc00049901bc000e0810765000278802e73190400240202d400560801a6b1cd6a880a22d7a9c0010080025f0d9f748270080006d0819b48030080015b08002d704796500620627d0005a09a994006403d49405ac0800fa10267b4804e02ff4000680ce1b0002422da68001e22d9e400781f9204007e05ce000006083ac5d000104801c1a8104002a077e98000208045ad0013948012216ec000be76bf9c00200803599007dbc800c087204d0000c48010080320904c7ac801208016e5009018803e04af24004e01f8500016080480b00954c800c080cb030004148020072404004e9d49900250080132d0c717081080803143001bc0802a07074c0680057d0c000a2171880024,
  0x29c1400a822f31c0012045620002274604c002a08001b708003cb034339000652c8e4000e2efbe000360892fb7000044800c0829b810003d4800a92a9780012768d44009808014bd00346c816235c03001fc08142e1000198804e037794001e535f2000080375700096146f6c00281df45401560812ef500025880e41d70600144d1d048027608003df033f3c8050c157040006080045d006d008040080dcdf00018080300802c390005a080780692d000020969ef700001c801c530cdc001408044fb0247fc8066069400002412d058000c08023350060e0803c3e46580004b909a0009208006d904edf480e43f455c00400801597002124802a0800125088560845c080036d007a588014248380001854b3f000120801d990093ac80240c9aba5000004800608005990043188100438168008cb4c4400270,
  0x800101080032903240100e0491d400046080007f08003730277ed004e0536880048080035b0232c8802a5eb89400e0080069d004544801608000df9684a8803c0801a11001b3080485676c0001e0de87c006c0867ca30000b4802018ac8402045da76c01d20800815002040803808017e90027b0803608000e900fa94800a0808995001170801e08000a3080050b049c5d002c0805f99009e4480ca08006df031128846808000e301351881920801a3f047bbc803e0bddd8003c080102508984080460800c070056348006706c38001e0801b650482ac801a238c88008a0a80040006080006d024e38808e080071f0024cc803e080dc6f000880803c08000ef013b38800a0992dab00000c802601a248003603dfac01140808e150048bc8192080092500469081560800d035acfa4801c33357c009c080089f019a1c803e080010f08001af124af901ce080ad53008b5483d60803c1700255080064aed7c000874d5bc00401793f40050,
  0x831b400420271b001aa87e4e400cc0851d2d0002c4800201afe000360805f6500082c80960805449006d4880063769b4004601fef0008608002cf07902480420800aab012f20800c086a14500003882440800dab003540815c0208c8023cb30db00012d723b400160decc00012080006708002c506a735008c080a1ab001fcc8124028be400d4081354d001cdc801822e79c0042080b21f000160804687c8c4002c0363ec011820a78c00982c9b24003ac67308000e02771c003a171c18002a6b913c001a043f10039008029d5072fb082e208073c100a7cc80040801ba70b3cac803c132bf4003008002dd149c7c8020082c3830005cc800c0808e73006ab4801208028210a5170802a68157400a60255300036095ee4300000c803890103c003a08122750007e0801808169e1000330808c080c2e300135880100585d8003c,
  0x80035f04c120802e1b21b4000208cd8cb0000808006081490f00377c80700e103c002003339400e2d4cc100516071c6400cc080594b019b6c80f0183d2c00560801da50355c0801202d5d4002804d334001a0823a59000478801008000d30800167197329001408054d10005f0804606a914004a022c1000360800b03009c34801e080157d002db8800408c580001a083c76300011c8090358fb4016814248400be0883200008080069d019cd080180803d79000620801c88723800500db898001008000c708001df0184c9000208000710d7fb4801804d26401900728f40284150f7402640f8cb4003a08000ad08002ef084e1101be04ef2c001e4f3fe80042085ebc00040800edb363da4804208045770007f8800c08004b100e1908030080968f0004b0808a0367d4000618e3d0000e0800e1d00998c802a080098f014b40800a656364000c,
  0x80068305ed94800c08006490d2c9c800810000350977fc8096104de800520800a9f0017f4803e0810585000458800a08007c9005bbc801a080011908002e70173e1000a08302950006cc804e0800bc30b6cd080240800e870027788014080ba79007180811408000a30177288058326da80006082b3e70003e48024086897b00012c801e08007c30055c8807a997e7c004e0800e7116131880c6028bdc0022080098f012f78801e0a1c5e300000c802612dc70017e080338300072c800c1c821c0030036b04007e080002966384080480813c39000a5081440801cf9002808824c0800ce500a170823634193c0096084411d000058801608071e1013d1c80081056f4000c0979875000014803c08002f946625c80520800e1d01f698800208008e100bf8c80d66caab800b6080481900058c81c008b0b5700006c8020082703100008c800a5106a8000e0800503002efc804e0806377024f20801608019cf03bba4804e1563a8000808008e90021e88054,
  0x8002e76216b4800c07575c00260818b570005c880788a0638001c080009d0176a0801416e5f80004080031d09b31080620804e170009ec8004080010d299574801a08305b900037081020800b3f175c54804608000b504896084320802593001d7c808419e8c400e008002cf08006f7006afd00160800047080033b142699008c5c747001cc08000e504003880d4080f02b00473080be09b19c00120fad7000082ba60000460803daf001ee4801408016750047fc80d218d5c800421709d400b401a78c00286db024004a0801df500114880060829b3d0000948006190640000408033b901cb48800e1d4a64014a02643800343d69e00098811450011408005c90060088054910c6001fe080013908007d300b855003408001a30189b4801808020ef01ffbc80240ab3cc006c02028c01160800ae50977c0848014b6c0006a0832bb5000114801e080002f08000651831b1001e47f0c4000c,
  0x8007cd0fcca8802408004a90672f080ae062bbc017008002d702ca94800a0f38a0001a0800d0100bfbc8006504b2000240801f0d13b118801c080035b02bce0800208f5d8300001480121d4248004008000ad141d98812c0860569000060829a0236ac02a2857518000c08037f10019d0802e085a34002613bab8002e43611c0014081c8d9000e4480422c042000700811c030006008030080004f080022303dc2100021d28bc001208016e500b9788016109a0400140abfbc010277e16000ee080016f46389c81b8080036d007d5480529cc1b0011c2172c8003a3f9aa400143b2b4c01660800ad900f6908018080244d00b3a08032025dcc0010084db8d00003c80720b221800920802f4d08f764835208000e9014910802608d4e1500007c8016080008b626538800e0955d2b00002c809a08011c303f1988032080102b01b91c808e0801b6b000ac8800e0448c40010,
  0x800af325aebc804257a4d0000c0800b6504729880261294c400400801d750037448026050f000028276a50003c080052911b5488044341bd0000a16266c002a0b3448003038791800fc102930006c0802d4901363880ba080055d01941c80e0175d14008208046130034e0804a080348b0042ac801e0817161000830802e0800e090165b480a208000950b847081b60dc65c0228467bd4006808089630118f4805a0830b21000250806a08033a1014b2c80f07397f40258080222100369c80080800e8f1586848022086b13d0000488060081c6130001c8805606c524001ea64770000a08001c1018e4c80720804adb026478800270efa4005466949c003c04a3740018d647d4002a08001e70104508030080da09004bd0800c080108701d858801e0c7664000c0803ca7000ae4800c0801a2100df4c80b4080265301069c803c7fdf0c00cc1157bc002e,
  0xa5bf640032d4fca8012a08066290008ac8014673a2c00040800757c54b04801808031a90562bc800c176fc4006e080bed90007d08076557784001808002ab005b8c803e09a74800060800b2306253480220801b5902911880720800a63001584800605daf804aa09501c00f00805b4b018b048086051818001c020580002c080193118fb988150050758003408007d330612080080d7b90001608016f9000cfc803c5aed3c002009c7cc00060244a00030080179b009d408024693898009475f81000786de42000740221f80186080149f00149c800416fcbc003808224b900031480de061dc80018284ea8000608301ed000154800a52d3e800861a3d5c002208293390000d880320801307005a448034039954044c0803e57007f6c82160afd380018179f3800600800e272c7a8880060800371080048b00b5f500ac,
  0x279ea000060805a5b009f9c8030080def10007d480181a67b400c6079608006c080016709ac20803e04969c0316100005350368881200800d8100334884881e44f800288f3fe800180809c650003d88050080c4c90001a880340323a00008027310002e0805453001164807ad518800022552f9c00180802dc5024594802a01ed9800cc080025705f2e0801a0bab6c003608011d707798080a8047530002a080007f024f4c80dc4ce69c000e0cae5801ec6dd3f00028135ba0006260e224029408004c7395a64838a080032b047f608022080060700ffe4800208058f90002f8800a0804751000ec4801e13ea98003c080041b21bd30800808060df0016c08064080003d08000fb0eec3900420800f4d007df4810e5559a800180800b1106cd3880020807207000a64800408005ad42782480182fc43c003e080096b0054b0803408594df0000d8806618174c0030,
  0x80016701da08803608980890000bc8046080029500af808012080170f00cf6c800c08000f1018234808a0800aa900753080080ca2a000427270fc0166080826100189080e60c75357000004803cd2dea4006a080010dcbd07880c21666cc018c0803659000ed484a808000c70129e480c0403df4003e0800cbb1276708012d67e2400344376ac004408001f70191e4808425553c0018c5464c003408a7d2500003c8018430974001e080033d94b270801a08000fb1cce74801608005a704deb0804201b534002a08007db0b0568807808011ab03eaa8803c08179450020d0800c080018d0098b8801203618c016a10b5000168080161b00301081ae08031ed011fdc800808000a3080016f026b9d00c001b12401f20810b550019a0821c7bb9480046080007f080039706c00d006827e2cc00283a1b5c001e080887b005ac0806e08004a30e1464801c0803d37016434805006026c000c1fed1c000a,
  0x805a77002c24804e0800985007b08809a03e784001408195790014fc8006284c20006a080028101761c8102038178010e080ab73000f0c81e281d6b8000608003a95d19ac8036080a8e5006d90837e04eb3c00c4d010dc00a8080961f00617480300802a8b00137480300cb49c00660800241350d9080aa08046c9002ddc80ae08026dd002ba0801201e7b400300804465029554801836436c007e33c9d00028308d60003c080001f12d518805a0800b1102e20c80900805c870195e48062082268100085080120807d53006dc480160444c0004408134350001b8810e461be400ee09fcc0005608d034004008012df0037bc804846e09c006e106b98044e0803aa50003cc81dc025f0c007808031610911ec802e081d49b000228807e08001b103690c817a04a0b80002080504701453c800c08003fd00443c80061c8d700004ac2a68002a035ab4000e,
  0x8003ad92b22080360806cc701a024813808053f500940c8202acca40015c080008b053e688012080004f043fbc80680845f5900003480224db770000203091c009a5cc3b80146080076d08032c80ee0800dbd03d65080a2041fdc019808001b108004cf01062d0060246c84000e13aaa00054113d38002408345bf00043080180c2840001e08014e718f104802a066730006008000470992f0801627d37400123d0fe00002034084002a080137b00e6f880361aa3dc002e08000c5013680803608cf7af00006c839e085418022c2000007080003b572881023c0802353017d88804808000d302e7f88054040ff0000a08087c500ea548006163e9000240821073000078800208005990a60848076080029503be988110081212b002608801008233a100013880023c64b400221d7f30004e1451c400444812dc001eb234500004056f2800421048d40050,
  0x8576dd00005c8076083b7530000788050c501e8002a0881a030000c4804608892030000a88098080029501ad98802e12b04c003608029c3001110801a080050301543c80a208097d3002a2880060401a40046080027772b940801e0800067590dcc801a0a3d121000010804c02c5380018080010f0257288030080052fc02868808a0816171000d5c80ae08096ef000fd8805a033114002601acd800120800515007c9c803a080008b06c12080c004dee003863f0224007053b76400e4043adc00660802f4b01a6a082a608007e10c8fac803e080247f002b28809c13e0200058081d6f90001b0805408004550331c880441a9b4000280802e79002df080200957b0001002469000060803235001a1c800e080016105c938806a1dc58c0014047e9c006005797c004e0816c8b002bf080340c442801160800fd90158b480a2081dd970001b8802a0805d65011c84805a085675b0000b08048,
  0x8014d5000e088012020a04000c51f77c003008acbc00580b88e40008080385f0004cc805e08001152c418080063a5b7c006e0801b6b07e998807c08000bf373860801a1fd80c001808010930199ac8012080017bbc41e880040800347da4c90801e0802fed004b0c804208000c508000f101707100a216eb4c009e0800bf53ec33080660800d69002834801e0805383000748802e0807c810002c4805c918f3400c0080821f000bec826e0800bb90e9d788206061714017802b19401742bc1f400ae0800cf75771888006080049300873c801210000116d9b488002080051b00319c8052080010d100ec080141db498006634c604001c01f1dc002608153800d00812eef001cf880246a2ae000e608a524b0000bc801e0eb378003c080013d30bb60806a08f5d2b00003c804e57ab30000c0cfa08000207382c00d80cbbac01b0080429105846c81c213bdc00246,
  0x2f1ce8008418c8b000ca08009590037d480488ddb240030081b66d0015e4804e0801a171650308036411cb400780801091007d1c800821515c000c01ef7c002408020ab14afdc807208006ad012fe0801808206830001f08034527178005c080637d007eb0808a08000839b729c836a0a1c2800244d4ae002640811545002e988212108464001c080085f15a4dc802c879d7c0006080cb030009888004080371b000c9080320331040054080004f1b7c0c801614ed58009838fa98006c241670001c033318007401d2f000060a1571f000014803a08edd0000c0802c57002328800e39e2dc005408149cf0006ec8016080030500e718800e080042700fe5c806408001b7035acc80300802a5f00ae548006080326b00163880aa084671b0000f48006080aa81000638807e679f1c0124033cb4025408b2a3f00002c80340462e40180064b9c04a6,
  0x4a4a000664974140006225b78000c2186b0008e080146f100b0c803803497c00460808023000258803e080f2770026b480100800397016554800e36d0600006081a0a5001364801623359800960e8a1c00680a6ea400122438c8002a08e3f40088080040901fcd4823a20f2b0003e0680d4002a0809463001a20801883f050000602095c002808031f705c76c800e084099900041880e20349ec04c8080467f00215480ae08008e10119e880303a54080014042a4000160953340014052e14003c19c1b4007808023b10c57f4801267e260000c0811381000458807e26ad3c002a08e1ac7000028800a06525c003e632b880006080300d000a1c803c324794003c0907c4000c080269f0199c480e408040bd007ebc8046080015b049b00819273788c011a08080f500031883809167680078,
  0x5a753800ac08018670168f084be0c1c20f00000481120293d0002c080148d008a688030082c9b9000398800c0d2da0001208483c00542f48a4000a586f8000a8085433700003080f23ee64c008a429a880012080c655001e8cc00a08049e5005a00802c080e76b000188802e080763d004ca4802a03e5c8003210dc8c0136080018d08002e3057139004808028070012a8804a03151c015a08003970094b0803808018c702e5e080f008003fd017c0085aa0800cf7009114c00c7fb0e400260b34980030028aa8007c08000c7027690800208c6d4000608001c10344e08040080017b017460805a222204004e08009d901731080740800d8b004eb8801008004fd0051a8801e1ebb2c000608000e30198c0804a080e3d10002b48060081c23100008c82e238b8e800160206ac0018081de2100078c809024c90c02be080044937d9d081f2083791b000054812606af800050,
  0x5b3b6c003e740798000a0b62740012080187d026400803226b9cc002e01ddc0008c02d2180028080e915000108810861c158000e0822e7d0006d4801c0800de700558c802c0807991009cc4806008013c31261b4806c01aa9400780801edd0014e48042094afe500001080240800f59003e0880340800a8100612080200801093028ba0805e02f64c009208005cb0aa5408562083d445000264824c27879c000208006d90111e0800a09ff82f00000c80561bf6a0002208274e500006c803823683400220807439000828802697767400182c089c0024219e540018080089b008e24802872fa5c000e01f3e80064080010d035a00802a44099400260800647009d6080360800c9105383c800c5f29fc00040e961c00020785500054080bf39009d88800a0800e3b0823ec8042bec350001408fd4ff000028807211a734005a1148500054,
  0x803a63004c9480961c54d8006c08008150037f080480800a99089ba080280863a430000308002080091d00745c80a0c67e8401580337e4061809c21400040800925050fc4801e08001e70084d880127bf444003685ab98001e080079d02b9a4805008008cb001eac801e0c6580015a0800407003cb4800c0803c71000b64801406f8b4002808021fb00eebc8074083492100007c80d60800a21008718801402d380000c2570f8003a09b0d3300000c8050151afc00580d857c000c16299c0014020b64000a080008b1b8130801a080426101b59c804c0808eff000264805a0802b4f00f9308038d643e00046081607f001cd4815608245c50000d8827208005f302267c837c080343706efdc801808161230004bc801801e9cc0038235e14001e0803f5f00b6c0808a1c99b400580bd54c005c1fcab4004808575b9000094800a6c17a000080c1f90002e,
  0x80010700ee58801215b3b4003c090059d0000148076080e46d001c8080b00896ae700002080540a95c8005e0cf30c009e08000290aca8084e0081f7b70003408040080006d08001992fed410006b48e5c0054080a0c900768c80260824e710001408012080ba0d0002fc809a080a7bf00235880060800301107a54804a08002a51baad8809408004452b5de0803c0800d21376f68803008016f70167e880c20469b400be01bbb8012e3efffc000a08082f90051d880080cc2a8001c31e390006c1f6548007e080006b1df46c80964659f0004ec2c514003e0acfb800580808b21005f58801408123dd000160805a1effc4002a08027d103b048828690081c023408226250006b480320800a6776edc08036087bef9000034800a08003fb029340807808015490068d08006389484002c09c44dd00001c801eccc430000a080025708003cb0155c500aa3787e8000c0c571000940802d3b0b5128804a,
  0x800fa7201d5c8126c0f618000827f5d803405016d800386f85e800460801fe700077480b40c5fdc00c2080033d00fe208048dd0e700060080028700e4708036080051701d0bc80820808ac700192081ca49a3fc00d89747a400884e0594000e08024cd00f5b080707889d000c00802d07029070802a14664c006e080098f007e20801e4ff7ec00060eb898000a4045d40002c324800028077af0002a080238301193480d20800a7f12c318809c08000130db600803208fc37700001480d64d5ef002ca0818c35000a2c8096092952900003080740803c43018c2884f613355400a403430c0034080026501278c80c6037860006e13a26c002a0806f7d004e70801e0fa2bc000c147dc4001e95c620003008024fb00d7008004080051101f21880120800233031d7c800c0804aed00186c801203ad280066583bb40062,
  0x3854a800300827509000b6881ea81aca40122071a20003a09eb2c001e1f017000067874940012080007f0cca8080f8acd41000845a29c8000ada7354000608000e3010e18806e09010c008e339c30005c080002b4be91880d0c57ee800720ad064006c5de85c01520b925801ba08020ed00a4dc805008000a708002690187b50010a2018c01a008049030008a48010080234504b30c800817c42c0022080bb3d00657080600814425000150801e93ef1c01280801a93107bf48036058238000c10f400022e08002875718448318080298f07fae4800a1258e000800277a000063c0584001c08000f1082944801208001a504bac880b4026d90015c0800eed04795880b6ab51940078035624000a08009d901240880441085e000220808ce90004bc805ab4cd680006087b84700009c801a080008305daa88022,
  0x80676f009dbc80de08006d9005928806c0800469031bf0800808002410f7ca080900800d1f3b5dc0805a080075100205c801e024bb000ac0805b9700fc18801a08000bf0226b4801208002b3038de0800a08001df73338c8018080010708001392a9ef5002a091c68d00001880260800dcd10c7a48024031e8c003c08002690117f4805208000ad06ae78804e2170bc002a068ad8002c08025d900f890832e03f39c00b608008bd007dc8800c205870008250658c0032cf83c800a8085c16d0002a880c008029ed06e318808a0800c7301e35c802a0a582410000108196080060745f62480d8080121f06681c824e08003a900ab08804e12a3340058048d1400300804fbb01c64480660805b7900366080300800d4f0315c080240800be9025fc880120801e4f06e73c8030080136900657c80da1bbcc000161c69d4000c2a881400080804609000a3c801808002b300991c802e080103d011ee0802a08000df080010f1740b500420811ccb0000d88158,
  0x81895f0013d4800208001bb05b1b0803c0811dad004b988004080043f0512108002071c14004608000ef119d60800c956d7800c012c648003c08003c70284708036206d6c003808406fd00007c80120802ff50082908064081b9eb000318805c080ef930001d080c608047bf01555c801208003f5017a20805203ea9c00f0071e5c04ee42f200002e382854001808023090028ec800608000c703cac880542553c000e40800199062d48801210ee4c004e08000ef08001f707876900682ded3800520804613000a74808c12c47c0022081b9b900109880740800223016880803c0802209002ac88036154c7c001e0373a0015a0f4a34001ecc11d0001a0801381000fdc800408c669d000024803608000f1025368805c0807673017750800a080274d0094d480200867747000034804e080085900bae0813608020ff0716c48050080219500607c853a667de00054081d071000178801c08000c1050dc0801e,
  0x684300006ae464400141354c4005408a186700005c80782119e40046095cf8b0000188254080332f0034108654092f9800103c9f780044080017506f800806401a5380008089ff800226a6dac00380714940040080132706194480360805da3001c08807e080010101323c802608002930437c08058059b5000080800a816af880804c08006c503d2d880aec88dc4001e08ed8210000308006081b8bf00141c8006080360704567880660800d6900342c80060eb020001a080240500142480360803d1903eb4080340859473000078804e0806a69000264802a080c89500025880d276c104007a356950003c0650f80034089b699000090802c08114df0001288022236c9400d208629ef0001b0804e178cd40084080049d0033b484e20800c830a5cc8835a09f34400222323b00008148dc000100f5520001a073e2c00100800959024d74800c,
  0x1672a400c008080ff00519c800263aa0002f4080dbad001a688282030814000a08003e5054f00804808323990003f0801808005a700b340800e15481c00460800071080041b039d09007e13076400060800b3f0158708008021880001c080017b01141880300876cb70000488018094f68001e02a834003e08002cf08004a3006d010006080020b012b9c80a8080009508000b5021d95001008001c94a5adc81020a6f80003208037c900220480460800ef90107d0800208014cb021134800a02fc5800600800c0b0017e8806608053b90005948006276c60006608015110024cc81b6057bb80228082de11000ac883141507300064401358002c082216b000070802a080e42b002dd4804c08083b900021c80c015528c005608313e5000068802a8422540028080077336fa74800e5bb688003a0875acd00014480aa0959aab00001080a008018f51f9bf08038bba8400028081ad31000c9080660800101080048b01881d002a,
  0x80058f01b7788036148154004002307c00b408005ad002a3c8164081f9db00022482e002d75c009c51f0540078718af4003e0801835001598807885f538004c08028bd043770803808014e7001d8082f40d2a78018608034f10021ac801c026e5c000e080a6f1001318800c080c91f0004a080463f9b940036082b14d0000a8805a08312dd00066c800cc6bcf4008a080398b000d38800c0800acf095b50800e088171500001c83d2ac93d0003c080ff850008d8805808754c3000168803008008f5007908805c591b900016038c940134080243d052ae4815c080103f0010248078080bdd1000704803408008bd02f97c806c080046902979c803c0804a1d00c2dc800c02187c00180801345003ccc801e080210d00b448808a0cb0f40014086381b0000448016b3da50005a08002f5022b548018080142f001d7c801a026fc80040080078d00544880c209e4ec001c031c2c003c,
  0xa911c00060801b55024bd08044080438d001ca8802202c2bc004207af40000c08020ef0009d8806805585800586f931800f20803f79001ebc8358bb95cc003604ff0800685a48b800de09df1ad000014812c0804d950009ec8030417fc400040794040032189d88001c080008908002a501f2c1003c02fe680062080154900ecfc808e0802335045a38804e08003b90123b4801e066db0002a400e84000e081dec10001a0800a0808f23000e348062372f3800d80a4f02b00000880c449497001f425e32800100defa8015c383cd0038001f5d000281d388000860822f910001fc802e0828c370001c880e4058d70003008001b70c25b08068421ea0005a0800c831675cc80360ac700002a080116f00454c8046080202d005820809e02d9ac00220801d41038fa080240936a8003e01e80c000c0446540066,
  0x8729300018284e4000420f6e240042080184d08c6188064089670000e08005cf0093c4801e0818c9d000a1880040800bf500c9f08006100e24004a0802359006fb0805208010f342e334806e088f90003609c94400120d4ae00028090db000da0f0d84026e080003d080007158a5810476599a2c015a080007f470d60804807623000440800abd004268802805db8800bc04ee00009623ecfc00340816bcb000294803e0a47bad000010800a2f6ba400420809caf001128807a080021d01eadc80160373f80002080124704db64806004eebc013006150c0018080f4030049a4803e0810f33000898822ea431bc00d808433c7000074807e1578e0004615677400aa0ce180033608008695f027c81560804db3040b98808208037f1000abc809208002b30080c0805202948400487edd34005608007f76fad60801c0356580006,
  0x8007dbbd1c5c801e08a2b3b0000188030080239508c388801e1b7a64004e08003f5046230807a08001cf008bf4800608414890000b0805409eb51f00000880120801e4d000ba480ac3513cc0032085c059000248801e0d1c140052142218006e11851c01b6080413500c7408166080050b1f5edc83680800b2d00289c800c0802573076b3480720524d8002a080082900256c8034080096b007fa480627769380004416520001e10284c0032496e80000408001fd00f018800618bb14004a025e9800f4080078d02ac30812c08010210058f8803808085b7001e98801008002f5013f988276080ca9300044480260c2810000624df5400dc05e4c4002ca1f7f400dc3fb514049e08a175f0000c080c601af1c00440800167a7317c803c1a327c00120803aeb02cbd0805e07bf9c002a08001b100a20080360800eb1001c44800e3e2258007888ce28000c,
  0x8078e500b82c80fc1e38ac00a8080108706474c8096080017f00efa081b60802d1d00f0b4801216173000060800bcb002574806227be4000782eaf5000c408196490001088570080011b00df9880846e4ae0001409bd75f00000880120801591028fb48018081516100122c801e08000fb61a908803605f584003c0801a2d00d60c800c08c9af1000014808a080887b00032880040c0870003008006f12c439080841deff801ce08000e9048534808001bf04005a57aac8000c08004e100afc0801845dc90007008001fd0141908084160158007a08011f5001afc81080800107080030506898d003c1a4cac003404743c004a08004251475b0800660c46c00d608057af001ed8801a080c18b0038cc803a08006df00849080543b8c08002a0469bc00360803a510152b880e608022f70011ec800c08005ab0a729c846833196401ae0801edd047d488036080f8ef000d2c8006080069d6ef8e0807e,
  0x80254b000bd880242e912001f03efc40004e100001308000c16121bd0258351e1c009e0802abb00b6088034157ef000380826315000d6080280800fe901f17080060804e5f0024848044143e54004e5c8460000408001c9011a18801a0fc01c00e44af5e4001808f464037c08b64f100002480320800b030346f0802808010b1001b00801e0804c8d000cb480063fe9b800a2075bf400060821c61000858809201cbbc0042863bc000360801aa705ba3c800608008c302d3e88576026cec00960a500cf00001080041d4078000608002dd0e925c809608000b305ab10801a080c07f005e648006263770001617f064002608062ad003278802a05d47c0076354af8004809e3cbb00001880bc08000c108003550131f10046893154002c1a37bc002e08671690000f080181a238000600801b2f00c6c080180801ff300b1f08014033fc80090020228009a,
  0x8033ad035aac82500801f0d0bd33c800608025bd0200e8803803368800240550f0002a080ac3900941c808e088f2a300006080300800481c74a00808408001b114ca48829cd7a5c0007008001eb058aa082b80802e970011d0800c0804115001ed880384318780018081423300012880160807ea70002ac80620acbf8000608064390002ec807e28bd40000a080dab3002244800e08067370003d0815608021a100cea4802a1a7fb00052080480b002cdc80e402856c01d4080c03b0006cc800c0a27a4034e5e6998007808015912a5a78802c08018b9005a808006323a6400060800c31002068805a0c74ec00220800449226a708078080eb09005b80817408031030034f88062c040dc00060836d63000538803a08011150c9b4c80aa080008908000ad22120100420c4f24009c080b5e700180480540817b400648b2444003e811d4800180800bb929eec8803a026e2c00262fe1a800c0,
  0x57a28006c4918d000040800af100316880ec74bfd0002a5d1bc4000608006b9aaa890806a1fb96c0056080085d0d2d70801c082fb4f00010880ea0801777001e9c803217d5c0003404d358003608008db0119dc8060080164f0f7104841a089298000e080141b00c7f4801e9e4320004604782c010a0800139acef80807e0be58c001e0800083080017f03d9290036091f62900001c803a532f68013210b32400505d6a3c00180801bd701de24807e02f2a80006081ba5100061c80540801f0f002c6c807070676400f099573c002608073df001358803c176f0000540800a9f025bf880520801a690333b480321318d000580bf8e0045298462c004608002d7080037700e611002008001a30f6c708064085a53f000258802ca706f000400809d5b000450804a0947fc001c0832f630007bc800225ffc0005a5872ac00480801d7100395c8024,
  0x8000bf313500802608000fb2c9b4c805a0b0e00001868c1500036022dec003c080559701d85480403c3a8c00480f372c000e080340f00fa40801008077a701a520804a080949700f29c81421b343800f80203480048080017b01ec0882ec0404d0010a159c74003c09ccbc002e08019ed1b3078801808005995c89f8801e31878c00b0098e72900001482fa01f8b8007841978800060372ec002e28617000600800ac10b937080540303d8005008000f101fd08c0180851f19000058801e0804c0701de9480280801fe1000c84803c45f804009c0c9624002c08001b10800281012cf5000a0800335016650804a03c07c01720800d811e29e8807e081d8c04280361f40016054de000502570c000d008102df005220801a1870c400780801fa50e2c5481120838c770002288006a1e314002c08353dd0004dc80168e46880080,
  0x800f43001e5480da03ff9800940df1a0005a0562440020044f0c00049e3ed4001a0257b0000c08a4e5b00003880341b78f0000632ed940026080664d000f38803c40c5a0017440a85803b808ca1800263c844400121175a800222f289c002608dd7d7000028833c080ff490003108018080648d0066e080166c888c0038024d9c00cc08104ad00091c8040080077313380c802a05eb78000e084db5100022c803c0801a8702e6f4804e0b7208001c03d3b0002c4d1de800960804207000464800a0806295000468803c1a26e00024804af800020f2d4c001c0846b7900029480126b41680024080022d080064d00ad1101260b06c40270055734009c080146b010c8c803e080028d4d657080220800cc70012e4806e081f69d000bf080a6080118145009c842608002b327db7880aa14446c003a44bbf00048,
  0x80264b077ec884225a173c0088080358d0005ac812e08682d30000288190080068504b3488120080035501a5c8815e084be930003c480101d4bf40042109ed8000e040b5c002e0800abd054e708002080191b018b84802408008dd06a924807e052b2800580801f39000dc8800c031bc0000808043a5000df0807e080d4a5000bfc800a08018c106a9e0800c01add80080080732b00d018802a1e0cbc001c4bb814026c061f4c02680801357381f3c80ba080078d0023a0802c080359907ff2881d20831dc90006cc80b4db045c007a083703d0007e880960a61fc00760802a01004a10802c080057702e4088090067628007c08001bb00d08080080801445253eb0803c08012fd034918805e6e53bc003008021c100108c8044080011b5eb8fc801c0804b0b01b564802a0800089080063d0409990054080001728b7e082ae1404c4007254562001e4345c18007408125e7002450801008007ed0a0410802a,
  0x8042c50019008046779d54008c0391fc02b007365c001809ed2a100000c800608008330180c080500cade0002e081091b00033c804a08027d1009b30804c06ae1800e408006ad175f5080a8080060767db80802c023be8005a08004fd7ca06c803c22a0bc000a08018e5199e1880749cf400002808004b1a2dd70809e3ac814005208011690020d080805195b003f412d8d800200a9c9d7000008806c1d49d000b20800dab05fed4817605dc800012080035f0c5ecc8130650f64006e08002a10d5be081c608006410370d4803c100004708000a309543d005c080013702650c800c03bb7c001608001390800151012121005a080243d006abc805a4ecc1800062227d400080c3cec000a083ba9b0000a8805008057b5001fe88084080768b001ae08004080046900451880060800e6b3c9e348062026498006608001a5d1db848070227274004e3c1a4000860815b77001d2c80be,
  0x8002d7013888803008253d50000b88012080048100c9a4806c08001b701e5e480160800035ccccc08032083dfb700008c80122f46e800181770f8007013b1f800140800859de2680800a080025701590c8032100aa8006c05f450002a02c2b40042087132f0000288040080005306db48801804498800b408002e7013a40801a0cea8c0040081e23900008480020815f23000938801201d84c003c080cf61000164804c08003fb08005f3005cad0056080038b145988812c8581d001b00823efd00011080d20800b9b35969c800a0805bd50020288042029e74002a3d00e0002c0801127001e3880a00368b8016808005dbce08c880a426aef0011a033e8c02acd98134000a0f09f0008c08001253771c8801803cc38007008041330064c880260b42d40040c9894c0030080006b8bbb7c805403cc8400540807a69001c74803c08034c9002f048038082204f00043c8042,
  0x824605000168801808006df0046688062083cd810001948058a88d24003c080021d0c588c805c0800e59001714800a8e30b00032026ca400161b1a40001208010e702dbc4803808ae28300007c807c08025cf006fe4801ad0f30000d60839a4f00033c82960800bcf016948804c040290000c034a880042232524008c0a7bb4024608001750598d0811a06f0dc00b437d68c00de0803c6b0018f8800408001d35249d080de25164c000c08013f3000f24800c08003b30ef61c8072080d7db003120801a01e7c40010080af7f00297c8008b60f1400402a68ac003842920c009a02d3d801be1b12ec00ac0800e270be3d4803c0800047080026b31ccd5002a080143b004278801a2ad31c00220955800032090aac029e0e93a002580800071080046307ee7101d4080014b00b0b88008d64eb8002803c7c8001a0801d3900149c800a165ae0008c,
  0x51acb0002a12aa34007808012bf06e2bc8020080017f05a284801e09a63000f0081c1cf000530805216e3e400420800013557aa88002080300100c55481c0080074500f8348008141c7c0016c9826800a80800c5b75d9f88002080123700481c8016080283100b1d88042778bcc002c080136d08b474804e34f03001020e1c2c0016080004f080006b20b3e1002a16332c005a0809a4b002fb8804808001f301b5b882e408001370800355044441028808002dd004f70803405119800060855fc000e08051f5016f6080b80896b8f0000908032080013d0619c480040bbb9c001ea184b8000c0815871000570803808002ef02e18080a21669ac001e0800565084200808a081e1ed0003348148080013301a4e482a0085117f00003c80620b08e8002a220574000a080042714bd1080440800a7580783880460c10ec002a0897de1000078808c080001d080013d8024b1019e08001df08455481fc7e4b6c0102,
  0x7264f0005410d4b8000667529c00b202fd1800780800abd00b6b8803c02ed7000200a15051000010809c83be680052080157d081ec48192080742d00a170803608168c5000c8480e026f81c000c08047dd000e3c800608003a1009100805e29e92c004a08345250003508004080079f009438803e10e21400240804e9b003c64802a080010700f8b0827611a6dc01060804159017838810a080150b0804948040082e3f90003e4802404383c0026589250005e0800a13001a4c8026080571f0016a8800c08034d3031630804208025cd01945c82be0806661000730801c8bd808004808049690017e8803004789800180800ad91626d880620801d691c5a34801c080018d082e54801a0bb61800c408011270012c0805008045bb039b2081c20a2be950000148052080062b00c048803c08009077b060080500b5120001e084eb7d00020c80100a569eb00000c8158086613d0000f482462c4a88007c,
  0x80008308002d70e4ec10172083bc6900015c80c0198aa4004208001af016e18802c04d00000a008001bb01074080240803ffd0009d8800214015c008821c48c00067fa1a800bc080119b01f8a080b2080762d00030c802a08018d9000b58818805da780226080017b086d9c80bc081990d0020cc802407ea3c001608006833730208018080103f07953080ae08021970157ec805a0838a73000060802a080001189dbf4802c0800647a3a134800608083290006b8804e080a10500139480360267e0001293263c0004707cac011c0800727003f0481e0080064101111c802a033bf800481fa5780042082c26f0006c481da191a200088054750002a02f8140012daae8800185028a8006c0361500410922bb0002208e38a300006c803203686800a0080067904ab38800608030cb00065480a40800175219a048004080856f000dbc80720800115172f08803008009ef186f78802c,
  0x5afd0005e0807db700159c801e2a0ee802f69252ac0076098dc0005c058e58004e080017f08001eb00d9c5011e6ffed000ba0800c5b0070bc80120880be50000a8803c08002512b5c60800204a81c0030080008b080075702fe3d000c080438d009b3c80180806d7b000cd4804008019a30017f481b0080063d56a5048030080222b030aec80b40808dd901289481c20a8a080038048a8800360801369001a848054020e8400ee0800209080044f00afc9002008060110034e8806605c3e400d608004c1021e10819a08034630045bc8024080004f080006b18299d009c55dda4002a01a048000a080e3690001748014024adc00dc0800bdd4a1a2c803206a3f0007877c32000585f1f9000300805e750030f0803e0800be16d310c8082080005908000b509f331008c139e08016208131b30003dc827008070a500578c800603b4880004630300000c0804a03001ab88048080808f0011b8806c08005f31fe7808020,
  0x79f610005e272e74002008010a500599c808408476a5000034801208035770039f880043f6ae00068080d4c500059080ba08000bfde26bc8286080007f1e1770809ecc58c400b4080637f0013e4801811f86c0058080017f064adc8048080013d02ac6c807e077640003c080036d00d42880c0087f151000168806208198d300220c80fa0802543000b70812802aec00100080963d000b4080300ff7e00002080125f012994802a95a27800a8080521f00a9d88048026588001608011f5014094830208007bb007ce8823e08000df08000f1102bf50092080e9170007b8800648169c000c080017b01e82c800605e688009a70b4ec000c08000890b2d9480c6086c64f0000908042080119b063e1c800c0355d400080800ab5047f5c8036155df800a614f3dc001408115f1004c6c80161cda18001e087b14f0000b48072080d1c3000468802601d554023290181800fe0806b11000a54801e,
  0x5f2ac019859e26400360e754800102ce18800120800185352d1c801a0801003027280800a0800e270059f48024970eb400e03ab584000a08013ed2eb0f0808c08057a9004868802e0800175080031300fdd5015e0802c35008b608120080421f004ca0836608062830159f480220800a6f00b970800608001c908001cd0664750006b4bfe8003298755c01cc7676dc01bc080615b00147c801a0816723000790807652c44c00140809d5b0019ac803405d84c008008003e56eaf04806608004c71877f8806c080015d011bf08010080328d01b630800c0800265095e98800cc307e0004408004cf00a11880160800449166a4c8026080011b32546080583aae5000240852ff70002e8811c03a870002808061ff001ce0809608196b7000edc812608000c108000e903ebc900660c5f64005001a0b400c414cb5c011a219d800410080085315b7a0800a0803a1500450c800608b4400002080028121c1f48036,
  0xf191c018c03386c00d806f25c036a08022b70c0390827e270044006a080543b000a20805c08085eb00057880a0376068002608001af31465c800a08000e901b6d880b40802d610077a0800e1dca34001c0800139080015b0740f5000203cfe8003a0938dc00720802e570326d0801e08004bd0599c48042080042d099cf0802ab5947c011051a544004234afa8003c080044f9509c081200df58001aa0750dc030a080913d005dd88006158ab400663a494000e0080f48b00158081a8080d1b100015080060707f4006808002ab02d28c805208025d902eef08014132b08003606470c0012080022312aec880d00800449004f388002080755f00184480e80800059650544802408009235b30ec8098966044006c16d7bc0076b667d8000e25e67401b00800dab103234803a080024b20a58881c80811fb30001f8815e0dff04004c080017b1286ac8170,
  0x16b7a4000608002dd0101288066080006b08000a713b74500660811d67000480803808001610533b0803c851888001008c93df000018801a3dcf8400220800251017d0080264b5f840010080352d0258cc805008432730001ac80c008016d9132d9c80280b90dc0014c1729400220a4dd80042080040f01b24c88b80808f45002874802409c19f900000c80540803f79000edc800617848800a403d780000608ecb4002a01fd60000c0f45e8000c080337f008210800a1356e400080800fd10140e48084095fa2500002c805a0fac90004e2385040030080028707e52c80360803c170005f880042d5760002499ac3800aa065e6c002e080129700ff7880140805c0b002f80801214a914002e0815893001b00807e6655bc005c08020ed01e77c8058080283d00210c803ec303a0003007a440001c08002330f6438806e6817240048ce3b3c00a8,
  0x8010930107c080780820f000340207780182080015d01342c80ac080028129c73c80c6ca1d00002a080ddc5001dc4808a4009c803120808cc500507c8060080002f05049c800e085667d0000388004082635f000750801a08008592189e4802422c0cc0066080e1590043288012085cbff0001048018dbd9dc0064a5a23c00c808002cf06f95c800612d4f00028080026900ce4080300805a0d00066080024229e400221ddbb8001208dd7fb00005480c8030164004208003a1143ce0807e08180d700075481b68649b8041a0803701015c7481e65e5f68000408005d1017a9080d2811f440026100002f09fb0080040804bf701540880300804847004518800608006cd29450480360802fdb0046e080a808001e70582f0804a21edac001008002f500dd04806e0800101148840804608000c708001bb1adccd000806dc0c0010198a8c000687a75800140813ed300073080040229680012,
  0x5e08340046097bb3100001881c40299600006cd61e4000a08009fd001e008002d2269c010008001c900e2ec802a0de468003204d65c001e0800209186208806c08016b500e6b08004080356504768880501866c800660806a91014804800a20b8a800e00eea78006608006a10585ac812c08227b90001f4802801dde4000c0800eb103fb64803c081b6a900186c80200801ddb007174802404397c0424080008907d3348194080592100bcb4826a1fdd680010085d9410002b8805008031db0058a880042b03b0002608394e100076c806408008f5017124801838ad140086080011507ab00800a41d03c00d20800071080023b0f04f9001460fbe0000a6e5af4000c080064149c1f48096082e8cd000078800ecf47bc004008002690364a4800611e6e000860801d7d012e2482620804451000b708048687cc0008008000f1b6c3c0803609f4c4006408035e7000f848026,
  0x894a53000088806010b80800040553b00002081b60b000154806c19ef940024038a44009608018ad031900800401b5280086080a8e5008014800c03431c0040080207700423c804a1b2a40001e052e440006080014b012bf8804809162490000288012070b0400d20800199080051b012fe100660800bdd002e7c801e08001fd014bb8858008087f7001398800e460bbc001208025810042b8802212f48c0030087fe650000e4801a08030ef00fb0080900319a0001c0800d8b044b38805a2dec7c003c08001eb08002cf01f6bd00f0080597b0016bc808c080013d00b57c802a080576d02af108010066750007408290930002c880240892beb0000a0801c08003cb1a7888801e0800f2500c1ec806ed426100078080476f015ce08006050d4c0006089fa8000c047b70003401c5a8022208003b902e11c83f00800b9900750c8056080059f07b47880903a93a8004008003df3568988032,
  0x8d7554000c19542c0104083cbc003a15f6d8005abbb45c00020801fbb0e03f0800a020eec00140801a89220eec800a07a5e0000808017cb0029f0804208003fd0059e480340800b034ddc6c802a0801b410039f0804e0800c6101011c803e045208001008001c108004cf0092590018202518006c427a700012080114712f954805ab90598002464a4300006080493d0006cc800203736000941e8e08005408061cd026df08060080110500285080025884e4001e31b2f0000a08003c706909c805a0800761014c2880260c9a5400820823cb9000078800e089e83f000044804e080033d05330081c008012fd02c880839014f52002c4080dea100052880660800427c72f0c801e080057772e97080c6180000790c48c800e085785700003880640808609007aa0800e08000e9015b8c800a080059f009f90800c02d4380002086932300007c800c08083ed002b3c8024080161300fa64804e,
  0xc1a680024081c8710016608012277b64005810000132e4d84823a0808b07001ab880fe37880c00240cd834000c2b3dcc000615cd100006083012b0007b48010080b91b0094d480440800e21012014801608063c1024f90819a14a01402e80bb2d402bc8762c4006c195bdc0002263a3800040800049098cd080141d34f8001e08029ed000a048054081e2c9000694802e08029e30039d8800208004fdbac8a480b43d570c003a08001cd06b8f880360800af1001974801e08015f70afbc0800c069ee800244831e000540800b471e508880301033c8002629203400a208003b3080055700c849003c9f4c10005808c460002a080061743686c80b412216c0006085f7a10001c8800c01c5c00066080002908216480301f6b8400020800f6701d8f0806c0f5cf8004608036370030fc82300800c7300184c83f00cb57c008808041f900591c8030,
  0x6f3c00066081654100020480680805a1700068c81a808005ad0045e480ce0275a800100b84280060115008007808033b9010ba881260ba2c4002408003550eb2e4805a0800d81128d608014440a98000a086c0400da889c700072d8bd940012149768038806640800aa1eb6d4001cc5f0f4001a082ea71000188802a51fb6c009a0344100038146c2000900d6e400036093e2400160805683002508806c052b30000c08010af12bad8804e1a43e4001e0692a0001a0826f410000a480a811fbf40538082238b000174812c027ffc02ee046458000c08029830100e080080801faf002e30802e15bc0400aa01b220001008a0c0003209bfd5d000014807c3603540018034f5c001a028900000a183fcc001a080025f0678b8801e0801229002a1c807608024dd00f6308014,
  0x45efc40036199d880006022b6c0018082406500041481040814aad000e2c817e0800fd301585880301f0c08006246297c001c08006df2275ec804a08483e500009880c408000950300008092080074b99937480a6080025f00ad70836e0299740046080416b01bbb880180827e27000108801e4074fc007e080010f04224080ccb122f8012e0298f4002808038a7010d7c801a08001eb0850e8802a3ccac4000a08037ab000a2080aa090873700001c8012039418001c082dff10001b080143d4fa801ae08015bb00edcc836801c28c0066089750001c01c188000208f2de9000034806c453f440022080848b005b0880420800b5701ea8c807ad6d5c000c01ada4000d6080bdb30006fc824e4258e8000408010bb00147080c8207460004c081e58f001638800c0204900002080151f1247fc80d8515ac4000c080a6df0003ac804e0362c80004,
  0x801855002b98803e08011f54a569c80ee0805a4d0003c0832cc7041800062ed5e4001003fdec0056080d603005e1080183871a0000a0d0e240062080214f0059f88024080438b02e0c080a60800c6d003fcc806e0800eef04b5a880820800e8700d6448440bf05dc003a080f96d0050a0800c3da53800120802a83075d14802a0b049000620e30e4000c0410d400fa9348c00096080477101c6bc800c08004810058a480384ec01400183eaf6400880800ffd00ffb4806c1844dc00e60966c800060803bf50080cc8216080da290017b080162d191400aa09052fb000050806c18384801aa01e11c039c027cbc00240bc8e5500000480f61d7b080036080d811001364801c0817c1500084c80840805c0b007f2c80062644e0002004b9e00030080109d34df0080460c7bb4001e08000e908002390151f90030080dbaf0033a8800c0864c0004e,
  0xe415c024e08afd2d000040806a06aecc0054026de4003e1ef428003a080aa470002f480622008f00004366918002656551400e2080038facdbf8804a02c314001c080076103375c818e032c5000b8055ce0007e080179f1dd27c800206f22000122d62b400420801f3907de5880240801fa5004510801e1e9d1c001c080030500bd3c80141f623400520825ef500087080026935bc03780802e5b0042f482e608003a908bcb08008031f6000520800b1b1f33d48008451fdc003a0816183000858816471a970003a080125f0012cc80420890ea50000d8800c0800af30196e0801e0808b9300030c80120e5d40007a0806209012bec8018280664002e0800b23003840813401fc58008e0800ab50ac0bc803e0226c0004c0803469011b08808c062b700004790a8801700800a3d00d22880460800d130585fc8066080004710dcd0815c,
  0x8003f504693880ae4a3994003608005db007770802a4762ec000208840650000e88082342a1400440818a3f0006f480840225bc00785eb94400ca0228c000121ad354009208002d70112b8817e5c1d2c01bc0800a7f38358c804a09d01000ac14f4d8017a080215f02244c818c080483d00096c81dc0eb85c007019a19c004805568c0014080064705174c805a037fa80024080079f01054080123b1b9c006a0800167037f98804a0e9c8400fc086164003608297df00047080940ad328001a081039f00043c81c60b51e800a823dd68002a0827adf00008481100801ee3001ce4801208021f1000f80801c08205330001688012ac76c401380803be100af8c80303aaed400381efea40006080023b0800577014ac9002a0846f4300010c8064080011b0593ac80420806f2f0004c880020a12fc011a23b600014808008bdd99590820a,
  0x80044f0dd16c800c08075d100c32480480816bdf00042c8006080564d000b40801e080017b08005c9009bdd002604853800220804969008eec80481350b4002cd84cfc00223de0480048084de550001f880a41bb81001ae081125500096c802a08017950774c08096051c0c001206321000a4080026b00924880e85dfe28001e0aa245b00000c80805bb9d400c6083276b0001908052080023908002cf013bfd000201cc4800ea08044f9001eac806acb31c000086de730001c080cff1005898801808008150733c8802408151ed00078080360aca89f00000c806218f710018c345f380306254ca400060981823000020803c03d53800461b071400c00bb404001e080425501b8a082ba0574b40036220e80000c0851b9f0000b8803614005c004851e3d400300822a090005fc801608033410010e08036614f4c003c28000076d3be4802c0459940016,
  0x800f4d002ef0804c0cc1680150a833a8006208007f7148b6481980801ec70192bc80a814fac403ae883ad8003ac72264000e954dd8007620b50c001e0243600110083b285000580800a02057400261fc66000040806409003918807e80d57c000e08000433f380080640801357083c588108065448006802e6d8004ca731c0000c080146f02eba8801802ebd8000e2c597c001808013df07b794801e080075722dfb0806420314800601a644800060800b5719641c80086111440046080036d0f0fc0806008000a30b70008072118d6400787aaa7400320801e71002fd8802a04e28400c45f28b40036080139332ce80833208023c500068c82ce0800095ba6a80804a0812b6b0008448022080f0cb0056e8803e080374902bc6480540815ec5001514800a0273f0001a01e94c00d2114658030c08008835057808046,
  0x20254007008048b9002b2c80c27738a8000a0b5404002409cc61500000c805608964550000508058082d3dd0006c0807808077030009f080540808215000b58808a080132701485c802004a2c400420826f530000d08504025d68015c0841c4d00005080640809f91006a68801459722000401c2f60005608004eb4e857c8018839a4400040800167080017f01de15001a081f6ab001738804e08851a500005c800a1d71380008080917b0001b8808208008150a9164801821d80c00300802033000eac800c0fcb7c005a8eb55800d8080e6750008e8800c08029a70a2a2080141aec4801ea265d4c02dc8c4e04003033f4d40008080615702470c80161025100066110424002c0d1c5c00221788780032080006d04f3b480520800779002160810a0804b0b00231480360807bb30017e0801008039a702a6c0801e0801a89001734806e1d1e3800fa08411890000b48002,
  0x8002b3015cc0803608061e1000b1c800e08008a56d43d8803c08006fb009f40831614d894004a080003d0800061acae01006a7cdfdc000e01af5000848cdda8021005ebf800fc02a250027c0931d79000028807209ddcc00220800e590122d080180800301dc4ee08012080058f46097480324a99f800ca64a6c400320800a130738e0800a080046900c9fc8006080015d045300803608000831a8b248012080010f08005770208510044233978005e0200040048d83a5c008c024a2400100800ac004e080085900f588805a087a44001e054e58005a082dd3f00036c80240804121028a4c80380d7d34001809b65c900001c812a0aa92801e60834ca900005480540809d2700078c810e0836fc1000138815e080076d00205c8262080160f030e888008c4c9580082080020b222414806808007cfc7bb84805404c8dc003c0800a6700155c804234753000040518b80176,
  0x3bca00024080051500d5488044080229f04f31081420812c1d00092480e001b43c01260800eef05de0083ee08013df002064801e9c49f80030080011541b938802604b3ac001c0838575000054803c0cb04c000e0db6d000460800bc30b86ec80062f0fe800380896b93000088800408002a51228e0801e080083f06b6dc8024080074f0158f4805041d57400280806c77013404801a08000bf3c20a880180801b9d04eb78801c054b100078080002b08002693d25a10062de277c003405e5e401c4071ac400ae08099fb0004f080cc0f1ef8016623b3ec00c2b272e802a4080049300456081bc080023b85b22880600c21780050080133701907880180807beb000c28801085eaf8003608f63cb000024801a0800139058868800c08003fd1082c08016214ac4003c03006c00180606cc0006099d20008a04664400380803551036a6c800aa3f4880084,
  0x8013eb05d044809a08027a70081f0802a08145130001a4801208aadd700001880a40804c21004670808a080007f046a3c83220973ea900001882040d3b90018cbfff580042080028700d3a4802a080045516ae80803e0ca09c00600800125080016f00fd0d0096080002f7711b8800c080398300440080300804e53005960800a1555a40026085b7e9000040809c080a5df005e5880a608001df304ecc809e0800049062a8080a0b0d840003802fdb000d202734c00420800a67002008801c5582d000aa06b9b40126080011902551083360800641045bbc823a299330000608010bb013574805208003d700ad40803c0804e050013c88024019f80002a080007102934c803e080d9b5000170801c08036d10315d880620803c43000fac80a608002416be488804e08095bd0018fc805a080001d080007f135d39001a2a946c00280804c7901203c80b40800fef2e88f48042050fb800a808f134300001880240800a310cfc9080661e954c0072,
  0x17b898036408013ed1d31c081b02df7200080080fb7d0062208030080eb3f000d00802e2af024004a0604d0003c628f280024672890006c136418007e0801a7d004ea4800401a6c400602a5cac00380c6de130000048024080aa5900150480946b505c00b6a1a5680198023998011e26a65400d80806475004e8480300802327003204807208025d9007f98800203b26c006c04cf4c009608030b9000b008016080002908006df065bd5001808006cd00b064800e29585800640801d3901614084ac086fea70001588064080003bacf0208098245090002a0808a490148cc804882fa5c002408001c100f014800a0803bff0022b0804e04a2140042080349d0009308014080501d000388814e08013570089ac808c082e20b00025c809a08005fb0b970080dad1b8ac003a0800259714318800202f51c000a08001a50812408036ae0d8c008c1c2d54003c,
  0x8004fd0acda0800c02f088001a08008bd009d9c802a5b8880002a08595750000c480a8080149f003b9c80d0053364003e080006b07b340801e0809aeb00f44c80c0080017f01be4485b0080244d00141c820a31ffb000980805f11001160800a08012732ca1a48002080c289000148803a080cc610001bc8006b028a80056080159b015cbc801208009250220a88034080017b0800527009931003004cad0003e01f63c003a081c58b0000c080c6080079d06fdec801408005d50242d480220801f4b025188805608003132a182c80042ddeb400ce028898003608064f7005b948148100017501ebac8008080033706e79480280800137103c2c8228080ee7b0068948032080232f0018588012021994001208a08d1000020800a1dd5c40098080c00500058c807c8961b4000e05b138002a08023d50139848054338264007608028bd0476a080e4446628002608037f30154cc80a60800ac177700080800801d75037d00803c,
  0x75cc0c002a02ccb800480800d3f00adb8800c080591b01dfd0806e080289703d33c814e279c4802c0080242900bc08824a08074e700767480c8080b0fb0021ec80780ffcac00240810639000bfc802e225ba0002a0897175000024803e030d30006409218a10000488024080003dc486008014080279b000de880404937880030032cb8016e082274b0000e4809002748c003e0c6b80006008003b9024a40802808001c900c3f080020811aaf0001dc805a0801ff3001b88804e0803a1f000c948030080478700daec81d803b1b403960e4ba0023a02052c00180870b6d0001d48026253370005408072a3000518800618103c00186c251c00100800e8f00201c8032065ba8001632426400500a72fc000a03433800320218e4006c0803e290220248034080085f004044805008023450033ac805a08008a50056508118894480001e08041930265ec8012,
  0xba00001b00800335006a20800808033350123b0800604e09400101c1364005008008f5168554806a0803d33000c308008080022304ffa080229cf894007a080221b0007d880360824c3d00019c8064080374900264c80383cf4f402440a2137d00000c81520dd398002808009f700ed788002080d16b0006ac850808fc28f000054802616c7680040042408002408000d3130ce0802c08c3d8d0000388018081d05900008880060d07840060080018d099fac801c08008e906240c800608005ab00e3e8801a032974003a07536000180802beb039090801e6be5b400140841e9d00012480660804ce10016c08036080644300ba8c802e046638001e08001af036804801a08003c7b9de0880720aabb402700800e590458fc81b00805917000d34805808009c7001b3c803e08027b90011a880040800dd30048908006080543b00c06c80a208002b3034e608092028e440108080a1a500190c80060b6ce0000a,
  0x80040f054a1080b40801ae301aa6881261701ac049608069c1004ef082640809ebd001428803208015170076ac800a080004fca8c3080186d03e0001808019ab00297080c0023550004e080d03d000864802412cdec002c08057d300077c800c08008cb7cfc0480460dd1300002bf4dc4002e082218f000090806e08018ad00172c80a608005ad309b88806e06653c00e2c20628007208006f111a294803208046010027208010080083f93a800800e12df6c0012617840000c080663100e5b8800408062dd008760803e080021d00c04480280a9fec000808007cf0051dc800602ef780018147c080034241da00080097582f00002080c008013270cd5a080480229900558080215b056860820a03c8cc00163478e0001e08006fb0024fc808aade1d0000617141400389033c4001008003b9085e6c805c08040670025dc80100807a230012b480963a89300018,
  0x80003d080021d0abb4d00080801b9d0025948030080016f288794802e04c93800a8080d157004788805608261730000a4809608539090001008048,
]

theorem S0 : RSFrame.seg 52999731000000 52999731997822 0x414504000111505115140115155411554555555554505145544144111555450514555554545144455444555544544504055515505555555555514555145544554505145154554555515155555555155555545555555545155514555555145555545555145155545545555550155115545155555155551545114555145155515555555155555555555145555555545155555545555545555555555555545105555155505555555555555545555145555155545545545555155515155545555145155545555555145555551555155555155545555545555515545555545545555555545555555515545545554145555545555555555555155555555155555555555555555105545555545555555555555554145555555155555155515555544555155555445555555555555545555555145155555555555555515555555555155155545555555555555555105555155555555545555155545155555555555555515554155555555555555555555155555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999730991808 0x0 D0 7603 = true := by decide +kernel

theorem F : RSFrame.finOK 52999731000000 52999732000000 52999731997822 0x414504000111505115140115155411554555555554505145544144111555450514555554545144455444555544544504055515505555555555514555145544554505145154554555515155555555155555545555555545155514555555145555545555145155545545555550155115545155555155551545114555145155515555555155555555555145555555545155555545555545555555555555545105555155505555555555555545555145555155545545545555155515155545555145155545555555145555551555155555155545555545555515545555545545555555545555555515545545554145555545555555555555155555555155555555555555555105545555545555555555555554145555555155555155515555544555155555445555555555555545555555145155555555555555515555555555155155545555555555555555105555155555555545555155545155555555555555515554155555555555555555555155555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999731 * 1000000 ≤ n → n < 52999732 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999731000000 52999730991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999731 <= b) (hhi : b < 52999732) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999731 52999732 RSData.cov b hb hlo hhi
