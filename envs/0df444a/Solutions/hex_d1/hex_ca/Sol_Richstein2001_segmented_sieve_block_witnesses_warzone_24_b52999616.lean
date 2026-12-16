-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999616
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:29:10.794779+00:00
-- url     : https://prove2.me/submissions/c6ab1072-a046-45be-9cc1-422c2c520c66

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999616. Every even n in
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
  0x7d2a4c0096069198000e0800259041f54804002d15c001a0804f090004b880520801b4f000e4c8002b03e90000a084bbab0000fc80120801549243d08801e06587400660526b000620801c33002c9c803a080094301873880660d580400d408150f10000d4804208007d3c76e808048084768300019081a20800b8d1cea2c825e1c839000084642a005280920f0001c0828b0b000078800c08004430381c080200800869536800805448a6b80018080003b10923880420805a3b0014cc8016080121d346db8801e08000c508003d706c08500082c825c001e01e3d0000464e8b8001408001b10650c0808e08017ff0230c480ba0c4b3000260896fdf00001c802212306000664774d4003008002e3080062b00a4350056102ba80040080142100c708809c08238fd0001508002084f07300017c80360801acf0029208036080048b288ae4804808004498ba27c800a08000e9d66050809609058b300003c9636,
  0x805fcf000c988058097a27b00001880080a7cd800340805beb01b900805608002f500eb6c806a080090719a880802408000d3079f6880c608126a70002c480cc1029540014151b94000608006650044e080284a9130005c0800061c20a38801e07cccc00541751d4007808021dd00127c808208016bd00ea00846808040b700057081380dc5c000a4080856d00a9288036080146f041b84802a0805b4b012158804e082a07d000464800c36a78c0028080576100039c801407d47c004208026cb001478800c0804b25000a10808a081247900295480485b8944002a100009566c1588054080004908003050441d10018cc25a0001c0254b800124738ec0072047160000c08055510026b8808a08078bf01122c80080800dff01e1f48058055b9c0078080c27b0002c4812e0804d83008098812c08003c700893081bc080062300558885d608339130001b4801808078e5000ebc801608010f14ddf90801208cbdb900006c800c,
  0x7ca37c00564f25e00070086ecdb0000c0801408012370d8c38801c080038b0aabe0805a080b21f0012848002d6cb28005a4d87fc0016021798004408000a7128d40801e360d0c00101efd14000208006cd01c520801202ecdc000a0800f0d0d5fd8802008079cd000848802a0c7df91000004801c7d346c00860251b00042080154300512c8210086170300007c817408003730185ec810c0800e4b00123c80de02a3f00002084e209000034800c01afec000a087fc000326015ec000608004a900df70802a23f854007e070a00002408085f900fc888466081c1710000b48030080009509edb4804a0801147001028805a0809f2f002dec8028080194500fa2c800608024df00c8b8800e0802f570015148028080759d00024c803c212cf400ce089a9801240a122001700800dfd3275c080700b0d600050081f585000140803a0908f4003e080015b01fe508054,
  0x2a060039e1aef0c00ee325f9800bc0801a8701261080160800b470130a4803801d92c008e1cc6680026080b17f00029c802ec49a7000420801ea10b62748012156318004208002ab0c4f5c802408000e50800833018115001808000b502597480620801885001148801241a1cc0030081abcd0002748066080134f002f08811a033f4404563645280124081c4db0002708078085d127000120807808013912865f0804e0cf65400740810e1d0005bc813006f36c002a0bc388011c437300001e02011c000408003a909465c80b00869403000034801e080846100d36080220806a93006e7c802408006cd003b94803240efb00022080a7d1000d2c800858433c002a0dcec8001008052c3000ee8805c08009890e5150801c0813b610015d8803808005171359888100059358013459c4200316c2ce44046e080199700cb588032080af9f00016c802a080003509bce0800a,
  0x801877052ef0828a1ddb1400240800199244b4c80ee080026bcbfe68814661c33c000a195af800f2080003b06dfc4805401bd84003002134c000a2a8058006e081193f00010c80161f4d90000608000bf0b7bc48032080588d00122080482f105001ce08001c1079c4c80b20802c090661b0808c692d88009c080490d000a40807008002870286e082420804b1f0032248060100006d1c016c801c028aac00120378c000309f5ee0007e08003fd03090c819a081085f000770804608065ff000984800e0800eb7315ba881d8d6a35800fe06a894001c076bb400a2080069d67bde08018a0a7f000500a62d0005408003d702f8a8804666a9bc001a7c3c1800240800c91001c60800aca4c4c009e79a0b000b4080804b001258812a15fc0c01ca0cf040005e0c5cac006602c238000e080283100a1ec805408fefc006a,
  0x2b31a80034080089b01fe3080060801aab02f514803e080002b080013706d499005207188c00501cf22c03ea080a2af001c90802858b00000140816e730012c8802ec7266c00f00800ad90062ac806c0806511001e0c802c080129703ed7c801c202d94002a18b3a0000608029d70181ec807a0805e1b01bda080820a49ac005a068448000c03531001340805f110011a880640800061080008b3be3e100360803983000b4c80ea080013300daa0803208003f50a450c80520805e73004d58802a62bf5c0104080159700497c812005380400280803707020a6c800e080279b0013d080b80800101039960801a26f74400b80803445084e948002082765300098880640804be50285f0856c750a88002e08006c518e07c801215d158001a08002830066f4802e03e98800443d72c00030080050b234ce080160808687000984806208006f1031e708072080051b007da4802486e2dc008e05f628009c,
  0x8005b3bce338800808000d301164880b4082cc4d000730801682c074001a01d390025808114dd000380839c0808e8000c0365f0003608010690034f4802208000fb080029302ef8100240800e9b46888880243df4d0007e3f4044000c080b3270008c4809c038b14008c08172450004e48072048248025e088004100005c80967805c0005208167ad0000b4802c08001eb1ff474800a08004b14e56d080360800a99002a548042080003d2202c0803c0801777007c0880360822c43000804801a0801169018a4882f4080618701cac0805808220af00015082dc080ddbf001248804e58137c00242e6e6c00420c7dd00032051694001c25c11c009c0802983003dbc804e080166f2fe38080b008000fb018aa0800415a9980102080220f014e74802a08077b300024080020832ecf000074802e080005307a76080020802f7d00097c80600800751003e5c801e0803ebd0003a0804c0cd42800140825f3d000ce08024,
  0xb4444800705cb218002408000ef080011903b911007a1fe104001c080134518542480c265438000d00efe2000c80ad3900136b8059c000c032394003e055db000780c2a2000b230e1e4012208005954a7f98803c69394000340800a856d240880e40802d4d010dd0814a075f24017c01f844015a0805d6d02a810806e08007c906397c8096080bdeb0007b8802408035bf000e80805e080006502d0e4807a0d0b10005e24ebec00084df5fc00481764c400780800e2152eac4801008055e7023244801e08002c506ad88813e08001a300a2b4812ecebc10025c08e12800320294f40054080064905f5ac8022d37cb8006c08198670000f0801e0804bdf000b0481340f5c8c003440cc5c002c0800f4f04d8ac80040804357007e6c802a1572f0004e0bd39c00f0083316f00089481504ef48c00320800305080049300cbf10094,
  0x800e9b57ba10806008fd897000010801e0856dc00c4883c44005a080008304063880363511a403ea08000590bbe1880180801df5037bd88056080033d009b8c801850c03c001250148800b40802353022900801e14abfc006c080127100a604800c088d4db0000ec802a0800a6f200480800608005090986d48048767524000a081e27d00015080120a9344002c080048b003b3c806008002dd05db9c806c08005cb384c04801e050f80004625296c016a0800133022ba0824408000ef01a838803e0ef3b4001008020a110fca4806608011e70339f0806808005ab0b10a080a0080e13500012083ec08102790005a880a6163ee401ee08032590540e080040800d6900bad880140800b470d9b10801c245a18002c0800fa3016d60801e0a108c005808000df032ff480062428f80018039e2800060264cc005caad5fc003c08051cb00e36c80580875d490000548074d3780c0006,
  0x80026501d718802c080240b00a4c0800408001eb700c98803c0800295298bc080860812ccb003d94807008003f50469bc803c3a6b0c0030085fc8100011480128598780002035144009c08024b509c64c80a608008bd56cf10814a0802cff001dac814a080026945efb8846ed0053c00de101a30000208005bf002adc80e80813559003c6c8014080e42b0001b4800a100001108000b544dd81002c62f25800644b132000480757b0003e080403100b684803a08000710dff20802608002bd08005d10073050046093768002c0801253003350806a08002c5069f548014c9ca3c0006206518002408007c900a960805a02c6b4005a081fe13000cf8805808003fb084ee8802c08015cd053090806008008270049f0800a30b67c00561fce7001120800be901704c800e080335b000b50803c0801583002078803a080a9370005dc80aa1676f000a8080575f00682081f60800e4b32805c82700810a0f003bf48006080006b08002e3026689005c,
  0x171f80003c08007138854e8801c0802b3d000bd080623e9a2c000c1378ac001c0a7ae400120800bdd00706880b40c8670000e04751c004c01ee64006e08046a90098e08036105d340042086750005208009ad92d5c480bc08098f500115c803401e12c002c038e54034e097d52300002880660c74b4006c08000b519256c82340234f400760800a39262d408218043ed0007c080085f0e0a188048936798007e6b637c001208026f50070c880c00804289006a688012080d535004d4c80140c0c1c00360865d91000070805808000c7080039703b8810048ac8570000c080122300de188026ad4674007e08082d5000310800c01f6a8002808082bd00c4688030d5e7a800d2080543b002844802c4e088c006a0832cc30000488054030b700008899540000a0800cb50014dc80543dac4c00a808118db002574802421459c002a,
  0x1461f000860825c2d00055480168453880006097fa4000e5245d0001e0802b6f0005d4802e1b3e88002c0e43a00028686f700072080319f0004d4807e03c570000603a0d400620833dff000220809c2e8388005e17027402760615c0001a0830253000134807613a220003e49174c01de09fac802e263e19c005c0b7a3a1000004803a0856065000078801208010e702c034802c057b6c005a039f28000c1c8290007808004d5169940800a4ec4a4007e081104d0002d0803e0805c0b017294808a0800409006860804643a6ac00a410ac8c0028088674008689e67002c257762c00d836de54002042067c00420804ec102f7c880180b179bd000008803c0805ba30014b0803c0526d800c40800ce3005d3080020802c93000bcc8058177f9c02a00800f290059c48186085718d0000f08068,
  0x1ef410003a09b01c01aa1ce07801040819cdb000200801008003a915efa08012080195b002b1480062f5290001a097edc001c377f7c0090080050b003d74802608021f1018ad880a0cdc4b800085f8bf8000c05d890004e01e64c022208002e70053f082f20801b7306d9a4801e08000979a61708050080029300ba5080b40800d870023388010022098001a0806ccb019ce4807008001cf055e848012bb9950002608058a3003e7480840801e9501b90480461e2a30005a0800dff029694802c7f10e4000409a932300000c807e0810003000ba080301260c0003808061b50003d080040800281033648801eb8fb9c014c08003734a032c81c6050418002c0800dd345a310800a080514701509c80241235c400180884cb90000248014080027700a844811808000e3012c0c80ec997a2400ea40de0003480804fb7000a7080d8080671900cdc08016080062b3f1e0c8012,
  0x80009d08000ad0c0361001e0800fd300158480384d9e3c000c0624c4001008076c3000abc80180807f8d0004a48008080e6c500251c80340803c170003e4804208cea4700009080324abbec00d606e94002420848f650000dc82aa0800b8900d15882ae0801115002f5c80f49dd40c001a10499000223bf184000241f42800589504d8001208040f7010af48030081515100255c80c86b0ad40052080044fb21c40802c04b23800e208003730fe0c480540800f0d000ffc80180275040002080026b486a4880581e2ec8002014e4480058c8c4d8001a08004450b62fc803657bc38001e0237f400460817beb000e408038174f70008a08006490bbbf4800a08013f90098b8810a0802507000a1c82ac085d6c70001c483fc1d89240034080193300627c805608001990903d080580827721000900801e08007e19b31fc80240800f47007c5c801244bf08001a112e2c002a,
  0x4eeda8001e08001070647c4c05c0ce53cf000004803c080019100bf8c837e105140025009c720003208012730179bc8084082dca70004f48010080d5b5000b6480180800b1b00a05c803c081165d001a3480080800a3d01fd2480480404cc025e43c6300006147e14002e08038e3000e8880662a4b0c000858a5ac00580803541016d0480181344b4002608025810ed760801c0c03180018ae0378002604cd740016080051b01b9c0805c2a3ff800240800dd51fd9c0803cd12e280004918e400014826a98002203af7400420800a7543b63080600803b11000e1081ac080092f00dd788444080078b07d0508022080194506387c8032044d280186081af690002cc804c08002f50ee3a480120801bd9000fc0803c01a95800180804025002bf8801e88902c00420803c0101ac58803e080090700689c801e08196ab0006e080b4823f48013eb7b98c002e,
  0x800bb7102e448106080022d0222a8825a08003a120671c83e2080340f0129f080ba5820cc001e0ed5a00068190b7000540b4c369000008800c0805827012eb08040080015b3a8ab0801405600800ba08080e1000754802208004fd01755080c00800aab26dbd0808a542f9400660a0b90001e080855d007404802608001b19e15a8802408015650cf640801071e260003c058098000208275b10002a4801608000ad0e73a880c60800f070213e480b63dd30001480a5330001a080792b00ec8c806408032f30031a4801467a1dc00de0d4cb00012080044500b45c807208007790f767881680802afb015e08834016333800b00833a7f000898802840b9d8000802c97800100801609005ce8805a0803c5b00750c803c282024019a02d71800a64b95c401020800d3f0d5588800ebcf7d400420807bf100858880ca082eaa1000744803c08005114a20a4800ca732ec001e,
  0x8005a70289b0806808b5a53000020802e0f2ae4003087744c0018098754009208007c904a9508072080349d000854806008016150010e4801008000f1089304802601be000136066a2c008a08001af036d808282440934003e591b00006c080ac15000aa8800a168504003e08001a506d418801e080982f004834805e0c28e00408080293f040fb0803e0bbde4005204acd00024138eb8002c0b7590004c28a20801ec1f5060001a081e70100055480400805c1d001cbc80140807859017d94806c08ac9c300008c805e075b100074080064104887880c00803ba700fbf8801e080311902780c802e088663900009080ba05828401d4078ccc0062080001d0b045080360f487c0042078aa00004068058004a08d850500001c802808014e30063b480323a259000042ecf3800140880a95000020806a1f077c003c08001511ab5cc8020,
  0x8001070457b080480834f130001e0808661a9d4011e0800617008958800288e04401507cdd1c00de1db258006c4d122001360a338c0014084930100014c8538080035f3c55bc8024c8f76c001224ae30000208049ab00bdec801602d600007808039a70018f080e6080d82f003104800a090a37500003080120808acb00099c80300dc92c002a2bfcc8001408000b3021890808a080151101fcdc80603b45ec002e08004d5003c00806208039230440e4800c080133714d3f48028080024100da34838c1289fc006001b5a400420b4b18002240427400140dedfc00dc08018850724a481be0800329026f98813646d28c01bc081e77f00057c8054076b54003e08017cb014d7080347fbf780020d19e88000408003975252a0805029d680007008135af001fe080981a9710011e08003290b26d4807a599fc00012080199703c7248016,
  0x9d9118001608103f90024248006385a40001e05c6ac00a2080028705b8c081ce080002f0709bc83b60aad08001c080195b00120080320802db3001ffc802e7f4940000e0436b400a007db5c00f808002f50177dc810e08023d509ad0881b621d424000c08025f900b20c802a083bedf00040080700801bc5094620801803fe70003e08533c30000648004234e4c003010401c002488d61c0032080556702f2a080280807d77009e108098080078d0038e080040be3c800140272b0000a23bd940008066cac008e95cbb0016e32f94c00de08083a700022880f2087cd401a208000b508001c9048cf102ee08003010056ac8002080021d02059080121c4c84006a1d1ee8011008000e902a148804e08005110064fc804808016b50a5bcc8022084ac7d00004880260e7904001c0867cf700003c8044095044000a45bb38001e08019a90344ac801e,
  0x2b6100046606c24003008004251caea4807a08003d145f010801c073878006055ee88004202466c0026080107b060cc880240803565004ee0807208ce15f00002c8052100001d2165888078023a78005c0800eed00469080facaf82406140801b9d111dfc80d208002f500eff0800a0c3714000e0800bc3292f40803489ce38008a080b28100a644800602a168002c0657e0001e080095f013b74800c11f384004c08070330006cc80322ee410003402008800120800c83116fac802ad205d0005c0806863000b7880360308ec0160ccebec010408002ef0e9c3c8058405b94002c08121b70010948006c9c770002a05495c007602b290002c0a4a98004c1cb00000140c8a08008841eb180036080a3db000504800e080da590004c08052111474001e08003730049e0805408005c90651488018706e7800c8,
  0x8003cb003ffc801812894c005008001df04241c8046ae3a2000140800e590029a88004126810000208002230145b4801c10446c00360250c8001a08498c00520801079003cf0837408000e901a7b8811e084af0500030c803ec4819000a206181c002408008e9284bb4803a1adb10002a0804133000e4c803c0807e5500335480cc1260fc003c04017c001808008ad004bcc82ca04b6300192081708d00089480080802ed300133c8024080187d06a9ac804ca8a77c00181501a4001408268b50000ac80182e9e44003a0800685095a6080da080880300098c807208001f7031c7882b0080127900f7f881e0080194500994880da080030108007b500832500480803f5f001f54800a741f30006e0800139bd671c80720a7110004008c4279000030825208587630002dc8044dcace40048080160f00d01c804607bc180008062728003c0802cad0170c0803408013af0c4b788044,
  0x24348800d608029d5000aec80dec036f0017c0800065092308820203845400b60be98800160800e1d01d8ec80061d3070002408002b308005db0090790008080003d0968a88052527e8c01b608000c108000df0189a9008008006f100854880845f356000241feb98005e081984f00044480260802fab000eb083240942880046080032939c564804a0802f09017528821403750000360803edb0204e4801a08001cd08001df02dfa10034020928010201fb6c002603299800349522c000540800269005fe8801450b19000043dfae800860800dff01f73c81e63736d000dc080094f1b031880d201da840006085bbe300004880120800d850028a4800208002c5080031d01a201008ab67154001e036a70000c0801fff0054f8804004732800540808b1300027080060804e3d00d5b480c2080069d03a5a0801203b68c007c029a9c01ca875bf0001e300e2c001c,
  0x80058100acbc803608081df00030080080dbe3000160800e4b10d424803816bdf4001c134f64003215f5080028080d0cd00028880060768fc0056151c10000a08002a50160bc80de276ea00030146b80001e08003ad2060ac800e080405d0031488018080160700d508801e08029ab00077c804847174c00cc81c92c00c60863c730000e884bc080112700257080402ecad00054035ce800d25fc5740128080055d00c8fc802205c6d000080800bcb1734a0800a08007511d928c80f00801813009984801e0ba27000146bca88001608cbdc50000848008664144002a080b053001e688034080085f01a670809c4d1a98003250ce04004008036e30006e480a40801e25001dcc800a0801a4d003438800c08057610003c08002080163d026284804e81e66000540485d800d8081cc8b0002a881c6080038b6efd3c809c0801c9900506480d2080e37d0027608044,
  0x81675402f40d202c00421760e000400511200078080020b364d7080060811c3b0025d480325a634000ee0800ef905da148104024f1400fc0801a3f00f41c80460ac038001a05689c000408000970341c4805004f6f400960529d000b4080f91d002f488022080cfb3000a5c80660802e850037c8805a85c8fc00080800751035884809a080045d01faa0801a01d32c008e0e6eb00122080298f014a6480ee13c83000a208004e100bbbc8030080019102652c8024080735700050480420809fe5003480800e080a9430013cc802e72a7b8000c03d41000128fd84c01221c086800400a4e68007808043570007c880145ce5d004fc080006b032208803ebf726c006c080025746ba7c8090080235900419c801808001eb01c0c48006080555b0027f880126916fc006c080051128e40c805e6c117002c0080c07f0061f0802e092c1d900000c8024,
  0x782edc006663e698002408000b52e66c0802a0989b4002a47e4980054155830004808009713cafa0800cc57cf8009c023cb0008e08000fb01979480e00808e2500137c809a0c1f8000961c3bfc000e0b0638006408035bf000930820a08005110bb10481760200500100901bf00030080510b000750812e080083f002d7c80540966dc0024523c4c004c08011150fac4480322e9208019eb4ee6401e6080002f0b39c081b04afae0001208010a30512fc800a0804adb01a748800c080024b032a308008080179b10130080040800137d03848807e089d3c004e080e4a9001920802c37e8c800700800b3f15d3388036370f2c000c35bb3c00506a77140070085dacd0000e480320801051004ac081ba6206ac00120800b656204488026080aaab0006048084533bdc001c4d3dfc000e072980004c0806dc301fba8812e,
  0x8009891bc628805e08000f103855c80380db434002a080365902f668803c24bf50002402fde8005a0801d99001a74800a546120005a021b94002006b06c00220800557006c78801eb2e63c0008080074f003334811e0846caf000060806e034d6c033401ecb401e6b8e8d002b208016e501fc2c800608003b3080043f00f1e1007206ec64001a0c0ff8001e158f24000c08000b50d8b5c801e080080516aab8804e08011d700427c801e0800f4307c6a08018080064d0262108046080fa9900072c804e0c51d8004e0803871000ce4801208004a9004cf8806071ac18002608021a100448c807e16130000fc0800233080029500c509001e080ab0700062c80400a78cb100000c80924bdc280040905fe8001a0800c910128cc80ca082cda100006083ea0801ddb00252c802408005ad0800727004525000c080001747fbecc0240800bdd00177c80380895ce700005c804002e3bc01ce27ea480002,
  0x8073850008f88076080041b04a31c806c0800a93388b24805c444a6c01542e67c4008c0283ac049e8c570001c80809d010083b08010ce9670006c08722800300800083093648802608008f9002c84804608001f3539c40801a02bf5400ba09d508000a0813627001914804ed8e448000608058a30166bc8008082a5e300014c80520b0028006e0268ac001008068b1001a048014080875b00689c8022080095501bb40808a0801bd70025148096080149905a48080240803419004f08805a01cfec003e0800313198bd880be5c25240012922ff800683b7868000c58c4800010730aa0003c0705a800a808000e30b992880480800c730a525880cc080030508793080d2ae6f0c008abab808004472c13000820800065080007f023dfd0186080078b1b8fa0851208010bb008164807008008ef019f14808408004bd00ecac80f208031c307fa908018326f00000c,
  0x715f402da2be540008c080014b433bc8807e080253100b83c80300800e21034ebc8016080083f00b2e080420344f400322938a800220716ac00243f1704000e084ff8500029080061a039c00fc0ddb9c0058026bec000c08014b713971c80420805cbf000540800207dfb4000a0800611048fa8801408020c301dd808036080121d17cdf4809c12c2e4001e08000b35e916080300800359013b4080101c896000540a4058002a08010e70cb214879211d30000b6080058100ca1c8034085eeb50001d48062334708004e1b8a1c011e3a8150004e3a4dcc000212ed70006a08001cf00b07c803e08002870855e0800c0858380010080005914d8b8803e09439c0016080076d00e940801a28238c001608096a70004208024081941b000a3880020800fd100143c801c080051520712c8072089b4a7000018800212b62c00ea080025f1e63a08054,
  0x53c18000cadb3d0000c08a4ee1000038802a888fa4000408061c7005d24800e0800095484460804603b94c002a080042501ad008006080006d0800115061a1d001202f5500060080320905aab0800e0552ac001e056728008ebb029c00440802f7d0016dc80720801d4b11e69080247d8f88002e08007b555de148290312c5c006408002ef073f8c800c080148d0a97c480fc0806be101c55484dc622f4c0022080015d00ed78804e0800cfb003e948078082285b0006cc80ae0803d33000570800edaf4dc001808007cf001cb48058080003b0ae2f4806c19455c003808022db09b2ac803c0258ec00060805171000398802808b3f8003ec4126400060802231004df0806608104a1002f448096080017f030f98800415537000080ddc000034100006509d308806001d178003024d9080020080033d33dd08805e080161b0bcf1c803015c27c01b6aa91f0045e,
  0x6d27001080804e85000a6082c208008a5d15be4801a080179f12e61880220800083214f5c80240800305006564800e08000e900ff80804c080010108002410c6169007408000670800125098801003a03084c04a608051df007f408006085398d000044800a03ae6000a805dc30006e086a1400303c86ec005208003d104f2f0804e080affd0024cc82460805bb10005588092080006b061d5480106de504001206f2a0007a7df35400120801871045398801602793c00960867b0500021080f88bd0000010c656a0002408003c70951d8802c080010d00e8c0800a080410b00060c800e027e90004e08006d305350c803408000bf080013344c97d000208049550122188060080041901b23880283250c8000c01f9e0007a74722c006a02311803680800959011ba8860a08009234e4dc480b60800d3d06dad8801c08002f50172b08042cbb0d40024120084000208096310002c0807008006070da2e0802c,
  0x2121c0001419f6d80016029cf400bc674f14003a143e80000c08077350030d8801a1fcb7c002a0817d110000a08058057390001a0800e1d2bb46480460217b0004206dd1c0014232454004e73a3a800f408000b308000c13e574100380801b3b10e850800c0222b800400925d97000018801a13c694001e0802513001478800c0bb27003e4715258002805ce080464080227300a790803a28c29c000e08034550010c0806a07d49c0012027408009c083898d0005d0809e08166990000a4800a40cd40001e0801a210154a4802a387c30006c080c93d0005e88002092e2df00002c801c0e8dc4002606077000360806db7002554808208260cb0007e0800e1c882c0136080759d005ad8807208046df00e4e480080806c0500049c801c09583fb00000c800608002593446a0805a0e304c0014080005308000b503fa95003c06a53400ae,
  0x80013302c9d08242106dd4000c080125f00f404805a08134510002c080cc6e2dd8001008000c108001d31df569001e084935100009c80141013bc002204da60004808005adbfe41080303744f00018080080500234080086246700144080768500071880244213a000180a60c4700001080823b915400120801ca5056958800c080094302a87080da080cff100043480a81375cc0058080010740feb480720825435000288803c01c6e000262a793401ba733ce000440e2d3802a6340cac000a080d15d005da8801409ccb0009a082bb610006b480200801ec100640c80040800c8300243c800c08000b501cb9c800c0801e0700234c8078080147500360c8012080003b08000d304cb3100a813908001ec08003a15f9268811606cbd401725c13a800389e9ab80024080597b000460802220dc84003802452c00220fa36800680bddb8008408006fb54ee3084a8,
  0x802fab00dc8481360b872800c0056a78002c080260f047d7080280b820000420800d87117f548006080503f0053708036046b240008080550700621480100804bb30030b480b0081f2cb00040c806c03f89c01140205cc00461c76280014081095b0002c0815408002090134b880660aff14002a080e32700010880261d0efc00f0080004908003c7033dc50070081bfe500042c815695dfc004040800065080033507a0d9000a027a14007808876401b6080064d904cc8800e0df70c002408013ff00141480340c8b5c003e0800ab50e2e8080e408108c10032988034080006708000a707f7d100420807807000294800e080058fd69450803c09e36770000088036080127300106480ca08012d10019c88020080018513a708803c080011b08005cb013a81008a082f81f000104800a47bf0800020b30a400280800b3f00780c81fa26a0d0002204290c004208057e500c258800e0d948400de080bf33001f108370,
  0x8002692d5be0801408157490000c8803408de0e5000030801a0b9df670000048024080dbf70001b4803a0800d3f5d2d60805a0816211000f0c80140801c3d0042ec801c348f3c002a080045d1df4d8801e06b46c006e04052000520805cc901f29c801e0800355328e00804a082326900046480c40802acd07ca7c80361a66b804f80802a2f001e78821208003d18c24548120080076102cb7c80a0090e78b000024805002f204002804cefc000688780800aa08049df01307c800405802c0002080138100705880340e046000140819fbb000c98802440fcd0000a21651c00388a3344001808040430006348004080026911eac4804e0803c35000618800c08005770041408048c93b70006808000ef94f960814a3329140084080025961e89c8316080037100c288800c0800da3017a0080440fb33800520828e0d000a74800212d030001c152f58001a02724400ac080002f14efec823c,
  0x6b394000321f9db400ded0b4a0001808000d30137f0816c0800be922dc5881a403bf70032c080ca750030c88012183b8c008a080bc03004240803c05aa28001c08084f1000cf082b20820f09000e04801e0893b8f00009080323ae8440006c24500003c081a10100015880040801087439380804207454400388620cc003c5d541c000a0801237000f0080180320d0002c298af8008e0681b4001e081f2fb0001e080981ce470011a080939501143481080800869008954869c061fe4000c0ffc64004603f510004e25cb3c0066080218500c7f8801208000895e752c800230b2c0000c0dd0f80088065fb80030080044501be5880360801039598d1c803c08008a5001c2c802a02ec80001e99c51c00060804819003048802a080016700ddc4800202816000642a3d68001a1a43d40028085e89b00003c805a,
  0x8008ef8f1364807e0800449098a588046218cac00200b57ec003008001332bcd84804e0801855006ce0811808a3f00108080011b010ce0c0560508e40024718a7400a02c03c4001a080009d08004a903f689004e082fc9f000124800601de90005820d120002658465c000482308c00323d7de80028220338009c080ad5d0090608096cfc1140020080e621000364812c080179f001fe4800c28ccb4007e08bc3b100002880dc0800161286d1083f205934402c8080052f645354800c08055fd00228c80540bd624002009f80eb000014802808001990d9e54806807d3ec000a0fcdf8000e081b5e7001574804008d63c00020452c8000642980c006c1e79640004080d1b100015c806c2eb684006e63927800400800b9b25aec8800e02627c00fa08011d12091188032c00c7c000c0805c6f01762480040800427039da4808a,
  0x805957019d84800a1716780008080220304f4188036080060700c94c801c100004909072c800208002ab006580822e0ffba4000c081096300073c80580801a6b064cbc804a15947800ee080089b136554813e0741300068080023301756080240800445704d38800408b36ef00003080182e5ba000840800ed11eacf880540801c730c3c908060082a2350000f080180a4b80001808011394278308092243c4400781b472c011408010393788a483c440431c01dc080103f005a8c802a0fff80004212ea5c003cd0a4d400dc0802bcd0015fc813a08069d300036880760805381000c6c8002064e28002a08013930ac99c800417cc640014029a640066082b69300011880960813ccd002e04800a08008bf0403f8801801eee800b4080014b1ad8408030061aa00006080038f9d7e8c80e6047d680016bd45fc012608020ed019ef0805a060864053a08001190326e88002,
  0x2f918000a0802b9905a29480c89978ac006401cee400de080122b0209d08012b2875c00320a9768005a65f234004e6006e8002a01de84004808009a932a82c800c0801c2b019c3c806c642f64002a04007000540910580054299920041a0877f4d000044830c082a7f300009480280807207002f3480420801849001f80801a08047830165a4801008004a9003cb480368862c00024080f02b001f68801266462c00420803d37006ed0802408000357978688018080002b08000df08d7f9000e0800f4d1ae6fc8216082beef0000d080160811d25000804805a08061870025b0804a0adbe400160800e17016170800827c7a000220854efb0000e48002027d78004c0340800008029390013c036b8800b0080028da7bb88812414f250007e080103d00caa48462080021d221eb080021f1c3c00100e2b5400360817ad300030080b4d1ee480026,
  0x80024b01f8cc800e02d520004e088b9cd00008c80186fd784004c8e7b8c00020818b59000388806a096b1c036816680403221800011263d9080422a912c000e0c63d0001208001c901e35c80220228d8006e442a2401667c8a20002a08002510329dc800801a084003c514acc001c12ac14006e081f7bf0002308054080103d372268803c0307700078b748e000040801231004d88800c68e5c000260814603000be4805e0a90f80024164eb000060800a2100ba6c804409a084000a5a3b58006208cb7c002208009f7011f408074c5dcf800640f1ef0003e080078d00fd3c800c0817a01001ad48004080634f01034481aa24bfa004f204527c000882244c0046080044f1e2460800e080405d000404802e1184e800c8080470f0062088082080314b013c148006166c0800082278580030,
  0x7361c0010080023b03f0fc800e0800ce30762e0801008021f100ac80800e29cca40040064ecc00060812c1d001578802c1f7a80008808016d302775080724d94cc00a20800da30335b880203fdf58003c227230003008000351d8030801c08000491c5528832656503c0018080107b000fa4805e08149a50000c0801e0965f4002051305c01983f425c00100801fa50109bc80ae0800851017898800c0fe580001e33f5c400da0819ecb000f70801c08005932a66d880084fa968005e01c11c00060a2d80009ca794a8006e3aee44028008005fb00f11480361ab5000014075248004608009a3001e6c805608054910005208072089c35f00004481b0080015b00e09c8052080065b52eeb880f008002dd0800337009079001e09bff4000c8f04cc0042080003b08000712f9401002a080098f001fd480140bbc7290000048028082d5dd0001448096312b880006,
  0x8007ed034d80807c47ff88014c080090505735080f00800e1d00a870809a08001753f92ac805602f3f00054929518009a08009f7001d1c816801fb3c003c0800cfb16d66480a208002570060188360080114700436880140bb1e0007608014e7003864807a024500000a080040900fb64800e0800c2f4f351080ae08007e101765c8136380f580230a9a8d800421599ac001e2827e80028080071f0a5948800e0800a490031fc80126ed3b80064080002f080094d04f4710020082c9630000d08030b87b3000480807e7d00c2e0800c08334cf000148801278347c00c00802a9704ea4c809a08178f100021080361cd91c00120800b3f063f60800e7d7c94001c04401c00980805afd001354804e3bbe4000b251d074005008366c004e098a74d00002080640800469003c4881883b0e48008e57243c000608000b301a0a0869c22e408002c080edf10002b0805a,
  0x2e252800268d24a40034080d159000ffc801408004b100697c82746249b401380800095741f2483800210d400f40be67400260801f0d000b20806456d7f800060877dcd000084804808006ad00684c800e110ce00010080397d00ec40800c080063d3420a8803e0801e9504ae7c804208087cb000c0880de03e26400a608000d30a18e080964ba56c0020905204001608030fd000e2880b0085de410000e8800608125b900130c80540806ddb00199c800ada8020002a0800c310128f4806e02db900198db0d00016802c270040008aba390000908048062ee0005408007e1007ea8800c031ce0001e0815db10004ec80300807a2700417c8050084fbb50000a480720808acd00c7c080160a8abc100000c802401cc14003608b78930000608006080aa710099fc800e08008cb041e78803008004190043b8801c86c2200080023ea0007008000e520f1c0806e8d7f340072,
  0x800a8500162080202173600078080078b00d5b080220800c41005f0480020801b05027e988028083070d00016880140800c77003a708066085c16d00004481540800a61028fd4819808008330dce24803661f92000f8084b2150000d081a2786d74002c3e3dc4009401c7c400de080508303b43080f60802335007c74806c47ccac000e0808b09009af0801e05900c002a0801319299bc0805a03f3ac0046080006108000950bc10100fe0800f6758c4cc800649c048001008004c1b763a8804406a0f0007047d1500050080224b01f4f081f85bc4e0014802631002f0462730001208017ff0014a4804c0806053009084800608006850168d8807e08000bf0724d48072b88e2801581db388009c080fe9f000160800a1fc194001a08006f7005ca880660804b6d03c73480460429c00006080018d2a16d4800e7b2878004208010f3003094800a0804c6700e5808048083a900054,
  0x8882ad0000e4805c080541900348480280800b5708724c80422e0d88000e08004457fb644803c0820e85000164805e0366d800060801727001584804e08000590800241053d6100f207aeb401124fa1d800980fd5e80072074444021a01ad9001e60805bd500039c8084082e4450007bc800e03e560000421343800020800f4300c9a4801204cff0002e080019100c0fc804e080159b048f7880600804d0f000648811c080c395005e408064091bb19000018803008014d5028a28802c041ec000540802f45000838802a080025f0667c4804608002810404e8812003d9f8006808002ab005ea8802a063b2c0036082ba8f000c3880420800dbd368c0c802408001f745fb148096a799f0017408198410000f8803a865ca4003c0803f0b03fc3c802c04035400e2080001708008db0c4e01026c60e16801240800985024d2081223dfef4004e08003fb17fc0080160805efd0009848042080077300a2908018,
  0x801c190c190481c80802c170039dc8070141414006e067ac000540800577006ef8807603b12400c020a1bc00260801c09024b60804c0814731002cb88078081f039000a0880840802fcf05a870801269b6dc007a334c5800040f9ff000b008115b1000f50808406959800160801bd115fc54801a03ce380004080134941ee60801e08003cb1053b48038080f595002ef4802a0802719007420803a0802f4100de6c800c0807dfb000774803811255c00dc05b47c000e029dd00046080411102a0548002080014b00f40080600804d2f0008c08004906eb800e63a0bf4040e0eb45001b608e724019e081328003008009890037e8803a066954002a08000b308001e701b181008c080031308006d90097a900d2130274006c0800a310dac8c800a630d08001e0800a7b02f364802a080161b0063a8802a0c7a04005408005ad092cc4801a0800f53027658802e08024850025bc800c,
  0x9e92c800060fa734000608967730000f0806c080373f006708802a080393d002274803008073610013bc807a08031d5011d5081f217978c0156311f00041408013c3000ef8802e080315d00af8c80ae110fa0000809b81000100af8f0001a062efc00362160700028d6f800001808014b10019b0802408138b3001308800c0802c69002850800c087ee800961e431400202dd6dc003a080ebd5000a08808c0800251007de0801008000e3533dc080ba0df86c02600800b9b003a0480060bce000034067818001e08072b300d3a4805a08000c5091488807a04bb740048085ad5b0002ec818a08004ebb4b67080f226f41c00cc08066b501cbac80940a22dc00060f2ca00018276e70000208110870004848060038fa4006c0802c0f05c8548022082170003c0801e7103e988804e0801f91002904802c08005cf2cdc04806457c87c03c8,
  0x80025157978081320802fe70004ec836e08013ff00b6c080a028d400003c0a51c8001a0800db700126480283f0b04001abb5490001e3ac064009657a82800120800f070f9a348024156ab4010c08007db004aac809e082894b0001b88016080013308001370174cd008c0d0bac00420860bcf0001a08034080189d0405d880ea080a00d00168c80540829de300006c809804883c001646602000380c1790000a87696c0042279ac8002c15ba40002208c09df00009c800609bf70006808001eb00fca0804811ef7000c610ffc400120800d81079ea0810c0806ac9012c48804a0ea3a4017e080078d5a31f88008337b0802280d9bf80244080004f08001616484b1002c815e88001e14980c001808180110013e4803c080ba29002644806a083220f0000c080680800511014090821c080276d00e2e8800a08335b900072c806c1cdd24000e0fa6700004,
  0x8018b9000b04800e038800000a0551dc013e0800371106a10818c08009d9093b88807a0808e8d0001cc805a0824fcb00037083b40802065001e68800656aab4001c0c713400242cedc4003c1568940096080050b010728801e06d2b4007e081d86f00012080260802f0b000e5c8048202624001808030a904fff48040080014b0b592c80620805fcf00b950808e65eeb4010e041748008c99d6400034080badd00082881220801147005eb481180804609000e0481e6337ae8006e0359e400a80aefdc00721435d80190cbe3f80062080775f0019dc800a073b90002a080152b006cb4809e080015b08001d3028a01005a08224bd000334804008006fb0a3d34812c5d765c00320e045000180800923002d20801e7062f400065ad858001c0802ff500552081ec080006d044028822e12e12400062fdde0000e5ec2ec001e0221180124,
  0x1818280040080026b01e5b8802a076b9c005408013ed2611bc809c0402cc000c08000c50aaf1c803820b564003408001cf00d05c800e0800d3f0081b8803c080118d0669d080280928e00024c8485800080449d8000a59b7c4001a080c82700074080942da3c8003e2493f4000408075910107f4802a08434410003c08122080010708001a307630501ce51e120034e08f968300005c800a08037f70018f0801808222df000900802008227fb000c40803a54d7ac0012080003b05a168800c0803b23016470807808017c9003120802008026150376a0803a068cc40062ad1538041445aa80001207ffb4004e2ee8c00004024a0800180c1428002a08003cb013e84802008008db243d84803404391400b0763ff40040080038f009774807e01db50000c5a8928001e0b991c003005940c000ca69a1c00d408036bb0016fc8010,
  0x800827036d08800e2d854c002e08097510007808018080156501ac108038080006508000f102b2a100040ab1980018100548001e080329f092184801e082a64f0001b080149a60580016080f1150039e48036095944300003080b00497f0000408032ed00346880245e1dc0004825c11000f008fcd0004202cbd400740802e8502252c800607faf8000c0800685002740803008005990114e0801cd863d8007e04629c0008084c2c70000448046080172722e21080020808e7500653c815a482808007a08006c50bacdc806408006a1224ba4802a080612d00e7a8817a08000ad03ad64806e07e30803e408016e50012d08066080011901e3ac8036080007145cc58803a081925f0000cc802a080057701719080ae04325400560800445035d58808a0802c69030b6c80300821e7500024480820801381024bd080c808016eb001ae082281b083000580800fe9007260802a0b6a5400840800c41002574806e,
  0x1036e80012019f4c00100800251019c14802a08001c9039e40802a4acebc003812779c007805346400720275a80058080006d080019109af3900480800a6701186881f2080150b0cc72c8288084e77b00009c84562ad5d8001840e438000c08004c71983008060080022d0300c0805c10bba800420ca7e4002a531010001e092d543000014804811e69c007e037358000a566b8c004808004b10400748026058da8006608021dd040484805408136c90005e48006124288001219ae6c00424018f0000608002a50197bc803c0841425000104802a61f6b80028082842f0005888048080094900961880681d92e8002208010c1116bbc80984ecaf4006c06dafc056408017630ed11c800a05886003fe279754001c04377c0056080187d0097c080100800565454c208008080052f0c67d0802e080061f2468348096080d6610057488048,
  0x827c0d000090806008003d103e1908036080035f0800617006d2d006e083f7cf0002188064080009508002b309b4010020048940013e0807a9b00082480366d4a08002a0fad7400040d7454002a0801273036588802a08001fd547efc80120801f4b001590800c0800be107ca28802a1fb29400382564e4001c1cf644001e095b2000c208539f90000a4833a0801bd1015df8801808018f501ce18849e08013d500da0480927dcbe8006408001a50249f0807208035c3028d4c8044082a52d0000a4800628b75800340800dfd06207080480847bc300042080ce081681d0001c480401d1bac001408001f703d864804ec7f4c000300818e21000860800c0c8b18000a080003d080011903e9f5005c08001a50093c4801c0833d0f0001a4802024fe9c003408002b300a11c801a08002ef115eb8800c18eb700010080025700ad10803208022ed001a8c801801a9bc003a1d170800081295d800064631cc005a,
  0xaa3bc4005e080a5530003f0810a2fffbc01cc080036d13c7ac80f0080249b001554802052397c005a93ebf00006080099b00b134808e0803c890604c8804808489f10002e881b8084cfe1000148809c1376b00150080220f00e930816c0801999255b8880480802755003a9880443aea60002e0867853000024800e0800cc70e7728804c0468f0003c080075101573880261c184c00300cb0d40012a9b968000c898550001c08005a70fd4b882464ecf3c0036777d80029c01a788032202c004006c0236340026113aa0004e1f23ac00649a4244002c080009d0dc96c80302564bc001803cd04003a080f0d90003608042080031307b1148014c440ec003408d93c00b65ee220001e08009e30017ec800a045a50001408008dd008a6880300802db3006ec8803a303b0400b68da978005201c68c00ba,
  0x80079f0370d4802a0d9a4000d208087dd00036c806c0842ead0001ec804402cb3c026e17aba0009e0801a7d07024c808a08001330188b08082080089b8ffcac80200803be101a39c80040f347400180802c57000dbc8054020fac008c75d6ac00ba08922c10000208024188e78000a0800d4f0539c4806208001f701b0408052080014b0196d480548dd6440032045af0010014bdd000aed90d3400d4068ccc00e8080ed9500072c80e60805c1d0095f082380806da5002580802a0801a3f001b54806e2e1a5000b24f1154003208036e30239d8809a0800805072dd4800e02a8f8003c0802c0001e4ed8a400160800649137ec8800c08006ad359040801e08015cd00b0dc813408017d50102ac801e080075500a0a0800c080013308de68802a1a2d8400540800151080035502e30d000408004c101040480c60806a8d001ab8807808003cb01fc9880ea990aa4023608007cf002198801e,
  0x801807006ac08064081099900163880ec0805cdd0009a0818a08001a300b85c80360806be1013320800c09b40ed000018805a47b5cc00140554a4001208f60800760802acd05526c800e0800449148300804e0800ae70046c4802817742c0014080629500168480241953140010086571d00024c802c057d9c00c40281ac001208036cd004c80806e879a8400605e86f4008801b96c012608000bf130ab8858408001f31ffb80813e02adc4000a08015830010508050920a1000106399f0007e08034c90008348050175e94003405379c001206bf58001208000ad0424d48002080092f22c220805408030910092f8800a01c77c002c093f34002a09e408000408004fd7af4f0801ecdaa840092085cf000d603d434000e091c280078042e6800cc080db8f00184081c09e5d40000801c81000703048f000de,
  0x802e9300bc40801a21baec001e0248b000360a91bc002808097d3009dd4805025aa4c00820817851000930801e080b48b002304801a080048b0e03808046044cdc00a80800a3107f9ec80060801d750007988026c5ff2c006004b6bc0006080118327208080600801ec7001540801c343bd8008c4258f0005408717a10001d880280800a61004c08821c08000bf04ecc0848008000530800409037741022208000e50800125076a350002080a4c30005a8801c4f1dc0002c03c6f8005a080f4bd0009a48030080018d08004cf00d9dd003c0804b3b004b1c803c081381d00034c8016080036d1577b8806024a06800180cd308003808006f1015158805a0824ec007c0264fc004e0800397039e10805c2f7d28005e08001cf08002dd01356d000e03170000600800eef005e408022023bd4021e0800d2b01c1c083d01582e0002054cbe0005801c6b0008c08001a318db98804e080050994dd8c801e,
  0x1de75c000643e3a000545daf58002409bf58d000010802401c1f8001c08029470274b0803c08001b700cf488060db1c68029024836800880800dc700c288802008009711b9818800a14fea4005a0803df301764080445f363800b49c3bf0010e01fe8c0576c64bc8002208005e70127748030080129712c7bc803008006a30fd3bc80144aea4400180808ab5000274800acc73680012020e2c00202a09c4001608017bf09b0b8808030600800583b91d80020125fc801180803c2904c00880840808eff000360800601a1e40008080091d006404803408224210006cc800c081186d000e1c807e0800259064728806815c9b8002409f710000a097224700000c806825c77405529f64e801ae0229a400125e40b8003805c9d800044f6ad0009e9459bc0022c7e0f0022e0805e2700330c802a,
  0x3f64c00de036968000a5c25e400c608007610070088050936ef8005408d800000408004cf018d688002c2ef0c002808000fb188b5c800e080048b003d488064080524b009cc0807e03698400780800c25004d9482f60731a800062db13400460259b0000608025270327e48428080013d34b76c809408009770c16d480429b57e8001e0377f40096160e6000180dfd10005c0800737003f88800a080009d080011b02f305006808002e30077a48004080051b0561b4809e414650009008005ad06b090805a9eabb400245e5a4c002a1cb4a000c606d39400f41ccf2c007408027b90232e4801e0809319001c48801c080205f0cb01080060803cbf0003e4804a026090002a081bd9d00008c810c091d913000024809cb1d9d4043201d7d80180080bb4f001c088060087c0c100004880320806f9d000704805208002b30277e080720553740008,
  0x80952100035080280820c45000de0800cc23aa8004e0809ea100ba84804201cc3800060836b9500012c80f20d2fe8002425f1500004080078b176d788074080181d006080800c080062b004df88012703e2c001608006b9169f68802c0804a87017cc0801802789000780800f31061ea0805a3f887c008e0f4dd001e245664400dc091a5ab00002480de0800065a39fc880bc080238f000ce080fa0800c5b00a8cc81ec31c67400f60800191020328800c08035e7022b9080202a4990007e0d4c2400545835c4003a08009352c3da8800208002770776fc8088080042d08005bf00828d000e01f64800600800aab056e28800c1810d0000c936578001808058ff00b0d880d608008f931fc448164505e44000a0808c5d00072080d4080d42700011880ea0e449c00ee08000e904d988800845d6e801840800eed01d730808c081c71b0002d8815a7eb13c013a0314b00066,
  0x800acfc6e3f88004084db0001a08011c5009d9c8028080155f0020dc800208002a51cdc48800a03ab24001e0825d11000168803c0800ab52dff00802c0800d215075c880280802b550010988026054404001e082a16f00007080d008620090000f081985dc300048057300000020800e7500d9f48030082ddf90000dc806608035770022d0808e083f6a70000cc8006081d15b0018d8800e01b82c001e08083b1000590801e11912c00c40ae36c0018cc489c00080800c9d03df6c816006af8c0096080157f000ae0803203ec5c001c9e5c44007a14afd0000a08c00400800c4dadf000004803006a874002a021b08001008068e1000288800c080040f052350808c0801dc50bcf4880044e585000381f0040014e3c53f403080818bcb0008d4814a12070003b81555b0003008001cd08007ed008bb1000ed207640036336cc8002e08009f500294c800e,
  0x802441001d3c808811e17c005c04ad1c00302453140018217f6c000a080089f85c200806208000e50128cc804e1b70a004f2080581500093480d808017a5003214805408027a701530480780c87d4003a0800095065100804408016450bd21880d6518604007208007c9014d18801807f6f800120877ca500003c80620804e1d012ef0800c08001d3033658800c0801091051520808805d69000e694412c013c0a3974300000c804208002ef008598801208000c50421a4802a32ded000260fd594000c1cb704000cccda540042081ca710000b08010080074f31413080d2293f6400360d6aa0000c08038350045d8802a12d944002448470400b008009ad002aec834e0348500300081994b0016f0800a0816d8d001614801a0813b3d0014a8805e081acef00036c803c020124004a080006b04db60801c08001b106c7c880d208000132c0f4c80ae08021590013f88068,
  0x46a8540072d0bf70006008001e7b302d080060802c9f00955c800608001750a61a8808208082fd013f74804808006cd0674f4800c988be40024b677a4041c13688c02860538200036081dfcb0000e4802a08000490800089409ce1003c079ff80036081267100024c804a0801e010008a88006080e96900401c802a326ba8002249ea5c004e08091c1001de880da0852b5500017c8070080139304407c80026efd50009008019a30018d080180803605004e80805a0e537c006406e9940002080222b037400803608001af096af48052080756b000ff0804a080021d019ebc800a080249b00406881aa080031d62b0ec837e0d0f68032048c2f80088080099b3013f8806608858cd00006c800603df500032080010d01e344801608003b3005dc08048080cfa9000150804808002cf0059a08026026864001e063d88002a3fcca4003008008bd0cedf48016082eeef0000a8801a080144d00620c800c,
  0x80010d03f4d480189b2bb4004e08000e51639b08026080049dcf490c8016c131580014206750003a08002c536c56480061869f000a408000ef0657588006041bb4002e0801ca302ca60802c0ccfc8007e0d06c4002845b6f4002c08007d30251548058040bfc0008025c24000a080015b08002dd00f4b1003e6e70dc002a080c93d0004c0803608058a9000b5c801611a37800723c126c000e0800c9d0021c8803408017d508214080360802ddf000ccc8068180000d5af78480beca567800ecaee6f000060808e69001dec801c0801a6b00aa1c80a20801fa507da7880080806c3101149882a00e9f4801a202f76c00925376b0003008004691130b08058180000b08000671d6be1413e080184307e12c800c08639400c0088f159000024817a080586f019c0880480801549000c18806e0803c1700374c8042080e4470009b880ccd0a35000120242d4004e080132d002930801e,
  0x17d3180024085202d000030803808038c500c44080480803161000cb0805a08b1f8b00002c806a2b6458003808071cb0078f8803a01b5c4000208081c70038c0804601bf9c0018081138100098480d408038cf001aa4802a080512500c75880480801675000ef8805e02deac03386216f4012098d67c04140800209373b04801011cb140002020cc0000a0858dd50000fc80ba04588800060b7b64001e08003290602108080053350000a08babb1000024805a08033cb004b1880b4080004908000fba1604100146e19e8002408008db0044b080520801b6b008f34804a01bdd80010334668006e487eac0046080336b062bb080803835700136025f1400180a2aec001a0b30c0005408010b103a6b8804608008cb0b12ac803c0808d0100035484260800d3d00667883f808041ab015bf880182f93980040080003505f9b8802a08010c90332ac802c02f36c0040,
  0x8000fb20862c802a0800c61010c6880bc2bfbb000a008006df005730808024515000700800125035bb080f20801ff30029448142080258d004ea880b008e533300002881080800bf524357883a608021e90181bc804a033c08001010c308003c080017f03a1a0800c0309a8008c19b1d0013808083330014c080300801021009e208004080326b002958803607677c001e08002a1026cd0808c0805c77012b7880ea01d144000608073e70009e880040800b8d04fe90802408003ad031968805408007c9010140800c08000d3080014b01972900240d52a0006e0800dd500a1a480d29c202000700801c731b5700800c082065d000288804e081bae70013bc809e080034707fd50802a08ff8c00520770e8010208108f500011484c208000ad0a0d7080c0068430000608004cd0058bc803208006178d7ae0807c080384b007de8804ebf7a5c000e0f925000241e4538001e0802395008df4802aac97f80010,
  0x8008bf012e70809208100ab0042a48072101c1800f40801e4903324080660804e79000384802c08013191097fc801c080102100590480c6080003d42de48800c3a65c000060801db70273548098029f54000a08014a110a4f0800c7adb88009c0814327000f608024020e0800740859e4500005080220800815009684842c0800a318a495c829c0806a07001b1c800c0408d4001c1d5524000c196e8400320801669072a90802a08106c900097c80180400ac00462bd1c0001a213a34001c080003d08000b373748500a808000a30160bc8098042a9400c60800407020788815c0c8cf00024080eb810015c88028080048b86bf6880060800e7102c8448012080060d1100e8805408004b105a660801a0803659008b0c809c05de0c01480800f5300b4fc806e0800cb9297d88800a104d6c001a08016f900e900806a9a28dc0006135f6000080800ddb003550801608001fd62febc8048cc0cb4015c,
  0x80191b00d668802a08013370ea24c801823affc01a40805b3d020574800c287cc4022e0801f4b011088840808087a90006188030037368000238197c004870a7640012080011900ccb0801c032478005c080002947c2a0800a080038b00a0148014080007f080025f10cc65003c0800f0d001fcc80046bc6c400860740a80010506ad80006021d2c0068035a2c00360a3d30004233bb94001c08005771c8e3480f20803ebd024670803aab0714008014b39c00784ebf740138080026500bbc484441b1e2c00cc02954c02ee0c0200008410fbf8000408001cd038970801e8e755c0008080044901db54807008b3c99000024801a3d8a10001c080147500b9e8801808004bd00b4a880241517a00018082d22f0009f080024ee2dc00220807ce50009788006bd63b400060a4f1000440379a8002201ec9c002a,
  0x1e078012208174190003ac80c07b7c6400be083bc11000048822408008f901b2b081805a54d001c22e3e4c008808006fb004254807202c1d8001e01c434006e0802cef00580080281d6070000808026ef02992080706807c000240513d8000c118560003850ca10000a080011900d7ac80ec0801525069cac800408000a7136e0c800645d1d0010e0800c95064674818c0807a230056f4808c01a6bc0084080fcb5000a6c801606dd70006e0830eab0001248112080040f0135f08110a6b71001560800c2f00248c821c1644040030131834002aa02848000a080006d09d074801ac89ef000f60897ba100005c802e08005571061e8803e080a3e500034480e2080065337b0a880240a90e000140802345005468807c0fb8800050080892d002ea08004080f7eb00136880240897ff100009080540804aef007518800205338c00064c19680070,
  0x8002830059948012b9db100072080034702fdcc805036933401c203f39800760af14c004e04c2c000485a1e300012080137b00bb4480141b925c003a0803d21008e50801eba17dc006086802c0018080006108004190293350018043584002a08012cd00b1c0800608008052600ac8044080058f003cec80540800be9005f0c801e1d09f8001008018b3019098802a08003552356a480ea0806227000a80802c031a0801d2080586d0048fc846e2c1a38003e01bc74002808013ed0326f480c80802755029414808201a1a8000208003f1080040700b175000c08010af0122cc80763a0a4000780800a57089250801a3bac5c00360801afb003cd0803a0804ccd00ad348032041a280078080d49300138880fc7dfef0000a08000c119e864806608004a905e3b08062080763f0002d4802a474518003608513f700004c80e2081bda90002b88042083c3400020803a630094408094,
  0x80058f00a46080488afa90002a6d3024013e0d2e0000e4280e8800de989b9c00529368580012080051b008094800209038a7000010815c03c4b8000a083611500024c800601ad180078020b0804ee20a88c00400803dc100041480960800a3900de60800608008f500ec7c80847a71bc00320801e0b0086c8806608037ab0324a4802e08042e3050dc0802008575e3000080802e03ce340036080de4d000378806206becc00cc08375fd0006ec8046080089f01e7b0801804bc60004819ccb0016a080955d00c31c806408002f94c67f4806c0284c4001401c124001808f6d40130080ae0500597c815e08020fb0008d881e008009f7bfb98881443aebe0024c08032d1000b68800aa9635c000c0800301111774801e0800655021f60800602f5740084080015d01287c817c0915dc001e031948000c08004ff01bc808028084b4df000210801e,
  0x8002f901dcb0807e0803d2d009dac804002e314003e5875280016080045d0b247c8002095b180006080037712e8dc8040ae9c2400600db36c00a20b25a80050020888061e08001b102abec8096097f62700001080c42f86f8009208003d100af64800a050af0008c081c69d001388802208005930271d480240803e110124bc80842e682400420800011244200801a080037305983c80300ef41400062535e0001607d42400320800971018d30801e08007cd00f8d4803c0ebec400280809b9f003e1c80320d121800220803fd3000f5480540a75e6f00000c800e08031a900322080280808413010290804208015291fdcc481c2080006d0cee38829608012d105120c82500801ecb00cb7c810e0801b3700fae0815255648c00220a7478000e08003370bd184800a080018511f8f8801a08020c500700c802211e2f00002080366b028ab48016080db110012608012cf948c006e,
  0x8110bd002db4803638b398001e05726400b40800b89436dac800e0801ebb038ff880ac0883b000d40800dff018398852e0a5d4c0004081574500032480602c1edc0002080285109ad80809a46296c007e33969000c80847dad00014081d8080f2b900075080200a6348900001080040800bb72c0ef8801808000ad080083f0188b90024080042d025c50807208069bb003dd48084080013d08005b3013465003c0206640018a2c21c000e3597a000be5f0f4c004408dc63f000014801801bfac0010080065b01593c8078214404006808663bf000034807c03a6d40036802068005601a9cc005a08101bd0012c8806005b7f8005e3214d40006080047f08a3c081d608004e1004d8c81c6080f6cb002658803806054804747a47d0001008395ed000690801407aa0800340800259007b0080600e55c0009010000133e2fe080080808c3b000370801227aa84001e,
  0x809e33000bac808608bb55500002080060b9a5c008e0801d710ba7988062041f6c003605bc58008408012fd053600819e080056501100c813c0800dc90035dc809008033b900849c825424376c00400806f53000a748098386bfc000c080ecc9000f34804208011d704cbb8817496ee70003a02de64000e0800185061640800a08225770006fc8002080253101c148804c080103d29abd0803208746c50001cc803408099cb00aaf4800609ceb8002a5d2c9400860800295019558802e10000ef210a5c8186080006d0e565082660800f67000e8c800402a6240002085af9d000028804e08010fd009f94803c0956aeb00003480d2081c6db0009e082be080215b024d248252080614b002cc080720801b6b001634802e08055d901a880806c0800fe91770188014080007108000e90dfd81000a081f9a300156c802408002f90a1db4800e08043a50008a880ac044fd0001852a28000321f7dac0114c7ac14000a08017270033608006,
  0x8000d356bc0083f466580800085440b8008408041e7023900804c64a02800023c41a4002808002f500bdb480260908a800580817d970000d8802a080477100a71c8078080fe2700021c8002021910000c08053f500053880a0024918007408003c7080062b0073f10028585840004897a67000201e8230007c08404650000488042080077385d73c800e080019908001a3009e390010080f5c900049880fe080069d003bfc81b0080016f03d7d480282fd5640072080c4bb0001f8800622d1fc007a01bbf8001208010250137cc80a20406c0000608053230129ac82ac01a80400dc08001cf0605348228081429f0007a480d8081ba3d0003fc803c260a0c0048365db4000208002570e865880b20804bf701a8148026081f657000b18803608a28770000ec800a081764b0004f880140800f0b01e74080580c3ab0000c080010d0ed1c8803c8b500000f87e0cb0003a08011e7014e748198,
  0x99cec000c0801cf9034454808208016e50037c8825a3a8b8c011e0801093043ba880c00803b03001c9881261ea7dc00440e4884001e08012df05907880160341f4004a18a79800280e78e8001a91eeec003c08c018d00001c801c10419c001a0e5de00064081d12f00049880ec0803023056000801c080230308eed880020803d7b00104c806c08000fb5c5f0480480808acd0004fc8076c2949000500b4c5005ac0800ad9008668821603de3400229355c800481d2c3800081cab4800280801e4f00c7f8801e0b32d4007e08001910214e0800c0802f0b04a80880320984b770000148018095ef4003a08008210a0d40803e0801d3f0b9204801c03996c00080801c5507a74c801c1e6dd40002094fc000dc080006508000b31dcfb900182a4a58007408141b90001908016080f93100014480420801e0b012540804201a034001212c678044c,
  0x83e64003a1b25500018045de000060a2f0c002c407df40058bc5674004a3b8f880028113448004e086a63300018c813808020ed1380b4805a0805ad30010f8806c082996b0009f080020ebaec002801eccc0038080103900565480160801d4b02a1e0800608007f7001d94804a08000610800371041e010070080026b00e3a080380b3bf000e805a06002e27dea4c003212df180082080928d011274824c18143402be0800a93002b208020020f60001208025130327bc80189cccc400185f5f6c004c080059500504c80c80801163008b7c800a08000470f37208038080055d0121108004080098503b5c8807e080028d08343c8008080c1db002374804208001070ff338801c080585b003ae08014040eb800a80801979125ae88162251bb4022c08e4e0900003c801408024670046b4804608273970008e8801e08006a101eb048036080adff0002708062080433700235c8024,
  0x80122300170080361f6bc4001c080006d03dd4c805403d8b400620800757001f108106082b19900009c802c7a7914004608009f7a4d000803e080185505f4ec8034080c9eb003d5c802008066970008bc80402b461c010408211ed000574802e081466b00169880300801a11140298806e01fa1400300801c8b032a8c8076081aadf0002108002d7558c07620597b800540803c17000e00801c08258290005e8803081dc38004408002a503032080cc0800dcd004bb8803a080041b3277ec800e0800517129c28801c026b800012080a421001c5c801e080023305c760802008004d5154220800a0800acfa97b14801a063578006a080acd9009444802408015670094d4806801a5fc003a08004cf130b4880d402a9d0002e08004ff00648c803610d7d8000e08096cb00019c804807ab0c00a8081482b0001e4861e34d7b0004202696c013e0800359258c70802403daa800280286f8001a,
  0x802f090004cc800a0800067080026b0e6c110054080cb090001f880440802ff501b80080409dbd80006eca1bac004e0798c800300800d8b00bd888214a7028003620801ec700db94835e021c000014080247d0557a8800408027d1000810800e080023301eb9c8016695f280080088b83d0000e881240801fff0396c0803008669eb000060802a08ffbad00003c8008080152526cf84807c08009250202448008080135d002684800a0803be10005a08018081651f000330801a025594002a08002e3009658802e05b32c005a080059905b8a88074c93f7000a00800407666870801806a44000026d0d6c000ac1ba38000808000f10970e8807e0800c95028b6480400800b891fa10c805c4abdd405020801619038460823c02f1b8001e08004ff005e64800a0899e77000018805a41d32400780232ec000627c1f80062080155f003a648018085a0a100010c8016080059305e548806e0bec4710000048036,
  0x4eec34000804130c000a20afa8003008c3e95000048800c080085f002580801e7a556c006241bd800040083d0000240800d3f0233b8801e2824bc0020080cc9100015480285cbe6c00cc3666b4001208078770058b08026096e169000014806401b60c001e08003d726c4608072029afc004e08004e13e0a608080442be0001c3bdac8003c99ced00006080269b0005f48014100002508000c71c232d0042068038003a08015170348fc801e080062f00bf5880020b3614000a080139121ea30801e0800f0d001af4801e081f0690018d8800811394802c8080a7c90064c8802a080038b0097d48042080854f00bc40805c08001a33b1118801c08008690107d0802c01e908006c0800ddb031f60821c080073722b2f880dc080594b00a9b0802a03a6bc0120080011b05643c801226d438003c080002b07ec008050080068303a760801e27be3c007c2a79140074,
  0x8051b90004c080060800407852f64801808003f50334048046080e053000e28800e080025905ac04802428930c00128ece10001606540c001a084fba7000050800c08010390864c8800a0800e270035048008080827b003584801c13361400540801993001cbc8290b0c81c002a0807aed000500800a08005db02ba348008099b6c000c08562a30000dc80de08231350004b88352073b3c00020b1220003008000bf08002b3051201006a080128f00aaf48006080906d0091e081347098b8000c09857bb0000208078067090003a08000e50800517015ad50006040d70003e0800b7b0085848072080061100ff10802e080017fc545f48068020e4c0004080015b127be4801e082cb3100006080c008333910001e0803c0800ce301060880320800dfd00463c800412417c01340803b5900119c806608062530155d881bc08034ff02f1d0827c0bd83804ce0803bcb0006148036081b9bb000950800a0801bc50114248056095530003a,
  0x80100f014950802e58e2dc00065de8f800420803ba5004254802c097701700001c802e1bc510004808000ef09f000805a0800bc300144c80060d6bc0001405dbc8008408137470011308004080076d0033488038080a64900d958819c7a7ea00380d446e000ca30e814002c0689cc006c0801091015a4c81a2d4c808019808255f10000d8802c0997c1b000010800a08108110002f480203bafac000698afd00058080025f00ad408002c85ec4008a08002330141588064b5ae200020543da0007008a2f470000c080200800f47001a8080300828b01000220800c04c85800221548e4000c080052f022efc8050089f60b00008c8012080d16b000178800608055670011fc809465f03403006ef244011a024a8002e276596c002c0552640190080319900afec826a08001cd0aac70801e0800509cdab44801406d0b4004c080042536f7d4801a,
  0x8103e10058388002bca3f4028c0804dc901c5cc8138671bd4002c08032cb02b144800c080c839000154800a080050bd78638805a0801537004e0c800e08046cf0003c8805e080040f687f84804a22e538011e0809031001bfc808c08005a77d2f4c814408002e702324c801e0806d61000250806a0804ab10467348014084b46d00004c8070574914018608002f505ad98801208011ab488544801408262c1000094800606cb50039c20b4d800fc24aea0001e4b18ec015c24e1d4003c1730bc003408005270033cc80180ac7ac0008081f5410000ec8046080002f363cc0804212ce64001a0800907120bc880640762c0004e080045d00d86c80241c3adc00540802c810bfdcc80300800a8105652c802021272c001c06741c00300f37a4024622f0b001700800a3d02c8f0838a08013ed01c364809c089282d000064819020c31c002609e73800360801b371e7664801e,
  0x80215b0068ac8002084c6f90000508004080098f03241880b0041b18003408010af363b408048179730001227fb94003808004b101217c801e16a1a0001608001cd0ccaec816208007610317d0807e07551c002c0801387018adc80220b3c28003c0801e2500f4208048080229f01545080cc10000470fb44880500342e8000a31aebc00327a1da000580804b13004ad0800622713c000c08011a50338c480a808002dd00503480f0120b7c061e231120003608036d10019a4802008187b700067c8016080003508000711021c900500d70a8000a01e8dc006c03168c004a0d8ff800242b75a00054019ef8000a1762d4000e0802033006cf880a008051c10003d880020802e57007454808e080188501dfe8805c6195b00004080144d20dfd8800e783cc4003408010a50c8d548006175188002003cbd80094080bdef00735080440801a510022288208,
  0x8000a78a4230809201d9cc000a0355f8001a080281b057f1c807c08000431dc88c807808188c30000e4817016912c022c0800841010e24800e21cf88002a0800bb7012614800a0800a85005a60800e080011b08003fd00fdc5001602f5080030080056500a968800c0800043069d20811608208cf0000d4806020f75c0042080356f01dfb08130080616f00a11080ce08001a500913c80e439725c01cc08044ad0045e4800c080026906479480124ba9c800d20801fe7015c3c805c355da4004e22b8e000189642500030a7b070000450ab580012326c1c006c37cecc004e08004930aebd080a2100003b08000472f14bd000e0f629000460817a35001ecc81dc080094f02df1482dc080736100af94814a08215d1000200805811a9900050086de59000050801c0800d85139068801e08005cb01a01c80360a16700012d9812c001208350fb0004c8805a0800e1d00165c803253ef7001ae,
  0x800ec301eb4c80180800c890023f4804801a5a4000c0801b3100ac14803066383400141d89cc001697b3c0004e24a7ac0008054014002215c030005a3962f400262bd3b00028276780006e0dc3340004b4ea84000e08001b105a580814408cbe80396839474003c0851a2b00008c80542bdc8c002e072c90001801faa000ba0800de500d14c80180800347004bcc801a0804121001c48801c152f10000c08b8a80026026c6c000a49f938009001f1e80164057e3000fa0801223004af4825a0800fd100def8805e0a78e1500000c8006080924100924080140b74a80030080563f026dc88004080003b080015d443eb100c003f0f0000e0805afd016c6c808e080927d000d9880bc171680028c08031b100502880e612235c014a0804d27023ed88064080055d0e40c08054044f2800500800d0300baf88004,
  0x17b3dc00f408b944000608019a9091d10800e080094d01825c807e0800fef007c18820ea64e7401d403db24002c07cda4003008002d7080064900a99d00360802f810081708096080205f0f523480040800abd0129fc8050080038b00833c806004339c0064081bc850005048014bc998c007e0800371060e508112741f0c02c4080134f0022bc81380ec8d400080802089005774800a080060dc0c21080387113a00028080ca01000210802c080005308001bb0619a9001e0bbcc4b000004806c07a5e400d0083a54900036c802095f3e4000a0800301163b90809e6a126c00ae08004c1035a38800c0875c2f00008080785c4830017a0800fad020554801c08001992c7dec802a0513900032080675b008abc80a6088a0d7000060808c080580f00240880343bd4e000020808ddf004ba4802a0812a4f001088801e0804771000c3480ae0800fb5297b3081a8080058108005930031e1017c09d0280276080099b0057ac83b8,
  0x801271005880802412ce88002a1d0784000803640c003a12d32000381f42700022080743f000abc801e0800a1305f3d0804208247310000e48042081c58500061881081634e8011608029e90535dc805815a5cc01ac29110402fa082eebb0004108034080014b68a7c88024080040f030d80803e081f7f30012ac804e0abbb1d00000880f408078a1002e80807e08035bd048dbc8086080037702ae98801008003d101e1c880cc2a96c000080800043100011b03a1b1001c080468b00088880660800445138c2480aa080028d08003fd008bd900a208007550347e4807008006c56e7d5c810e0602880158b8202801b40800049080004f08dc010216a0238400a4080061f1235d4801e160370000608044590019948036084c87f000218802408057af00be30801602d4ec000e08022390b958880043039c000f008010a50158a0801e08000f1525474818008001df0800595013945006c08006bb0086c4808c08150650023b4801208001f306e0b08006,
  0x818589000420807e0800dfd00578480da080536300a7f084ae11259c003e080093504614882aa065994007404c5f4008e0282c000a20f1584006c18c90c001a091390003c0802e39001778805449277000420849f6f0000c48010074dcc0024081223500029480120803cdf00054080360e1fcc0044080c2530005b4801c08018df0935dc80025dc230003008004c101b3d0807201e30400240800eb90035b4800c080004f06dbdc80280624e4009e08009d9003fe0800a658be400b0025e74001c06ef4c009208006cd01097080186126e00150460cc0039c0800b9b00501883de0812bd50001e48082058cf8004e08028610c7d948048080023b073e5480440800a57073a1480481fb40c00100287c400240274ec00128f58780008080610f000398801c04e45000320800af11bb24c8078080019903be248024057ab4000a,
  0x800133013098800e8f2bc4066008209cf0002a48088080067912f9e4806c0800313169adc80140c2d3a9000004800c085b83500008c803c09034710000148016080059f0090c08006088d15700009c80c00801039003cb4803e4a397800060801915007d54809a082db2d0003788030080a7570007f8802a065094000c01e684000808002590800469006ee500160800199072b708086989174009c08006530cb7c480289724a4000e7812400010080e83d0017a0806840ac30001804bca000f0055840016e1f6b94052c0801bbf05c82c80300800043040fec802003fcf400120802e7f08a278803416bc6000260800d21004844801c0800d5506bdcc80b008486730001348012088a7800b2080008908005fb029875006208008bf0566f08036132b8400a24a530000180802333003c708004080044900b9e8802a01c68c0032080a27d00d97080100294f0001e46ad0c006c080feb30038c4801e,
  0x804973029340801808001cd9519f0804a08011ef02747c800a080314501714880c60803cf10115bc80720812fd70025c8848e0801459008b9c82bc81d9a400ea088a5d100009080060800e7515570c80086fbc6c002408000e9372de4801e385c30007c080005908008bd036979002c08018c70699e08010080026b09918080060800c9102c91c806208121a5001190803008005650a3bb080360719b400180807b7700be1c8010080076d1b003c801205991000420800a970e214c80e608036cd000c208172080009d019bfc81e079e3b4014609988ad000010804201ba6c000a0800ddb063b2880021d96d4002408002410fac24806608004bd1502c0803a086393100027c805c08257d500017c80d60800dc9127c68809c08000b342699080660ab99c008a0c2010003e05f93c000c08006656fce9c8024051e8c00660803af30192e88012080c1bd002f6c80c00806d930009dc8028080001708000971c0b0d006608005adc7e288802c8807300154,
  0x80018d08960c806c519404000a301cc8000e0b641c003c09541c001201e550004e080141b01392480180800dd5044c44803408194e900156c8018080151f002a0c8038082656d00013c801203551800303cb06800f40804643004b3082a22376440024080167508c284803c081598f0009448028080170f01c56c809008028f70072cc802a08002410218b8800c08008f9001a10802679642c001e08022a30198e880341fd4600024080006708003a105cf890090080116304075881ca080064d002bac81920800a81009500815c02feb801d80812983000138818e0966307000014800408325d30003548006081bf8b000708804408023dd000da0800a08057a10074ac801a2dba38003608034f1005134800c080040f18752c80361bf9f800123059d4003a0800305087a5080de08047ed0127bc807809c2a8d00000c81100ececc001008000e3297624801470a83c002a2f3ea8001c02af300018,
  0x8007dba900d4807a08003f50e1b90809609c874000a08004930242708030080031dc297308072080089f00a50c80260930800004080003535e308804a080468d002e9c80340808c5d0004ec81b808071fb00364c80de081c83700151081060800d2b27dc5c83ec08006b9008c5c80180802719002aac80060800f5b0e6b10800411b8d800e408030e500b2208018250c5000cc08003fd005e6880780818595001fc880aa08003b308005ab00802d0046080033d6cdb7880a4512c80000a0811f39000e34806e02e19000060802573000b6c8088081ebe9001584808008005b300293c8046080033bc26418802a08001dfd23d5c8012894570002408002ab023058803c080076d0167d0806e0825e43000c5c80a0886efc001a02fce000180805617003e90807208028810853e4803c0807033004c4c80fa08000bf76c7a080c608005cbb14fa481701573940112035fd0003001c6b0012616e0fc00aa175970040008000c50800599021b71003e,
  0x1087bc000208023f30090e8800408008dd07dfd0805008069e300439080160942b2300003c800808004250211b4805408003df0043b4807639210000360806b230009fc8072080075500c150810a795bb4024a264eb8002c95555001f0c7e750004408010fd0494788006080928300d04c803a080092300dde880ecba449002b60800e6b0088bc8006080701f006fa8802008000c105700880523f8814000808013d511c4d4801e0806811007738806408025f7004380803c0800f7f000e88801808083b900394880720a6a64000c0d46ac00020610b800840801feb016e7080940913a13000018827293da6c0220080580f0034ec808c080166900138480be523e3000627ca7a4004008217f1000c24803608004b159b44080020d4044002808002ef0800397027985003e08000c71c2850806a0800b7b00144c80200817c5d002594801e080139d000be0800c0804e35001328801e023f9c008e08149c50011708036,
  0x819ad5002548807808170bf000fb88006080009d08000b3033a0500640800b8918c57c80c2080c8030002208036264a9c000a08000b302a960801a1442d4002e022dd0001e08036cd008d54801e0803121028758800e0800a7500467c801e0801afb17b1c0801c08007db2918888114080157d2ed76082be080072702cb14824608016db0a38d8803e1c1a64021a0806b5f008658819a094c1c0012080003508002951ba99100520802335004d7c80123f9288000e1d7c2c007c4dbac400aa0927e0000c0803b53042f68800c5bdd70008e09ab54000601a838001405bae001740803ee1014c7884a8ab72d8004e080076d00dd3480300884f7700003c807208091030001f8801403a9a000180800617044ff080240804bbb0387b8802e08101ff00189c803e9655d000a208051350342dc813e0b98f0003a08004270397ec801e08027ef02ec2080680802753024fd080d0080003b2987108014bbf1180046,
  0x1cad6c002a3d7bb000121ddbc40002080098f4dc0d88018035e1800902cf638001e083fe7d0003f4809a08207d100010880840801bbf03ff00803608003a100e5448084080015d080022d011b5d00120802ec1028608863c0800815007e30800e678d04000c0812275002864800ad458780062a43e0c0018080848b00065c803c0802159000b0c8006bcd17000960214b400403c54fc00f008031430549e48278083c07900032c800610c138000c08007ed002570801033e310001a143504005a34e0c8001099f8b8000c01c53000560b423c00487747dc007c83af9c0086080508303677080360800c110037c4800c331694002ea3cf500054080121f0028f8834409a60000d6088839d000084829008000df0365ec802a04e86000240800ac10ec0388052679ecc00120800035080021d1106d100140801d21024878805408007cf05db00800c,
  0x1a98c005424f2cc007808080cb0090dc819e01d31802ee080477d009a54808407646c002208000532fa060803609a4a2b00000c803c08018b903108c808404511400b402f1fc00a808006f1061f1480180801a9315b2d48012066378002a080377f00087c801a19d5a000280801949093e708036039354000c41285400500807f8d00358c806a080005308002872d90d900026ab3c400100807f3100141c8024080238f08a744810405bea4007c7ded34009c0806b1101152c80060800851311e3880121a9a6c001a1cf0300060080015d06815085eeb7c22c001808009f7003c4480700808bfd00771c801812993c00563a7b58001203d48400700800c730053dc80124796a0002a0868f5d0001ec806006032400080800a9f14c2048052795c48003c08000b5080015b021a2100020802e2d0013f4807008023290d97f4811c08b26090000948040052df40060,
  0x5c8c800362c8e3c004208007570350e8800808029e9000a48801e0824b4001008001bb03d08c802608489000520801567000f848024100eb40096080403101fd88801e0d8cfc00080d7d7c008e08000470982b080c60387b40074080139d0481b4804208000710387e8806408069bb0004b0805407e708001a0800a8b08517480660804879000bc880160eac0c03d205ed8800a27425cc000808069010009f4800c01cf7c0028080050301106480f6058a70028e08002b308003fb01ae2d01da081700b0000c080b40800f4325add8803e08000fb01776480360800dcd71029080120813267000734800608004a9003bc080840806779000fc8801e08006a1557cec8106080025f34c2f0807e08d33c1000054806077c724000811779c000a084ad550000908020b4a810005a0802f750044e4802e0801b6b00fb40809e0801e8f004c34805408068c5000634800a08d31800b0080f6890000e88246,
  0x8005a725d9d48010080045d00b9dc805a4ecc30002008000650265d0803a08c976700003c80120801fd300bad8803e073564004e080003b08004250419c1008408002f900efd88058080738d0002b88056087a65f0000448018080aa390058b4807202043802f44274e000825177c4029005f27c0394080096b00542480200a8c5c000a0813b110006c08012b8520400120801dc502d3a8804808014cb263748803008005e70716288006cc7aac001814a9b4000c0813b2f00102c801e0800b2d022a88803c01c2000014089bae5000028802a08204a100007480061bf598001e143efc004c0801c4b09075c80080800fef0089148024080e72f0017cc802808001a504fc8c8006082a22700039080240589f8001403fe80020a1e954400a608009251077608050080139f3f6c80802e08032d100084c80a40476a405a0096814009c0805abb009eb480120803bb700c140806434c0680030,
  0x8000a701e820802a08125cb0001fc806c73227400a0a7bc8c00f0080007f504b64802a08009eb0621c080e4536358002a16e8ac00260890395000118800c0926359000040804e080b1b3001aa4801608005110a67b8809808000fb2b1a28805a087becf00002c804c081dba300012c807801a78401c2080085f018a3881040802417059b0080ac0802cb304273880fc0802903006ab080ea026bd4001a0b0a38003c0800bc34ddcb08018081e39b00010080042f734800260800cb901348481fc080010f980e4480321fd6900018080431f001460804e08045a3001e1480489ee13c004e2834f800b2080b3e100054c806e080491f005cd88010321228009e0d8ee402f4080e4190020848096080065b3da48880340aa640000c08589070000a8806c0269d0011c0ae548011ed0302c0036080560f0039f0827c0808fab009d0880804a573800280801ff300085880180800fa1008aa8807a,
  0x8004fd06a714800a04186800a432dfb0001808c678b00008080ac08028750046688030046a580024080031305ec8080540800b3f032e08801220000059598bc80a20ce070000c08005290310c88122080074b32ed5480ba085575100032080049c478800180334080108200000724fa9880b41d2e900578ac37000006080008b0b7e5480f40802e7900b8d48012084bef300034880261b103c001e29f6e0001008001eb00e1c0803c37fa58004207d9c400140810edd000d848094c4385400f004b81c008608753d10000f8805808036610599e880020800469039254801c08174c500021c800c0802c5902ce44800201a6000072082f56300020c8040080476f008cf4803808031ed00229480060811a25002aa0800a08003b30150fc8056579fe0002808002e310ca7080020808b210043cc819008d6ae3000024802401e6b4003e0802443020918800a08005cf002ae4814a0801b4f0034808050,
  0x1d05240034100b8400440a1fcc008208003470076208072080b119003e6480420be758041408788f300009080385664e0002a0800265080041b0246ad000c080ed5b0001c480b8bbee94008c08005fb06fba480cc0d198c0048570c44006c67d7f4004c0384e4002c073f24002a0801025003d8880820802f57048b948054025554005031300c000602fd70004666e40c019e39196800a20800139080055102bfd5001408077f9000e74803c080b69f0003ac800402bd3400180800515065fac80020800df30012e8804808000e91c72d8800c080177725cfc080060802c390a54c4807c0df88400320801d63011a38801c0819787001020821e4718e4052208006ad06bea0800c08003d7117bc8809032a388002e08ccd3300003c802c080d7b30004e480124f3db0013e092a2c003003466c0052030570002a08083d50007d4800c16e3fc008c,
  0x8031a9025680803c0c7c0801b801fa0800ee0800097080035f0e169d002408006fd073a34807a0824de100118080b2080124701a4cc808c757ec40046024198005420457000028a044c007e0758f0001601a8a4015e08009d900ef9880a81aaf6801da080406703088c809c854bfc00522c7a08003008e0f800180825c630001988050080006b05ee288346080061708007d3003d5d001a0813ea1000ad880048fa270003c0800115992e08804e081b2d50004ec803caaa9240014156ddc000a08033eb0160f8803008033ad0014b8804a7ee58402c844bb0c009c01c41c00da083b28000621c454001e525d30010211318c00ca07c5a8004e080017b08001f300a02d003c0800b11232cbc81100a246c0178080341300ddf480140801a7b07e3c4801c10bfcc000e08013f300d74880300ec888000408005cb1258b080b0080005908001f3031e71001e,
  0x2da6c001c08048a10022ec802a7ec510001a081004900140c8072291538000a08001af24bbbc801241316000020cdcc4000c1375dc000608007c93be13880a208020110039ec8030267fdc01bc17ea8400240f8854001c080dbb900246c801e0800eef006c60801e08536b10000848056a8adf802800801fe1000d68824ece7be4022c0a7db400aa087204d000050803a080008b48dca4800e0816f1f0003e0808ac8ab2c003c0b804c0034080118143cf4480120de378001817d4980008048368001e391f0400067e4fc00022afd34c006c087df6f00003c82700800a75036b1c800e08309110006c8800c08021b308381080280800a6fc9c840806c5a96d800c203106c01c008000973c8a0c821e08023f900360880ca0e60ac000e141e38002a01d77c001802e5d4007c080013300ba0c805a02eea80024,
  0x81ab55000ce8800c08000d30127a08052581304005008007ed007124808a4361d8000c08ff10100001080a8d0ab6000162a933c044a14226000260806ef3008374802408031270037cc808208009eb013248806c08002e7046590805a080062fb49da48008089a1510000648066080003d041ea08280080026b14586081b00800971766080800e0ba99d5000004800689a75800241b9c70005abc7c1c003a0809ef9000318801a1f39b4006c27280c001608000bf03e970800eabd64c000a0800017328080802403a068002c441be0000490820800320803b9b020f8c800c0812b3f0016fc80cc083b6dd000094806603bf3800180801c8d000a18801e080120d051f5c807e236bd0001e08000fb0117748076080152b029f88830e0551cc003a0279180018080090514a4088062bbe91400183775c400d0080bfe1001ac4827c080098901454481140a874400bc,
  0x227e8001251a98c0018080017f08001fd067ca50036080166d024168802408010bb0137a0801a0824ead00053c801e080019908002f90252b1001c0800089069f48802a0811975000bf4805c080560f001a24802a080ec4d002488803c082ebb5000160820e080026537d73c82520247e001b2024cbc01b4083418f0005f480148077ac001208033f10014a88082080017b00eb2c805c0619c4016208283df000598805e1016f4005a080121d06e50880240800425117a50806808009fd004a00802e080006b044a6c803c08005e70066b4805408004b1160b6c801a08000e50132508022093f12100000c80082d64dc001c145764007401f75400ba0801d9f032938826408004090dc5e08226080a3f10091a48012028230000e1f40d400047f6be4007e1391d000b40405480216296034019a083ca6f000568805e06a164006c048684000e2eff88004c08018b3003c00801e08003fd4c99748026,
  0x123bac015e32cbf00618053aa0001ed1346400164ed0f8000e045eb4001608001af06063080183f7b00001221669c003c0804bb3000414802a080098f0063f0801808000a7016ce080140688e800460810799000c54801a06ce78005e08019ab210234800218ea98004e0800a7f163b14800452b8dc0026c43358000408014990039c080300353a00038088ab000fa030e04000c080010f018984800c1ef3e40012b08a88006e0846c370000dc804608004c70b3c40806208028670099dc807853aca4052008ea9401b8088b08700006481eca1cb1c005a0230b00028080004355ea808032b0bcf4001015468c001e4ee7c000020d4bac003408045ad0086348048517704003808009f50827e4808e0801475000f4880240823b0002c2254b8000a0801609015174801408005b3008e0480fa,
  0xb70d740002099248007801dd88015a26a17400120b71800518089e8cd0000d0800c0825181000658806c0b422000a273789c000608ede7b00005080820803cf70328d48066080039700a5c0802480dcd8000c08004eb003de0808608001011510c4803a020e2000380800841006d90802a0800287a949bc80300811a95003d4c804808001910090ec807c080640300123c804401e19c003a075a08003208558fb0000648022100001731aa9080247a9b0800c00800115060858802a09d817100000c81f20811eed000750832c034358001c3ac08000c808069b3003e9080120802c59006e3c806c08b61f500001c807c0801ec5007e3c81700811f51002f6c801c10000436311348032316a8000060805ced0002a4800a059220003c08003f101af5880120a3554000c036084001a086b267000028805e08ba93100006c80382eecbc01de0800bc3453ff080c208000b308000c708061500a0,
  0x6150fc006007700400a2ce8308005a0521ac007a0800e871126c0842c0746f8003608305cb00061480040feea4000e0809841002bb880c003f7580238080194901912880480764e80158080120d065668805e08001c10404648032080094f02ac5880ca08012b301e9cc800802b94c002a03d210003c0800fe90029c8801c027360001208005db0be62c8044040e940040083488b00053480200800c95050ffc80042aae24000ca8096c0096049908000e0801b55000ca4806a08004a301c72883ce0809373002194808203e35800c203b794007e0d4528004033bd4800f208002e308003350099ad001c0835045000054805008016d90a45048006080096b005750801008000a3080038f048f310014080773501164880180289180058080082961ac5880026a271c008203d92001da8a5cc400020804d9b00cf58803610a1340042627b680016,
  0x800f67003884806a080431f01b468822e08013bb00240c811a080181304102882fa08078dd0027e481e008035a101293c82461d7288001e08000d3454b3c801a08011e70074188018080463d020a28801e08009d916f5d48012080a3a5000bd8800a08b7c4001a080011b080017506430100e2031224001a044f98000c0822543000fb08012080043f00fa6480341c66d4005c05807c003c0b2edc005a0801c4b014f80808208000971748f4803808004070ce41480cc080151100b06c81140813559003b7482f808000c1080042d015d75001e0ced6000123ee77c037a05af58007c053910008008004fd00b590801c0801337002fe8807459d550000a084887700024c80544c191c005608027a7000748807208175a30011fc800a10000112d8af0802a07b8f4008409e473f00000c801a0811359002b008034080062b08ba8880980a479800068a467c001608019ed09213080320801a2f0011e4805437115c001c,
  0x8004c11bc1bc8008080146b0044fc801c0804115031a9480061143480024080003b043800800c0802309025068802016f808000608113db0001cc8142709ae8002408001850134108042080694f0007ec809e04859000be08012970023c4805a24ba6000200a0de0004ca1a6a8001808000fb10d3e881200800e6b157008804e080041900ea9c806e30d9a000e447b6d8001008027e30646c88056080890900cf1c81e0080061f0071d483de0859d0015ccd088800160800a312010fc80542ec95c002c080ac7f0003648034255c9c004a0850ce70000708022082705f00096c800c345abc000c0803ba50068648032080023b45fdb880ca08007730020648072084c385000060803804bc10002802802000600812e6b000d2080180800b47079d708012100003b11e79480020801d3f003478800408001cf01d400802a01a9dc005c025e44003a06d380003c08038c500df98800e,
  0x560d800160800de574ec5c80780792cc000801e4dc001208005510062988036a1dc34001e2b8c4000060370640022085eb89000030805408007573f9678805c04a470001c08000d35481a880420a4d5401260802e1f0311b8802a0800167153d4480440800557047f6c837208002230800397013da902164f983400a60814afb000a508078351420004e08002f505f5bc803c080023b01b9b480020213b8006408001bb28320080200801271073c4081a20800949d6dae480623b3f380132080015101a41c800408089c300306c8024080b6db0091ec802c2cd49c00284a5b6c0006080085d0349b0801a09c34c003608002cf01c150801038d150004e746ba40042996c30001a08ba00700001480780238ac002802f97c00846b05ec000c08009e3058a7c8072080193100289880240802653019770804a080610f00476c84ec0668bc02d0080232f000be48004,
  0x2292001b808b809d000050811208003a90048fc80682ff9fc00247cc4cc002e08000e5034e1880a808191cb00169880b6080010103244c820805c79c002625e28000280800d797d6c10800e1c2df400060800e3500a6288036056ca4003408000df0a2534803639310800420802b5501026c8090086d8b90000848050085e3af00004480fa09b130014c0808e01000578803a080561500042c831a0803f3d00083080580804955036ba0802004e22000b4080819d0006e8801ca93bc000481eb850003c08080230109f88002089f22300007c8004080025f00669c80202cb67c0052071f58000206c2bc0082082f2450000c08038080050902bed0801c37cbd800560d2f7c004c0800137289d1c807808018df015414812c0801f97051a2c816a0801d5d075c6882b008057a1000d988158080071f00716880ba475c84025c03809400180433ec000607e8400044,
  0x80007f08001a3059401001a5b5934001e08001cd024f10804c0800151075b88801a080044303b344802a057fb00312080c307002df482d0080aee50023e4805a080022d008698800a036f0c002c080609d001744802e0801feb00105080540805a2901a6888014997ba000061f702c004007968c02a008036af03003c801a080019901bda0801e21a64c000c6fee7c00c41b8664002c0e8a74001046b3b40006080072701ec00806ec13244002896351c004408198830000c4801e033d70005808000ad080018d179ee10036080062fcdb4d480388206f4004802da0c000a04b120001e02d24c009c0802965000f54805a6505c8017408031c7003ed0802009b491b0000108058080035b2666a0803e24cb5c003c350cec002a117278007208a675100009482c8083dd5900012c80322579c00040412140001e0808c530075cc8116019ee8001c,
  0x801087003d5080200800f29491a1080120837c7500064c80880868315000054803008016250285e4800608006c52dbc10806808002ab063e608024080013309165880e8c376980044958dc0012c080dc61000aa88046512b8c005c03172c000a0800713a56bd0800e02879c001c8dd94400c80c2ae0100000483f009c767d000014813608005ad06bb20803008023b101b180801a73001c002e08000e901aa90800c07a89800080807e470002f8804010d598008c08dd8e500007080428e0364003a08031c3022188803e098eeeb00001481f6080009d01b87082180805eb7005120800639521c002808031db005db4802c3f25340022c8a67800480802fc30114d880180800edb049ab880186fcee800560801afb00086c812608000c51a5dc081240d684800120af77c00480445440026080026b08002a5016fb900a00a141801d48371b00002096916300001c802e095b2570000308018,
  0x3a49b8008c0800a3900974080a2080004f080025117084d003c080319f001e7484ea12e2b000081112e0006408082d5001a2881820768140292080005326bc50801a260ddc001608006f70031b0800c0801223004cf8800808025b1007cd8800a0804d270060cc800e1e94d80012d4acd400340dea74000e02bab0007e080135d00277c8022091a5ef000030800cb35128008a0230f4000c93579c003c1b579c008a0c6e40014a0818bd500219c802c107af400120800251095150802a080cbe9001cb48016042e7000ce10421c00780801b830019b48012080004706e8008054262d38001008009890085c8803247d4e4001001dd0c0054439f14003c09dce3300000c80b0d54fc40004080028d058224812604266002820829d0700090c836e0f9200009c0804409001538801e08055c900172480402a1e240024040d64005a,
  0x8017d50cd8508094080012500eb38804e0800d8b00de6c80a20800c0731e1c8801e01b4bc0002080077900bee8802e80a714001404af740012035c80000c11dcf80046080b03f0001a4800e08008210484c080280800a67008a908056a3ceec005e420b88004e84e4240042080a421007578816a06c49400ee20167800061e2d6c001e01e3300008080082300cbe080ca74cf940024b8c194012208009719aa74080e4294958008e0802b6903690c80080800599007fc4806a0801afb002658808008062e90259a8801202310401620239300132035084014e03f510008004db10003a08006b93c2bd48066080022d0374d08006158ea40072080317f001b60801408041cb056938807e0800fd900310c80060904a3100001080be0829d1d0000848026082d419000658800a01fb24002608fd40500002880220800f0b1fdfac803608111470003d880c0,
  0x69de140034022f7400120800eb900400880421a87dc001a150a9000280801a2d000b4080bc08054e9019ce8803c06b590002e28881c00ea08001b70671a0800e0801a930c01cc80340807fcf00045c801e101820003808000ef02ef90801e056aa4007c08291130004bc807e9b60400110059c200166072114001e08088eb0017e8829c34b6a000360b2694005808112a5000384802608070c3000268801e64f6b401cc0801327052764800ec331480250081d203000558805408005c90108c0803801f5b00094080033702d048801a08001f308005950100250006081edeb000608801e08351af0000ac80180822d40046080159b00bbb0800208198cb0002e4805208018670e065880500805707001988822c3ddbb000200800da304d99080040804f07001ed8806c08029d70005d080c00800dc70016b0811608025cd002ffc82b8020bcc00baad6720009a0800b2301104c81be,
  0x8006a3121b14805a080012520b700801e080332500178480720642e000122e568c009657005000120800cf100382c801c0809c1100018c805c0df5d4004808409d30002fc80160966c00042ca605c0078080030108007f700747d00141e40240016080756b0011b8802a0a0f7400745da7b4005202e8480020080aa47000518806a0800de51634c4808a0a341000200805b1f000d70810e035df400a00803a6700fbf4850a080002b18eac08072a4d35400726750a8001a080184911f03c801e0800eb7011b2880c608655ed00019480a20802e6f002728803a0800dd3003aa4803208012970086e0803a08019c7001fa4802c080031335afbc80220910b0900003080180801a03000ae0804427ca18000417d3f0003808a19770000a081d80825807000bd0823010b3b0003408005178ff3e88038026908000408017c904b63080420bc37c014c2b7a34000a08003770051008056,
  0x8002f9651924804408013d90027c4806420880c004408260ef00034481500802029000ddc801008006f1033b94805a0c2970004a08007d32e2694805e080629b001aa08042080065500293481e8080094f070dfc8408030c2c00ee0802ac503012081ca192cc4003c77900c001c091fec000c080003d0891fc80145cb8f40034080062b010f5c803c080048b0196d48002105c38004208019ed00134c804696c46800260800853174efc801608000d307daf0803c08040870008e8802a08005930117cc801208000bf080085d01be41005402b848004408000a701d5f080120802683003e6c8082081e335000078809008002bd011898818e02639c0262080df2b0002e8806cc967b003b054b510009c1dfd08001208017f3000f7480882825dc005408dd9cb000054802a039378006c08004c100cc30804808009eb051ea0803e0802b1306cd6480b21b4680006608055fd00a224803e0806cfd0023f88042,
  0x8eea710000108016038d9c00bc9bdb1400be080252700dcb080aa0809b9f000524802e08e63f3000060800e0224a400be089cc95000048854c0801aad0250b080380802719001f40800a080059f0facbc8032080004f27864880281f80d8006e08014e3005d34802208001bb0ffb58800808007372e9658803c0807dcb008ff0803c0800821004898806a08002b300dd3480142398840046292050002a27cf5400300808ec700045c803e0800d85092860823408009eb0b912880ea080023b00eb04802a080246b05ad7080820800107080015b02718d004e082aedd0001508054080098f050ec8841c080020b037db0809c135a88001c0805aa9004260805a03e0f40024080024108002e30089f5006820b744002a0802c0f001b80803c08003474951d880640804ed1009240809608e2bbb00003c805c3cda14000a0b0e38003218a92400161e397800962df78c00f008022e5018bc4805608004e10523008120080051b00a8408022,
  0x12020c00184245a4001c080016700d50c802a080594b004a58802608036610204a4805e08010e700153082880804fcf0004e08032080128f01af0c800c086e9f3000164802e0e09e8002008098f5002548802a08097cd00064c800ada5aa0009c081a9ed00016880080238b8001ea96bac015408080410136a481940801f3902680c8088083514005c0801837254a2c8082064c800062124bdc009c04cb7c0136485d48006c08065390015c08008039670016608004a94f349480ec096a940096080052904b0e0800a0800b03029ea4802c7bee6400a008006d90262d4807208048a1004230803c08070ff00e028806e325a2c00e208009a3063f18801808072d700079880080807901000488800a0320dc0054083f9eb00051c800e0800b990021a0801e0812b87002be4802a08001df02f7b080160800af132ca8482b20800f53026880809808004a3097750802e5e833c000201cc700060,
  0x70469c00100804d510111e480740806bbd001504803c0800ef9036e8480a21457c800282dd4280002080092b03b8c4802e080130d185cb880141270f0021408147910010f880bc08004cd010270832e08040f902049c81f4085b44007608000ad06a38080120800b890f7b0c80209d9c54003c080afab0015d48024094814005208001990f63d880180a93c80014a675a00040983e20002a0a8d2c00440800d4f2d379481125caba0008a30a6ec002a080268300385880260800bcb00c634800a0a534800083e042800dc291750000e080832100ef0c803c691564001e0a3a8000a808531fd0000508126933304006a0801a35000a5080c808001f708003a102558103ca0801b9d061b84800ca5ee2c001e0807c1b000c78803c190da000500807e29008180802a9d65a4000a73cb18009e0538ac001c1c72bc00e60800f4f05115881f2,
  0x24b100032080135704f48c81420801343022b18801208003fb02b6a480380800125058ff4800a0800907005d60803808a3db70000d0806c08003a13f0e4880760802531009c54820a0801e8f17704880f84e9f08014a039d3c0046080082931dd788242973334000625ade8001e080d259005efc801c095956b00000c80480bcfc4008608083b1005d6880a6080013301ddfc807212c858009c77c2800062084deeb000074806c1049240048a215ec00283f5ff400ba08012cd03c270809c080071f0377b880420802849001554803091b534005cabe8ac0048081097f00046480341d1a7400f60731b803540813735000990801a956ddc002ac6f598003a720b0401b21fc49001aa080005308002a10f54150004080078b1081ec800608cb0e100001880780804e79035c58805608011a148a6dc8210080105103925c802e0800a1f4ebfd0800c02c808001e08002d708003f50057e50008,
  0x801d7d0804fc809e08011150379a080660cf05c0154d1bd7c009e0800f4703a99083ae03bedc00240800e3b0f85ac801e023f500004080a41d0020b88030080204d007398803e4af10400ee080048b2fca30802a081b91100018c802401f824002cc5e95400d80888e8300006480960fb900005249da6c003010fb6c02ee08005d5007da08068080b25b005330802808000ef080015b00f90100080801ea1017270803cd3cf8800460811593000594803c01e60c00025711f00046cdb45c002402bc8c00622538f800360af6640304080051b5cc60481ee0280e800060800b9b01d93c8012080a3e70051988010139f38008c067a60000a03fc84008c10f18403342154cc00b403879c002c40ba0c0034ba90cc012008013c30039248026073168001208003130057f480060262a80012972a64000a,
  0x80085d01a9c8805a080b9ad00035c802a18b440003016b02000468212d4008c99e1d4010c0800e21022c5c808c6b69b400286ee8b4007e0405c000322a1f1c01120800e09014b38801a08176e300022c8040080092b3e2e2480380205f400300b9655d000004800a080001f08000c119e961006c080049307348880200fc42800300801951039f08802208172f1001a4c807e02df780062037964004c1115c401582d1064049e0805bd50006e0818655ce2c002a08007cd282c4080460801c4b001ac4804e08050ef0084a88054562ad000801063d000460801ad70130148012080006b553d40803c061e18006205dc74002807b8640024080c365000174803c081aec100009c80080c784c001c0800859064b548002aeb51800de182b64001208003d1006778803a0804a7d01a4b4800219a29000a6be2d7400de8f00e80036,
  0x80003d080025912c409000e039a84007e080217d001e4080c43e749800aa02885c0186097cd1f000028800c080402100524080464542e400425f8470003e92caac001e0800b9908e9b8807c0800065080009d4fe0010054080089b39c0488038066d58006c0e47d0000626c77401180800a390bc5a4804808003df0133bc802008045110003948034081b5150009548078080322900303c80f8080003d069854c0ca091ea802d80a4e18001008633eb000108805a617604002408018eb13e75c80300800c410172d48008080044f052634802208000df5161c8802c0800fa10083f08004080226700220880500802063017e48818c0806faf0006b0806441bb7803f610a544000203a88800100806b930003488044080a039001b10800c3a482800040800071342ff08012688b9c00080801247003df480a832086c004603a50000200da0c000280803db5006f90800e38a1c40006,
  0x8247a9000b10803208005d50ae35c800c0801369022ed480780210ac00300c0dfc0018080183b00098c8084074cbc00d028257c010e37509000200837711000350801c08008ad0db6d880b6c2299c004608000590a93e0808c35d278041404de60002a0acfe4000c37b4ac00420800943003fd08070b7075000a80838a4d0006c080b00627e00006080345703361c803c08003730109dc80220800be95c66b8809c080000db032e08102172d04028a5e988800340836f770001e0803008000c108001c92475010006080349d00ac74804e0842b890001388030081dcb7000078800e0826add00013c80be0e652000561758f400dc1ab29c002a620dd802820800047be3374817c5a0d7c001c080026901d3c480200800c9d02aed4804008004bd00dc2c801434462c000c0cf10c002a0800851001ba08006080d67b0006bc807e09bba800242fdeb0007c,
  0x2514c0003c08026050015d8806e01ed6c002a22be6800240849add000050801e080064701c8a480e4080064901d6bc807241b52800de0cb80e9000004845c088adff00008c8066cd5548001c098670000c117f18003c0257a000b662077c0082080403104f5f0806c289f0800140811c1700301080a20816d35000814800408010210031448056041ff80010080058f1db2a8802008002777ffa4880703292f800180800653002e98801408a4a00028080118d1bbc70807808047fb0175e0801acdfd6c00302fc4640060080276b092c9c8022080021d17e848807e08020c50039cc800c0313440072083248b000090805a08066b5007254816e080002945ba0080a80800f6b4a391085de331db4004002732400140809c7f00527c80a00c1f44001457e2f4002418dc4c007608004430cac508066081cf3d0000b4805a03a8900020de0ef00010,
  0x993c4022e08008c3001d3881a80e173800544c0e6000540823a9d000408800610000533b8b54802a4c90c8021208081a7001c0c819208008f500b6b0804c96af9800200800fa70566f8801c08000d325a10080184986f0002010b13000b2658c8c0056443c80002e08074b700a4f480082cad4c012a0803ec900bf40800c0807f33000c78802a0801b371481ac8074171a24005e1187700068080092b00a420823a080bb91000a1c80cc01b9ec0106080195b00f468839c08365b7000210803e08039a10073dc80a2139790006c08173d70000c880160801f9d07e06c802a01e198004a08000f108001cd01a72d00700ffd5c002a0b2e90001411f8480012028654003402d60c0038080006108001670c3ed5008201da18005408000c7c66d20805008006fd69e0c080282afc9000063545ac007e50de88003c1e171001020804fff0022d48096,
  0xafa868001e0818a4f0007d4802043ba340070081cd99001a348006080024b0143d08018080089b2d0a20811a26f94c000608016e503e3a0805a1461e40036080042700d3808024445cc80002051c94005233a830001a0802047014fb48550080a805009aec802c0806c9100e17c8006099728003c0803aa50091a0808a2506c402bc8888dc003608024290007c880bc0804bbb0005f0807c0800e570fae18807208004fd003594800e0845be30000888006dad4c400840800b572f8d0c80583c7bb4001a08000e5040580803a08111fd000c3c801202cbc8001202244c008c08a050b00001c800a40321800a20800373009c54802629aa7800900a1e375000008805a28075c003a0800e4b0e22c0804e0808803000d1480c2046ba000f60802ce90009a480a005286c00540800de70bc964800c0814ec001e080090500c618801a314944000a020fd0003e,
  0x37a60022c0304080122080009d36572c808e2589780006080268300618c8006080016700cab0805a09a944017c0801feb000df480760803139045e28801404a09000520800a39001d1c80d253ce68006e0801cf90732dc800a035f88007208012df03dc14800c01c9440032068e480142ad5adc00d2088d899000030800208001b103e66c803008fd64000608020ef03262080282129d0008c08057ef0003088588ac06d8001e08791c90000348024080524b00ae74805a080a4ad000cd0804002fd30004208005032749448072072708005408000670f31e0805c025f5800040801e8900bca0801e099e2a700000c80569632c8008e067824002a0800e351c98d8802c69f6b00042080051119d594802803d794001a494f080012dc947400060800851008a58819e0801e4f000a9c802e080006d080035502142100243b0bc8002c0861800004,
  0x95b39500000c8042080059f082ec0801a25169c02b00b640c002c0cbac400962b5c98009c080028dbcf27080100826c81001050804e0316d4002a241b60000e12f544000a49deb000900800e09156ab0809e05317400fa08003351726e082e40800f4700e12880828899ec0018147324001208001f3080043f01fd41007a08009eb03784c800606d4c0000a08001e70c885c80e4097b09f00000c801e08009ef064458800c0bb3500008080e639003580801e0801345028ad480700478ec0390080058100bdfc818c0800f53001ecc800e08007eb04e5b0801e15ce24001c0898fb30000b4802009472c007e08015050203e08010080044308005cf0035410024081e691000ac8806203ac2400420800955003a9080b212fedc006609d980019e0804021020f04802c08088510003dc80060928179000020800c143368004009f9a9900001880300800049080008b06dea900ce04e61c00f6,
  0x1bb4000601bed00002a080051702f7248020094a24d000034804e11e27000040801e2f041b9880620c8092300000480060b3780100000880340801cf90033908210080015b08319080560800dfd0230cc821610cd78019c08003590277e080ae0ba0e40086dd1998023e0b1ec4006608061790157b0809e8ff0ec00820816f6900117080b652030c000408023bf000a2c800226d8d8003c080017f035480801c0803fcd000468800e3e9a34001c609ec4003e05448800588b477802240805bb100088080fc080011985b35883400801a69008bf88014080489b0011208060a67720002865c0100038080011b08001cd00e1e100640315780044080015d77a9d0825e5b1254002a0800c110244008034d80348002a3447b4002408314270006548030a9218c003608013930182108026080089f0424dc801608012bf2c8128809c080027702da80800e1d35f40010,
  0x80001708002a51960e1002601b014022807a51c028208005d11aeb80800a03ad34007a2dcfb80004ade3b0005008005110231708022882504000c08023f900084c8008d16b4c0024d7ebf400a22c03f803c4a4cc10001802e6e0000e080026b0ef89c800622cac800a01bab18005a080476f01e72c80ea080033d01d730801e0806aa300bfac80780d1ba4000215d4000058080044f0347708056080ae8b000eb480460800b7b0031988038080019903677880100732a800180538f800120806295011f64800ccbcb5c0044081447700236c808e420eb8002c080153d003620836c080353b00d2388162c8c8540010044acc003c08024bb013854804e081228d00039080d808069df01caa0805a08007f7001f448036080010d108780801e08001d3871dac802a0802e1f000c90806e510d6c00041d2e84006e080af99005cf0804008000890b4db08078,
  0x3c0c80036067c4c000a08004ff05293880e60dd0d4007845d35401b608a98fb0000408016080470f000cfc80360800e5d0cc018801843b7f8005a0806053013104802a01e15001c208026cb0565748006080483d00e2e0801e0801e95009bdc800e08014e302a8f8804608001f300bc0483e40c5ea4017408012b300c66c803e080289f000a30801208027ef00464c8012d2dc78000a90a77c005c0761e4001e083000500020080deb4718c002e085bd80018377898002c4c6ea0003c080373f010cb880240804be9018020803608383d100005c811e080ce65001578805a0805efd005c4c822407b0740118081fc870006848116080008b08000ad3de0a102bc080010105692880120811c03003c0c801402a704008201e468004a080031d011af4802e080094308f508812208002651a11f48006081e4d90000e8801c0568e000062abcf4002408003ad0a76f4803808369df00010480be,
  0x800e59002ad88180085fd910000488014931f60001688e83400da0802e190007c0802a0801a8900913c807004bc54001206ed480018d1df180006080c137006f54800208003738d216880fa0800e17005b148020137764006c0810f3f003fbc804e080002905c8008036080099b02de8c80be08016750023e8822e0814a97001d0480bc0802875002ecc801223ff600078080010d091b70802a2993d400540e2afc001808004a9008aa4808e080b2150022388014cc22c001ae08000a708000d3b29a95000c15876c002a05ebd8000601e8ac0068080027721aeec801e0800ab50078e080100800293008340802013108000600807e2f017e40802a22a7040064093e23300003c806208aa5e7000020802a134f0c00480dc0f400300f553c00a2080041b00d2e880d0029748015202392c009002866c005a080013d378940803a08003df01f02c802a08002d70ea258c008,
  0x8006d9003b3480b001bcbc007e080025101d6f0800a0800281005d0c80b40803463000834803c0a74540080080124111af74804670e870016a08016f9025d3c803456bbe40030080017f08091c80da08001673a70c0800a080138b007254800e081494b0001108006080082700c8e48034080025f8aa50c801415485c000a08000610c0c60803c0806989000438803e08002dd022834801601b840030c0804fa50005e880268ab314006607ecb0011ed46cdc01d64c93480070028ba8004208b0e5700009c8032080b07d0011208028538290001a082affb00036480307e92d400420a36435000008805401a7d00034080136d083b68804408020b90009e0803401ca88008603a2ac00ea0802dc7001e9880580800bdd006c488048080090703454881a00798b8000c302c800066080028d0140cc820803a5cc00f20801c810d65408042080183510705c80d683df3001a4,
  0x7773c00660800c0b00a96880060815eb7003354803e0804ee900bab0801023ac90000c08005d501669880c60800de50030cc803c041ebc003e0800d010287f8801c080060d0036c0806e1b4bdc003c0801d5300d18480101fdd5400060459c000663d88c400420966b2f000030801e080008b02d57c801802ecec001408004a99db38c80580803a3104194c819a08021c1002be8819855b7d80190080e0b90003a8836c194fd00026084226900005c801c08003058ec1dc801208006f10722588014a57400006a0800c4100564c801a080094d03270880040800a7b01cb908008093a60001c080008b0228a8805c08016e500b170800c080102b0dad28803c0800199049460800608072b301a824802203015001d60825c670001ac80540814afb000124805208025ab0007f8802a080024b02975480b008021730014ec8060080906d005f2c83de18ed58010c08011fb001b90801208000a708000c5045bdd005408000610c983480cc,
  0x80521f00baf080ae0812aaf003a2c8036081ee17000f4880083f6f8800280816c610017e8800204cc6c002a08000492615308054317cd80006080146f0023e4801208012290073b881e008009eb00e8b8824a01e75c001e0801dd700f048801408650ff00026080420f124c00120807aed0001d8802eb8611c00ae080057756b98080080800a9f4af290802a0803ec501111c803c08009851cad8c803408001fd03aeb4806c080206300162c801e01a2c800b60802f5700736c804c08004a903cfb4802a080026b03ae90825ab0d1cc001e01e2e0003c078dd80064080022d012d2080140807e9d000718801c5ddec0000248e32c002819812c000810b85c002812549c009608004d5014220801a080aba70006bc80a208001cd1f4ac88190080022301bcd880b608026f5040fcc80700801f750110dc82300802eeb000a94843e2327600030087ac0000a058adc0038080b8af00614c801c,
  0x800bb71a2574803a0804ce1000510800808000fb080013d2d4601009a080415903815480144ab4bc00600804165039c4c801e02cf38002804279800660840a1b0000fc800c08032b306b19c800805380c0012155540001c08d2e1b000018805a089a2a100008480ec1f27f4000aa7ac4800380800a39001a68805e927dec00240694ec0030094122700000c8114036d8c00a808494c900018c83e601b8f0004e0ec68400220800851249b70822e0549fc0176080634300383880064dfd8c0054a0d9cc003c0803445000454800408000250800047bc3a25000c07b53400840801733003b348014083577900010c801e05471000300839ceb000190801e08004cd026df48040082aaab000054806008006a3072d4481702902dc00780805da3008284822c086503900002480a402a6f4019610f818003208002d78487c480100804f3f005fdc8078080152b00bd248230080073700fa64809a,
  0x6e87dc00020800779b9dcd080128eca9c006c080035516705c80420800e5700be10807808003f100b120804e080055d26d17c84b008015f70fb6548222080011b0a516082fa08004bd3968548016169bc0003008004090d07a0801e080568d00047480485e7634002a07d9400006037f8c00360817c150001388012080005908002f908850d000c0800859005904800808021e90b11e4804c090a2c001a07cf70003c080b467004018809c080098903e80080fc0802c870019a8800a096189100000c8056a88848006406738000a20805f950092f4803c6bac2400a88069dc000208029e300aeb080461424f40054dd32ec00320320a8000a08006cd0030548042080047f3492c08012080113900879c802a080034700ccd8806c08e4d0010e080681700939c80241b35c400060800ae5522d80806285423c00361a4ad0007e08017a5005c14806401de4406da080151f0012f8802a,
  0x106e7800080805efd000c58802a0800fe900154c80d0b4da3402a208001af0b8000818a109d7c0020080a993008cb4801608002c5058080805609b090b00001c8046082149700049880f201c6c4039a08520e700003080420801bbf00138c800651e760009c080006b04369880089a9028004608007732a1b3c803e19e97000120585c4002aa91fc8006c0826fd10002008018081d8730010d0803a1a6f1c0050080004308000bf13d04500281049c40108080041b255a1482de083c2a70001a0800c0801a17059e48804805423800b401b43000a024771004b808001b7080022d00ad21000408000bf028278800623841c003609fd20003203c56c001011a7ec00a474ab8c004608058d5000be88008080119b001af8801008038cf002688800c080003b04fec08018045a5000060801da51236e4800e048ae8001c031a70002009bd41b0000108018080038b0097c08016,
  0x80016708003b303b9bd00ac08054f7014c64800e08000ad18a95880220800137080032b02031d0042080010f0606c0802008009c7002080801c13eb58007a0800e5d006a54820a021dc0015c7fd438005e19020c00a8081178b0019ec81e2081e97700029880ee570d74001a08004cd00f908809a2d39fc0182ac4ed0004c04d1a800180800685017aa8800c080006b46113080020800355005aac800c080c09b0002fc80827441b0008c0800a85022748805e0801e4d00075c801e03c8a00042bf2bcc00300801093001f7480320808923008168801e0c6175b00000480640884ac300005482362b5cf8013814ead800769bf484024802635c01ba080c51b001038804e23ac0c0020081fcc10003a480cc3cfb5c00600c59d4001e4feb1800040801d3f00dd7080020800a3100e0748084080ebb700338c801c02367c004a0819e77001f4880046da850004828e060000c,
  0x801237160bfc803e081a64d000e1881ba02325c000e072ec80022080116f1348bc80080800b3f0311b48016080295d031428805002822803ea029aec043e08000e553e4688016089aecd00006c80060800c0b353940802a080013722a844801e080042dc8bef0800e21b78c00100803481001b6c806c08000c52bab4480020801a1100b018800c0804f8500bc00806a036954003e080010d0822d08004107bc8000e49c2dc001602d9600002148f4c0010082bf4b000054805a0b6da80020080d343000c58801c080017f0989108074523778005808005039ed52880e6cefadc00160800191080028100b8810060080b14d0003c080540800347006b2882e44c6e50018001f39000cc08007450de20881c20800935181574800a10000c76f49e080622ba5ac001caacff40054086621b00006c802408006d3022f44800e08001f700ce0880a80802b7b01c598802843d4d8002a0821383000a5c8014,
  0x8045490012f480240cbe040076080283f0005b880421529dc006608008410038b880320a317400fa4e6d80004e08001af01c3bc82940fda640014258eb400720285b000de08005bf42aabc80e21de6b000f8b66b4000720809a130008e481c08d15e400f808038a7007b4480d6ccffc000aa080d51300302c801608007cd9c15c0805408000710290e88020d4ce48000c0f49400012080a3310001cc8078081f54700071c803608d4c0002402a5a800160800eb7088854800c41202c01d40801ef7001674815c1df0c4026408003d1012bf482dc08035b70019d4808c53bbf4001e08a5b4b0000808024bf2a9800300801fff0094b8800636f6f40006080005302e0408048576eb0006c040df800120812ac10007b48024080333503577480224a9f88003e19661c000408049b50010bc80142cd64c001208003df0366e880b2,
  0x1e5b800180800509013cc880260809e950001f4807c08011590137648122d046e000cc08746d700006880340f5460004a0c8aa4009a091b3cd0000188042082b35d0000fc801e0801b4100139881ee0801f0109fc64827a01ffc800b00c09e8000c08017a5005a50801c05d2b8003c0800a67016c2080740825b9b000a1880ee080004f080018d070b5501ca048328007c02e5300006080047f06113480120800097032b2080205cc420000a0803b03006aa4800c0800a2133855c803033dca4000e055888007e08389dd000064800a3dcae800ae0df554006e0418f000364c2adc001896029c006a08009a938ed40801a08220670001b481aa0803d37010ec8814a08002ab3cf4248192080005931ee00808205799c01ca08011c313a1c882b008016c30bb7e88048058728001e06e49c00540800773003b7c8014080ee63000724804e0fa43000947a1c780026,
  0x7d3c400114080d16b003b88812208032630373fc80400800581035de480320803f8b00f6b080dc080069d079728801218b184001a083504b000260801e279a64004683b3f8023c08008bd0455608058080266900d230832c7d35e80046080252700099c804e08005d18e02f08074080443b044f08811408002330208a0801c028518000608001bb01bd7480300ff2f4003e363140001039f8a000840d46580002080009d08000b309d625008a01d780002409d7e1d000008805a08014b1000d94804c180cb40014080268101243c82380ee97402c4080187f00bd248002081eff70002d88046080ab4d0002f481640805c390138f4838e42bf28002008009ad002918803c019fa000127722c4000a0800035080004737e2e900201b6598001c08038e1065550800e08001750204d480343005dc000e2d22d00010080010d0170108062914cec000a08004190083888008023fc80058,
  0x5fcfc043e0800e1703b5e880407c7e380006077cdc00200821d15000dac8034080c623000d2c802030017c002208036d1054870800608004c7003a44805620d11800340862ba30000308012080025f0311dc808a0800c2f0016c880364fa5a40080098e7c0004080064102c6f480960800c89002268802408023b1057210800e080243d000f2c804008858410000fc801a0804ccd039520804c0800d130642a8802a080235100e6c4808a0800a3942522080483bc790004e0802d070065f480e40802aeb0c6f3c801e0538b000a4080032939eb1880760801e250007bc8032801e48004617d8c400fe673d9002f40456c801da7b502401d408003b9064bbc803051881c004e04ea9000880801c4502d540804e324c0c00b002660c001e083929b000058809a0800d030042848024080021d08002a5007d050038042c4400640800409253ddc80420800071020c1080844335d80084,
  0x80410b0003a0804c080d2fd003168801815be3800260800a490378d4800c08067c10007c4801008028db00071480180800d010114e48044080392505e4fc805e0800c5f034ce0808c4a1d78008a8d83a401ba080009708001f704824100aa6595fc01aa080380504d0f8800a35d9b4004e04a7a8007a07d6cc02560805147004608801e08046c900726c800e0803ad502add080420a736c00040805e1b00dbe4800c080080f004a64801a08002a5d81238803a082044d0006fc821e0801a23008818810c08002bd026790802a319f5c011626eb10001e081c17b000214808808002a501b27c801201f560003c080127d006a0880ce0b8514001e08110d7000a7080cc08093f70021f88364cecd90004e0806a7b00e00480864190480028080004f080041b08cd79003e08016970157dc80180f9fac00400800e716f59ac806038d66c008c0801387004784805e03cd38002008039af00041880220831cb10001d48068,
  0x8007ed013d70806e0804159000e3c81000837225000054802c08011271d4274801608002a127c09080080802e8500110080100803e650008a080080233f003cc0714b8000408002d7076e90800e08026690008e480463ef1180152080045503a96c8442083c2ff0001e0802008000ad08001a317132100662a714400066230180018b0abd800122b1764002e2b26a80048080022d1b028880120c657c000c08001e75620d4800c08077b300777c80085578b40016035fb8002a1a9214007e136a28002a081c85b0000cc801a02a3200052751494002a072108003c094fb0000802ab20001e1ce47c00820800617065d6082604e59e000ea01e5cc05d402b0bc0006080003b08001f329a6a9006c435fc00020025a8000300802eeb0009e0802206b334000808018f502240c8028087237900003c8048080022d0086ac800808039eb0059ec80de,
  0x42d1bc001c4c5c24002a0880c21000030800608028ed0a9434804e0802a9d0b599880842c4480003c03d7e800860858f2d00028483e4081d7fd00157c8136080047f00dae880020800a7fb524f4802808010390a6f7480322edf900030070fd0000a080011506f0cc8048021abc000c0807f3d00024c806008000a708004d502cb15004a091ca0003609d6e6900001c801ecd3a7800780217d801a401f4c0017e08000a308002b302d3850020080006b0257fc804c080050b08006ad006835001808020fb00489c80502a3dc40034112a34008a06e5e002f608013810071d480280801ec50857dc80300800e1d31bf0c801ad60d50007608001d301f974806095b9a40092080f40d00010080420861a270001cc827a0a0248008c08206830000d081c20cdede9000004809a0801229040cf88074080082737eb90801c08002ab08004250064f90038082bcf1000148803c0812e2f000130801604778400300800ce3001a1c805a,
  0x80155f10ece480540800c0b00530480440801dc5076c4c80f608016db002548804091af58002608017231ffacc8004053874001a080040700f9b0802208001b1080059f0147850038cbb40c005e080065b0cfde08062177964015a1a6118001401e940000a1000025080007f0882e50002080128f00bd3880300800080034080095555fe608050083c73900064081e00824f8500028085f80800df30b2ad0800e862a840016900cd8001e0800067129d5c805a080139d007ae880da0207dc002a080028307a410803a495324002a031698007e22437c008a0803a31033a38800e0802dd30348c4806010a4040010080405d000e1c801402556400400800f170030e48006343c3800620677ec001608206650000a880380801591000c08800496666000302f7c000006393ffc00f61eb058002c01cf90004808022031207a080f00800641a3a840809a0863b5d00008482a8,
  0x800971006f18804408000590800071047381004208039cd05a874807208014590132f880ba08f104007c0801d95030864801a080016101bcc8803a08001331c52f4805a051570003c0addd8008a06840c0044a0b15401500807225001664855e080201b00182080040c16c80026085714003a13f0f800ae35502c000c19776c00060802881056ce880c00826ad30007c8800808005810197f881180800107080017f02794900200808f8d000748804815daa8007e080082300440c80be0800065140550806c08018850425e880740800eb7037970803c0c97d800a0080430702cef880ae08002770070a480021000053080006702bfe90046081ed3f0000b480188224d4005008015b501694c805a0804db1002848804608042dd001ca480367d02b000720800dc70070ec806c0802fdb001a04820a0802c590269a0845c080b25b008f28800c03e2b000120815ffb000594801e7298d0001a0800a3d00307480b45940740010,
  0x8012bf00d02c803c080037700eafc826408001b740920c801a08018d700d7c880780801efd011eb880461da4d4003e72b4d000520310440056b2fac000760801e4f00444c81f808014330081b4802009211ab00001c8030050c2400420804fa901334082d43c96d800c80f7c48008a06efb4001e08078d90005c880ac64cfe0003c186c78010e44670c00e60867800084455618003630d09400060802acd00f800803627897400ac080015d00c594804e08001bb074be08002085217b00008c803ab748d800180803119095a4880084d5f5800220c68c400140827a9300059c808a08004c10129c880520800b2d5a2de48054302a9c03fe080271701a86080dc080018d008fe88096ccd47c00320800713006158802802f418003e179d2c000a27a6380062063e8400581b3aec0132080607900036080f80382900094,
  0x8008511cbc9080800806ef901189080160800a21003804800208003290abbe0801008002b35713808084042b5800b40800abd104550814a0803bcb0016bc800ea72120001c0806a8d00319880b60800f4d19c12c802808032630014f4802608006c5004660804208054fd0272b4801806a774007e2bde90018a3f6b4c00201c32bc024005896c004e08006fd301900800a080277700807c800e080017b32cc50803c0821e2f0002d880100801e2504a41880989bc738010c0800f0b0130508452086d5530000f480c6c974c00064080079d066888800c1025a0001e08012290435848030081d98d00041480240806403000dec802a08003fb01768880200800359007c58821a174e04004808022250544748026038f18005808011a7003a3880240802d61007aa0800827c6b00034054d380024080083f0050a080500801795270100808208520a90000b480140800b65006acc802a0801acf00128080520801bd90ff42c8030,
  0x3e4d8016408003e50095b080580804177004fe08174d192c800e60800737005a8c80a270d2b8015c287710039c2c90f80004078630002a044214002a0295c8000808146a1000c08801c0800139243cc0800e465614007e03b9f8000a053754001838c93400060809df1000678801a08aa73b0000948136591c180032080341900136c80b45d1da400420803d33000578802a2be0ec00120802333000b9080280800443037aa080b40806f9b013e4880300802737027f78807e222ce40024080006d08000f108253d00726b5bf0002408026d50326b88012080007f29db94810e0803e23005d7880ea080010103912c80c8080a3e100162480520800f5b2c30a0838a65769c001e,
]

theorem S0 : RSFrame.seg 52999616000000 52999616997520 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510004504404011115005140001551410504154500154101155154014515510054510555144505140550004055104504004554105500545510000514515415554114501115114554555114514455114511155115514510154555514104554140555115445154514105514445554555555111155155555555545545114155115554515155451154511554554511551554115554554455155554154444555515145155155155515155555544145515555554544555515555545555555555155554555545555155554555505555045155555155115545554551155115555554545545555155554115555501505555555555555515554551555555555544555555555545554115155151555554555555415455555551555555555504555555555155555555555555555555555555555555555555555555155515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999615991808 0x0 D0 7634 = true := by decide +kernel

theorem F : RSFrame.finOK 52999616000000 52999617000000 52999616997520 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510004504404011115005140001551410504154500154101155154014515510054510555144505140550004055104504004554105500545510000514515415554114501115114554555114514455114511155115514510154555514104554140555115445154514105514445554555555111155155555555545545114155115554515155451154511554554511551554115554554455155554154444555515145155155155515155555544145515555554544555515555545555555555155554555545555155554555505555045155555155115545554551155115555554545545555155554115555501505555555555555515554551555555555544555555555545554115155151555554555555415455555551555555555504555555555155555555555555555555555555555555555555555555155515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999616 * 1000000 ≤ n → n < 52999617 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999616000000 52999615991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999616 <= b) (hhi : b < 52999617) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999616 52999617 RSData.cov b hb hlo hhi
