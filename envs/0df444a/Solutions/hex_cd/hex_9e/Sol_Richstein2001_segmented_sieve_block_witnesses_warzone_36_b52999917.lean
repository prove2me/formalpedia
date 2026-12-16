-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_36_b52999917
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:15:05.752567+00:00
-- url     : https://prove2.me/submissions/71dfbf81-0a90-4ac2-b578-ff5dcb50726b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999917. Every even n in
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
  0x205dc00a0d45bb4000c95b974007a0b262b7000008800c0802231000ef0801c0800097321ee880020b158c0046031068001aaae54c0046027588003e05650c008e0800b5703e5b0818cd2b838028e0800abd007884800e6940a0000608876650001248036884c48018a02067c001a080d6bd0007608388080a29b000330800203dc3c00466378c000aa0806371000754806c080141b00ee3c801e4f2a580048080058f02be68800a600fe4000e0809f7d0005d8804c08017e9006000801e04902c00320883237000020807c0801bc511719880323660ac000608002770078e8803a08068570002ac80bc084488d000064800c08213c005208013bb03b250803001ebd0001a10328c00420806b9f01080880220801079000f24803ecd52a8001e082b85500008c805a0803b110096c880160af5cc003808173e3001ebc8106080334700b5e095b4,
  0x80020b04f74080120800035086ebc801835d15c009c08382c004a08145150002e0800a88128c0048080c0f1000444801208020b105dd38805c0919e2b0000208004080079d0075d88098080003d328598800426ffa001b8080254b08989081b40800b89308fb8823c03abd001500800c7300193080e81a7660024e14b43c00ccd42f04001001d754004a080a60d00ca78804c2a2a60000c727d28002408001f3095ac080180556500020156f50000a080005904f194801a1479b80028897fd8000853b92800840801337002260801e75081400167a5ae8003c0807f6d000240802a21fc2400242bde8c0018080109d0158dc80a80802a97007524821206440004727e19a401340b128c007c1092fc008c01a09c001c631c440036022e00001a33520c0016080018d63f4e0802a0814c810004a4802c,
  0xdda5a00084080c2ff0081788026078efc00e408006cd002a44800a1f2750002a0800d55511b24803008006b90024cc800208623c300003880700800e9b0015a8851c08dde00354d4830800441bea70001604247400d2080b951000720802c0801273018dd88024080559700e20080580801327002250801e535fbc00143865040006dc8560006a3e250c001a08163f70001b88028354828001e08064010005648026080155f0283008022080a4d5000624800823c74c007201c1f800065f8a5c0078058c3c0030098884003c12fe14002e0808be1002808801a0df8a40028084ce2500012c8278080f0d3003d9c82400800313031d7481148feb7c017a7f56b801d4080085d157ca08036080935500032c80100823a2b00012c800c82f194004408041e70003ac803c0be85c003c08302950001f4805e0cfb88001a727ff4000a,
  0x4f9464000c0800175022efc803e32c330001252321c00220805e45001d58804a080064d00a72c800a08002a526b0808090083c8d5000120805079b5c0002a0241f4010023ae4c0012dc8dc8000608011c3000f84800816bb14001c0804e1d025044802a08002390187208044bab968003c523d2000404d6e2000188221b00020080102b07ab70804001bbd000501cbbb0000a9fec4c0080080082900974c80f008031f70042d4803a0de37800e07c05f800a60800e7500120c802608081af000a3082be1fbc74037e08078250007d88012097841700001c802a1df720002e0802fb300aadc800c0224640008080430704f39480162bcdd0007803b7c0001a9228bc001029cacc0080025e44007e08000c702b1f0800a01d2bc00060802029006e108078080074facede0802c51b348009a0805b79014d24805a,
  0x800bcf005724805408007510057b4804a0800b11008000800a0800a6f0041ac801e08050830370b080620aa3fc00d20802363000c088046120084002a0801d210029588084561420001a08041bf00afdc833c1279cc02280be15400b408005159e4fbc80c60806a7500c1f08006092e8400060223580004168b10003c0802ccb01cd2880244f3530003e0803d9d00259c803467e8c4003608001518e1c40815608007d3002814804e0392b800660800107034f44800c080eaad0019ec80024f0db0006408001190b21b88042c16efc0018081096700036c802c11f1ec01ba0803a2700052880440c3ec00006080062301a894802e080024b09f5888030080b0cf005cb8803c08022630120008024080139d0078a880a80826b990008588042080010108004fd00f3250038269324005e080067901d778805408173d5000750818808055c9001f00801e080bb910001fc803a2b221000743da5780622,
  0xe340c004a0800bcf0d0898805a080161b1595ec814e080038b0041e8806c13ddf00080052450010808004550293c080066e334400660800f0701731880400831bfd000108801408048e5042c40802e080082724ba6c8048075e1c0012193890011636f87402460804d95004df883b8519798001eb9f4b4004833d6740060afdc64003c1dd42c000e06207800460800ab5034e24806e08015cd000b00802808011a700b3d0802c0827e69000248801e1bbec4001808000a76a44bc804c08007db04afac803c084a617000204808c080689f00068c8022080038f7e1680800c080021d0f75d880140801c090050c080060807c37003d7c81ccbbca4c01ca0800a9fb076e8804c0800ddb38ebf0802c0800dfd013f28801002ba28001208a4d4001408015d7001444800608006110930a0807e091cb4005e0800fad05f328804a080671f00a48480dc0800527005ae480500816f0f00070c8160,
  0x209bc00280803037018ffc8038080036d01697c805a01c1b0007008006a127ee508114080003d080061f0a843900ce07ad4404147ad4dc024608035bf005cf880280803fbf0006188012081c2c70001ec800c080227f002c4c800c0801de1050ea4801e207b58002608007790bd93480300b14840048086a8d700017c802a1324e8003a0892c9f00003c814a8b3260002c08189bf00021880040800ce50e97c08060080009d018c0080420742d4011a058f08026408765a9000180800822f7f000a22fa44c00220e971800680838575000388803c08006550032608024081dad700068880420801951000c8c80400802d6503e91c85461fbc7800180328680038054148002a2fa29c001e05f258000c1c6b8000162a37ec002c465494004c080024b16adfc800e08043b500152880468343cc00780800859002b148038080215f009034801e0823987000ee0800a,
  0x97abec000c080644900675c808a082d5330002b8805408009eb008be0801e03282c003c080118d0019d4807865ff1c001e100011b02bf80801a0800d3f04457c80360802203013de08042052aa40004082002700018c802408445c100006c8024256434001a0239b0001e2f02c400b401fa2c003404d2d400a2026640007e0800935ce81dc80c008192370000e48192158520000e7b8f1400248a6d9c001e08003ad06b200803a0805209001ca4801e0823c2d0003908066054624003208002830153a080d00800101031f8081ac08000c7031808817a0c89fc017e03ef58017c0800709122b40800a6a179c00200800ed100a534801e84e650008a039f1c00181231c4001c09327c0044080127300689c8034260f4c00380800ae50026748124086d1bd0000b480a408065c500151c801208a3aab000020808808006fd243630804808029d5014280800e,
  0x37fcf8004e2727e4000cddfe8c001e08016ed00d54880fc0815d13002a00800c0801ad50f5ef883bc83b5d0001804e040005a03f39400100800aa9001644802008204fb0001248006b04760000a08a7635000024801e2127f00006080044f02c88c80140802ed301d804805a0baf88006a0806d930034bc800e08214cd000c98801c080050b4ac1c0800227dec400b4080078d5abe54809408010850057cc80f259a5a801501ab32800ea080378d01a7ec80cc0800f0d000f3480840830e950001cc8012d007b00070499710005a0d3194000808004fd00a0cc8010080107901cbfc807401f054004008043c7003aa4804e08010e70069d8802408012bf008d0081086190b0003008000c108005d1013fb101b25f08b400e208003ad00430881160800f29047584830c206aec002a08049e502071080d008052db0027f0801e299634005608049730008f880d652a61c00b4,
  0x80e455000228800605b4ac000c080745d0045248032080064100abe080340406f8009210da94000a080004f6c5a00802c68c1680028914388004408018071adb508028187680009e0803d0300194c80900374d4004e0800c7701b698802202c814001806fb7c004808011a7001e3c800e06b038001c2910f0005a7372440276080236b002310831208000e90caf2c83183fca14000e6372a00028041250000e01ceec00cc02de0c00100802b6908922c803e08020ab000c80800c0801b4110e908806c0800d810884f0805469122800360b34f4005a9fc208000cc89fb00028080005908000656541e10012083e0a70000cc800c082598d000474804408002872740648046080002f138c908060082b2490008108060080417b00393080120800907053b1480020803481000f28802802bae8017c080006b02b2a08354080d9ff0038a88106038dfc0042,
  0x8037d5000edc80680803be300304c80244cb68c00464f9ba800da08001377204cc822c1fbdbc00d40818a9d00035c80300d2004011483c9b4000a08002bd162ca880780835aaf000048800e05ca740174080317f000ab4818072682c01e4080220300081c802a4f1b68002021b638000c123ec0001c0806e17006078801a572054002e0a71d8001a0817a3500132480ca0805afd027ed080080b6620000a04a04c0002084d95100005880a058939801320801795265e0c80b0d73984001c0800115080018501547500080800301053aac801608007732b6d108006191c6400d2080163d079aa08068036370043014fd9001e8bee3200042bfee7c005a03c928000601a0fc006a2245980008080161901005880840a11d000460572c4005444b94400a4080058f002d2c80600a4b24014a0801a2d05c920801c,
  0x17095c0042080026500a400808206402c00660800b29055b90802608d7dcb00004c80d6021c18003e0214dc005407f96402a40405e4005408021c702163c80ba082a6050001508030080269f00183080140800f29041ba88052111dd40030331a4c007a476b30049808000bf9344008030080064d00e660806a0801223023ebc8014080214909538480a80cc1c27000004803aa17660000c060288000c095bb000361a309400562c33d8043e7d08fc003cd1d5e4003a0800f59001fb080360f8e7400309e75dc005c12e014003a24097800020e94f40010080032b01ac04802a08000a301b6c0800c080cd810063a8839808086b3002db8802e0800265011ab4802a080050b68080880180800b3f0287b8804208004bd07ac4c80c008035bf0004d48050080254b038434800c0225d4000403bcdc004201d9d0001a0803dc100c3648040,
  0x80003d080085103f00101fa08005f307e904807801a7f400fc0802573010dec81ba0800a490055b0802a53a0b4001e0803e63000660803608011810f1dac802c7c275400306e3d2c00b40826a1900097482c408003c700640481801412bc004e080002f0afa50800a4fffec003e1880200058080139f0a0f50800e268d0c000412ff240042ad21e80012dccbcc000c08051f5001e24800608017b30bbbc080540801d3f007f9880f60801ec50105cc819e08014b10034b082d608d5e9500003c800c106d7c0080080085d03037c800c082a95f00010c801008e3b450000248042c35f70003805cf8000dcaba7e801800450180212d09c34005475c2ec0036100003b1069d0801c080033d0800397004d590002026eac0034080128f01d274804e11379000620816fff000154800c1e5264002a1d68600012080575f00064c8016080046308dff080141f6d180012,
  0x303dc011e080238300331880a2080e789006024801a1c09600412080f2230003848036040cb000441078d80010157c380020080fd67002378802a03358c0030080059f008624801ca30d4c003c08001bb0a0344817c065984014208008a51fd08880500821e45000c0880522c742c00c80801e0b1129cc8150b98c8400340800061033a2c8012080045d098088800208004e11274ec8076c3c85800021ac14c012693e368001c0d14f000060dc2840006a5e5f80014049bd0000408008230a5a08802a080141b1672a4806c080012502e41c835410809c004a0804fff00b42080ae080fe2f004ae481260801993005f68801e11ebd4008e08069430152a080560800359c225f48046080010701a65880180800223013e18801a0800e95006eb4805e08047dd019188806003829800aa0802635012fd4809a9a2b40003809a8d000be08000df022f74802a,
  0x8041b7006ef48018080ed070044f480d804638c008608019b11486a8801e080269f00576480060db2c0003c14d93800402203980036080a759000cb480a2090b835000018800e01b11c00040800e4b04fa1c80200707e4006037814c000a0800f0b00c1208072080368b00de2480540800ac1011fc480ae076f38005c49c0c0001e2fb10c08921515600014080122b2c1d78800c08019ab00a5a080040800e950f4cc88026080111507a3cc804608000b307f5c08008097630006408275800140fe740000a080002909324c80263f862000ae03f824009c61bc5c00280f1e2400021ece18000a2d5dfc000c080a59d0059f4801a080019110ce68802e02ad74003cb5e2f4001a174fd0004008693cb0002108024080223900cfa8816810000253bebd880a8080025f029778800c02da50000202833c0088380f4c0074,
  0x80050919d31c801e08008db0027f080320802285070fc48048060c34001c080425b0518f480aa0801505071f90801008051f70008d0800eaa9a2c000a0801dd700ccc080680aea30001c03c9d8000e9ea0140058080017f08006d30134f5008c080065344b1e4806412228c00a208086870001c8819e083a8f1000054816205d01800b6080f55100322c84fc30d4dc006201cfa000900801ddb001d808012021aac00120a61de10000088010081692d0008588018081cac3000378801a0c3254007604da1800621a77640034080bf890009fc8008080283f00ad84801ea6fbd0002802b200000213b29c004608003df0075f08008078aa00022080287506447c809c0801ad5006aa48014084bfc0058080191b002f0480a2080c1e1000d988014080078b414a60801c080035f025638876408006bbc79a2080643f3a68001808199f30003188006080079d00a17c80120800409744d088042,
  0x7a4600056086dc7f000044802e039fa8000e089c371000034801ed8424000902280e0002e036c24000829c234002a0800d55001b208022080281f00eafc805a080ca390008b880142314c000b4080067f002f688018122d880006087522700003480dc080ae9b003e048824d58f140012b0cdb80070087a92f0000d880560851c310000bc805a2b99a8000a65343c001a1a5e70007208131cb000fec801608002c518a920802c08015290016b8801e14650c0076080008b08001fd02baa10024080167520c95880aa0acf3c003408b6a0700003c80185618f4000e0a229000e8080d5b50003c0800c081179100460880d80811baf0000d88014022250006008000ad0aec10804c058ea800844e981000740803e87004898828c01bd50005a245d2405a202fd8800b208372430004748002a49650000c80403800ba02a83c001c,
  0x21cdac00126d73f0004207205c009a109878027003a15801dc0ecc60016cd8ebf8013409be60004088d8e000c2080d5fb00011c800a08d81ab000048803c0802e6f0083d0800e08014330f7f64807e09e698002a0446ec013e0da8d8001e0a7564001e0800fad5f8810803465d858000208007bb0196fc807608018c105af78800e3de9ac002408000c7080028703cab5000a35502000485e437000a2080085d0888b480ea02eae800c00c9e2800ae0944eb900000c847a5716380258080946d0016f88012081f98b00009c801a07006000040800223292ba8807417bc100040363ed000680800955029f60808808086ef000ed0801a08002e3004e648022080c1e700109880682faea8000c062150000a025c8c00a44e0f2c00660323980004080010d01a940804a080a7bf0003448024080b30300250c8022,
  0x599680028d7cad8002a2ec5fc00aa0c5bc003780800e2100b2908678027f20001008001af02f1c080140801c09009358800408000e94b9e108018441660004a14d184000c5cad54002e08007372a28f88078080026b00ebc8801205646c000c0801ea1005334800206ee48001008011c5002a48801807f8180038134f380070080c461003c788084080127d0cc900802a46bec40126c2c2e0005a080470500053480426870a8000e102014001608004ffdd6ee0800e1f68440082361a40002608035bd0014748010080b377000174824008172750000e481b803342404ec2d9fac0018084a4ad00038c80b448ed4400164b54d8000c08000d30fc450801203af5c000e08001df008ff08046080637d026154801a0261b00004082874b00010880962bca7c002c022fac000461ab2c000816c574003c,
  0x83e2810000d883300824ae700010880660800a8b07f38c80540c0834006855ecec0018081b515000b74803a080002b47fb80801e0828a3900012c800c0e951400440806fbb004bdc801e1a24a800721205ec004e08002cf009b0880126b0a440004052b9c000e080181d1eb120808ec7e2dc000e180758004e97957c000c01f4cc00c4081434700065481da01f1b8063c080003b080008357e401003e0c596c00126e28a0001608002d7135da4808a32bfe0002c0802737009958801c0806073021630805008005170427f08048d50760005a03db1400060811953001ae080220801d9f03c48c803608005d102a930801e239bd4001a0809b17003b80800408002a13ab4688050080293f03a41880480a2b98002a05c77c005808001b7128acc801421f73c00820801ee304f4e8800e040f1c0040bb316400c84d9f24003c04b194001e,
  0x806629000310808415cbd803dc1a31900006082188f000e94804a08001fd00ccd0802e08001c9009c8480ce332e58005423a530023a08059bd00fa84802e0800e570067208026056294005e0278280066080739f014a248068083b6ed0002d4806a390c780018080069dc75318802c0800b6500e1208070083ce53000240800608005fb18b9c4809e45e7b8002a08cbe1b00008c80227169a00014104e78000408032a701e5d0800c08000b31e70f880266159c400342c85e400306e886c002c080020b08002a5025d9d00a608232690011a0802008002770fa1e0800a0865cbd0000b4822a08159ad00177880ea0801a69008aa4805210824000300800191008ee0808c099218000c1c4530003008029d504dff0813021819000b40801ad7001c68803088ebb8013e080303b00a044801a0803c85001178800aa3308c001a08006f1003c5080f00805d47002990808408c8a80280,
  0x8152d700010880020e992c06dc080015d249924804e0aebd00014080bc030004e8804c0801aa7000b10802c080352d033b48802ad03b1c001608f596b00001880300913980002080f403002914800a08145b7000360803c080045d700c9880b008025730665c8800408008212b4880806008002c5012540801a1178740022830868029008020b9016a9880c608163c90029bc802e0800bb7068340803c1f555800380802861020a98806408002810231f0801a080074501e1cc809a080099b0054a880620800029383f5481c208008ad0063e0826808020770063f0807a0800ef94d8dfc802a40fa7800c608002591f4a14803a08016131ccab880b0080018500aa98800a643bcc0008020d1c000a080474b001fb0803c98d79801140833d000c008006f7004fb0800808008f506eb00805e13d1b40026080ccd10012e8800a05265c0036a90b18022206f414000209a8421000010800a08021a10cbc1c8056,
  0x7092b4000608058b500235880c8083c5a10000f8800a0ac5cc002c349e4c00ac0a5234003225d0b00036080152b14092c803c08004a9209b6480220802069002f888014038ec000100abc60000e080022d00c1b48006081f127000628802208099490002ac804463a48400720839bef0003588022080357b0773048188080017b0939a481020808c8f0002b08040080cc8b001e9080069126e4003201e800032e080003b0bea0481ca6b12500184ac5c78000e0802d9d0018a4801008006b96ba444802c0802735062c2c8028080260b00bab4801408010bb1260a48024020f1400460498a8003eb70a8400900587ec000a2b5a0800240296d000c28abf5c0058080262705052c80660dd7f0005a08006d30172bc81d008007e100b884802a1000011b55c98801e0800727006694801204cd680018080208911a628802e0802849001e0c802009b68ff00001480ca,
  0x65d7c002421cd34001e080015b010e50800a68829c001e0801ae3186780803c0e8788000c08012710213f0802608071690025e4801294f180012408007eb061d2884260800d1f004cec802a01fa2804ac563ec000180803d2100d970800a0a2504003c7a1ccc008c0800b5700aa84801802f3540022080010f0800329052f39000808000c505be288016080008b01fa94801402384c004c080161b000bac80184dbac40008038824004608016e5001b30806c080021d1464a8803c04b0600096086fab100009c802c0801565029654801e08031c701ff60805a05bdcc00f608003a18f248081743838a8000a06192c004ad665b0001208024cd02f0fc80162896e0001401b118000a07fb3c001e0815001000288801e0807e4300027c80300801b47002d0c804e9e061000861e48dc012a080258d007bf08444048b58032a080adff000e1c8030,
  0x800dff134700803c08001c1010608800208004a9134b1c8078cd9fe400460800ddb067a58800c09fdb00236080030508005290066bd0318180b2c00060804955002618801608005ab1fc23c80660d2390007e087f9b1000084807e0339a800cc080022dc8cdc08174080031d0048a880bc0809a8b0003a08010077f40002408002b30252d88036056ab4000e080166d002ef0801808001331849c0808e080610f00033c80260804601004cd88006165bcc00963782e00046199b9c000c1601340072080997d000c78802c0801ad700ee4081780800cb30042f080c638727c0354080006515ab9c806208009f572f908804c08001a574fdc080600802a89002e8080925f1a7c00722a6218025e080201b010a2c803c019eec002208002a55d6300801a0802e0700995c801ca90b9c00ae13d928000208178bb00214c801e01f34800462027c4002601a56000460813dbf0008948020,
  0x33cc60002008008bd018fe080e4c136e8001c08008c3019aa0800c0aad18003208000c1080052f04702500120800257060400800a1f05cc00a2080003546d358802a0806f9b0146c4800e0d2418007e08010b1234cd4803a0809f2f0004088092080d8f50004848054051944002e0800337080051b0089a10020043ee0001c038a78003c0800c95351090800e51c1cc00160974c53000018804eb0fde400023db038000623c1ac00761fa73005b80804285000ea0813208e66a100006c803208026270a49a880060803445000574804e0917a4300001080120800d810070948054d479a4003612e618003608004bd02d90480060304c00016041e74003c3c963c00480800d872bcd4c803018d6d4020c08006f119e6c4801808051230002fc8084085a5ef0002e4805a0bda88003a9885fc005c08004e1011224802a0800fad00d618803008011391edc78805a0915253000014800a,
  0x802b8d011f68800a08003130055ec80180267fc000650c298003608013d5001e2480d208002a1c64f388078080359b00055880802ec4a8000c5cd700001003666000aa06dea40022084abed000288805a05becc000c032a84003c080001f160b6c80360f01980024085b9c100009080600800139112470823c109738055008b5195000018801a21595c0028080086900e214800602fad800240800137012de080480ba0f0001a02872c002a0802c23010e2880221be6ac0008029b4c000602aad800060440cc003a03cd3800440823cf90000a0807c6f35b800e40801c990095a080200852b2b00022080e204905c004a8aeba8006411ca00006e1245ec006a080b65f0002d08468634680002c08003d1075ba883780801d8701155880042a3e700008080092b0053e080162d0cfc00740801f75000e748016,
  0x80f23b0033d08036080063d7071ec800a0802911001470802c080487900db6880700a52b8000e080012500dfe481f60800a578065b0828208156950016d4802a08464e9000318801832bf080024080028d1c4a60806e060f8c0024080156721b2048012080357d003fb88066080615b0002bc80ca080ff71000108808c08002b3080042701ab6103fc0dfa7800d022e9a800120800dab2277e4803c08021f500c96c805a08d4d2f0000188020081fb910002f8800404f2f0003855d4800048080010d1d6630801008003a908003ad009ed1005608017a51c4f2c803c0388e4005e0800e3b0014d08038080001f62b180801c08012cd33c5b8806c081cd8300177080800800d4f6ae610819c08000b3376428806608497c500015c8110111c1c0678080326b06ddbc801c062f4c003608004a900a7e880025f21e40078080165500ab648004080002908f964800201ce5800300801f49007f28802208307c100081c8030080a9eb006c848008b9cb4c001e,
  0x90e04005a0808365004d8880020d8344004e0243f8003a080349102bfd4811c080019100c1cc802208013bb001218801408008a50308c080243fc038001208029e90007c4802808008cb0078cc800208001bb010300804212181c006407e234005c080982f00043480ca09e9eb300001880e40fa56000ec08014cb02ee888108080065b015e0880765dc21c00300800e590046ec80540817ba300057c803e96824801321428dc032e08c1411000018803205a2d4004208046430204e0801208057a1000db480b80811c170007d4808008028f701fd24810e08001eb03a250805a1415cc000adcf0c800203f9278004c25f6500018080044f0043e080121cd16c000c08000952188bc809208dbc0017808049630122d0816e0814515000744801816b6e4001a081e461000f50800c421358001e08009230070fc80061cc2100018080025f1c0d00802eb8f74c001a,
  0x834853000450800204ba1c005a10116800cc0805fd5000680826208001dfa762d4815e02a700007c08092750017b880da1e55dc000a080002b08007cf065f410020023200004c0842b8007e08017b30b4e34802c0800095101b1c80360a33a55000008801e08018f50e66b4802a08555950002d88060646fb8000c0802f410010c0801e0350e4003c0ee0dc003408001c90dbec48090084948300027c80fc0807d59001d4c805408008bd2bae1480f00805c4b01092c8468080afab000264803e0800a6f00a5f8800a08001b70141e4800608000671c6c68807a128774001260e500023808004270040508084563178004a263bcc00640817e45000324800608000b30ae060800208004eb003e5c80301c3e14002a08000bfa99ca88064080022d00a02080020825fd9000fac80240801537001e64806608006c53dd87880d22bcc24001208103db000140801e080cb03000424804e1ed288000a080121f0cc8f48054,
  0x8022f7001ea0824408000df08000ef0cbc29002a0a86dcf00000c80247116cc003c07e8940098080174100cc74801604efd800020802f57067aa48004438ad4002a1b343800780853e57000168804a93f0f4008a3883f00082800514025a08187af0001288112080014b0159e480660804a570052088002083990700068c804e0800d2b015478803c292070003a01c2e40212080396b008d8880602665b803105346d8000208010c9071714802208011270016b080c2c01d8c00540817b4f000454803a2669700018080cd63000ba0803808001a503629080160804205014c4c800811623c000c13855c006c0e89cc009a08018d10def908006080040703a7dc8048080132d0069e480500822ccf0010fc808e01f5a800260b07f40232080004304a41881c208461f30000cc8096b30a78001401d270002441eda8006604ea3c0028071b8c001e,
  0x804aed00060c805608001f70753e08046084bd190000cc8084cc89040012080260b0b83c8803c08002f90e26b0802a01c0d400200801237004564802402e9540022080bfad003810801e0818b57000bac802003845c00780801b59006de4801c01af9400020a92763000008805a7a79a402160800b8938ccd882d60801ab9000b3c819805ab2400fc1876cc004e08020e70260c880ca163a7c00180809fb300186c800c02394c0192c6bd780008080080f109618801c08004191e14d08006080a7e300018c801208002cf06ace0809e283d54005a08001c937703080160803c6b00077480260802b1305561880460800dcd0e2b6c8012623da800246b844000120c64ec001e4ec4e000266f4dd40058d46ff4001e1f14a8000c080a283000e1080da080079f001dfc817451924400160802cad009f78804808824db000048802408003b304b690801808006a369b1c080b0,
  0x817e7f000c98801c080028d558fc0806c5d2bf8005c08505f7000050807608f9c4002c1063f400581d32ec00980a336c00780ba545b00000481ce20c68002400801093022600801e0cc1640022042780005a08046390491f4801e0803ebf000bd0803808006ad0038e08004388398003008005f3cd891880505ba39800063f57bc005208258070008e880c01e5ce8013e08091f9006234809802585c002e08039010065a0816e0801307005e14806808008bd02fe3c8006317db8009a08006fd4c9ca480140800577b113948046080279b02e5c0808cc0e94800648fbda0000208006554aa57480e47aeb34004c080048b9f9dd48026a3b4f0005a0bd97f9000004801e08006d901b740806c080016108001cf041ac900640800a850122a0827e08012d10310ac8004080035508005d10067ed00d808006ad0083c4812e08099f1000370805e0825363000a4483a819a24400500800cb34b995c80ac,
  0x80032b004ba0808a080a31f0072f4802e0804cf1004e30803608ae4c7000024802c0800f4f028624800c081d08f00012481a80801d9f0012cc84500804091009b1c8048587ff40092b76b50001e0804c3300132480180d4d4c003c0800313295154800402fd9c000c0ada84001e020df0005a081ab9f0000b4803e09938000ba54e1d4024608000710800151318f8100281929900012080207d13143c800c01e74400020803631000ad080700803b81003b708026087dfb100007c81c20802f270016c080061000071080008b0403b50016080018d03a728806e080055dd96354840e0288d001380800241054a608040080419301cfe08038d2ebf00004080006108008bf0320b900cc08008530070b080060800265d0880480429ffd80004808001672891d08060093e1000600802ce1007470802c081a0050002488010080503f0047888012bdd80c001e080274d051af8800602d5ac000e0800c5b003650802e328b3c000e,
  0xc7df4007808269410002dc80380801bd1002c0c815cb001040166080101f15234081560801c09009774806c60a0a4001208083cb0003a880500533a80054024bf000160801df507e63c80120803e81058c80801a0bd064006a2844d8001e97c314001e01b9000038083cc1d00023080de086d5c00520903f000324b2014001e08107f9004b7080fa0800089081f8482720835bdb000578806c08e7e00006087074006a0814aa9000f00800e165bbc001c0800655007e9c82720800301006d4881e408013ff06120080c80d6b10001c02aa080002082fe5500007480a20801d35000a10809617239c007e08020ef04df088016056ae400424d31a8000e01fdcc0028080006108000e90a0a95000608159b30004e0802a01d0c40072080103d1a575882421897fc002e08000c7080011b351649007a081c48d00062c803c22da44000c08012730a04b48012,
  0x3faa80042080055d1ebe84807e0800035cc05d8807c1fbff000e008f6797000010803c08002d708003130158c9002a082e7230005b480540aa1440004cd8dd4002a080c7310005a0806608009ef005e4480500800fd10b1fac800c10460c0042137608000406cd50003850bae000be0805413000ce48152092e4001800809b6f0007c084d408005273ebf18800604627c00581750bc002ac9211800142a39a000220808c0b0012e48032457fa8005208015290c3b0480a4036afc004208006490ad8188166dcf7dc005a08037750015788038023158000a0721a4001403bad4001008002a5080041b00dd05009608344470000f0801e04b99c002a08155c30000c0809c023dd800146dd960008e0800f5b1872fc804a08016eb000d108300082e1050001f08136513bac001401f72c00760805e9f003570804a08120d7002ccc805a6f61580022,
  0x80009704c33880c008066eb004a28838a43725c003c080907300039c804208001fd02abb884323fa59c001a1236a000460801ef7002a0c803608006cd11932880420836e5f000234801e080022d025728800e0800b4703139c80642ac4bc0038080bf3300059c805e0805ced0280688014105f50001e082c7b9000a04800a0ec3a0004259bcec003208036370358488018186458002a134c8c002a546520002a5c488400240db2cc007804888c004802a4e400f601c738002a08115930003d4809609bb18001e08002f93f86bc80128b6678004003e65800060808f3f000cb4803808024cb0ef84c80880a5dd4035008024af05740c833407bd8c01620800c9d10f020801a56f02400340800d2b09126c803218c220003408001f7058ab880020800c5b24217c8042083630001880800000729dd82400462dc4500014,
  0x4a1d000065e6fdc0076609b2803200393580046b5b564001e0804eaf0003f08002084ced9000154806608003d7168740809608004430159ec81de02d34800ea075c6c0044091cc4b000034808408001e7007e4c803a0801a930a4d008012b3903400202e5b14001c080055700d6ec80120800bf5065c40800c08174c5000168804a1f5f64003c0802443003c3480782033cc001008082090007bc80a808001c9013c5c81be1e63400006049cdc003c080026b08004d5005c6d009608002573bc3b085fa081d61d00008c800a080010f018c188018080006d02b0c8801a02191c00720902c0000a03ed8400120822b4d000eb88020080eb5b0017c8801c02c73000781097a00050080aae9000e00805a080062303da9c80843ea4b4005809fe1c002ab4c54000080800af10017f080120800f950010f4801c0561cc000c080055103591c804e04a220000c,
  0x80006106e1b480300807ef7006204803edbc2a800a85ea9d801180814c1d0024a8800601aa9c02b8080489700c924819a0a0e5800720225ac025e10ec38004c326e500018080010f101ac0806e085b2d300003480f608000bf0800277041169012c08186d10028a0803408cfe800960801f85000d44802a08a6ac900001880180a4a780038080254302982880120811cf5001b7c8060080860900147480520a6d10002a4e9804003e1c32400088080061102e590807a1e39d402386ae6cc0264023b4400b408000f10800119016fa5006008011c3004314803e0399e0002808000a701f95080260387ec000a0816d71000ed0800639ae3c000e3f83a800a2056554008208000c708004c702454101e038310000620801d4b00667c81ae037020001408007738daa7880160e4bc40002080555100302880a80454e80036274d5c0010a56edc000e,
  0x136228007c0800d1f700f5080560802beb0212e480180809fc10002ec80160808621001bd880680632780040c58db800ba0a3471500000c8038087ad610000bc806a2043600014080055d06a2e8801208046a90172e4802204adf0002408007c92987e8804208000ef080010701ac6500805292a4008e08009490069a88062080421900613c805208003770054c080cc86aaf8005a0801ac90013a4802c09987b100001c813679e99003b608a7f1500001c82e20800097080059901b8010216141b9c002e0a4bc800080815fa1000458801608003ad024f54808a08016db04ab38803c942450002a01f2fc003058c95c002407098c003c09c9fbd00000c8050d5ce5400043d46dc00020801b4f012e308012a4b78400fc772324003a0800d210f9900805c08001df039f0880700806f17004bd880620277f4000408008230035f4801232f0e8004e30366c002a08583eb0001f8802a,
  0x811fc9000204813e03391800121a9604003e080af090007e8801c6bd3c000363f67bc0026080314b00366880960801c810038b480120802f4b055118805413cb700022080230304f734800c23cd3c005c080f043000824816e08000e38356a0845008003a901a200802a595afc00a00800371004e9c807432c24c017208000710286e0803e08405e900034c8030080134900696480402171dc006e73b818001c0800eb12ea370803e080a897003bcc802801ae2c00420802c9f01e1e080860804c0f0120c4802808002a100c894808608004bd00bdb880b808034630032e8801e080959f001b3c801e080014b01daf0801a0e8da4002e08003c74c8c00805003a060001e2c508400820bfb2000a808000c1016d10802a0800fa13ba23483240812e390002648194a2017c01600222e4000e143870000c0802e5706f65881e0087054300011880907a4a480076081458b0012e48092,
  0x24a54021c0801f9d010d9c800aaac3a0002c07797800605aef38005408009f73a6360803a080299b00d404800208508a30000388006083f92f0005b480460803037002670800e0a6574002208d84c7000030803c08d79a7000018801808009c70478f8800c08012fd01173083cebb1f54009c081c583001b7c805a08210f100008881d2b60b5c009e984e480004376d40001e08007450172d4802a080092506627080720802abb0cde0c80920819e2f000748805a08003fb0546c4802e087bb800120219fc005c0802359000c94803408020b10a6cbc803238b090013c08008bf002088803224b08c002206183000f001afd000500416b000d208001cf02f41480a20801d63043f2880fa0800097080009d02eb55008a18ed60010a090ff40052039cd8008ca6a1d002323f4734015224bf08017e032d54001204e5e800a403f0a00046,
  0x80c6f100056482060800167014470c0165e2b94005c08005cb012ff48028076c740014100001d4ec25c804208131e30026f0801008029870473d0801234af64002a28e4c80030080250700a8188006081b00b0000cc808622ca600070177cc000300801ec70e1a2081201d5560004a080201d0061dc814a08056ff0015c881ea08034570004bc81620f6420012c06d4880014ae4120008e08000df81108c80a808128150017f4801409fc4c00061bb7400054045418002440b67000822f4a14002608014a1052c008016080b53f00266480800807eb9000fac800c243764007c08699490000cc800c085291b00003c811a202fc802d648f45c00020800af100665880a808016d9095d888048080074b883178803c080881b001450800c08004a9015ef8801e08011f5014f84807088d124000802377c0006c3aa20000c367108001e0804ce100588480f0,
  0x4daf4c004e0804031001508804e0804e9500885480221115880056044c3c0076227610003604cd1c000c0801bbf0405548038080da23000fdc803a08001f30800301017479022a0800f475a3cd481660800a615822588018080018d196818800608001cd03143480081900f4005e0e5bc0011ab916b400b0032744000a0800f315a00788446083292300010c804e082df000460b450400080801ea1028dfc804608002cfd26a688098187ad800240801f9700263080160801357006b1c80080811da10008a4800608047390026188012a6dd74001c0681b4000e113510004e080036d005c5c8028779f4c006081990c0002080030503a66083222f688c00d8080376101aeec8056d23640002808000c507c7708006080004306363c803608dce37000018805008073e5000218802228a0c400d40ba87402760800a97210980806c080064107301880cc035b70003a,
  0x208e400421030d800540804a0300ceb0802e05bb6c01040800c9502515c800a0a1fb8000e34d1640004081500b0000fc800c080026b076c14805a16933801347ac1800312a6a08c002208002d700f5e881ec0bcac00002ac6874001208001bb024bf880120c53e400060a7a68001c6279f000fc0804541001818803608090e9000594801a43f7f802f80808ee70002e880aa4aa2e4007868fcec0022077d60000c08000491b8c58801808324f50001088074081216d0014f0800a080009d10ff2c804e03a8c0005c41b298006608072c7001954815030fcbc02080b136c0054080bfe10052a480a209daa0000e0800617007604809a08003e501bcf0804808169490006c081089fdfb0007e0803d9d030d44804408018d100137c80480805f110198f4801808006b9059a448096575cc0026e61ed7401521612c0016e,
  0x839a250000f0807808005cb42e820803e48758c01fc08006fb22ca04802c0801a690ed94c802e08027c5001f6880180800067154e48805608005990c3794801c080991f00ab9c800c08079a3003084800c0800e9517100c803e08158410012688042077fec00e40f0cdc00c408008cb001bcc80c80801b050045a480821ed050004e08004d520991c801e0933edf000018802401e6f000180800c835655c080080800c250041f08064080097701f8d8832a0806785001a0480aa1bae4003fa0800ffb130494800e1a7f50006a15f9e40014080614b001abc802808002cf34a31c808c5b30ac003c202cc4003601b9c8002408006d900b2608114239d3800900802a73002f48802e22b00c00182929ec00748eeab4002808018df00c39c802408000e50627b480320800f53289588802a08e4d7300001c8028087084004808006b943d01c80120912cfd000030830808039bb0026008040094c800002,
  0x80029508003b3006b2900500800a6101e9c88046080590301dcc48090080055d2c11d480425b7658000e0d6814000601af00004c082f1d100025880d40801aad0016c0802a7a45ec0010dc9e0c02a20801a4d0014d880f6080bcff00026c808a052a7800f00810a03001988805208001fd09ae848096043d28003e01fde4000c23b3cc00302e97a40010081058500096c808408a50d300003c800820947c0018037aa400e20a6e1800363b4f54001e023610006c08275c50000788002041d64010e0c39f801c008000ad08000f105abb900305fda380078226278003621390c003c0360fc008448839402c00803f5f007334814e0801583000fc0825a0806a8700163480060805df10019008046085661b00003c801462d004003a0863cf10001f880200816abf000c58801c07b4e0001a084aa8b0000d4800a0800d1f8b49e8801a08000610800065035df5000a,
  0xd5eee800180809a4b0054b88016bad164008a081b9bb000138801e045e640006080080f02ffa080241700e8008008005030088d880ca01bef400a2080006502c40080da08a87b700008c80b2080085f001b78816e05ef2c004a080a5a7001aa8801e080f595001624858e6bed6000460a5ec400480817fa500101481340adbc400369d3e7000300800869010010801c0800a49430e188030062ec800189ac1b8000c08058df00cc908024207ee800020239bc00d217fb0000de0885a2d0000ec80d2080abd30003e080e408002b3047af88016080026b00bd8480302fdb64000c1d5d04001e09f04d50000188044867610001008004a90a9e9080740327b8005e0805b7902ee9c80a40812f9b0001c481720800955001c808240080351d00060080e029ee40004c08000a31368d88036081e41300072c8032088048003a08009e31e6dec80204f4aec0016,
  0x2934400240800ae50d3124801001dd6c0264c13b8401aaa84ed8045c0800a1306bd60810208007bb3edabc80442c70f4003cd3688c005e080010f18b52080260802203011374808401ea7c00182eb6f400220842a3f0003a8808490a6b00008080669700c10080300806dc101afe0802a08052930003c4801e0813b790005b0800c08008db14c518801008003a113a62880140800463ce6e90800434e0a8005608472030003ac80129c72f800460d65b4003208033c1007ad8800a08022090007ec80140f520400ae0feb700010082438f000ab080ce080023b1833ec830c083a9bb00064c80102154e405dc08002f935eb0c80360800199062508802c08001b7025ea0800a08c617b000024802a0801349002f58808432a7b00014084ef80030049048002a081d52700013c80161db2780012494d2400020816bdf000340803a08012df0027fc80324f7cf80048,
  0x41c8d4001e082e87f0000c080240a46b80018080050b005148818c0802f57011310800805c7a0003408002a1007728801408003b9145750802408010c1003188800a08003df008214806e080002b067b8880365e1bac003c080f4a3000344800a0800a97446d6080540800f4f02d2b8802a0800c41003d2c805c0802a830a0714802a080668b000fb880ae2380e4003c0820663000b1480061411d8005a08719e300007480281903ec0012270f90000cc5fe3800800800827003998804608001df080021d02c035005c080010d0201f4806008002a100bdec8774080041922244c800c04487c00820803eb9013830800c0804ac30100f880d2081c3730001bc8060083ed400180806e3b0017c48038080020b0796848018317abc0006080430f000b48802e080832d00cc3c803cd47b7c0074080228501d2f4807608050530004508024080162501069880060800133795cfc8032021ea800160e49840026080003b0785008012,
  0x68c040008ad27d4000a0800293056fd080381dafe0007808005650126d08364080062b005b9881140800125941640800c080025f0800283006b59000c5c4d5000209afff000a0080007f0270f080500808ce9011650802e08015c52dc15c803208017b30a3ed0801e0879345000104803608000b3355d98801e0801c3d001994805408000470608a4802a1a3a1000c6083562100014c8052080d96f0001e08120081cba90008a080480800139027510803608004d5167814806808d457300005c80420800d87615310804e1cc28c001c04be4c003e2140c0005a082ab6f000b3c808e0800d69150ff0803c0813507000fd880080806779022ca88042b11144005208163c90030c080140517e8001e080327b00b2ac80040801fff01b05480960801387039bb8800e8940bc0228080062b0147bc80402e5d5c04e20808fc90002c88004b834d001b0080038f00c990803c08002c500a398800c080017504f68080020805ea50021048040,
  0x6db68000a292734005a0e20500002077b7c0012080494500059880840256a001fc080db1d001ae8815608046e500276c803c051bac014a0506100284080061720ec188036085d5f900019480240801ee30502048024082ee5b0005e48036219980004245952c01a4069c34001c08001670a0aac8020301b2c0018080101f0095b4802e057f90010808022030769e0802c01b928001208148310002e48012c47900000a08137f50019bc806e065c30000c0800761b4e858803a0800a210dce54803e0b29a8001c08059db015330807e10383c001208000b308f790806c0800a3900421884322a1e54013e0301080116080013304a9d4823e08030710018f081080312c0001408001c98b8568804c0800551006a8080080b2190000c08000d303fb7880b40802903000cb0801802df40007205d154003040621c00460800d0f009ab0801e,
  0x73a4fc014a0801b4102851880b6080a6ab001bac804c3e097c008a04d520055454c41801140807a1b000a308022186024000808015cd004b8c801c082d365000c0c80ba0856fbf000090804208002dd08009050052bd00143df43c000408005e7004284800e074b00001651b274005c082cb6f000784800608026d50913f080a2287134001e0806d9301ad10800a080065513ef8481344a95dc0064080294700552c801e080dded0018308018290fa000127c2504005494f9ec00743a0cb4011808055c90112ec8608048e44012a348fa800de080524503651c804a01f558002a01a28400403a8c6c00060241f8003c080004903edf080540800805012f78805603046c00120800577191b48801e0a6b04000c08026dd01f5f480580ba20400320801697006dd08042081415b00208c80460aa10000cc0802d1f08c628801845d2480050,
  0x800bcb102d30804c08240e90000d882b808013910272b88134081317b000380805a08005cb00ce1481743bf98401861401b8001210e97c00420995e27000010801e08018b903a274801e7673a8007808760f900008880107e14b800320801df5033c5c8090113cb400ae0e2b68005e38f7540060080163302058c8002330388010c0817d71000e7080482a1020001808000e508005ab03153100f008542f500015080721b557400480801c2d00855c8044080c72d0021a4805eb2f60800b479a79002fadc845c01040815043001e2c81aac80d20039621d55c00160828ba7000bb8804409282c90000408018092650001690710400264eb5e80010057ca8001e080443b00f33c8020030df4003c5d13e4005408004b10041bc801208005e7099d48804208002dd141c64802e080a3a90005b8804e0801d9900324c80442bb4ac000a07eea0002a,
  0x8026dd02bd5880307aabe800504c2188003a09414a900002480ea09e2b0001408002811c44c8811a02cf2c04b0080109d00ca24803609285800180b222370000088006080621d00079c801008465070002ac8006080035903f84080120824acf000444807e0460e0003008003c70624c081a008006d3002200825c0802dc70428e88032080ae6100a97c801c0800779003a5c8020179b3c002e0b32500042080004908001bb0cfccd003c2293bc001826976c002a08000ad020df080d40832cc300077880f60bd6a400be73ae80000e6f13040060080f2bd000d7c80245a86e400ee0800af10826808150080127d0058e08296050b54001208044ad02245080049f1ff800200804b130021088088112c680018080003d0cce588042080003b08002a517eb0d000208024df000880805211858400b4080770500207c801843ee04007a0800293d7e1f0800a08017a500a71c800e0807a4b000d608018,
  0x9bbcc005230000036d02c0802ad22dfc001e4e5fd00012080ab8900045c804e08037070004b0800e0801e4d003f7c80060801b731683e8803c08114c5000230800cbf16380010080010d55bee88006080cac30002c480b40800e4b001b9c801e080909b003a08815e57412c000a0800b1b65c17880620c3af59000004807e58958800b408000e50b0030803614734402d003e8fc014a0800a85326ed08132087bdb500004c8322080003d6da718800c0819ab7000330801ab46a3c0004080569b0002f4803c080061f02a1448008080933d00134c80460800f591b15c0803c3d579800a8046e7800b008119e70005388184097410001211aabc004a0800b4766edf8801e0806943002554807c080037306ba54803e080014b026f9880041a682000680801871009a90812408001a508001af00e269008c0315b00252c02194019608183250001e08014083ab59000208802208012234284cc801408837b90000bc803a,
  0x800f5b0eb98c8012066948003001f33800bc0800c070440e0805208043eb00470480bc0816e070002cc802a4a335000e40633680016080011907254c800c089ba40008080416b0028dc805805df3c001e080014b12ded88098165698012a0820b69000594809c258abc001833ea8400140437e4001e05add800183ab3c800280834be50000a880e4081975f000c308104080069d372b488064080001724180083e6058ccc0096af8068008808059b1028878801208020650977dc8272059530000608003371e2d9480540800aed0103f480460802b5504b930800208003770056cc801c70aff400360804061003648800288169c00460d291800320801af300190480121d4cd00012080b46b0001f4802217f6b8003209f214008808005db00b8ec824e080008b080040908f27901da083932f0000ec820e08006650749288054080032b006300809c08207f50002588032,
  0x1e9644003083a5b4019608000f1080020918a159056a1e653401680800dfd17277c816e0800883001c98800c0a85d0001a0c589c00360805ddd001df08028034b00002a0800eed15e52c805608021c7017200802808083e70002d0802007ca90003c927ff800280f7818006008003470590b8800208dcee30000148012083b66f00004080241bee48001e080009703fa9480120e7898000630ceb4000c08001b123cf6c804808022870ff3c4801e08196f3000ab8801c690690006608001c100e64c806e081a915001348806c083235d0004108156069fec04c2062840019c086a180296067d84001c0800e2762238c80420800df31888e0801402e538002808104bd003288802008304ab0002f8801e0c99dc004008001e721f1bc80060803d2d04c0e080128dda7c002002d8fc001e0ba400003a08226df000954805a080ca7300547880068f49b40078,
  0x8004b1007a7c801a08c5597000068806408008e140fda080322e445c00a2080010f33b5a8800c08019ed01dda080240f3bf8005252cd1c000c0a9044002406279c0024080051b8f724c804208001c10778f88152632804000c5d184400040937d400680802653004f0c80221e0ab0011408001250f4518817c0854ae100007080362e3cb4001008048590051b4803c05e20c003e0801741227770815408034190016f88534083f3d90000c0801a88c1140004d57a4c000208006d9326a80801c76f0f800200b2bd45000008806a025b0c01020800a13036bd0800e0a7e6c004221a0f000520802a6d00459c800801af24002e6ae480000e0800f47003b8480160800527259c98800211c7ec0064030fe4005a50a0480074080894500ca1080ae070394008a05b9a00052089f64001a080457d0003f8803c342e30007e,
  0x8000890c3e60801608140f30001d4818c100b84000201f748004e51b6240034087e20b00012c800808008a532c07480406164c4000208022730318408022473544007e08000b365ca0080749793e800180c521800120b3314004602482800382883380028039228003808c480d000038812a0800a85027e4c8332080156b00ce90804e080115f00c5d482aac4d2e000844028b8025a6ed874002208005fb007920802a0804be50005dc801401facc00300800ae5001a4480160cf73800c64f475400142316d40006139d380018081e64d000428801808295910000e8802e0857c4d0000548002085012b000208800c0803e410013408070080048b0167a08018055710003c081970f001998803e08029bf091604800c78c99400b2080003b08002bd05d84101100800cb500266081660fdc8c016a3b3380005208cf4c042e08001f300e78080b2,
  0x26728030c0800a3100271081b0080014b08002770672b100580800653180240800808000c1080061f02a37100d608000890cfd5c8026296b480028a66968001808047e100712880260605b4003a01f068005408007e1131df080180800f5b05c0a0800e8d7204005a7eb6f0004207244c000461977c0006080003d3bd8888020080f7e7000488808a0d156400045092d4002a08002414598e880500804dd70003b8803610ac740082080041902d2e8802a08001850b778c805410f704006008004ff68f48483361f6f5003184c28a002c40800133080015d0103990002c5b52c000a01c5000006080273702376c80500837fdf000064802a09f8000102225254002a08002b30112b880480c6578000a0812d25001b24800e029458004206bd1c00060800551003b38801619a43c0020081a90300089c803c03f0dc007e02d5c8006c02926000c0,
  0x269600006292a0c005225b690005008063c1000e908028526500004e021ad40050080004f0800167034e05000a6ee47000020845a6300010c80ba024ad8000a0801faf0218dc8060096e87b00002480f6080098f00c468805c0800745360340801e0800b57002f24810c6f686400021ea958000a080c1e10010bc807408010c100d61c82d6080082300ac40800a02498404920807b3b0017888008023888000c170720009c31c2e8004801ef88001c0804a1d00186080444d6d9800280a1058005c13cdb0000c0800ed50043b880305a39580004cee0b0003808007db0c7e208004080109d0013c880061800017370014806608000df112500801e0800dbd001c7481142764d4003e65c0200040080014b023760803620706c000e080124700b85881540800c25001650803c98b998007a080227509b16480460802359001c38817c07c280018c,
  0x818b570000d08016080033500c6fc802a084450002a08063b30050f481344c1da401ba0751800116089fa40094178644008a08076730005b8807e08050830003248126082dc4d00009080243697080032081138900037c8088d4a59401a40810223005a3c80c608bbc0003225b724002a0800c07004e98802208257bd000234801a080201b14b8b0800408000951029d8803809f8a801920804a030007fc81c0080b1d3001be4808008c3440042bba93000f6080090701417c80ac1c6c4400ce080f06b0021d08174080085d005cf880d010438800860800a8100272c806a877248001a0c1625b0000048046535ab800380802ee70024b8801c08027ef007d40804806cb100098020b00002e05c40c00907cb4a4002a05f610003202ee340010080055100927c8062081c43900009880e20fc6b403b00c50161000004831008004c7342c0c8002,
  0xe6fa8005e262ee400a24ac8c800180806b0f000ee8800e08062d50265548066080009715bb40806c0832315000158801c080006108000c784cab10090080003b08991080c612018c001e1440a8001a5486240010083004900018c8060080276b00639c809808388ed00032c804c0800bb7001bb480200803c85000bcc80700b808c007e0800047202b908024080085f48df988284080095f00568083720801edd003d048076080017f01a730807808002a100c3c0805a96d974003e080ff5b000190800c04482800760571d4004408072d7001d3c800646f0a8008208001a535487c80568ca848003408019450c0d20805a080191b09a29c80020801d71019508804c084c73f0002d080860b8aa5100000481680804e8b001ea4804615262800120d41e400420805d6d023b8080de025a1c002c0811881003f4c800a080ae67003858804a044c4400c0080c71900224c801202876000160862e5100003c8062,
  0x7433d000f0c7b0f000fe080eb0100013c802408003df00c47c80120801b05041bd8807c08000350a4cd080f81d4ca0000a08077810005dc801225522800f603e99400ea0800b9b017aa8803c6a5ff0007a08068b1015914800c08611c3000074805a08006d90042b0800603e16400240801a930f7acc8064106c8c00300800aa915918c801e01e3a80060169c3800020800ed501bdb48036082cf35000068801e0800419039b3c82da0802a13001a2884b00805f65001188807408016db002f3080520d0374001a9d6d38007e47dff400220800b99001b4880500800269095488805e0800dfd05ea94803c080458f00bdfc80440eb21c002209910800300854f190002b8800608277c00360806c31000a808020088b06700004080f008019a901382080408515e0005a11f7e4001a05d6c80088d72a5800bc0b41300264266b7804561c1b640012,
  0x80181d00998080580800283017df0801403c268001c0804d8d007ad080cc288948005007ce580010081ee17000078800c0800eef10c50080308552a0001e080022d0aab2c804e06aa2800481dbfc80050025508003c1f3060001208651f7000094804076539c000665d450000e0801ecb02165c8006080abd700470880186f1898003c0b28a00016087aec015e08013af00609880ea0d27fc01aa109d90069608fe23f000014812c0800db7009614804e110ab0002208003b3004e9c804843d43c0008053fe40066080010f0c0c40800a080e917000a2c80060800b2905bc208026668ecc00040804f07014c3480120805c4d0014288014180000b1db000802a080785900052c800c08009490018d4802208000c701587080180806fd30004e0802408022730020b8803cbb0020002a01f464005003427401121e55980168080594b00391882f4,
  0x80e90b0006b4806008003ad00e58c80960800445018a50803c080a9a30003d880180238380002080076126641c807e18bbb801e0024ec8020808060f50007f880180800c2500f01885040539a00144502458000c54a8c0005a080004309cd5c80260800c0b23e1c080a808022310b10d08048080089f003be0801008001b106444080141f4188002208bf83f000024802a080035b080050b007c81003629ab0400204a3c2400ae080028d00c80880060800ceb696e3c8004aab4f4000e0b27a800780801d41000ab880180801279004b8880461734fc00f608016e100399080360805315000354801a7f5070005403dc18001e0803b8101e82c800c080006b16fc7c8036090778002414f8a0001805179000360812db7000214801e58c86800a203feec002e1cb2b800120800f5900ad04808608137c3000238802402515003ae025f1c01d445fd0400f6,
  0x8005e725507881640800709002870814460a168002e11b5e40012068f58001203878400080802d4902ede4803608016eb020e78801602d48c008004f7e4002893e2ec00149f86b4001c080003b069d5c811a065f2800b06691d800060802d07057a048028d2d11c0050616ba4012a0801d230166c88002084c90300004480b8080d2fb0002f48020080059f01895c810c90785400f208057af00075885e011551800123b0b740006267648002c849850001e15550c0016111e88000808008215b36d8800c4a9380000a08030c707da84807206f4680036080846100027c807e0800e270a5420800e080148d2eee0c802488b77c002e0832a53000060804e2b3c74000208015290f7ac0806c0800b29005be880168c10e400085afd4c00302acd1c007683b7a000021359d40036080058f2d3f10803a,
  0x80043f00e38883000800265066738808a1ff674003e0800e87001478802808000ad1c7898803608002870096e48042afc2d80014084931f00037080780801f7b028820800c08001993f2e7880480a5c980078080064d2b7d68800a122acc00322ec2b0004608034d3000e34802c081771100010c803608000ad080065302270101de8d88bc016a0802615000830807e41d16c007208030550009d0804819a60000460bcdb40146a6b418021008001b71d6ae880fc0800239006b30804608240f70001a48066083c1c1000138800c08045770223e0807213203c000608021c70007b080140814ebb00029880b20815fc5002d0c80ec2c015c00780802e07043214809a2eae08008c900410011408041150036e8801853afc8000a0800ffb0049448008080047f01a144800a01e3c000680285b001360e064c02de08011d13cbbb880dc7d87100098506fe000221fb6e40072,
  0x800b15336500803008000c1080026b10b1a1036c0800f0b1b3ff88088021198001e0a619ef00000c8042084b04d000078804a070cdc00406eb3bc00180801003097c1480840807d53002de483780800a31425e2c808a080011b058458800e0806f2f00077c802808024dd0019ec8014040a840004080146b00e28c802007e4b40030080028703f2448024132844001202780000940800a9f456348803e05dcd401ba081e26b000a088290802e3800ca94017c002a08005f30146a0809608002f5012f54806e080455300095880241e929000463154d4000e08034c900da68800608013810ede5480401ae16400420802983053e0880021c0a74001c08001cd0308f480027089f800a60801517170754802ab9197800480803c170130f8802620d08c000c080a2950043dc80ba081394f001b10826887fe400258867c300006306a74005a0c8cd00020094219b0000108064,
  0x82162f00010c803402f40c035c711aac005a08184e7000250801808009710628c0805e0800097080013905667d005a08041ab017a90801a0801297019f8480540819f7500016c807eb7f98801680a5b1bd00000880221f9d1c008c3d334c007856502400341164b4000608006fb6b26c88012094128700000c8042085d4870000c0805a080a76b0002dc803008f302900002480800802d430016e480900800af1001f4c8024046dd4008e02ebd8001e0800b6500429c80c802675c013e0800e4b0064a081b00835da3000100820401b1d8001608009e305dcb4800c08006cd00590480b40866fc70000fc8156daf9a0004e08084ef00c87c803805a7cc01260801777105f0880e40811401001b80817202970c00144ba744004802354c00340800aed0fd89c801e9501c0001e3e535c00cc08030df06fda480b608001df014000805408004cd04eb1881120803a67002f34800c07f134000e,
  0x800397915870800c79186800300800191080033b0252d90012080010d574584801a08004932c6200800a08001fd12d08c808a080074b0032b8819833e5c800d2080018d08003f501e74501fe5bdad80032080348108785c8034080b9990001d481688f0a540014083f6370000ec802407195c00ba08004bd240688804206adec0036080e807000e788018258128000a08004631243ec801409754c00180803191000e14801004d214003c0800f4d0079d483c008018d1031b8481e2032d20002a080080f10cb948024080098fac721c800c080526d0002e4805a436f48005e0a040400320256580058080c88d0001388002080521b00076480ae08177df0008388052081f6b50000b4803c080448f001d4c8050080020b2bcfb4810c726954017408000a307e8c4811a08000650ce988800208eee8900002c803c042ae400be08002e30191a0824e080d577005e1c809c026354001e0802c8100343080167939140050,
  0x80389901eba080200931d6700002080580404100042080325d0009e481be0800e354f8a90802808002d700e82083ce30d99401e41db59c02061d1410003008207bb0004308178080029300fba0800615f84c003c0802f8300120c80123f664800140804b4301d4b0800a0800665004554801415aba40022080283d0173d080020ca9b400245a83a40018354b24004208005513d0a90805881a020002a4d1174002601cf00002e08b858f00002480b002bb4c04500295c401da080044900467080102215b0001e080c95f006abc80440801ab1023cec8066080ce4d001940825213cce4000680aad00010402db00078080013d0ef880801802ef5000420802051035c6480180eccc400381d0a4c000c01f2dc004609b9280048084e8cf0001c8803647a09c0056082742d000b208054083191f00006880040800f2903a1d08030,
  0x3615c000c53b1c400060801a3506d308806602418c00b408001252e883480c608000b30660a88096080210d00d2b4836e01a290009a2557bc015c08009051d58e482300800a9f007a6c80a2080655f007a008016533c6400380800745032384801e08000df080022305d959000c080146f010d3080480800b3f006c808054080013901e87881000297a8001808000e3cf1c68805686f67400362b86b0007c86a5e8001e06a4ac0014305e640042cae290004003c1b0001209c2ac006c6f31ec003c0803d7b025584800208027b90006b8812408002dd0b01f0818c105c7803180557580140334e880030080f679002f48804003e568004e0802e9701368c806e0800c730023508054080382100be58805e080b93b00a47c800e0803841013450804e045ca4000c0800aa9001a6c80340800137041904804408001df9a51f4800c0a3ccc001e0801ecb058ca8801c,
  0x8000c503464880787f15e80046081a1a90016bc81201230fc002a08003b3036498800e0562f4007608005f30184b080020802359003c9481540268ec000808156a9001d2c8114080b11d003b2c8018083fb5f0000448064080055d00329481be1de658000650d644001c01ba2c00086f13640066a21d780046080026b24834c801a0823dcd0000e8802e0fa50c0036ce1bd0005a08072fd00ebbc80187bfeac00a80b25fc00b435bca400c008000b508002cf04bded01682da7dc04d008082df000434809018526c0034084df6f00021c806c5e2f6c000e0807a590003288042080642100640c80160821b8000c080c88f00732080501d1800000608072ef0021ec804c222b64004a3800c80190080008901af5880200824be10007a8808444a920002808060bb008af080983a4a20002409a94800180818d73001808801258e6940064,
  0x54ccc0020082a6af0002b4807606810000082c19d0000c3807e8006c022a0000be080030100672c80060800b9b0047288030095a9f30000188026080017b00e984801c080fe7b002124800c020a6c00020801147002b18802a08057470007fc8006080f5c90001b88036050354003a0801f8501db9880080800eb9004088804883f488008a08000f14e5e1c810c047064032a0800de51053a8808408008a532b77085a00806179009150802c080106900239880240801fbb009fb08004334f3800260816ec5000134800a080092323fec8802408167050001808002080344500337c8028080201b0092f4800e0aea90001c08064c901c3988002556e94000608012cd0029188040058ba80078080194524c0a880260803f6501afd480060800e9b270800800c0800409010108801209a7bc004610018800140a3790002e0d32b400502ad5a402bc0802a890a4f648096080044502f3d08074,
  0x8020690008c4801a68a9f801c6536b2c02a80800727005c84800c08314770008d4800c0830a7900032c805a06cfb8003408000a38cbf8083bc080025173e99880dc080290302d4b0804808002e306bc408030a5636000120801c2b000ad4805a080099b0413b880060807f190002c48060185fc400620e72f8007e08009ad2a043c800408023d50ec06480e00800f4d00b654803008014a10080d4823808333c50000fc802c26d944003c0800685063e9c807668e818000c0598b000300804dc900cf3080b40800337040308806208008e18e585c8082080025f27a500801a085b44d00014c80280a1604001858eeac0006c05c40004408001997c4ab880480642b805c807f54801d6080098f00bb848030080037700e4dc80460807e55000300804e0800871001dc4801879664400360804b49022548802a08001e72575748002080dc27000a90803411335800620e3efc0052032ca000ba,
  0x87378003205c8c401445ee5a40186029c00000c080010f05fc788082162e7c002408341650001a4800c6505740002024f8000a04305c000080fcf5000e26ffe04000c08005fb0c84248036080022d08002870067c900b00803b3900246880b41860a0018608013ed0bcdf484a48ede04002847c22c003c259d04000c5499e4003c2cdd8c00020a3dc2b0000108024c038780010081d1110000d880242bd040006c080b5df0085088060080006b060f7880180800ef900367880840809bb100b6d0809e0803bb900e87c80d803c634029408006f705289481087ed8a4001608148f30001e0801211d534002a08006fd3620b8802c08e70d70000108010570b70004e08054df000354802a0585c000480831451000150802601adec003a080003509d65080540800b8d0a9908802a13655400300f4aac008424a9740018,
  0x802e0d00ea68809a0810a7500014480f8089140f0000dc802808003a900adac8210ccbe5c010e04159802a22fedb40034082c3090008f48012430d58002601c19c0036085850002805e6e0005a0800035080004924a2b50008080bfb90004f4806608003a981e030805806b820013808019b500579080bc0800dab0035788048093f680006031024001e08004fd0071208066080439300538c82460f707800400801655019c3880360804d2700291c81040821445000b14801008001f3d8b5ec80920293f0007221554c0084080adff001504803a5618d0000c8e0878001212b82c00900817e250005ac8024100003524296481a602774001fc08016d91764a882acc0a89000500800c6d0019d0805222fbfc000608000e50131a0805c0803c8505b858802a0b854400100801ab9001554801208006df26079080680801d390fbf80806a0801d350234fc80060804337011fa08054,
  0x4115b8003208005ad06820480a80f533c00401d712c000608013810356e8800eb96dac001c0800cb956787c80120800151139080807a08013ff020044805814b97400c2080059500d50883480818c0700180883001b5dc80018080035b00965880a6082ef5b0005dc82e403b894005e9ad4780024032280002a92a9540024027ce400186f1854003e0802f4d000d28801c42ab00003c0803173004008800894fc28000a080108509ae0c8008085684004c27806400500c490c300000480f408062d50060fc800208000e500fb90837c06fa380038080121f0458788016d979ac001808064c700024c80140822f070003c480941cb06c004803209400422388180002048f5c007e1c2c68004c08004a3060ff0804440f568000a080018507794c80020286d0002e08019150ed42c803e2b7ee8018c0800623004d60821c,
  0x42e1fc0020080748d000884803c0be424001605c538000208013f3000c8c801e1fc2e8004221749c05ee08253c70003888234d7fce0010008142190007e080420867ea900017480500a9724000a080d6e10003d880360802c35000e1c8002022fd800180864a810000b8801c0809521000ed0808a08012413028d4803008e065900006c80b40800ec3228aa48020d18f1c005e080d2650015a88014039a1000906ba0500022080074b01ea5c80a20807d7500f978800808018c10c9ad8804e080112750062c800408065ad00a5cc8078080bb4b0007a4800608000478ac0788066080141b0012cc80b4081b3310005ac802a0806cf5002250814410177800b402c700076e082ad7900030c80f002da8c006e3d8ad800121db07c003608145210028b880062934dc001e025cf000280801525012540801405a7480018468038001e080632f014b4c800a080a463005d188030,
  0x80029502f2fc801e08000ef080035f01f581001015e52003480802665014df0816407e60800d20d2e74010e08007270022d881620809fb30062748022080004908000d3051841000e08155b9001db48076082ad57000078805c38fa8000580815c650000f0800e033794001c084522d0002ac8026080002908000950da9310028083dfaf0001e0825a086fc1d0000bc80100801d0900249c8014da3dd4001608004430228a88002080715d00c8ec804cb1cf8400660800757002490800205497c00100818b990000fc802c0369140160080034701871482de0af1c8008207b1bc002a080009d01a40083000800b6f277200803e090e09500001480540249f400945622e40024046cd4001a0870e650000688006080892d000cbc8058080299b0006e480387e1b74001208132b50014d8802808011a700eb38809c0e56e00036081526300219c80383c7f0c002432dd0c000608003ad065630800a03ef9400a8,
  0x800b9b287488804c08000e50171c0800e0800e35002d5c803c0801ff300c70480a2b44808003a08052ff01104c80aa3866600298b747d0026c0805e49008528810008023dd000888803e38188c000c080d1c3000124803a08009f700195080140924c8001608033eb00075c8008c4d0240018080153d00994480240473ec00d2375af0004808000650800755024381001208005b3003214803c080032b463dcc8004080044351762c804408005d1004bec80124552900046a0be64003220a44000ae08034e1000464807608000fb04ad488006080116300b1cc8060081dc5f00027c80aa0813c7500134880420801d35001acc812c082b2a9000b2c843004556400ba0803c11000eb8801408015111390008004368718003eba5ac40024aac4a400f408005c901d94c815e0cc530001c080006d08001af21fca900060803be100165c8014080009504be1480460800b15070848802a0e919c001e0800175289f388026,
  0x1a3e9c00429f0cc80036080aac90041bc80100802ce30128c480ba082f94b000078823a03c1a401ec3ed33c002a0800e9508cad880da08079ab000374803c022a3c000a0803a67021e888020080bc770068a8800a13dfdc000e0812d25000f988052080766300030c803e0815c8b002888802a079c94001208001c900f800804e081e7f700094c8036080009508000bf04f77900360a08a4008e0258f00392081e00b0008e4801823672c00480bd1dc00ae080080518ed108040737eb0000208081a70003348058080ff5b0002ac81860af170030e66888400041156140012080026b01729880020800d8100191c80120800305007480800c08013190c9908802ed15efc002a08001cd016d5881925b7de4002662b2e800d20805107001bf4806401d5140078276cb4002608006170226a08018146170001eb320ac003c438c34002208006d90787388050,
  0x80085902a0b8806a080055d00defc800608003c70289c880440800e275eece08030080002508001a57bc281006404891800b408010bb013a1081ca386e640036080524b0015d0801c0ecce8000e0808e730002a480940d13f40078080127d0019d480ba05f250006095db10015e0800515029bf4803a03f780050608053e900d1e48004042c6c001408022bd000994802e0800907121878800608006a100d6a4800e0923b050000408016a773e4002c30d42c00120800d4f4602888094080042708004bd003b11008049a410007008004cd014550806c138f480014049a500036080a9df00424480820800595004e608042082088d0005ac80181bd4f4004e32e6500066073a04002408c10c009c05ec740042080098f2b818080020804f25004994801c2fff9400020557c000760eefd4008a68d3c004080f2fd0000808005d118cfa08048080a63d0001908012,
  0x801af311fba4802a029358000808003df5226f8802a0cfd7c001c080038f063e64806c080012503f2dc803c08005e70099fc80121134a8009008000b301ea38807a0e37a400640842aab00015c822e08c11f500006081aa0659c40048061404014408149d5001d6481be0807bfd002378800c08006a34008a0801e080611b00059c8006036968002a0800f59076f34805a08c2d0000a080963100873c801201ba980056080268f00529c80880807a05016a94802008127b7001ed4813c1cb4ec010417f74401248a29c40086082536d0000f88006413ffc003a4d3aa8000608136e500018c80864782d000462cd1a400140802987037e7c804870c1b4014e080018505f07080440800313080033b00800905aa0801b4100aac48008057b5c00ac0803c4f01251c80120800cfb686208802001cb58000615a13c006a081893d000978802c09647000481d0060000c,
  0x823ab3000f6880040802753000a80801e2442cc00420d9140000608064f7004e9c803608001eb08f088803c0802e190045f0804a033a9c00c408017d50adb1481f412f26c004c1a442c00bc5f8954004e08026ad0006e0826a3b7d7c024a340f98019a080010f080025704e2fd0010111534001e094ea8002a133b9c002402042400064d4a80000e080788500020c803c04de3c0034137cac0020115b4c002408002f5030704801e080010d030dc0800489d19800240ceb50003e080040f003c8c8022081cd9b000090800e071f3c0034bbc77c0084048b1c0008080082302a97c810e080032b6ccf2880fa0800713036a7481ca36c2b0005401faa800163897fc00ce080a82900230080d602c52c01940800eb900318481da0813751000818807e08005ab07aa4c800402580c015e01fe080084069490003a,
  0x39df8002a08000c508003b301953d00500804d59007e0480484e06a400704480d4004a0801c8104b4f0800a0ab924009262ce580024035890002808016e1025da0813a1d92ac003c50e70c015c0829d8900034484684cfff4004e751c300028080c145000180801ed0babc0272bf8220008a080052f09ce448084566adc000a3bbc500056080644900332c80280802a650ac6d480080809e1700ac9c804008017a500105c80427e9060002a0800f53009204808a0801ce100ef2880d408012530018108028080060d019140800c02ac48003208f92c01140259ac005e0802ec30337e0803008000bf2fd00080aa074f54030c08340b500008c8130019e3c01642c491c0054080281f000784800a0800e2f6f477080060805a9d000384801e080289f0192a8803c080007f02eef080125f90ac007202ad38001eb823e400080800295179d64808a,
  0x8821c8006808128390035f88040080035f042048801a080017b00f304801e249778001008043c7034de8803c0353100026080204700bfbc8064070f5c004808534070000e4819406671c0066081b65f0004d882884dd8a800723c028c03a208030b90005c0811a080091d05ad948088080026549c974800c080f30b001b3c807a08010850012b08088080143b0010e0800c2f1a380024099180003870c610001e0800f95070d74800a73d040005008003d70d10208004080049d25a71880240808923007a7080060800c310023dc8054689bd4004a0801ad70017d88156089ecc002803f2640036080006d35e860804e2275bc01224489c003941235e800d4080009d50177080189f8840000a10d76c00300800f67001134801e3f387000120801693024c0c80480e90dc002408033b9005ae4806608002f5005028802c2029d00022080036d0078fc81c2,
  0x3f35a4007c13dab40030027abc00120f29b8002c01d1e001a210000e9094d34805008003290592c481000b1a8c00b6432bf0057a080280d032304814609e0881000010806015163000180801c55006f2080a00800a9700e0a08024086c86f0000a8801e080059310a244801e0aa6a000143001480046068ae4004e080029316e4b0809208039af007294802a080add5000a78800a08006cd00a104801208586000200d7320000a080059f0102fc801e44a1b000843a81c800d40800049094e20808a0817fd100172480b40807edf00263c853a080236300b1d081fe0800871009ed4804008023ef03047480aa08002810a786080a090b5e0001808000830b979080180717c00002080088300f59c803a0907f800440803ae50017c0801648a8840006080031300a8188024080127d07df4080540802ecd001698807a080164509bb548034080fef50001d480129306480018,
  0x811c5d00054080600805035000780803c080756b00d9f88170075fc8002e03e0ac015202f0c800240800b150e8a60802e029c4c002c080062b048bec8010089185b000054804a01e5a8001e080399100415c812418342c015608019a3000a08810a042ba400061de3880004116820005c080003508008dd0546c9001e08073bd000ba4800c0c026c00120e3cb000b22363dc02405747dc02660800aab0032c0827602535400483758d4000a02571001048518a800040eb260008606d9c4003403537c001208046c901f7288002080061700cd6480343f4e0c000c3cad1c003608158b100247880203036080034080d0e7000390803c1741f8007e080023b009324800e05d26000160801c810e5e3c806c082f5c003c32852400081f7df4002a036e0000420804db1033cbc805e0804f87002dc08026,
  0x7381a8000608033410319ac80400800a9f13d60480ec107bc401ec58625c002a0800ffb002f388024a254e0000415553800785b89a8000eb59fcc003c080011b00d724809a08002330e3e20803008029e90007808078080078d0020d0800e080274d03f16c80580800871002394802405c034004a0800fd10906588058080038f08006f1004d5902f06ca2f8006c080093500398082080c7bf0006c086d480006080181300de54806249314800600800b8d175418814210110c002003658c00247b0ea4015408022030c875480f207ee5000520c0b94001e08096d10050708006099bcd700000c8014abde4c00a008002590b439c8050081d37d00167c8106080277302373080d4080836900104880a8080285d00a25881bacaf20c014004816400162d7e4800140a4e10006a080013d0d3c5c811a0807969001578807a3249440082057e100078,
  0x363a8002a084d9210000e4801a080a18d0001d080e208042b500156c80360801f97064e008024050ef80008080044f98f4c88034080102100594080b40629280012080a5f700036c802011c22401f0080033d239a9c80660f163800020808d01010bd48046188b0801dc0816cc7001b808238080079d226e30813a14564c00fa01b9480050082fca70001d8806a095eb0100000c801a08019fd044000806a04bec4001e080002b05aa50800208133bd00025c800a080050b0043c8805a0800b2d06012c808c08024b500073c801e11b5b000a01f9470003809946f3000020801e119d3400de0809e6f0024b8808208002810800503008e4500fc0848ca90000cc80ce0802b13056a1080a008000e308000ef0108f100060800e57001a64805a06f390004e572f7c00d40edbcc02ec025f1402be0803f7d017e3880381651e8003008038d50664a8800c1e2e9000122e0f9c0054aec65c0066,
  0x2b46c00f0080df4b00187481080802dc7007c7c80583ff66c001407a6bc011e080d397000138801a080662900397c801210f2b0003a06372c0018083a5dd0001bc8054db1fbc0086080103f00180880ba131c5c00d80801a2f0444f483580e79b400540801f99015e94802608004c7007bd080280801039029e20801a98e444000a227778001412b8f0004608001a308002690157ed002c080219700e5cc801006287401081f95fc007a0bbfe80004080146b31746080b608005d116f7748136080e287000bb8800867ed880004080521f00ce10803c092588d000018809c315480006e26cb4c0112080037300c48082300800b290042a0826a082a15500008c802208001af008ce8804a08110830000ec801e0800af31281888078cbf2b80052080398b004704801808007790123b4801a4b85c0004eca6b64007843877c006408629690001748090080175d054a8c808a,
  0x808d0b001b6080b6081241b00062c808e080015b28db98808003fea8041e080337f01d88c81f80800fe90044048200080970f000d0c80660800b3f3412608064080405d0175c8802608004451151848028272964005c067a6c001c0814237001e3c800c08003e5013794802a08003a114c5e080380800851147c10801e0807d1d00dd2c80360af7931000008805e0802a1d01db74802a08001b74a46d8801858a9e8000808001f30376e8800606e6b4003c080d4f500262c8034b00f7c00021000611007628808a080cd3f000a3c80ea0d2c20016c4f82b8013801e528004808be33d00004880240802ce300510080140802fc309f2c8808402c4700172080024b46332c83200808eaf00922c80a211892800660766e4017a080014b0409a880064f5f34001608108df001770801801dac000240802f7d0144d8801208069490004148038b1a36c003a08003b9006d508060657ab000841ca2c8015e,
  0x8a41c0022080035508006d9006d69007e08016150512ac804a0800a6100e548805e080722f00086480d8080f60500186c80cc080cf61000234801808000970281ac801201b99000200803335010a3080ba04ea940010164afc000808048550008548012080199900264880120238b400c40a1d45900000c801e080026b52200080540800e5776ca8880a40800905553510802408014d5016e08801e0801b551ad9dc8036080057716a4a0802e080856d008cc4800204ccc00054d5be8800040a287000380803d33032b60805a1dfc2403fc0802669000fd483f0023df4000a081bae5000300801208003df029acc801408009d9005c44801e109c580028080012508001f30c9d3900087cc5f8008807ea08003806ddf80066080224f01df5c80100807bfd000f54801ed2d0b0001e0808d3700171c802c08025130015ec801015ce04001808007f700a92c805608002930195e0808804455000141de3e80004,
  0x8000590e28a8804e0ced9c003c0803701000564800e08ce58003a088a7510000cc807e090a28d0000188032080a76b00a324801608000e501ee888008703058000c1530b0001c08039ef0027a8803c080023901ab2080360800d8d023d3c800c358ecc004e1560c000060857f1f00009c80060800f4d00100880180a89d800c203f88c0010080025907086c806e5efec802b608039830004bc83841c92b400061b76f800b4b7045000566a17bc0012080730d0081408024080d4b1000f88805a64f78c009a080011508005b301ef31006608f3d1f0000248146080016715e5788144080202d04db90804e02f2ac00766cb7180036034f8c0012af6ed80008080009708000ad07587900a0039198004e080010f0127ec80021f5478006c4ea37000ae7f198c00663e798801847eb220007e08000fb0800139049165054c080551b001c8c802c080017b00f2a4800c,
  0x2377400048c6359000340811c0f000a6880320807f1300020c801c20c9ac0012080042700718880685b5d58002e9f537c005a0800ec302b8788002080080f0040c48028080009d08003cb0281f50032080065b059650807061fa7000c8080055d008180802a0800683004ea4800608000ef057da08046083e68100003c883c08d664300001c8142084005d000348800c85b48000200806317001240803c0846f930000588018080299b004f788028437fb8003e031d4400160263a0001a080031308003590207d500102fe85400180845c4006808011ab00172c80121cef5800220812ddf0005c4804a08001f303b750802e0801855018dec801a080016f0134c0801c056b38002c08003050160108070446a300054080336b010308800e545cbc0024080769f000b0c81aa3dac9002f44e3fb80108186538038a0210d40084080086905a1c4800608009550933708016038d9c00de,
  0x24ffb00058080006b099660800e08004a3300064801c08032990038c4801a060a7800ae08115e70010ac80420833305000268804808591dd0000c881740801a6b0010c0849c0838dc50000a880129aeda4007a0800373035ad080b2022d1c006808031f700ca4c803c3ce65400cc905ecc00a0a23a4400f60800655002a00813408020e301e728800c0802fd10005808004080428300b4a880182aaba80008088ccbd0000c88046080831b01647c80960800107040380800c93670800020800a392388c4801007199400500801ae316b05c803408000e9080023b02a5050024080a43b001a648084073a640072080169f00b3b88038080cd57005f7880660800959001cb48046270e4000240247c800560868ee500004c806480c7b40068204b5c00ca080843b0010e083e0080214f0324e0835e35ea3400ae1378c8002048adc8005a08050ed008df4801c08013490072e4803e01f5e00030,
  0x14e394003a267be800b40800d8d2012d080569c052400541ec7ac00420800dd3177538809c029e000048087b00d00017080de0806b95003d6480880800a1f016ddc800e08009059f4f8880180ab7ffb00000880180b127800b408012df001fc0807608010032acaec80180800125013104800e100f88000c0d859001180809581000b40813a080040f011bc481d401e3a4004e29c27800127da82c0084047d74004e080004908000ef07ec41000a3c5a54002c0e030c003001a324005ea94388007e08135610032dc8012027318000c01c200001825de500230080026b01ae90813c080001f0a4cb8808a046a4c028a608bd0005e02e3d400240802bcd0008dc8204081231f0014c480808d2bcc001008004fd01641c805c080c37f000974808e08002090260d0803c5ecde800427d4bc4005c080446f00d64c805e0815aa5002e208008,
  0x80009d02b9a881a4242480001608075eb00d0bc84c40805c770006ac80280800acf002f0480740801d4100352c804651b7a80018080a379002ec88078186be800120801387008214800e8f71e8006403db600012437c9400b003329c0072133d68004c080006b08002c5035b21000e03166c0088080377500f324805603c518001208002930d4e3480460bc9b8008a6888b4006e080042712ef0880660eb8ec00b2080045d005b68811c0817ed900010080a627c1bc00ea323be001f80801b6b00d0b08060111810004e08005db02435480060463080020080f5d1002968828c08046f9001a708240c1c65000140800a85734d28800c0235f0001c0800f47070db8801a17c35400060810bf50005c880460804be9000bf480086aca9c002ad7d098002a0800101d15f1c8030080040755418c8078040c5400120718c000240d9d080006,
  0x86bc110000f080aa081a66300170c806608346f30000b080788269c0000a0ebd1c00261081a000700286800048080007f080010d3432f1000e3ca0840028042ccc0024756864005005359c0082084b84500004880b4280710009e072ddc011e14a94800240802f6f07da30814618a84401922fb9c000240800f4d0024f8805a08026ef07958c801608004ff04fc68819a0806c19020594809a08004d50a46108060080003b42bdf08008369560009a0ca434006c0810ff700021c81d608011d14a841880dcdbcf90004e49038c00c26a0a3000520800313007d048026095d145000020801e080055100b63c80ba0800397080064d00673100040801d690e11c8801a080abaf009bfc8046998da80014087282700004080a008000711056008140080f4c3002680805e0ac103d00000c80ce08091d9000fe880160563c4007a08002c508006a30078e9006a080d55f0051fc805a08000830800209056e81005c,
  0x8018070034d480625fac58002a083b04b0002148046080041912a398809e0800fd127133480b2080975d0001f880389b795805440868b0001a08003e5a895d4801e0800829007d8080180808735001030803a08000ef04b384805408005a73084548042238a7000020da324001e128b70000a080061707d70c807e0844ae90000608060022b6000300800469009540800808043b502b390800a039c24013801ca1c0012080003d06c7c880120836d7900008480360920ff1000018801eb5aed400780fbc7c0092080210d0048988010037368004a024a9c00f699206800e20803d7b001a7c83868a2cc80006080280d001804807c080240b0042248002068ed000600446b00048080229f00ce20801008005d10060c080780800dd30016508018080111539d1a0807808004bd006990803e0802333016694801e1bda68002e0802d3b00182480500800dbd00562c816608085a900021081b0,
  0x800f470352d4801401e05c006cbaf61c00541f45c4004608028210258a88078413988002c107330001e4ffe6400d6058c9800260ad7640022080011900d578806e0286c40040ccd1f4000c0809af700560480300980ea5000024800c08090530032dc80d2093dc8000c0800e6b1065f080080800f590019a08004026e38000e080075102705c80e208001cd0e8f68803208106010003448036080492b043498800a28e57c0054080008b08004cd01a065005a5f6fe8003e27da74026808001194953cc82dc0a43c401c8160dc4005a7f05f000180814ddd0002408020080066503bc00801e09331c007c08064490032ac801a08035a10038a8804c0800445005a00802602708c007c080015b00b034802a08001371fa02880120800347007b3c80620802c93002a8080229d9c2c000ea8f9a0004202440c01620824db700024880180801df511b7f880be,
  0x800b2901bfe480500807a930009ec83f002d374027c08043a5027c1c801208172e50009588016080119b343eb480181000067a81734801e1662c00060080017b0097808074081095d0001188036020c8c00063a4120003a01f3d4002459295c0012080018d080035b03f9c1000687f42c001e192ee8001e08077e10012b4804275c79800781652e800148bd5a0005e08006790188dc810a08006a3013c10804622386c0018082271100036c80020807039009d3080344ae308002a10000e3103d04802c08056e7001eac85e85a52e400040800a7b6d8c54821208007bb015e80802208166990001d480061ece7000440800233080036d01668900520800cb93463bc8030080043f01a15480060800347029d78809608014d500aecc80180af56c0026085f3d5000050802808061c9002ee0802c08018c1002ac8802e5f139c005008009ad42c28c8082664ab80078087438004e064aac0018,
  0x1276b000140827ba7000ad8800a098dd0900000c817408000c501413c8312080090502c8f881082b684802880d05d801e2084d3350002b480065805e8002a08001fd00cfd4802804d0c4000208006470045d08018072aa000460802f7d00093c802a080003d050280800c0bc718008008067c1014758808a080062b037ffc801e08107530002188048980b4800de92b3f40024081393f000394822608000bf32425880b60809f3b006eb4803a08059f500b988805c08000b5080011b01586100540be19800120adc740034080955700e28c80242fda8c009e0b9d6802aa084e4310001a480ae08032e900c168832a08007eb0ef6948032090f8000220800c89024264802c042b54000c08003f5046a248022042258001e9ecfc4000e02b0d000100802e93008f10803e0928141000014800a080001da1dd80802a060bac001a02b76800fa0826bc700006c8020080036d0e225c8028,
  0x80010708001cd00ee7100220800a6701140c801a08051f7025f58801e08027c1000dfc802281358800141ed010012c081b01100032880d6080026b49f71c81220800649013ef8823408005d50f57e0800c0800e354dc9c88010080031317b308804831d7a8001e080f3d7004194800c0816325000774801e08007090044288024080315d000f0080020856591000134803a08013452e015880540800e4b01c2608114080122b1859e8810208007133dcfbc80de08012bf04aad882e80801bc5004b1880860a67cc00100912cc000e01b820007c9ff528006e244ffc0066080a6cf0001c08022b7a4dc02300807af5000314809608e811d000010806408003ad056ef8803808000fb0204f880240931700030225ad0002a080244300d96c801c0803e7702dd2c805a5549d00032323404001e081f9bd0013f08084080bce10001b8801608003a1165bf480240748bc00b608002b300c3c8805e9b856c002608009550018408028,
  0x80d21700036480700806971000ccc803047f904005a08005d10036f0803008198410000f0802602328400f00205b4000408039af007e24804e08002f966a440826c08005a70185d881c2087947b00006480460803509000e88804e0a3b6c000608023290007b080320803fdd0009f480720816c450027b88018080341b001d988492080bfad00589c805a0393e000065ad454003408001e7080029500bff500020800c6d001958801c0557d0001e08a6a2300003c80180808981000a2c80120800665bb18208006559464000e0838e8006a08311cf000114801a03ad50003608005e702267c802208b5c000063b57c4006086b1dc00c608003d7bf64788060080371b033a98819a0807e4100028482e608000ad788c28803c0b17b00048080035508003fb005ee1001a0639c400d80e7a2400e2080040905d04881b808016d9037168827008008a50036c88004029ee0001a05c90c00100816655000d5c806e,
  0x80cd8100024080081563b0000a0801d2106d974804e02c1000020080e7fb003640805a0270bc00280abb8e700000c806c080060d9029dc809608001b149edc881202b276800fe17d0d400660b0290006c08005e7018c5881e676cda400160809d310001e0801249a6640036063b70006603996c001209cd200014081809b0000f8801c1800005727800809e08001f702a1c480040803e810129b4802a080089f03f6a8802408003a104f920811a53afcc001a1f341801ea080006d0644dc802a066210000e04cb140006b5e988006c4820500034240a6800a80a4aa800981ae618009a0cfcfc00ba07cb0003b408044ad002b68811008008ad004c18807808023c5002d2880caa73cac002049b25c0024080063d0047a4802a3a1978005801eca802780a829800dc080370701f44080380802c590bc4708036,
  0x882f8d000060802a01be7c004869dfa4002608005cb060a90801c0800ab509cf78807a08008e13ba95c80661695580096030b4402880dada400d6584250001a082f62d00044c80700814b8700084c800c080007f054ec48012135fc00024064158002a0811d110007bc808008033c10189a480d208002771c50808006080219701d4dc801c04917c00bc08001190149ec82c4628444001608004cf2ba7f0803e08031ed0005fc804c0288e400ba080603700040880ce0801c1905b32480780858dfb00010481b608164fb0002f08022082b3c007e068a90008614ea8c00ac7a9cc400a8080035900602480d23c60a800920561140052080020b14c4908048b7aaa000320800b5d637274801e0c2200001e080dd530002d48016279eb800729fb55c003c04edbc0048112ac4004e0803fcd00f810814008005cf0066b081ce8f5e1c009a,
  0x8092750006f4800c080d95700028c801204d96800700803e5705b6c8803808013813bfff8800c0803b0300235080b808012b515f6c0800e04862c0018080be75000c4c82b21f9c700064080130d309b5880480bd318001a08062d50277cc8046080004908000ef191dd900c80e9188003c0800653005870801c080071f002b38803e08002e307e02c80162be2d000c05ce890002402794801082775d800080803325016b888016080004f02d96c801e080017502de40805008001255810e0809a0eb1c4011a1ed36800480804dcf00df68802a2c5c440024080028151d0ec80aa0800551007a0880521651ec00480801051000ef480300807d75002f0480063767580048080bd59000bb8803208009f70037dc8096080156b173ba8803a080e23d00107480060801d39000918802605c8cc004603b1600030080017b2b1c40800208002870a40e481de08003d1004b00809ec48e3c023472a30c011e,
  0x8003fb05d594805608002c5057988804808028670296a880160804f19000e348002bd8d58004002b2d8004a0ad63c001e2096980048a056e80004d3c9e0007a0800a3d03beac8012168338005a2342e4004608043a901ae68805608023b1008ce4811e0809ba70005a0818808018d7000e508046080078da0a274805a08000c50f2010800636ecac0002080020908005e7009881006c08010790168b8839c08009492341308142620b44001415e95c01c61f61b800c8100059304289880340801e0b013ec0803201f5f4003c08744c0064031344010e0800bb93b8f80804808009f500a350800c30000038dd548801e08009fd0e8bb480a808022f70b7c9c801e793b90004408001cd08001d3040629003080e778001e081689d0010ac8072bde968009608008bd1c0694804c08248d50000e4803c0806e2900896481b808000670daedc8402083e3210001488004080380500d47080180828ec5000a208026,
  0x8005c9033ce880fc0800de54538c083b408004a90fb1f880520f71c40006080018d0935b8808673f8740046080026904ec308078080134f012120807a6399d400b808000fb05edc4800c080025901467c8044558ddc0016541230000e08002dd080014802e080007102e7e880020462c40012348550009408ad0d7000018802a67eb34003c44bbb4006c0bf8a400480847dcb0000b480b40b36dc0002021218000c0800bfb012c70807808000a72706808010080047f0277e0805408215d100031880240804c01019d708036080056500ca14803c4c70940062080ddfb007c28803a039594003e084e65500006880a8080e951000848803c119810001c0b4978027c086f7c900012081bc061b180552058584002008002e3080035900725d002a08004c7029c50801c081a123000948803c08001b70088808014159cc8006042677800ae0818bf30000a480120800337080049d0095d90052,
  0x1b9cc004e073a10004a229eec00e45631dc00ca080654d005340804e3649bc0066027648005c0807ca30027a080284ede900012082e94300005480620fb5b80066096ebbd00002c801e020e60001c080390100f9d8808a023d24001816929c0006130ae8005a08005930428ac800c0806c83000dd483740807f4300e3cc82da4d6c100068080024b0f34a0804c08024dd089b688012080792b00597c803c080031309803480060814a47000120803e2eebcc001c0bbd0401dc08000e508001bb011b6d00fa0802a970b460080380804bcb000550801613350c0048280aac000e08001af008a588040137f5800bca373c0000c0a2f973000008804619fd1c00020a4c3ad000008806ad1301c00323869e0003a039624001a080002fa47fc8807e01b83c00340ae4ec003c01c284000c095e0c900000c804a7716d000fc,
  0x7f16c000222105dc0060080080f04b504802c02a34c0010081a107000444800608011a70ea4988078080064996a488804833fa0800980f198800640618c000420362f4009e042700005208000df1ddef4801862a6540006080429d0010e08054080103f114ee8801e080443f0047c4818e0881dbd0000208262334c2c00b60800f17041830803a08045110153fc800808a6ae900008c80360804705000d00812a0800cb5001a1c8282084068d0000a880b43c0840002c0c9208003c08ff9a700001080420800cb902d464800a08058a300f01880080382b801f262ee7c00460800aed00f528804a081b54001c0ad424002408013910e51f48048080003b07b444803205fff0000408017b308db2880261ab7cc01b603863002160802c93000af480be0965e8017608008cb0055c48048080008942be5480ee08004e1032010801808001df023ee0807a0aaefc0010,
  0x1d06001f25d908c005e080007f09ac80801202e914001808011f50052d48024080036d039b34802c0745340004080260500275480200800f4326a67480be44f1d802ba045764004062fd3c00420bd990001808e9b25000060800c08d926d000048807e08011630026ac831a08001b707916880043a7490000e089848f00007c8010080028708004a300a92d000e18d4c800165ed51400120830d970000d880020803ec90040ac80d6080206900904881923fc7bc01c20800dab0020d080120803f6500062480060871fab000060800e082f0e70001b48082080509f000a8080200829519000640805e0846b40026080bf6b000ef880301436d800543cd27000d0033c30018e0800dfd004b8c807c08013d91149cc80e0080398300578c800c54bf3c0018084509500046c807608022b70207a880240863e590000c080d408371f50007a8822873fbe80138080fa3f0000e880a80800c83009d888264,
  0x80490d004afc8012093388001c08000831e9d8080080c7090002e4cb75c00f60803f0d00c73880086831f8006008012fd008288804e0406cc00ac01f74c004405d62c006652225001c835e58002ca0b19d4029808014b704542c802a08149e9001e7880360801db70049a4800e0800b7b0021a0802a0800a4901192c80667162c000161f2cfc006e0812b8100036880121b3b8c002ebcc298002a5c03dc00260474b8000a02e79400b001ca8c0006080236b00066880301158b800405c8ab8002002fdb8009c0800b3f0058c080e802fd90001e080052f004a7c80200d2a0c004601f668032015daa802680800137044d1880309ae198001408001bb0120b080240a3bc8001c5f7e10001a34bfec000a35524801040455800072ca6d7400245ef1e4011a,
  0xca4ec003c080ae9d002644802a1e181001c0080010f0189f0805608020c3038c1480460800a8b003258804a33001c00a6080006d080020917b6f9001a1957e4006402466c0348080443b033fcc818808009fd1d834c80b2184728000e080136904cbd480240803ffd003aac808a08016091b27a080520800c3101fe3c802608014b10ebd30800607ce8c008208003d102b92080087ba9f0013208b49e500004c8028080b89300122480540800d1300144c800801cd5400404795a400780800a9f00171c80420801a4d000e10800c9315a8000c08a6c0003c5116f8003c08016d30026d0813a047b2400243cb45c0030080215f0037fc8024a4a7e400840817b0f000adc810c0802405000984852208034f1000be8800c023c10002408013ed1a29f880260801445006a6c80640ab8340096080a23100aea8807202cc4c0062131b40003c0eb348002a5cc974000c,
  0x8012b90377408002201ddc0042a013d8000c0816d330004a08010080009d08001fd0a2001007208006fb1096ec801e08020c501602080123800003aee12480200cb65cf00000480760800d876ace30815c080096b2d8268800204d51c0018367e7c00582eac7c01c2028bf00510a9e870000e01ab84000656a0280060b19458001e036044009c0804e9b005d348028080401b000a8c8018080092b00e604808c08f501700001c8010d933d4005c08041bd0020fc800601f9580060093658000668b30c006677a4a0007808063b3000470805a0815adf0000ac8154080205100231c80c06ca80c0024080011b080055d00e04d00800801a6b004e748046080121d004a40810a138f7c003014755400302564bc002a4a7208000602219c00040833ba70000fc808002c81c0018077f0c00361af138000a091ee9700002480660e72e80026,
  0x21574001008002e352e84c8072d566180008021e48000c080079f0058f0803c07b89800420c9bbc000c08dda4900002c8042080323500bf7880280801241004ea8800208006ad008264801608a97ff0000a8808c2230a0014808797410000f080145fa3e800040f86a0014607b1c4015612d3780142081808b001df48428085f9ff0000a4803c5a796c003c080f6370019c48024080bff30071a4800624b9900016082ef3d00039c8012080c56b000780800e2b8afc00760b17f8004216068c000601f878001a315254000408000e319f0448030081ed3100138c80b6080c4f1000260800a080061f0d827c818c08005170122dc821c0804ffd011f1c8002a57e2800520867ed100005480505bd054001e01eb0800ae0bc5d1900000481aa080493d00ab88811e0c132c01340c3ed4011a0802a8902233080a2080022300b54c80e808008e90498b4804e,
  0x80f4c3001af480660b0340006608000c101dbec806808002dd0415e4802a3fd63000dcb490d800120804e37000894816e840018000e93db940090080269b00133c808208002f96d6788803e17ff54002408027b9005e4c80520800463b58e108014080a9a3002068802aa5c34c00c601ab28005208070750098f4805608031c3000d488142080543b00045c82f408183f500153c804a02bc180010080059f08005a7004c3900140804e2b02f95080780855ed70002608022080283d06a704802023aa4c006408000b3080033b0255cd001a080001f08001af0c3821006c0800c41261688811201d91c02640800283045e94802c080654003608043af049678809631b70c001208008cb015ab8807008011f5001c3880920800f4d34d2f480060d76f80004470bb0000c080004708000c58cd9a9401278b7540048080011507344c80b6080443f00074881f00800c890cbe6883ae0808e7f002db4800c76bdd4006208002bd05f6e08072,
  0x815583000b148016080008308000ef01f4a1003e01c42c005208003e501b90080540809a1b00ac98803e5888740022ad7378007227177c0002661b10064e8c20ac0024a9a09c0064c93f2400320ddae00004080564d0059e880362b4ff4000c08002570ed7ec804a0800455ac4080800a168f0c001886817c0014200bf400040809c650003b4809c080035b006bc4800e080127d021e98807e0803cdf0007b4800a086d31b0000a880f008018ad001f38804208025bd027b04805a08002ab02c85080560963aed000014807032199c00120802519005820806608004a90064bc8012087e5e30000f08008029e60009a080085f2c6a5480240a4930d00000c8006230bf800a8080008b129948812e070da40022080062f149238803e1150e4020242adb803f2080665b01ae6c80103cf834001e0809ea100a398808c1559f0003412d7b8003c31db500012,
  0x8068450004b0804a0c0adf100000480d608570ef0001508072083244007a0a17385000008805a0c4524f000004804c389ab4004e0802e1f05643080140819c1f000b488232080b8750005dc809808c793100005c802a080123701dbc0804c18094800a4080868700d3a0806a08000ad080010103d82500cc233bd400c2dddb900024080076d00c308800a27f1bc003c080020b732f54800e2a43000052080f4850017348168080003b08000897f5f6d02960801499000b2080e2080fb930020dc81ee08007cd006c40804602049c005a0801d75002e80803202c804004c0968c4300000c80420804dd702280080aa08a005d00001c8012150688001636347400320b8928000606c46c002a08693850000988030080ad3f000a78805a0800af34807c4803a0800977013590805608050fb01e27480360800493c64118804c0800b656191a08018080003b7deef0808c78c8f8028671eb2400c80207bc0006080085d002b708012,
  0x54ab4008a080358103b90080342dfb880044080121d0035f080120804cf3031984805e138f90001808007bb002100808608dbdeb00001c80602bab8400ae2b81b8020810f48801e0233b0801d47957200002139604008e080024b018b408032089970700001c803008040a3005be48084083567100010c80061b2b78002244484c006c080230900a1ac82046f0b4c00d2c72c6000140359c800240810ff70052f080101617f0006e08001010a823c807209ddf8300001080240800043062188803403966000662d56c4010a25f9400054080181d0491a8809605e924001c01d604007408001f34686dc80c00806b0f00067c807806c3040120110e4c0160080035b08004c700bcad016a0dfe88017e1bafa400da08325c700008880ac08001c105dd80801e0800a3103945c802604f5b8005808001d3077358802c08002b307e0d08010,
  0xd477a400126ea4200054031f68001e0800ed1119574800c032994002c0804d5900529c8028080118d00336c80ec081be5d00014c81e60800649171da8823403c3b0030601a7bc000a080c18d0005d0800c0807e2f003e58808008098fb003568800a027fb4007e080e4c70031c880bc08063d9015c50804c0817fdd0004088006026ae400560800d2b0022608028059790001e09b67c0084082ae5d0005c480240833de5000144800c0803fcd058674800c66bae40012081e35900159080361b4fd4006208019cf001b4080100800aab07a0a0803ec17744004808cf43f000034808e080c8950011b880380467a8008e0801607000fe4820a0200b8004a080076d00b974847808001190112d4806201ab30014e0808b570017dc800616d2f8000802925800527685f400447b766c006402819400740800e5d000fd4804e317d20004608570730000fc8020,
  0x8000ef308cb8801810000132961a8802a2a3dbc00080802773006014800a080228700126080d20802b97015e1c80120805cf901ab0881100e23e800300800a6112c668807008005bf005c2880080808ebd006c98801e088c84004e08003710056b0802e35661c018208014d500163081d4080285b002e8880d6062754004208009f508ea88803c080489b007b60803c08002bd012dc8801408001f302254080100473a0004a0ba2355000004800a177eb8008608fa30f000034801c080d513001dc480f257f4300486080086900341c80160b1f78002a080090500ba0c803c03e22c00720803ee1052db8801a094cac001808004c10053e480184f76a4008467921c001e063eb0012c1b4ca8005e081b2db001cbc8024080095f0073d4809c084549100012c80500813bc10009ec807008082b5001ecc80660c45f000620596ec00f01161dc014812b04c000804fe2c0034,
  0x6456c016208000c703da5881ca080470f015f2c81f808128050006d4833c0829c2d00005c8028080543700399c801405b46c001c080007f080015103708d0108080153701284c8050080085f003c74801e0f2510001020fdf000360802cad0bbeb4803815539c00b40802b31007e2c8004080d9d300231c80c608ec6e3000018802408000e50181b0803c0e7c78000608008bf0108848042030a9800020800e590efa448024021a6c007c080047f0136d4806c0bb7c400a808004810098dc801408004b10059fc81c67b34f8007e16a2a4007a430a0801980801645000a1880a2a678cc0076180002530e6588150088f0990000488044080007f2669b0801c08003590303188020081f2b50000b8801c0803df303c3c08002019f940016080e33b002370800e0800eed000f3480060279c8011e0bd894000e161ad0013c505de801a406b2b0028423fdb8002e08409270000b48012,
  0x70cac400020800095991400807001d9a0009c08003b303b9e880305f2158001408052810012e0802a01ca0c0016080025112ff60801a08c1ad500005c800425c62c005008002a500a52c801cb23cd4000808002dd0258348034bcdb940026058cd80004080472f0093008080028a0000340800f53437208801e08007d3011694802a0800e2701ecd8802c05ed9000dc09e0b802ca094b59100000c84b8080a7d7008444802a08081af0018208010080017b2bc980800e0801d89001ec480300800ed1007abc803c1046a40018c97f4c002e080007f080017557c601000e04d67400d65148a8016a0801fb503c794800c1b19c400c40819be90002f4802a1bd050000c0800125036af880443d0810003008ee21300001080241609d8001e080c1db000874802e0285f00002080064d013fe4804648570000ce080094900610480a0039ce4001a09f56590000108022,
  0xc6fd94008408051a10002e4801c027cb4000608000fb067410801e0804b0b003f3c80248470ec00120419b8003219cfcc0024086d31900007c801e0803029000700809008008dd001e20803408026dd021d68808029b7c800a6551a84030010d8d403e60803145068ce0804e5736c400f00626b40006374368006008002dd5d3a18804890fb08000a080038f05646c808a19d160000e080288100066480100663b40054741a8c006208754fd000038801c080001732a780801e08083210007bc800808000bf073ccc800a0800cfb015de0806e03709c00180800053065ee48034080025100f45c806c4844f4000c080503f000b1c802c0800a610159948090518c5c002401aa44000a7d8008006e0800b930148c480cc080619d001eec846808287e100094c84c208135f5000620802e02c9c40006080041b01d088800808037490039688034080033dbd2f40801e,
  0x8000c708000f10168fd0042832f50004a777fac00ee02a8a000121db25400980235b40064080033b5beb7c80a8080078b021d148018080004708000717365b500320805b2b01fa20803008000df0b4c8080300811d8300022080040800cb50520988012080012508007f700c42d0026080097706c6c8804c68c070001a0800bcb046d8480585ea5bc001e080187f000d50806e56347c000c149434007608012711a499080a23f46d4008c6e56cc014e080017b018348802608008f9050f9c818c96f2b403d81ba90c036408003fb0071348002080af5d000338804603ce6400568587000010080006d080010f485521001408016e50011388004080210d008c10800226a82c001c0935ac007e0a00635000018801808121930001f8802008091f1001a6880180801ead001a088058074b38002a0939fc00a808146a500260480840816fff00077480ce0803983005d20803408321830002b880a20801565088e9c802c,
  0x8041f3000d58810015dc38004208011c30b6b4480123d4010002602f224003c08cee8b00006480760803637000420807e463e0c02520800115080016106d801000247fbe400e8080023b0800241040c1500020803c530304d8801c0fcbd0008a32f2bc002c0800edb0109e4806c08014d53078bc811e094ad0000c0d720800261bda9c000653030000ba084df6b0002e48052080018d0213d8801a5de4bc0592080c707000150801208484010003b4801a081800d0025e88048130628001e080a0f10045ec801608000652b4040801208aaf510000b4800ec42e00004c083ba6d0001688138081b5ef0000a880140b7310020e080ddfb000f6c8048ce6c4c003c042edc006e27bff0009421064800020803835000604803608001e700ec98801008e87800aa18a1b400c608007bb0f32a880720a1e6c00ca08011ab01704081e80933997000010837c080010d010d288012,
  0x23f82000080231d00054080160f01eb48803408010c10018c080680803b5300335083d60805d1700747c800e080044301e878831610000613bb584804e08080230002a08038080010d0a823080e208fe2c00420800f0d0018d88002080107b10a3d4800a08005f30bec5080200801d75013e10803c0800d81070208801c086f521000120801e07953c00268e84d8001c14b3200038080268f008710801208007cd0a2e24801c0e7cfc000e08033d3000f588042080c211001144812a081e559000120803208011d113814c8010a5dca4002c08004c70064ac804c0634bc00f6061bc000480818a4f000ab080a205c39400ce20edb0003408004b1009ac8809808043370049a8812008058bd01f3a880060800251015514804c080260b058bb480300f84cc007a280d0000226ea234002c020e8400c0152e040442860220009e0800a7b048a7c805208020c31057808018063870002c,
  0xadcc940008080154100cca4800608b0580018087f80b00015880423ab134001c1cf254016a0d8bc80202080ecc90001ec800ca6764c000e08194bd000220807e080333500058c80dc1bd1f400020826fd5000958801609c6fdf00000c802608011693760f0802ad98e44005427dedc002a11e5e0000c0236a800f00886b800160807b770010bc8068080166901535c800455f764003208002dd00584080300802ce102666081ea0267b401d617e3a002320800c6d00570c804e080094901e5a0800206eedc0070080a85f0034a4800e05eca0007814317000160800a7504176c800c080206300e67c806e432170001c11dac8002cc4cdc0006c0811381000c8880c408007c90022e0804adab654003c078f4c01b0080092504cdbc801c093c3af000024804203bd780188080024b080051b006a19000a0800209048a448012b81fd00048,
  0x80e7530063e481c22d763800060572ac00540a110b100000c8042221340002401d29803e60801b9d0f1a8c8028080374f000ef485120800a31014bb8808a23dfdc000408007f714493c80301839cc001201af88004208037df00077480140800c6100121c802e0800b03459b10802c080c1010014d8804208013eb00931c80280815e450009248008084ed210001948004dc18d4009608141ad00132080320284fc00c408035a10075cc800c0800df30c2de480660525f0002402335800180800e873d05d880244937d0000c0800be91c6d58801408005810140f0801e08001250800397057225009408005030143dc802a080141b0065b88072080976f0005ac80f808011830041748094080022d19eeac806c0800565003a2c8018167bec0020080c3670014548046080b0870002e881ca0801efd005a1c803c08d29cd000034802402294c0006022348006a3bfb14005401c04401f808001b703ed6c8264,
  0xb621c000a01be70005a081f55300008480f0086c2530000548266080065b005d508048057640002208016ed007854802008033c1002ecc803cabebf4000c01c934001c0d2fb4001208018f500d7708024080041900e028805a081cab70008048012080398b0006308014080033d0060c880100813c790005e8804a03f4dc010208303dd000050840844f8c000a808127bb00203081fe080021d0848b480480803bb901a2cc80ba095b7eb000010805e06a014000c0802db306dcbc806e080082905254080240800f43016fa8803408005270521d080061e4f44002a080008306ecd080de05da440044080a4ed00051480be080047f0116708012080293f000ccc801a2b72b80010080013d42d7b880360801795001f8c80b4138e4c003c0aaafc00122295d80038080163d14f678801610c5fc001e0822c75000690806e68f86c001c080085100309c801a080040f009cc8803a0802753000c3c803c,
  0x82f20700013080042f86c800260801237006734802808164e9000f3c80260809f6d0023e080425f497c00540d72840048af8e6c016c08000bf56da44824008000ad04a5748002bb97c8000a080aabf000264804808002dd2108c48006047658004a085fbdf000274803a0251d000080800fbb1f7c00804e1d54ec00960289580006080254b018aac8072022e2800e24338b401be0810123002af88238778f6800a2047d240014080010708002f90123050016026a0000060800449041a9c802c02084c01320814f5d0000e8802a0800a6702946480280800c1100837c80080816eaf0020148016100017b0192a8800e0804de101783c800608002870dd3b0804e0b8f867000004804c0802a1d0396cc80140804a4500e38c80300804783020fcc806009cd33500001c80841f6cc400ae0812f77000d30812c6920180114085253100023081ae08221450008ac8162080006708000c703cc9100380d28c0013e,
  0x804b1f0013f4800c08003a103431c8012080071f020600815a05e1f400060804a57004d4080627a699c067e27c280001ca4d01800060800d1f2aa95c8024365d84002c0312bc001808019c70992bc80587063a4003c080010f3296dc805008050b70003d4800a0202b0013e080017f00f59480fca9185c00181015ec000e08015bb005830804808000895d6ec0800a08000490a878c800e08096ef00ca908108080049d036700802e0acfaef00000c8074085bfeb000064804e2c4b2000f40809d9f0003d8800c155b20023a170b5c0384089464f00002480a808053ef00702c8002553150000675e3ec00120398e0001808008a5006250803004399000280800cf10173408062071d4c0078081140100031c80420a169410000088004032100000e0802e2501bf14803c08020ef000b0c811408001cd018b2480be0831b95000558815808010a31d9ee8800c08010914cf0008018,
  0x4af1002423eb70c00180cf31c0010d35a14005408004d50725dc8092080026505a83080100803feb010ad080300801727059e5080661aab64006c05f01c006e01ca50007e0f05fc00cc3995ec0076080caed0004b08014080013708005db016af9005e0809b8d00d044800608017e9001fe08086086eb4b0000f4801e0802405040f4880640800a61ab9f3082580801a210224a080920806e75002abc83220818af7001098829612e5fc001008d093300003c801e0b7390004420e328000a8ad08c002428859400789404340026096e5000b208d41e900003c80302c5a7c006808008238740e4804e08008db0069a0803c0800a9307ed8880940800f4708268080486b22900036bb0ac400860800649028658800a08e0eab0000548006043a88005008024fb008218801223a7340076080009534c038805a08971ff0000b4802c088a0cb0000a4801c08030c7034eb48014,
  0x800d0300480c80600800b99081aec8054080148d00291c80fe0800dc95a4658808e08000e90d9e54803c03591c00cc0802cdb01431c800806a774004201dcc8002a155e3c00c60800a49b8dc4880f4081c09f000210814604e5540216080cea5000128802e037944003c076224001e080245f00226880d2080300d000a7480c202a68004360806a6700a53c80a40643e40076080328d0011a0800c67fba80014080132d005ce08046aec72c002c080f4030003a4805e080013d08dc0080067feabc003803c4dc0028080006502d36c8068149f14005a082429b0001f0801e08089c300037480100908e350000248008d7e0e40088087d6d500014480900b60c400ce080252702f618808e08021e900245480d4080045d004ce481560801a230047d8809a0808d010008c48042081a9a1000210819a36c0c400a854c83c0046124740006c367338002c1bded001f0,
  0x104d94000cb6ffd400065c62f00004086309b00013880720802e9701bcfc8056080b729009418806054567800b8080004307972880964531a4010e075780033c0f9798007a11f324000452e294000e0459d0004e0809b2700952480300cc65c00540800745032a0480660803bd1012c8080540f00f8005e03cf0c002409a116d00000c8032133af0004802c1a0001204291c000a080002909a938805c08000a706e0f0803001d090004604407c00c80805d55003e248064684aec00240808bff000894808608001f7121e28800601cf0400ba0817455000488803c1109e0005aca876c01d8080bcf3005a0c82be08012c1019f808038080045d00e0b080540801d1b1cd4f88036080e7dd00014c80340800bcb00d8cc800c0850a7700018c8050033d7c012c01f63c003ab6e770017c0800df30029188036080161300f2b48028,
  0x8030fd000910805a0cfecc003408587830000cc80324f481000063f485c0028021c24001e0430c80006b6793c00129df27800020891a8300002c801c080112703c39c807e490050001408562f30000b8800a08005510142d4802a0927c00036080534b006a148006080010708002b30541c9044c080089f042d1082a60c43237000004800a080157f001a1080181ecea00038080337f0006b0800c01bf58005404fc300028080a1050008a080300315c0002408000c105830880020801997001e14813008008e9003ce4804e036c780096dd193c0066554400003603d92c007e08016ed02a798801e0879ab900002480561026100076080144d0010d4800e020cf80016080a7b90003248014c4dedc0004080319f0006fc8020426d6400a0c4b4a4000e47ec1000360e91bc02bc08000833231e481800850fb10001ec80089991840084,
  0x470dcc002c02ff9c000610113800240295700004080df3d005bc8801e08063430210e4800ea9e550005202a66c0006080002b080004fc7ce0100440809b1d000658804803da6800a8080139d06ab6880be080047f1b3bdc804a114448003408001b70425a0801e99af14039e080142f005668806c3ca4300252cffd7c029e0803f4101ca108096180e1c0002080151700fc40800408069290077b880240619b0001e01a0ac001a0e2900000a08084cd01253480080805441029b8480280254c40006080335f000d80800e11a61400340738fc0102065328001801b768000c23a330001e080ac45004404808c0800a6f5fc50c80ba08000c50679a880460814e8b00012c81ca0801169003178814e0800c1121a1ac813408003b9043d8c83240802a9d00442c800405421c0002086467b000050801c0ec988002008013af007fa8811a0bc7ec017a,
  0x801843145bf0806c0b69b8005c0839d510002e080c0044da003482805d001c208005b300c5ec801c6844ec000c08017b31566b480560e5f1000280807fed0120c0806c05f5f8003c5d2c10001808002591a7b40801e080425b00f18c80de0802287032ad880320acf6400ee080282100364880608d6588007a08008f90130248082b4f690008a05145c000609387000063f0e9400204cc0f40010bb323c0068083fb9900004c80be08002572d4a28808018cbf8008208004a3009024802008089b30015c4803c027ebc00a0080051100687c803802eb4c03e40b9609b00000480120df220047a0c4b7c00100804613000f54808a558bb8001e0203c40002d50128001c0806bbd0120008024083268003c78024000d2081ad770004a480660e9d900018080cb6500012080420f6a2c002a08526310000488006,
  0x4709400080805afb00040480160800e09006288802c255e60007c08027550b20688002081d393000914803c0802f57001b14804e0809f3b002690808a4fa9fc000a0800e8f494508805415b04000ba08044d700198c8026d60d00002e09993c000e255ec800840b2e80006c1af818011a11da3c00348304e4002a0825bdd00058881142a9f9001d60c47fc033c08002e70075dc80cc093554001c024e64006c080020b01ead48060a373f400140801d41187bec8004080114712ac748006080023b00bfe88008081cb73000268804c1132e0005007678000106d5a200072080877f01434c802a0cdde800962fcfc40086080a23100ab708120220450007843024000103a6fe00002216f74003a08067df000678802408000e5080030506af21004a07d40400040800a970071f480b477b0d400480800a21001b84804e,
  0x4aea40006093d5000120801aab00258c80840803d7900279c802a0801445023250806e0800bf5008b048010112a04000c08004d5006dec8012080151703af68802cab7b20000c07ed28001c085eddd000090801e080943f00204c806e080292300bde8800c080046323006081da0e429c0070bcef4400e00801ca503b7ac8058264564016802b0bc008a0ec29800a20800fbb006dd4830c093fbfb00000c82220c9ca8000e08009070331c4801228106800041c67100096cb699400320800047100006d033bc10006020bac003c080001d08003b31bdf65002a046328005a080747b00d54c801608002a52009888056d10bb400e80803e23025b3c807408005cf020adc8010510bf400c20804d810009808034080017f26e9688090080406d0411d8805607051c008405699c00a60800c11079a88826c08412c300056080be02519402a0080242900120c80020800d130054a08016,
  0x80031325f3ec809c0800a8b00bcac8122080029532c9e0801601bccc00840802ea500309c809c08016ed0b313c8012080775d000510802c08023950a280880102a06d8001a0aa6b40018034ffc000c08018c1000f8c8036bd7e10001c0429d8020a23ced4005a0cd7100126095dfc04a0080010f01dcfc801e082ad67000098801208002e301005480545f858c00be05b62000140802a5f00170880180801bd900ab38802a080006b10000b5043bad00b808000f103b37c80386205fc0016b14668000208002cf08004bd007985000408001cf08004cd00b85d005608035b7006d7082925963f40008c8d214000c0bf3079000004801e021358004c0800bb901d070800c080963b0055c8802a08000d304fbfc800c03d1c400603de6cc00141162b4000a0c3ff00620032b300060082e565000070802e03e01c005a7e9000008c0800b5d014398805832f058007e,
  0x9fc27c000e08017e10c84408046861ffc00420805071019a708048124620000208007bb9c3dac808208000f194b018805608121d900313c805e02115000dad7ede40016793170008a080020900b4b4800e08081b3013d60800408fc58001a08dd78500004480180800ad98280ec802a080004f2f1520810c074f28004201d0dc07da08006c50086d080260802d6100518c8028080143326cff480200800a974bd6848010083801b000474807a42b2a000600802c5702d8e0802e08002571366bc80a44a051c004208010bb0060c880240801297001130805a1a039c00340800b2d01fb248008080095f049ffc8022100003b86b800800808001fd1033f0806608056e70002cc80404950b4002a03e670000c2cdca8007a3c9214009090fddc00840803b1b00114481ea08008f9013c6882420825def00007c823a08046f900e45080102ba8b0006e0866d2700002c80820800647c54ff0805a,
  0x81718b000714800608027c1001dd0807a0825159000604805a08015412aaaf882bc08299990000f0825a08008dd4cb4fc804c0800a93ac89b48014be2fdc00880474e40018079494002a647b9800480800d3f0d2948834808000e902fad880ba1edd6400021e785000a279bcd4001008001070efacc80c05c98ec0002a54b580048080164500be1880100822b59000078800809596800666bcac401480ccd1401220804969005ee8838a080013927c7c480060ccf38006408001c9921300801808005811d8a1080080801b73024c40802e0801db300cb1c80b6080f29300011880640807f0021e083c8c0060081842700028c80103b5b6c00320201100150080287500d07080280807b55000b40805a27270c000808002ef126fac8022888d38005c08270c1000200803a08060df000e04800c6e1a140018080038b04c4f481509b138404e81c8d2401fc,
  0x854761000048801e0556d40032080152b31da88802208047990022d4804208009070180c0831a0800151011354801e0804cfd015cb080700804a4100b9108074080602300bc988064081a4c5000b4080e4080071391e8e8801408003b902d830800c08013ed001b588022032e2c00180c6864014694b56800fa08000ad080018d399445000e05ec88001808231cd000268803a08007e11cb18c80b408032b3000ec4808079b3ec002e05db40003808015b50016d0800c0801b6b008e2880600800ffd00ee18800408068170039f08014080222b029de8803a080009508fdcc86740800985003af4808e0802203015d5080260800dbd321764808a080113940d350812a895e2400200800c5f00b57c8052097d9e5000018806c880fe00044082a7a90007188048080009d021fe881262360fc00a016efb40038ca49b4007202a478000a01eb1c001802b5b4000603a428000808bd28f000058802a0bf084001c,
  0x806c5b00a2ec807e082051f0000c8808e5252f4001e080300d0103e080120802ccf01064480180800b9935823c80420800c9d18de188008080d7b1003e788010075e2800a407343000047b44e80024080024b00a800800c0802527032f2880200800cb50040e880341d3040000601b15c005a284880001e10000c7080b74800201a240000c0800eb10043b880f0065218000408001a500b4c080420b29a4005a0805245034938801836be98012843e11800b206ffe4031408010690b6954814284754800080cf05800ee0801b7301abec80aa0fac880154080008908001cd185df10006023c4c003c080061100d1ac803808009a92f24fc801c6b69dc004a0809401006fb0802aa53b0c005a0811aef000c68811e08005cb0f029480c208002950800665005f99004c08020ff1655d080262db12c00040806d310005ac80920f957801720740ac0248205dec002e,
  0x804577001ac4802408001df16ef548008086578b0000448036082ab8d00008080583772b0000e0801835013e64800a08a1200054566d18002c0800d8100fb6080160801a3f176ff480300802f4d0042e4803c08002a501fdf480ba0800ad9004ba8807808005ad00bc588074050b30002403f368005a0800151036524872408002dd2676e480ae02b9b0001411d00800240800851001b40800a45faa40002082e8950001b880180807939004838801c0705c0001e043d1c007402ee9400065ae35000120a73a4001c08010b1376dc4803e0f0cb8001c080023b074b808026080794b00a804802a14b360000c0801471006fc8801c08002bd05aa5080020877dd900002c807008012290d2624800801d83c002408069df00d66c80469fdc080038a995b8001c7c06e0001e3ab21c00600805da30013d4805008018d1000b0c855e0aa128007e08028df006844836c,
  0x80012548a23c806008d57a300003c8032080291100be78800a0808c890004ec805a023dc0001803fa50003c0806f8f0028f8800e0ae0440046080040708007d30048f1020c0803707028b5882ec7d28000062064cac008eceee6000c8080092501bad0828c0ffd38006208436db00017c80700804ac50228fc800c9d5c6c00080803d9d03b92c803a08001c93993d880320cdd5c00360801de100437880180caee8000a080025100be748032080fe270002c0805e181c5c000c0802acd001b2480381ab9cc004804082c000a080f679000408802a08026ef01af94814416d364003205f698002408016db09b3b08004032ec8000206acac046802494403841bb44c0084080006b065194805aaac7b0001c080080502566880ce08015d70a58a480be01cda000120801dd70b8b5480240282b40056080388f046648800a0800fd3009414801208006413a9a708066,
  0x82c2c00ec08004cf2f537c804e0801d1b0fa4908094080139f1a065880bc0376100268080055d33b280803006cae0001e080050904413c800c025e3c0024080210d068b8c804e06a48800180802b27001308806e3f99ec0006072130004808000b50800329017d4100280800e710312908032b2087c0078071ad40012083a6a900005880700d711800aa1a836c001203b0e0002808023270797d0800c01cae8003e08007d30215e4803408029c300492c8054088ee4001e03069001b21ca86403ea04a4f8036c0800fad00c9e0806408006070cbfe8804a13b8b4003a35c3100060080242903e4f080f208001cd282454805850889c0086093692d000010801c08003a105287880080eff18002e1db6d4001208000251567088020029cc8000a080016708001e7063cfd00360800e6b038aa8800c08000c1080024b16341100020800c6d003f148030080786d0039bc8040,
  0xc12fc00020366a0000c0406e80010080c0ef00463880a40800083021a60803a8d10bc00140806d3f00274c805e08007550f7b188026081df1b0006bc808e0800fef006420803005acc00002ac818400300810d810006d480e4080047f281e6480660804de102f9488028084b97d0000d88008081219f000f288046b07da40078080751f00cb34806e0800f6b19807080c008051c1005ef080d87e8c6005ec080241912dde880060800aed00738c802008070c700077c80d05295cc002a08010510ee0688002083689500009480460802abb002298804e1beed4000c08d67ed000024804e08001c908005fb012859016807066800080806a6901f97880224a3bbc006e080cf0b0002d880180514b8001e1d920c004601fa10000608071ef007e24806c28bb7c005a08000c137f4e8805c0a6160009c080a379005c08801608031db001f148014080040901266481542f97e400da03d978012a,
  0x803fcd05a2f4803c081b4510007a48068034d840028080098f06b124807a048e18000a0289ec0032d67ea0005801ecf00050080035b041d10807e080138b000e8c80fa0805f99000ba0818e0819fab002324830c08024f505566c8228511c04002e08038c9033cc0802c5f024800f0080544900b7f881e602524c002a0481d8000a080919d00c6b4800608082fd0002e8800e0b905ab000004801008017cb000ccc8020082c0bd000c1c80280818c6500021c806608016d90032708066080122b006ccc803c0526bc00061000025167a60804a08041cb018e5480be08005f30105f0802408011c5037ed88002080a7fb001634801c7b701400182d4eb4000608013c30424508048080006d08001330ac201001a27a48c000a2166d8002a0809e51001eb4803008110d700045c828e0800cbb06d39882064fc5f40130080f50b00612c83e6063c70003002a53000280800137011d0080480941700006,
  0x2e53b404200801b3b00096c808a40527000ba08013eb03fec480200bc50c002201c0f8004208001d301cb9c803e08014d5000f38806008000830ff78880068085740004a994ac000c082a26300029480260cffa00088080022d0e9c108026082f42900007c8030554ca4005408010910f7754809c052684017e05dbb800960801733058dc481a60415d00418d61ca00152080689f00049c801ec7394000223375b4009c08002830c9cfc80020800b9b175f4080064f42e400540800b8d00198480160803c17007b6080420de8dc00201b15640034120a44003c4ebfac00060800139330f908050087190004005f6d0002c01b518006a,
]

theorem S0 : RSFrame.seg 52999917000000 52999917998326 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410404014110504114400114104004514414414414114514004500514504510514514414514504504514510014514504515515115554515555514514554514554515545554554155555554555555554515545555555555555555554555555555555555555555515555555555115555155555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555545555555515555555555555555515555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999916991808 0x0 D0 7634 = true := by decide +kernel

theorem F : RSFrame.finOK 52999917000000 52999918000000 52999917998326 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410404014110504114400114104004514414414414114514004500514504510514514414514504504514510014514504515515115554515555514514554514554515545554554155555554555555554515545555555555555555554555555555555555555555515555555555115555155555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555545555555515555555555555555515555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999917 * 1000000 ≤ n → n < 52999918 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999917000000 52999916991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999917 <= b) (hhi : b < 52999918) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999917 52999918 RSData.cov b hb hlo hhi
