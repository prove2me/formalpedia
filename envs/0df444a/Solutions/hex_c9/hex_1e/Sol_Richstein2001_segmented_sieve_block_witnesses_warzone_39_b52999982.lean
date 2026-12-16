-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_39_b52999982
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:22:58.104483+00:00
-- url     : https://prove2.me/submissions/de2df0a0-0127-4521-94d0-c6472be0dc31

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999982. Every even n in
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
  0x800c5b00f93c802617c998006604c934015c242734014212e0a0002608007f70359a4803404569c00380820af1000ba4801c19f47c00b6043b9800342f5230002a08001af4a3154801a0888d3f000118802808002ef4793e8806e080009d08003b901cc65008e04e3600038127430000623011400a6080be21000f7881625a446400060fe7180036080045571940c80540803023005c7c802402e32c007e080002905d7508078080201d00078082a211191401d4084622500004480be08001fd030468801e0800a7500423c8056080028d35035080220421740030080002f08004ff112bb5000209db94300000880480db4b800060917440030080085f1dc80c80240b5ea400060807fc9002be8801c080807700210080420800161211e6c80540801c4f03dfec804846323c00320800071022e20801c8b37b800200800ed5001298805e28db44001e210990163c,
  0x529ec006e48a54003d07923600150080001711d000801e44cc9400129c972000980800a970be73080840800d690af71880a808001850200a8803c080bf7b001360807203d8040058024e9400440b926c001e0800ceb01632880720804e3702005c8006080325d00048880160801085002b2c800c098a49900000c8018080febd0024b4809801e6a40018080667d0009d4805408016750740b480ae10c18000940a2738005401ed5003c00a44f0002c08016130062f8804216301c002e0800b51013c68823c05eb80002e084d59100008482e80802b4b0b2344802464685400420e3c58001408005d14a40e08018d2a8b0001ea9d66c000608064270015888004080074b004260804a0800a3d0056bc800a0749580008080166f00c2d8802236e8740008080cc4100352c8024245714002403d08405440859677000204803c08031c30010148048,
  0x800617610ad88348acce5800420830f0d00071c81c20800665026b60803408406e50001c880244a63d0005408028210049c8800608016db006a148056080045d03815081863239ec001204fea000107dacc000840780780020080251900ffb8803a08005ab04059c805008035d5015ff48028080699700aadc8002b5ff3000ee0800c6d0017ac8062081b005001330844201fd1c012c08045ef00072c8048095fc4012e432c08006008001af07ba58802e080031d08006650097ed006e08013d9004bd081721692cc00360800da300fa20800c761628008c12ceb0000c2d84b8000612e99c00426094a80036080025907afec80240806e75001dbc8012047a70001cb9bab8003e080038f3c9a04809408060530013ec801e080a2b3000528802a0e433c00800800097202eac800c1b83ec009c08028750135dc802a080016f080026501a86100040802b8d002748811408003b9079d10826a,
  0x8003fd03f9c0804201e564014a080018503c16881b82306180138081406f0004b8823202184c008608023b10010288132080c0d3000644802801e0fc003808001a308002f5015d250004a5ef7c001a52f64800160814dbf00156c802408002ab05c06480a2080b885001a408018124a100006080001140338c804855bb7c00140806b9300082c804e0800199014410808a088eab900002c80181caf7401aa08052090117e880ca0983dc001e08004270b8a8880f008035dd01add883de91a85c01446025ec00680c4377900000480a00802755019fd480380813c2500100c802208078fb00402080360800dc7001a948026058598001897a6180028026898012603c0e40050080028d923e4c80360800359507e30801e0800d0301066480600800c110fb2f4804009e874014c07a36c00048085fc002004e73c00580801fd3032394803cb28f84008608f94e70000408084,
  0x829a8900042c8042034e90007a0d4fd401720801efd12d30881fa021a240214080016f33d614814c1dd2440034223e3c00080802f2700296c804801b68c0046081c70b000810800608000d303aaac806853464c00cc0806a3d0078c48016056c7000500354d0004e21858400ac08016e5006414800c081138100125480020428000028080f25f0045f080540aba38001a080766300038c806c7478e40102091902d0000288372080035f0849bc82d008016eb29176c80a608010c101f6c8807801ef48000e02ef6c007008001c106cbac800602a2100018080187d000c0080a8b708d00012081b953001464800c0801a4d03369c806202f7100072110bb4009408021850250a480b63ccad800185bacc800d2100002b17342c8040080cb9f001d3480800800463019a8c801c08010790152c4804808000b317631c8036080017b4c39b0801a080c659000fdc805e,
  0x80026513ccc4800a081097f0013508032080064701b41c801808cf4e700001c80721000053080006503870900127fe6bc00a0080034702e89c801433868c0048085cb810001b4802808020b107b894801e0801a11007b30806e29ad84001c04c4dc001e0bf7c0009e08acc85000094801e0239c8004c08035bf0015f0801e0801091092e2c80140802a5f002fec80060809fb3001540801e0800a3d4e0b9c801801cc9c0108d68cf40124080003b040d1c82600800493d1e20483544ddb5400040802bf306177c800603930000a80387f0000c080e1350064c880120803a670005948018085469d0002ac804e08008db01d628819808033cb0004c880c0094db80050121b28002a08103cd005d9480060804f07000748805408011e7005ad08052034524010435053c00c60c6f8800280757680038190c4800f62211bc020208001370201d8802c712db00052106c44003c,
  0x80562f00638c804c7a6c1c001e081fe8b0000a8803c080001f0884408026080b26d00021480485d733c0060080015d00b504807c08001cd2ca69c801408030790068a48054099d1c000608f1e790000108078664ee00072080127d0027a481380bc5840784080e1ad00020480269b4118005208005cb5251bc804e100003d7d4d9880080801763038f68802897b558002a06e6c40050022bec0024056744006608018d10442f0803008016e5004a308004533148002a080006706b9ac801e36d1b800240fe97000540804553011718802408001a5028e60800830aaf0001e08000e9016244800c30d25c003c57bb4c008a0838b43000770801e02662c00e808008bd466c5c8078080033b02bdf4800c0c87cc0012082392700016880780802735023e3881ec08bf50045c0801db306e68881440385b0000604f3ec002008059e9005d34806608094b5008c38802a,
  0x223b3c00660800175303ac880d80815ed10002588026081d3690001fc800a0861393000048802c65d26000480800e2129111080121e56840006081e6910015a080b8126db001b008008cb019b30804e080062f003654806c08000bf080017b2100fd035c080044f01016c82080284c400f0080019106cf848116038b28000605b36c003012ae64003033fc5c003408002c505ef8c8002080249b000a90802e11c5ec003e31aaf801d2116d24003208001b700bd5080468d7f74002008001f301aa04804812365c000c0800595007834804201f10800220255cc0036222b28003608006ad02f61c80d20800d79117018878603782400144c8cbc004c650a240006080008308000897283a100184863f0001416be980004080d27f0069c0803c08006790055988024080232f000a80801808001eb049b308006080025100960c808c1506dc00180813c3900253c8078,
  0x1a5b000b608019cf23911480f045507401fe08016bd0782a880e408006a10437e0808208098e30002f480d202c02800ae081ba2500015c80240b8d6400660805b3d00e53880de4dafcc005c93f9d4001c547074004208000e3124d888066825ce40030082c14000e02b150006c080059f014bb8800408020e3145dd08012829584001208009ef9295c8801208016390265448060080460900183c80800d462c003a080019900ad70804808007d35514c080b41321c8007a019f54006a0800233b4cf30802a08004550086ac8032080be15000f88801e083d6d90005a480e802c37c0014350eac01c831ed7c01ec0807e290061dc805a42734800a62401d4001e080e03500030082d29958f401980806e9f0011d480220800fe9001c08801208001d308002810690b50012024960005a080031d0424a4803c145fd40006080279b0f6eb8801208005810428ac8078,
  0x81f4c9000098807c08107ab000150815c022b7802661276ac0004087b34001a18c0b000ae039a54005e0800f0701f368816e08003b90048fc8266034f700048080008909782080120807589000274801208002a10185d880220808eff000b64804208004450130b0804e08006c50097bc823a08003f14993808048080017b08001b7013bf10008080084100a76080164b8dcc0086080006d05e058800a1272240074089cf3d00008c808a382df8000611ff0c000a0641e800260c4f0c0012321ec8001e0f05b400340802e190230f485fc6e1f1c00f00b619400cc08063d900040c80660bd08800400802ec30b13d88038080006d080049d02d2a940284a5d58001e08009070150cc801278ba4801621d411400600800b295ae2d48014080c6a900084480160810d35004290805c080189d0009c8804c11dc60000e0b3fe4003408003e50c78fc801e080f9610015608018,
  0x92f84b00001c8010082a3ef00030c802c063bd4001005e4ac00260d3de00070080001f08002815cd001000209fd3c006408064f70149ac804412f28c0118080049d0db98480aa083c24d0004d88054d7c48001c808000e908002570194b1018442e2c800c008e0f800c00826b9d0001c8818c0800df30010b0801408073e50092088078080cf4d000958800c20c560001e3ee39c0004080058100cdec801e080087101dfa080082294f0002803edc0006e1432f400e212f7e00284027d8800940bb17000020812b870020ec80280817e2500018c80981ba74400c607f1e0022e08007270028dc807808027ef00869c816c080a1c3000714802c6b5964000c027f74008e080015d4d6310803c02218800120c0abc001808018e50687e48032080010f01b500804e0810d2d00046c8100080dd5300237c802a08009eb00447080440dbbf8009a080003d1715348056,
  0xf439c0022080028103bdd8804803f9a800800aed28004608001e702dc0c8006080084119c23080780261000054080017500e5088018a8b5f8001208647870001a48260097d1400ca952590010e09719400ea080ce8f000cc0818203dbbc00de080039744f5008078364db0002e080c98900750c800e71426801d8c83f8800440800101014560807e0375ec000401ab8c003c0805491004d7c809619a0880020028798007e01e1f4003a296e9800ec442df001a2080016703987c80f2751c18002408001f7013240812443a4a80084081eabb000f908014c51488004c080078d01f7708108195660005608004450cf38c80cc4dbb34025608087f7000990800c0800ef901e2288008080a65d00e008803a080fc43000834809608089fb00025880c8080127d03914881420798cc001a080446f001820816008000710668a0800e,
  0x80157d022d908070080005928e150803c0803bc300412880d427a0900214034cc801bc1a271000c8082126b0008008016080eccf00012c84287e661c007c0849a51000204804a081aa530006c8800a0802f29001c14801e1a43d8001a17fbdc007e0804a0300144880060811aaf000a3c804606efa0008c08001a508001df0c7949000c0ae350003c22d438001c56d60000840800dcd0019388014c27c500024080115f008d98805e08001330800277065485009608001f7057660801e087210d0000cc80c66c41e8006e080096b108a4c8474080051703cb2c82fa0800577134860800a08002a11047fc801e020e500030070e9000144726d80046030264003c08026ef057e7c8002080015d18e540800c2d4258001283c97402100800b65008a34801803bb2400120800bb9016370800a52b294000608001fd08005150092d1001816e84000a804e5700030080062f00cc90801a,
  0x5a970000626d0bc00540a5efc000a08017b30daaa880180801afb004608800c08015f70124e08018081969700009080cc080009702b5a880140802881076c9080124e4e2c0040039e94002408001af08001b101a7fd003e080e5a30006f880885cbd28001a08010f1018afc806a035070008a0800119025e8481280808e1f000404843e08005ab017a70844a0801e2b002aec80040802c2f017244803e080279d0015f880280801ea1000f18801e03f54c0054080079d0077f4801a0800761007d90800408005cf002c58807e08055b702d954801a09c608000a080158311574c806212d340003604639400160803d0d000fa8801408003ad01d200803a112d64003e0bce10000a080024b027c3c801e0804a5d00204080240802aeb000618800208003296c4c648016974298005401a0a00006080169f0044f4803008002f90127ec800620af18003c080c3ef001b9080ba0801c4f00cf548072051d680014,
  0x800bfb004314806c080007f0cc44480243f6dd400060802fdd001398801e129c840060089163f00003c80780800e9b001e3c802023d2fc004208027730d2ae8807808019cf002128804016c3980006060174002a06d7b80108080289700d4e882580800409189768830002ca180212080025f0067c4803c19d9140012080051123f758805a0806ebd0008fc8090037bbc010003e9f400362411280008080211301721880649651c00008080512500faf08054080539f004dd8802208000ad0712d48020080049d00328c801c199eb400180800a6f00336c806608212ab00045080360800b5700231c800227f560002a0502c40028080017502bddc801e0841800074216c580042082842f000074805e08011390e3f8880668b554c00aa41bf18012c08021b30006e0810c082461d000468835c080b82b001390844e0456b4000e080026928d2588012029f9c0042,
  0xc9b940026413dc800523fe454003c0800d8d06c87c80320804de100f11884a820f44800aa0802149001a5c8028086962b00009c80620651d0001e05ba2c00120800e2f0e88b0803409fc18000c08001390777f08020141d90004608000b5679d7c8012080172300f06080120803ae1001a7c80300800dd32a6e7c800e0a97c0001008003ad06c3608006080019903459c8042085d2bf0002d080900803c2904df10802ca027480390d8bcd8002208f943d000024800e08000650464a880040800af3034110801408ef2800d018e778000e08003f5003c7c804c092c34006c0280bc03a45b0cfc021c398744001e0811ae5000500800451bbc800300da058000c080006b0800125127f81001a08030910164548036080384106baa0804c1b3e88002c081230d000250801c78b7a80014080201b0a83508010085a3ad0002108048080011570a3a08068080010f6235308046,
  0x801f510abf30803867ce80004e080089f03a2ac80a612d12802ee03c53400504c00b40010081fbd30001ec80920b8da8005805b57800600802d71063dc8804e2263a4003208004eb140d6880306c8068000c038470003a22bbf4000e0800095080023b0855a100040800649002928802c082569f000800801c0800371005d4880b6082e3270000ec806689bbd0006a5712b4009e080195b01f480806608016af001ff480c0134bb402c85bff740450cabf3c004a89cf90003a0686dc000c01dcc400421313a000aa334c7c004c44da440026080a31f000ff8806c160c100078802d20004e7818f4007202f320000a081177f000954800608003cb01f5c080540860769000108802a089cfd70000248012080f0a9000360801aca12f400ca081e17b00007883a4080ce4d0017b0801c89afa8000ead7f4c00c4,
  0x80015d074cc4809808002d707d83c806408010a50a67dc80aaa679e002100800fa70127c0804601c134003c0865af10001d4804e0800bc30817e0803c6839b8012008220df0001c880960344dc001434c3c4000c0802a8900d2dc802a08533150000688012d3b1ac00702fc58c02be9bae58005030f6b80136648684020608025ab0130f0804808021c7005a8080101000e00072080067901fe54800eb28320002a08000ad021e6c800a473bc8005008025f90011a880120801db3001bd48048080018509fb1480de0816ee30008c8804608004cd025be4803802f00c00360fe68001d2080008b4f90748104ae823401240800737008a8480185c3c04004213657800e0140218016c080199707d7c0804a08031b100179c80246dab94003604001800461186bc001e5f1ed000260302b400ca08006470024f083140803445088978801c,
  0x333a98005a08033eb00249c80500803103000724801209182000300802b99000ec08004635478005008008f90027e880be05c28c02d0080c6b9002b14807a04ea88003a080009d080011b022105001a08f4405000020804802acb0005e080c0bb0001ec802c1db55c003c3547dc002a08023d5000910800c0805d13001a08803c08b17ed00002080480356300040b3b1d0001e7354d40002155b30005401caf80042080b9830002bc80b2080092347aa80827808001b108002bd067d91001e08003d11dfd9480dc08025d9001464800e040b80004c0800013080014b0e17090032035a34000a083b9050000f0802624202c007254094000060801cb70070f4800402a984003e0a871000e40802c8100d2e880668a9304016c08009fd1680e4811018c11c00840563bc0148a36434002a081170d000108805608002ab08005cb006f4d00fa101388002c08a602d000040800a,
  0x811ff90000e4803603aed8004208030710009b48078080055d18e6948092252cd00132080010f01282c803c0c72a400045f26bc005490ad64000e08dcea3000068805a6ba8cc00be5914f8001e0800d0f8a468c8062082892d0000c8800a08075eb00378c802a080041b4cacd080560801e49011a8c802a08366c100005081f206538c001026add4059437aa24000208004a300c0a080587063b00012080229f09225c8008080091d0d72048022081bb950001c88006080534b000f0c804807128c002a0df6080008080399b00e998803a1e10d400144d15cc00361b06d0001c0801b59054c18802a6705cc00981b976c004219523000220808cb1012bf480680c071af00000480903a7264002e080017b020160805a0800b238b49c480240700ec00728dc18000380203b000220572ac01ce0810349005af08198080022d007e008234,
  0x4ea20013a051e2c0112080020b100698815e081b7401fe224c9000b80800d855f32e0803e37745c0040080d17d0058bc800605f1a8001a1e0104001e080038b006068803c08038dd00bdb0801e08008690046b4813e0824c1f00050880f4044af0023052777000581fd4c0004e0802597000c3c806008020ed0036548024080010763b7e4805408002e70054cc8012080019902e050806208012bf25ecac808408004a33599148016640f68001e080087103b30480321f91c8003a08021d700213c800c0803d430237cc81b808aeebf00003481b408001513af494807a04ac2000ca080138b0b079c800617a0c0001e08011a700e75480aa08001b708002c5020171005203aa1c001a064cb8000c06e8c0005e0fb46c00bc0800355202c3c82b005049c0062a9eaa800040800c2f003f6080320800ed1026e0c80160355b002fc080c881003ad8805405add0002e,
  0x8004fd00d9f880f808008830c07a8840864fe8800d00807489008e68800c06bd0000ae08009070cc9e4800e0800f0b0029d88024080043f008b4080be080070904cbfc801a080059553c2d08052080059901209c80320466e8004e9c926c003a080026b604458803c04770000908f6160000236f0f4005808c3f40032d14c68002e72ed3c004808009e302169c80de080047f006de0803e37bd94001208001334eed808066d00ce4005e0d051800020800f594680ac809608115ff001b088066049bbc001e0921325000040806a0813faf000c54821c03c4bc02d6080a4ef000948801acdd23c000a076d400020083c3cb000080804808006bb039550809607687400063f8c4800040ff030002c2e6ef8002808005fb009a0883cc08002efa94d908008080014b5357e0800a0879b3d0000cc803e1b48100036080804100077c802e0800b9300796880b4,
  0x383db0004c0800427006d38805a08006d3028974804e08000f101fff88098080551b001388802208003c7005094800802ccec00ca0800d0f00dd70807eb2bccc000201a210006a0388d4000c02ed4c000208059030006808034080e38300013880540800bdd037cb080780800b6f00f480800e9cf574005825b71400662ae058008c0761f000a035451001b657e1e401c20800277037e60822e080040f0ab38483064a12b8000209835c006c0801511034c34807803eb9c001208003b901bf58804609b8d4000ed12460007c080276d00d668800c080116f0040b0802c2d963800040802afb001f50801808001b114d0008056080beb7005bc4801e080d8f5000688800ac8b49400982a281c001c03846c001e783060002c0800283015818800a0800d2d04e9fc80140825ebf000b8c801215786800180bb388007e080614b0028648262,
  0x1f6ec001a04f99000120406e4000a0800c07093348807a03367c001e080477d0052488028123eb8015080c89800120800397040be4801408003fb003e14800608034af000ac0804e041b4c0030973bdc003c0ec64402320a4508007ad7b75404380800af103037480180862eeb0000ec8022077190003e08054a900c44c80b80355a4003c0802c090484d481b208018c1000fb8801008032b70013c88072081259f000dec801225dbe0000203467c001259da58000a08004a3546b7c804e0800e2100541880780806c05000b28803e08000d30898dc8040db9fe40006c97a70006c05b48800660806971013b3c80200809e17007fc4804e0801087004d3080e8082a65b0001808102080023b00740481d0a0f71400220808021001728801a6e45b4004c78551400080816ceb002e6c84d47d07640060081efcb000424805431eb14001e,
  0xcba18000c0813c970000f08032b8df6c000a08031390016f8804839dab8003808001df0ec2288160080001708000835e2979000e084ae330001b4822ebd9c4002800800685040bc081e808001a3015950801808006d907174080be08025f701004480362b05a800320800a7f1c03b4805a080033b004840804c08004c1a2a6f8812008003b9155e3880061e6c3c006808168490000ac802e07a2500006080348b000eac8014b912a400600805f5d006b6c810e209720014208023830014ac806c452c34005a1d30d0003c0801d6900b9288018087a26100013880740800095080026501d38100180801051072f70803c0805c4b001c18807803bbb8003003507802ec082f21b0000f08314080016f060538800a0801a1100e244801a01abc0001208023f9007a2c804c084e461000114805008658e10000748048c04b1c037008000e905cae4801e0b2f98000e0c4065700000480284c40ac00180803bcb000dec803c,
  0x80058f28bff4802801acac003009288c0054080177b15cb048096080007f036f48810e08020ab00dbfc83360800481008790800e4042240016080008b2d7d28803e080465d002ee481501ff6cc0100080101f0023ac822a080092302acf880701163b8012208003d708003fb00445d00480827cd30000a4800c08020330009148046080002908000e30c46210080145ba000120804ed100283c8016059a9000141bba8800b210953c000c0631d400bc0802a5f000ab48016080230302ac78804408009eb006680800405b728001809bf88006808028d500668880520816a890001148126080198100cd3882763ed27c03020806f11017e188060080102501f6e88042035df401120f8fd0001a080a69300463c801ca9a3dc00fe0800ae74ed5c8803a0801d99019cbc8014080021d029f2c80305ab344007208005770076b8811e0800239007b9c802a7f9338000c02fac0002002ae00007c,
  0x80286106e2808044099d58002eba6b7c001e94bea0009605ce8c001208007510a0a10801e082d391000114800c08001a30145ec804e080005308000e5d65961003e085c2ff00029c801e08058a3002f48800608b9a89000014804e08015170113c080422cbcc400a6080139f007710800c0a51c80012080021d0304bc80120800f47082530802a080aa6b00137480480801da50af14c80ec08000df080013d011d0500460805213008388861a01acfc000c0806817001e748084080016f00b4f4807e080135d14b3d8801802ea38003a0800e5702bb3c803c83f904000c31f73400180db78c004a08491d700010080a61c9584016a0821cc10000a08160080060d01236080300806251002940804a7048b4000a0804e1d002598806c080002f17454080205eee00006a080004f080007f0549850026080038fa6b1608078063ad0008e0809a550021fc80320673900018dd894000040802f4103ea1880360800665005bd48008,
  0x421260002a080ee4f000504803202c5a80034080086931a64080124958ac000608000ad0800119038f110054080022300dc3880aa08342d90008548156a91558030c08002510083b080e408012af047c08819808193df0002a880f4acfef0003c020fe800560801af30dee5480280800035080006b960835002042aa3c002815a3a4015e04bdd00030087e0fd000050803a0802cad008424801eda7060003e090074004008000c725c58480e0b2fc2400220807f33001da0807e0802c0f00117c802a0801e17001d10802608009070094948018797294017a0843a5f000320839c14687800580e8638008a0805597013fec81b2081f3eb000700812c080a4930026d880540806647000800806608011c50aeac4805e26d078004e080006108000c10e835d003808140d100032c804608008514c5c6080142051180034080010d77781080e012407000282a39c0000e78f544001e08021590014388034,
  0xacd83300000c802c08085a30004f4803c19f53400a808000b508bb8c82ca84a59803240804307043630818c06d95800545f0a1000400800595262650801e0801aa70025d480026e831000fa080037313a454803608009eb05dc30804208030fd0023348018a39ac4000c0800137177a8c805a086622d0000f080020c454c000c465e0c0012084e91d0000708046047f64005a8b6a70002a03c5c40006044070002008015050fee1080341c4ad8008c08028bd0af610803c080a00d001258803a7e795c015c084b26f00030c807808034d30012fc804808011270b175c8080080173301723c823e01d490011602805400de08011150eb468811295498401440801951000e3480f208001c101ed28815a0722f400bc084dbd300007481180d81140014080145902f84c800c08932f90000648034080037700e78480140801c27001ed480640892aaf00006c80080bcb4c000a,
  0x1fa280006080008b08001df01f5e5009c0838ec900008480260803bff00114880300800a93b04e388036080219700202c809c29ae3c01260804223001b9881080c225804f808000c1109168800c08001e7017680804203a7a4000a13168800240a87e0005408006df06988880c2042bcc005808000a708000ad355e6d003625a118005408006bb043d70808403acc8003c08007cf0037508020529fd0003408003716b2188801e17664c004e080026b19977080e40800dbd08cd4880081025c801860805b1f0138648010080194900a2cc800808072a3000434804e3eda0001ae082dac00a408038cf0358fc81180800d79001614815e0aa27002b0080003b3fb670811408002cf03b65880c80802441039688804608681a10000fc800608006fb2922c080380a46f00004136e1800500800fef002668801c0488d0003208005a7003b2c80d01bb73c00024866080028021f780006,
  0x80265303a76480301191fc0054080137b07e384802036dd24003603362000f6136bbc00fa080033d07c800801208001d3047634800608357a1000810805c080281f0014c88064067a70006601ab14018ed0464803e21000da30095ac80360801a350030d8825a08188c5000a3c80640237e4000e034ba0002205c30400e00876f5d00004c80063d267000180802c2f0bb5e08096084047700034c8058081fcdb00012c80ae080010104ee8880303aa38800060800ad9021c24802408000a30800199018e1d00ea022f200020080011b00e1a0800cb16d88000c08003ad004e508028080124100b3a080c80801499003350806a02afe4039204e148004c84e040003605db1c02720800ae71017108228838be00046080024100dc44800c02832c001802f25c0006080038b3c2dc0806e02e9e4001e08068bd0018e880220818df700050480140b863ef0000048022,
  0x805219002b148024098304001a3730c000780804cf30007d08220037ad00006905fc4003202d820005a9faa24003a26f718002c0800ddb027c20800c01d4f800222a5d24001806d88400061a64a800ea08860e1000084807803914400080801945002fbc8022161730009c086fb6300007880e607655c02020800a8b00367882c0080f01f0011788022081183d004d0480380800acf82f9b480220800779008970801a080645d00119c802a08046c7000c0880340801021010f808006080096b03009c80241a4bc4001e080017b06a5f080080803c6500bc60806c08001cf018128804e89323403ae1c093000180800aab016e2080400836221000060803e08011450044d48016080a373000ee8801ebbe54c00060800167094770809c0800047272c2881e0080bf7b0005b881a408ab6e3000030804419c588002a05735c023465cbac000c0c5c9c00a0,
  0x1be6500010082c3590004b0803c08052a50235c8805401c1d00054080026b010b78802c042010007604e2dc00082776ac007e080a14100173880280838c8001e02e5b400140801675003c048042671ec001c208db9950000148036080395b001d5082a6080b6330002ec802e325b78002a0801fd30868bc801e1c090800622f827400040812a8700018c806603d38000362331cc00240268740006080033bcf60c0808c11fe1800ead63edc026a15e600035a4c64540028080083f1e155480140800e35009394805e79de08002401d1f0000c080010d080017f04a839005c081174f0013008126080007f080037708ef4d00a25688d0000c0805623005e2880106b6d78006608053ff00030c808c08433f900006480165d2958000cad6f70000604dae4000c086a9d5000054801203d248005428000036444a0c030081d72f0011408042,
  0x80a4f30003fc802c080591b000dcc80b869edfc002a0805dd7014f28800873efc80114d3ec70003ca201780006080007f01c4bc800c0800ffd06571c8030080010d0800259045cf5000a032280001808190bb000990808051f050009406d5d8012603bd5402400a45ec000243d4b8003a080274d00c15c80c2081c7710003e080e208003551763948282080843b0008b881ec0806ef901e240801a0801ce100715c806408007cd02a33c8032667ba000724bd744001808135af0030ec800a15c0d800200808d410005c88022080050b161784804a02a7a0003c0805957011048802208080f500816c800806b56c011a0809f37004d6080be2e24a4023008064c1000ea48012080107b001360802a2c66440012081d539000118803408003050507c0802a09b694003801dd44000a080139d2bd5688018823008010a080038b00503c80b822a07c01d40c171c012e,
  0x80161500c6488014080051b093530804808001a50252a08076ba86dc0068541eac002808027a702e494801e0456d80042520404001e080064d119fb880c801ca98036a040c740090080017b0800455029db50038088b41700001c80540800eb90038fc802e0d986003b0cb8a00004201ad34000a08008f50078d880247c6aa0002c11e988002e0800c830500dc80480801bbf001ca48092571928002a22441c00486e162c00060801bd7002a68803408034bb0027608020080361101552080100800161362100805448b6e80030080085d00b8388090080a2d1000558802408000ef057030804a08002830b2f54809c0800a7f34a1ac806c7cb83c002a19511802d0080016100f9388076081a0a70000e4809608086cf0159608084cacc6802000c891801ea08014211a86a4807a08026cb016310802e05d534003608007bb002e388024028500010236093c000c,
  0x80fb8f00288c800e08005d5002b5880220800035084a7480020802d0703b9c0801c0a2228008408004070d7280821e1c4ccc00e229c58001fa0807f430018bc80580800d810084b480420f8208002a0800fd31a55cc800808532790000c4802a080005308000ad050aa10012086665f0001848046080be7f0086d0801e035694001809e5a7100000c805681afa8000614eb5c001c080031d0075b4805a080413f0223e0804e0436d4001208000b50239a0806e082af6b000a0c807848b3fc026e0a0b18001e080f21d000b7c8212a9b89801b6053054002405d58c002202a660000c085102b0003488062080913d0053e4802e2a9d98006e080042d006904803a080b0cb00904880240804f19026010802c0802e330081b880660275540096049f000208042e10001e080006b46ebf4803809949400160800161080023b06e659005c0884a3100002081800802db5044fe0811208002dd618e048012,
  0x8cccf8024c5609f0000408005b3246258808c080b93b00545080c60804339000fec802e080348b000828805a7b4d1c005609cb4c9000008803a08002e70bd4148042468270000c08059b3009a38801e0803d75000924801e080264b0012c0800e141d54001e1000011c003b8806c0800347005bd080880801357003d8080244d8f0800ec08021dd059060801c0816ed9000198800608002951ea344801268965800060932f1100002480842031cc00f0080015d16df64806808047890035bc806a080001108000bf15ca2100140801fa503167881ea0300fc006858d684001c08136f10001d480600801279003924809208002a57ff56881ea06fa440182081230b00082081c00842d3700012080020f2774002808000a308001f304c89d004a01b158008a11da1c003a0800a13002df0800203e914000a3d1fe80084071a30001a080f8cb00097480b408006fd0026d4810208010790e927082a0082c3dd0001908046,
  0x8001c902cf248064080033700821483d21a4fc001b8cefc30005e080029508002e301c77d004807a12400328ef9a000100801f6708340080027ce614006a080040700ea7880e0080098f00819880240803191004ca081422bfb240084093755b00000c802002d00400600904fc001208004cf01b770801804e8c000700cfa20001408001a30112a88042080032b3af53483d808429ad00028c819602c358017c08000650406a08030168f8000280718500006ddae1c0032080031d0a844080960c38b400462a21d800ae080013d041db4805a08003f5180fa8801e3dd61c001408001a308001e70a8dfd00221f91d0000c097feff0000188026080222b02933c802e08000c50d89908032bdcfdc00d8080052f06c2bc80fa080bb4b00088882720802b3300152c80760800125013758800c08001a52b6ce080c60800b65255b4c8018035c7c00380808d0b0001c480cc04006c014a,
  0x80612d0005d4804608009710172688054028950005c08f8d91000028810c0800469cbdfc08474b21028023c080044901112080300efc800070080004708000ef05cee1002a04d31c000c0800dfd02ca54800e080017b0116788042037da4003008006df00322c80c008007b50084c48010031524003c08024c500a44c800e0800d1f027500806c3765c8008285d274002a0f0150007e05940c002c080ff8b004c9c803c1efc5c00a002c94c003c03b5a400f802e2bc00b22f9838040a080307d00126481f22f42000088080008b08005ab029eb1007203ecf400200843721000124802208e6080020518998009473fce000aabcfd74000cd85d74001e0221780004080276b002310804a4784b4000a2273b8009808151130001188022080118105ecbc806e082ef070002c880c40800f0b01eff0806c081d6510000a8801e080cb030036fc8098,
  0x8002ef029e7c80400814c9b0016a4804208137b900102080181c8b70007801fd40003e01f14400184a1d3c010e0800259033da8801c0800bc3572940803208000a76081f480666da870001c065d48007a554bf4001e09c208002e08febc0044ba12d400c465379c004208045a30037c88054080035b013710802c7088c8022c02c5200090080076d052a4080c00800139080016103bc4100142142880018082b1a5000b9880540ab640001e0836cc00cc97ee8c02380a2684012608000c103c5d08168122e20000e08006fbd9a074800608052430327e88024080230b001810810c08017ff0042a880380800959002218801c01d850011ad1ffdc001808f544003e0802681005230802a01daf400b2080226708e0088072081160300027c801e080118309fbe8809208035c300986c807208537bb00007080060804db100c634808a11dbf00006,
  0x5b4b8001408005cb013750805a102ea4016e2b1cc0011a08020c300602c828e02ccf0004008001610167d0800203343c0040080016f01662c80cc0626ac004821b1b400a2080026b08002950570010276080020909981c804e0d2168005c080063db15740801c0443b80044080006d1f6900804202386400d00801999000e6482901592ec00040822b47000144801aa0b080004204a14c004608051d300237080c208004ff24cdb4806602f9e000403ea060003c08014a1025db8801423330000240aea88005e08003d100dfec81580807441000ed480060801ecb001c40800408b7e8002a0800059080011b10e99d0048080015d02073c804414201c00307e17d4041e10887000200800d13092cf0805e0a401d900000c800608001a308003fb01aaa90122650204001208050c900074080dc7f3cc802300b2ecfd000008801c080038b064b90806808063eb015160801e,
  0x817b87001db8802601abc4000c42037c002208058df0004208002080063d00b4dc809005303c004e751ba0009c0829543000068810608016090273e48032081cdcb000208801c0800aed0c4b00801e9a410c002408090e90069e4836e20426002100800fd30dc28083180815bff0001d080120877389000064804e0801d3f0fc19080280707400042560274001a080d7d10001b880340cff60003e027db4000422f8840018021594006608c113b000060800e082fc4006408228650001bc805008002874a8f24800408004eb04f92c800c080037103ede480365ca39000680800e59002cc080160e87f4020608607df00003881602090e8003626f16c008c080013711a4348160026f34031a0808f65000a7080460800b9997083c8038080059501b04480d030d58400208c10f40018080fbe30014cc80820806efb0005408038080c1cd00023080a0021cf0000c,
  0x91cad900003880220947403000024806e080194925a608804c08a89af0000308018080431f00ab60810e08003a1017c9482b408005fb02f1a4806c080085f9048c480c43a79f4004a0802d4d000b4880522edd3c001820aad40078080059508fcf4801803eb14002a08000c112432080bc080067f016a388120080006d03563881a40a226000c001e1600082074d5400560800a7b0439d0807c0800eb900184880620801c45019ab4807c080d711000f9c80ae81c4e00014080754d0005f880040804b2502c0d0802a0804c01030d44800e0800139048f40800404da1800060804021000714800608046c7000360801e08000170800065472465002c08b8d7700002c8060af7e4c01f0081911100119483c80387040022080b1790058f8800c0800e8f0927008074593c3800580654a80180080015b08004c100f3d9002a11f9dc009e08008690263a880a0080c145007e48804e08006b90154148032036128016c080011b0492c0803c,
  0x2d53c003c08004b10800623004485005a081af7b0007308030080db310001d08078023a200048083247f0002308028080015b0a320080da08008059f20848108055abc021c0800fad006ddc807020a2f400c208013ed013d60829873db50004215d6a4001e0800035080003d80e8310066026994002a17793001ec080c3070004f88008ce0d28003c01cff0003408000a7080020b01e649003817e9b80046080024102e734800208047710005d880160812b690005ac803208278cf000158803602262400240806c83002a04803a01b330009e08002930cba5c805e090c0790000188006027204014a989b08028a08003d701d4348072089ec4d000080809403d12800aa453d94000c080010f012c7480100801727001d4c800e08008330082908204148e08015408001afda2500803008010c1005ca080386a6b500042080c325001e8c805e0800377009a5080c808003fb007360808a084ebd10001648042,
  0x813267003f4080420434cc007c01b3fc01b2082b14d0005e0843e48bfbc025e0244280012166b04002e3ecfe800300800b650cf858801246977c003c63504c004808025e10038ac803c0811e6f00093c801e7abab800aa51cecc00604dc6e4000642dc28001e4385a40028284d84002c0801aff00f23c800a080125f1587f0803c0817333000d688066555dd40030080143b0033fc81147f4394074403da4c002c2e32c4001603e7d800a21800007dc96ec80f057b07c00020800683008950801e021a94006a25d64000665437440050074a44006001d6440006081d69900021880360800d873b91048048080006d0d802c80160826fd1000a20805606db5c00540525a4003408000fb040c1480501f661c004e0800301017c6880101cc248004a080009508001073c6e750066023d880006,
  0x254da40028081415500054c802408001f72ec6d4805a0433e0004ab8553c002e1be9700018496e000062080997d0003ac8106aa7ff00014069a88001052477800140801a03004ac0804c080d4690080288050080001d0800377112f49005e0807a9b0004d4800e08001c900abb082220807169001b2c80400807af9006abc80508d914c000a080169303b1488024318750014405c4d802e20800b89089c4c83720800043036fc0805008ff6a7000020801008017e106cf008020ad4bc0000c080116915bdf8802a3a49d4002e08001b708001c100b0b900080482c8002e0679a4001e0804505000ed0804a452e2400040802db3001fd48080080008901d0748004080181d00165c8032192ad8010e080458f00408480640c5ff400260833779000098808e08000bf08004930442ed00080aae3c000c08052970079dc80060807bc70020f8800a0864fc006608004c702b0c88008080253100840880cc,
  0x80076d0a12cc801003f0e4001e08000b5122c2880428bed74002c080b20100188c80280b091c007e08003b97e756080260805ebb00de148016080244300088880725a5afc001a42097000300801807002890803001b0d00048080006d173000801e0801d350320ec804e080ee21003ef8813e06184c02f20800bcf377c288114080017b0259208048080043f03507082dc0897dc300001881d4080dbc70004b08020044810006a099c11d000024808c7b32cc001841d8e4003c0801ae3008bcc8006080026908004eb00d371000a025794005a1566d8000c080003d080023b30057100027058240096080804700a9c0800a080102502526c8008135a4c0084027f340024a37ca4005208419d5000258800e08020b1007a8c80600803e1d0003d480360802897012e20811e0becbc02840809c97006d3c811808030df01652482120b468af00000881c808002ef0052a88004080033d19cdd080440863ce90000f8801e,
  0x800fa101c1c8815c080170f037eb080464dc84400a49377ec036a08014210012d8841c085c10b000190800a080507100227480120629880024047430005a3d7ff4007809d380300000c800608005a72da8c080722440ec0026080238f002930801c08002a513c7e8802c08002d700ae80800608001e70214e4800a08004bd0625208014045128003c08000250cddc080580800d4f013b308036080493700390c80020af8e000d20905af100003480780803f5f0012ec82ca08085b7002e28814e0811eff000cfc801e1c54e0007a0800fef063eec816c08058c7000804825a08d4a0007001a640003808174d1000b30801608022b70a800c80860259d80010022a88003e081b97f0003f480060800dff012770807208000df02ed54804608003a1004980800c0800827005d188014080254b03cd4080060829299000a3c801c080020901f86c8066d35bd0008408004eb05e69883e608bb47d00001480dc0801a3f0329c48020,
  0x814a470002d880066d552400e808008ef0092ac816e0809c11000390804a289c9c01ce08025cf0149c080243ce308002a60352c003c080576d00bb0c807e08077ad001e10800a4496f400561c55f00166bafffc02b2080008b0621c0800c0810ab9000318807857943800960800fe90630b4800e080e83d00167080726cabf40010080a27900060c803608003a9070c80807a0868873000214801808515530000448016080045d02d69080480800ed102f2208032080011b060b54803c080f0ad00050c8048080483d0072d48024b5994c00ae080af09005f9080a83520c0070e080098500a4b480043e28fc000608006110097b0802a055adc0048080057701293c801428b1fc000a2a37b000080800151080015b0d6a61001808113ab003b308004489d980018104658004e080157f1c302c805008000a74e1eac803c05e7cc00280800f070150cc80960823d9b00052880082465d80018,
  0x80505300153c833e3549b0000c0f3fc8000408056390030f081e60803749008184804e0800fad0041e8803c080c853000210800608085630129fc800220170000f009e7a00154080201b0035e8801408fc5000161977b40008046a140030020ee40084085907d0001cc80fc035e04003c025a3c00a62dc270007a0804fff00698c8198084af4100023c82be082fe2b000410801801fe2000283238b00024091b18002008000f1080060d01d049001208004bd2ac2cc80300811e93002d5c804206fdc000044feca8003e0807ced00337c804616b39001b20800d8d00281c8046080267b0de3c0814a080ee49000bdc80b0080076102eff48012080a4b90001d8804c0d46d0007275f36c010e080059514ce50806008003fb43be108122086def500011c802e15c3900018080011908002f501c501005003fd6000a008002571f6e6081580801c45001d9080042dec880020,
  0x3a78800660800f5340d61c800e0801fa5001990802e67ba2c0006c555a800080ac408001808016bd01de78800608ea50f00002c8078024bb400100804db1005ff480d80800907074d2480f00806227007a1c827e08008292a842080720800e75001aec801205dd180166081c2e500024c816a086f0bf00002881d48db690009a062acc0122082580700018880280821c8300022880780835cf3000048803c080043f003ea080142883f8004808073f3008798800a08001bb080024b009a8d003033837c00323d2d300058080543b000960807208035ef00441c8014b2ac5c009408015d701a01c803008006c500585c8086083902500020080d602fa9c00ce08191d70001e8810208002c50266e480820816565000630801a080123700104c805e08017ff000cc08014646378000c080065b06b680802206f7ec00cc2311d400a8080007f08001a505984500aa08005cf0e4200801251cf2c017807776c0030,
  0x1caf38002e6eefbc004208129e50001f8803c176eb00036690dbc00980800409b0953c803c02c18c00b80802065000c54806c5a0bdc0060694bcc004a095b40001e11410c000c0598f4000a08001f708001fd056e99006008009ad06d6c88152096190f00001c8124081c4bd0000b4802c01d2b4003608019fd0084e8807c080050312c15080b004555000100800f251aac3085e208001c1087dd4802c885f8c002808006b90603e480d801ca34000c08003a10ebf5c801e544b0000240802c2302b068803e076034001808008ad00d5748042080015b1b8758801c08000c508001cf067831400e79d3d400be0801d5d00c018802a0800e4b00240c8036699ca8003e08019ab16ebbc80480f14fc002e080775f000b1080e008091c9000d1080100861d0300003081d09f05f00120083074f00023081180800049033ae08002b4363400460a263000120800515016314802a,
  0x836c3d0000b080100800907c06f308006080042538106c802c0800f0b0a51348042080031d02da78810608050ed002d24803c535c5c00a208005c95f6820800610a52c000e0265a801de280c8c02541d99fc000c046bf4001608017cb0b8410805c788ed8004010da480018080254f00484884b20f361400ae04f4c8000608889a90000ec80100be9ec001402a274006c080786d00145c80462bbd5000480801ad70538e0806e0800209067034802808003f10084e4800202e6f000280f006000420803f0d01812c8068cd42ac003429b8fc035017be7c00a808004cd13775c800a01b8a0002c08003fb1305588022080202d014d24802a58fe3000c6080029301e33c805a549b7000380e7bc000284bb1f00050080028d01bf108102988714012008006fd266894837e05a2b0003a08003fb2f9f1c807e069c60002c,
  0x80112d0246d4826e0833ebf00007880d4110750004206e41c004608004eb00ccc080020801c09000ab480b208002f901e1388002080005308001b75cabfd0022a21830051205c4bc00161000029230340801e15432c0012080183b009c60800808001330800517016f31009001d2d00060080008302aa3080780801a2d000a0080040802eb707c7588062080037108003fd00acdd00880c9cb4006e080080f0030f8802228aa8400200891f4002e08053b90025f8800e08166af0000d4805e01e4500066088e6ab00003c800e1fe5080096080063d007ccc80060800281075170801808012af006dc081ae39180c0030080064700ad1c800c080015d00ec4c800808029870ca084809c0802f7d0008b4800608007c300d808803a081d5d50001bc80207e5524023408b1e405980819be90000b4801427a18c005808005ad32badc80360802aeb00b4d8801e7d3f640050080783500097c800a08000d3025ae880202070280054,
  0x80047f5cc2e0800803d9100048279200002a0801de103a8c4802808003291f8edc801e10000fb05e260806e658b74004c0acc20900000c803cb28774001808003b30ee5e4802a0800fd901fd70801e0804219000f54806c08177d30000fc801e0ae5a0035008228a9000140800a1caf34000e0248300036080b11f000484806408006cd010e9c8054057474020a0800b99009960800e0813f070001ac82b6388fc800260800fb30033f4803c371fa40148077d0c002a083a3a30000f0801208005c900a7ac80aa4c46f800180a2a76b000008801e08023270b6dac802a887ee800180ac99d10000088024088685b00004080543b9ee8004808002b3014848801c0a4d9000540d7cb80026412ef400cc02483c002e01b468002c080a91b00175080366d2b9c0028c7eef40006080366b04ad7880e00ff2480018033958002a08027e3002a8c8018,
  0x297d5c002008001cd5a977c833c45a954009a080d98b000c00801408011c501e7188016525114006c08014d504a61c801ea696f8000c0800455069a80809e08006f1017734809602b928000c0802ac5000800803c08047870013a8800408035bf028680800c01bbe800963c0e4c0050036934001208008bd015118801001c1b800180d26a8000c1d5830004e0800ad9001f7480c008008c302360481fe080025f00ebc8829c080a1c50014c080720793cc0028081d1bb0001d480240230ac0054021e3400d208042550003d8801403c350002e020afc00146abdcc00220800c917026d8801462cea0001e0808ce3001264814a0800161048250811e0760bc00020807af9008e3081da08a98d7000074801c12c114001ea00e48001208009a300326480140328ac001e0809cbf000fa0819808003a100413082160806c550005748256080103d025e18803c,
  0x8008cb00b130802a0804903004b2480260831cf3000050803a08020ff00ea5480b6021bb0000421e298000ea7176c002813fdc4007e0800bfb0a17008018080682d004ef0802c0552c8002a08021c7022c0c80100800c2f003ffc80480804bdd00072c8050080563900081480ac08042730024fc80420dbc18001e08007cf063c5480f0080062f0ad82c82e8081a69b0001d48366080013d15e34080900800133038fa081ecdb00d8002c17d250000608051790008fc800c08013272dbc248046080227f0057c0800c0987b9100001880260c35a400120800e950301888012080bd590007cc803407a814003c084bdc10000b4805408055b10004bc804401d62c00420800061080009d027d01000c181b68002ad6e1e400103998f4000e0800a7f004558801c01e5a00014025c88002a0808c7b004fdc80120278800054620f78005a08005573fd27481140332d404689d06f400a0,
  0x8133cd0004f0800a0825ca50001bc807808004cd1ea58480241645d400ec080247f010f7c801e080033b08003e5017a71001e0806c8f00922c8004080125f02fb748024080008357c45c8050081ea6f00015480460c217800e62fd08c00520808405003288801a0802c09026d4c80520803445013650805c0bd908001069efe8000c080666100f000808603466c040e08c14930000388276029254003008017b9104ce4803c03b7f4001c099894004208014cb110598814643d8fc00720800709028408802208000e314f934802a082be890000f0805a0800cf1035fac803208009f70677788046080061f018bdc80081573e4004c08007eb0020f481320807d090001e0801808007ed02e5f0801e278d9c00063ca0c80008041db8000a02580c0006252b580042c17334006208005e7005e9080ac080052900886880660c585c0012080d2830002588018c37de800120802f810005348012,
  0x8005db01eef88418080d9d30048a880c603cdbc005408007e1001f44800622a6b8001e08a9e49000054802c080366b0351ac803a08003cb020580802c48fa2800603cd4f8000a080243d001554804a080049d00df40805e080044f94db7480c201fe8001020801849000d84804e0548200154562488000c080cca3005be0806808004fd044870801c080064d2babf88006081469900333c8024498e940018095694001a0802a6d02fa2080580fbaf000082153e0002a0802627000994813608002f90056a080f00800a63048c0080ce8b717400d60800a6101bc78805c080008302b00082a6208414017802688c000e0897c6f0000388076080d54900099c803008004fd3100d480600816b4100027c809c08cdc2700003c804e080128f003588805c08018c10194b080544a58c800108cb068005c080ac4500d2d0804e08025cf018e84801e041938004e480f4c004801aedc031e,
  0x41c6000060b64f40036b2f948008a0803b2d02e424804c09d288500000c803e082cccf000140802a0803a8700982c80a01bd0d4006e0afab0001c0800a1301d808810e0808c1d007fbc801409bdac0072d1d050001e14d94c00647a9094007808052eb00069c81aa0801c4f00142880cc08001c100bfd08014080074f0122a8803608008271d0a5c807e0800fb500d400827a0805a77000aa483060800e1d003300800808007730037f080160807b01016af480320809e8f0045e0801c030048001460e000001c080fe9b00079880840800b890a17c08014b3b98800c00800b030033588006112054006608009a3012ac0804876d690000608c496700007c801008014b10d6dac80080801025261a1c80241106ec0054925b640082080103940578080380800aed171a30806002015000b48bb33801721a109c0024080039702f4548002179f3800e20800c9578cbf480fe,
  0x800e6b4d1bdc80140317840010080203305d00c8002080587b00e21080520a1364001209cd68005608034af0009a480660a75d0001e061bac002808299e90003fc80140803be101dca48012467de8005a080159b155d9480100836965000054807e0812c47000348811a021f54053aa977c0002a1fc7040032171928001e0c99627000004802408007b500262c80c450d144033011aa440096100002908000350beb91000e085ccc0060080ca5b000d84800407d07c000e07bd100028080067f007b60800c01cbd80036080300d01b9b480140800b470056fc801206b8900030080064700c0d0804898c96000060842a070001b4800c08001390303f4806c080050b0a6064807c08052b10016d48120069ce40066080e1c1002d6084b608073f300159c8020242da400180801df9001d8c801008138eb0001a48014020d1400400d7c34002601b5500048,
  0x2000007559080802a083ea050000fc842c08005f301b66c80140804cfd0031dc80940954fc002c0801df50077bc801208468e9000248806c082af190001908040081fe47000e70802c08000b502eaf880660818c71000104800c157ce4005a08968c30000408012081480f0027ec804808005cb012274802a0804f8100054880b4042bf0004c080079d002328803e01eb2400646041dc01984f322400d42e72ac00061586b000a008009230143d0804208006cd0c4adc80140802443003f64809c053bc4003408008590037d480120800137a23960801408000f104553880160232d4004e0800dab06a3b0803608001b743fc5c801a080472f0004108054065ae800300800517012298802401b5000064080569b0004c8821803786805c80809581001368800e02cdf400068f53300208799440001208005293349bc801409c3a4003a08000a3a9d580800808005d100719080540800a3d0017c88016,
  0x35b2ac0046cb0cd0003c0801ead000a08801208020fb00a71c800e080bf5d009ae8802419da7000480800035a16f00801c6ca368000e5da38400f4080035b8bcbfc80240803607008a9c807e092b8004e20b35c402dc02252c000a397b90003808064db020180802a13847c0082589b48002c080095f023db0809408091bd000d68806c269fd0006203100400161aeaa0002a080017522e684800c02f34c00060800455136cf8803e037124002e0802d43000e70801e14b32c002a0800ffb118500805416ebb8001e02040c00060df110001e01f734005c08060f5003de4808208000fb049a28807a02320c00be020c5800140803b81000f80804e07613c001e0800335020cf8804683dbac00a80807cd5001c5c8194080011908004b101dfd500120803db5000b8080280801bd915e7f08062081714d0008fc810c0803dcf06636c80ea,
  0x26a6800101188d80074032b40000a1193c4012e08007cf0eff50810c080028108005e7011239005408539b300003085ea081d2d9000134804c8f814c006008002231f296c8054080c95f0052d4802c0a7084000408466ab00042c8050313e44004c08a5f4000208001070150e0806c6ef9c8001821afa8005811c8f800500800443151fa88022080022d08ccac803808a5fa3000064802a080020b0df940803a08008e90528b4808c02b82c000a08002e7080039700546100261f7924002812e4b4005c09fc2c00dedb23f001ce0541ac00a008057a1009e6480729a971003e003895002700450700006a8410c007c0800c7316b024806e080038f078170807c08055510002b88032083e31b0000d480100805d4700360c80120452d0002a2a282c003001da6c0038080fc4f0019fc80540a2b1400480843a6900007c80b2080003d5fee3080aa,
  0x801387002d38831208022bd0025dc820e345a08008a080e717001bfc807a086a0e70000a080220200f4003c0817afd000f0c801aa41af0002208035b700d734808c08002f50367848004095a87d00000c805c0350fc0016475a28006618b79c01260800a1f009b7080aa0801eef05f2c480064133b00042080274d013b14800c4c07cc001c08000e930dcd4802a0800b9302f088806e080120d00335c81a2080368f00bb088102092f67300000c80e008462c00ac0a147a700000c80ea56d55804820edb2c002e1194d8002c08006f700dd80802801adf0001a08004ff00985c800408002e7c7e14481400805f6500485c801c1217040012049c3800320800dff00f2ec8010080024109986480381ef9c400460a48080062080b477003ff480360800dbd5bd00880060812ea70002ec806a03196800062dce7c005c08011450118c4800c032d04005408098fb001c9c801e,
  0x800ddb00852c808666bcd800287d9fe8000c0800fa10267c0801a080017b0099ac800a0801337089d7880087693e800b8aad6a800320802b3100258480585e04340018041a5400ea08027b90013208084085d865000078801e0379740044080470f0004348018196124005a09ba70004e080c91900017c801e09cbf8003c150860017a080127900466c802a0311780564a89c10001c080224b000948811a080066508cc948012c366c0001a027b54008a08021c700ac2880640802ba5029fd08050c5e570002868d840002a080146b016344800608037f30277e0802c0a15a49000008802208697ab00006c80320800a6300752080289ee2f00056080035904e98c801c080102b08f61c8044048fbc000c0804dfb0288ec801c06b27400120f3450002408003d7017298801210b18c01f409b41c006a1fae68000c11d2d00044,
  0x8035dd015c84851625d29800380803b9f002428801e080033b39370c802815638400320844ccf0000f880061fcc4c000a1207f8001e0800af10019448026021d00004c080296f000a98807e01e90c001ed2669000080804fdb0002e0801608001b100f48c80181b3c3c003879c1540036080010f00e2d8801e0802bbd003dc4801e1c9f70000a08c4b4000208003df0699888004080063d055c5080300801e8f00afb0802a04602c00300803dab000c0c8030082ab350000b4800808fe18b00002c805423635400240bd7df100000482521c83b803be0829fe900029483e6089e6cf0000708010085698d000030807234143c0018370fec00380814f390012ec804802b5ac00722174180024080156705f2d0801e026624000c0b8784001208002c5019d488004080058f8b2c90803824392000360809df100532c80060801e2f018268800a089376100003c8030,
  0x800b7b5556188014080017b014960c01c0800e710019f8802a0800455029e14800c1bfa5c003808074890007f480461d3f40000205e6dc001c0806efb003894803c10000c101fb54802a08115090017e8808c202420000a09d83c002a080f3fb0003788006080110b3128f48048037f14002007ccfc0012080024b024fb8801c1fb48000140d4d980078081909700081880340e100000481052d000320245ec01180801a89001b0c86cc080004308000bf30c7ed00a802763c003001bb6400180812a2d00015c800241d5600126080040f15277c802a07364000360804b31010d848022080094d2909d0801a048a9c001008009ef007d64803008006fb777474801e08011e70989a0803208009c7016e448054c015a400060b036590000088070080d1b100133880200800d87024448803c353a50003c0803c89002318806c94976000960801253022a248036518cd8042a,
  0x801bd9002a0c80e6086224300017080720da48c0016255d80004ac0586c00160801a7d034440802a08090fd000f9c80320807e2b0020c8801208000a7080010d0200e5002a08a8f0000a1462140024080276d0a449c8018080045d00720c80fc0e1e34021c0801d710bbc2c80e60f7df8057c603430001e080086918d504800a080069d1848c080860674ec000a0800d3f004fe081160800293067bc480660801aad0011c8800a08092bf005e2c80a8081be65000ec4801208089230020a0801a08113270001c4802e0800a670186f0800c08004c70048188006b1ef1c0048080ff650007bc806608000830f03f080203949d0014e080109111223c800e070088001e080191b0049b4806c0801e1311141c80a88a97b40034080091d05760c805a9c079800e670e55403ac080430f013f74800e08124b10002c8804605ceec005608014d51f0d60806678c7ac00420802b330019d084aa3eccfc003a,
  0x1cb58002a08008410440fc8004080235105f094807e16c6500032080002f080013704e94500040800083080010101fe0d00440289b400161dd870000e08134830004ac8006d2b4680024080007f1ce44080300852afb000160802a08019cf00152c80e80201b400b608000ad046a30810208019310025b480b4080064901e124800c07c00c026a9da09802a008005d100b2b8802222161c00240d6fbc004a116c9800fa0802275137034806e08976c300003880ba01f0b4007e080014b423218806402ba70004e051e340006040ff8002405cb200018080170901377080083fe0600016cc94ec0038735334001640e078007e0e8dc4003c08005090097bc80f20800089048bc082bc0316c8002c080017b029710800a0802975091a7c80120836991000138804e2ca4d40050080327b00512c81d44262b400fc0800ae700dffc812c08900350000dc8094,
  0x3e008005a0805a7f0067fc807859070400840d625c003408003a1005a5480360802a6b0076c8803c080013704a820800608087a1000f0c800e2fac08000408002abb6bd7080e46ec05800840910e0013408c0d3f00002883cc02a92000d0080015d077c40809e081003f00583c82e81eb5ac002e0806a2b0171a880326cefcc0010080de5900134480a40881b99000034800435f75400420800053080038b1440010020349040000c081d95d0001a8804c080151100531080380419e0000a0800bdd083934801409dc0400060800049269be8804015d84800360802d1d0030b4802a080153d02b098801e0801d2301d8bc801408017e10058848018080832d00533c80820800199022080801e080b7f5000b94816208001eb1b9780839c08010bb3106688420080161910be2880cc175a10006c1599d8000829be280018080b345000f088016080006b16c38c80140829c5300070c808208000950e0700802c,
  0x8017f3241aa0803c081a93f000e58806802ef7800063b5acc00a634560001a4080345500c048805608007f700f85c803c100001f5fa26c804e08001370800595015ea9000c08001d300f8208030bd4180001e05f83c0018023fe400f008029c30132d483340831e0b0006fc80060801b7f00204080c208006d902f2fc801e08014bd039200805201dd9c0054021e7c01c208000a7068670800c265bd8002c03c2c000a6080008b0229d4804e08024a1005bf8802c334d80001c0805491000f78804a08074e10013fc804e08001151a078880102020680032080fc370000ec806a080cfc5000fc0802603cdb4005839777c006e080051b97a33880120c3c08700000480241c2914001e093740016c0808f6900229880fc030b10050c0573f800fc027ee000b80811baf0038d0800e9621440024365a64007c09e733f00000c806c10d1b4001808a91ab000024801a,
  0x8004c185959c805a080009708001a315a57905528cde1c003c0801ddb01a3c480140800709022ed480640800125010f2c8008669244000c0802c5909469c8030079b7c00480801cb700e45c809408002d710f1ac80380800649da6354803008006fd1421bc800611b7b0001e0b3bf4002a0811e1b00064080480800257080029303f7710058584d0000f808a8743000070825c08055850003a880ba9b2ca4002008001b1080020901dd1d000a0329100044080020b01f4688054080121f028a60800a0800ae7001ddc800c08020ab005d5480740800e594773a4801e08046f90005f0808408090530001a880760800bcf03b22c83fc0800b290184d480540a51bc00ea08005150edd38800608c874000e37f180009c081c883000ba8801e49048c005e152c1000500802f75001b7080460854ded0000cc801e73d9e80074132100000a0800029213954807e081d4d1000690804a080521300a8ec8042080028354e5e8800c081e9a90002c08010,
  0xcc0f1800564e167c0012080bb1f0003f8804e080ac270006f48022166398004408005f3040dc0800a25d724001e08007611cdd90800c08034f101b618804e08b0909000024801403ad0c000a03b2800026080011b08003370407cd008a080032901d260802e0f2b14006008002cf080078d005ba501f2080f3d7000120805a080b4bf00609c80a20803c11000438809e1d6b3c00280801a8700096c81e09a8744000208016a900b6f880940801cf9097a1080984ac680023416fad8021617c5fc0016026340002001e680001c08037df01baf88002b4cb54006408009eb01a85c806c08057e5000b7c8138042fb4003e083f05300021880060c4bbc00b2080a4f300076880140251e000a0080158f113a6080061563cc0140aad9a400460802af100757881b608003b9c33ccc800608e6729000030805a0626f4001e087afa5000120800c304e18004425dd40000a,
  0x8001e715b8bc801e0801cb70174908056d2ca4c000a039570001ac9e56400a80804261023ddc83fc14225c009a0800a310018c080260652ac00044176e4006807e394007c08002952243c4802ace67f000301d8890003c06bc280030080ce93000708806c08000a7497340800e08011ab1b8d6483640201fc005a080a10b000168805408103bb0013808038061a3000842951d8002a08015f700dcf48058194994003e084eaa500021880040802225002880807e0809ce3009804803c08b0639000054807410000710898648054030fc4006408004d501b72c80c8083931f0005a4801208008efb91700802e07f884004863eebc005a4b7260004a0801e2500722c801e0804d6500dff082220800c8300139c8126080006102ec008028080015105d3f082e40806839003988837008003b90239288006484374003008000fb08007c901509d005c082888f00033480488c5d54002e,
  0x1f2ec00580800529002c4c800c085d1cd00027c80060800b11232de88036081057f00153c800c08313b500039c803608076b50041b8800c029400001225bef4000c057d8c006806fdac00220302d000481022a000e4cb6058000e0276a4002e08012df13d5e080543f625800329b2c0400480ec6d400120815e0029a08dec6100001c84b6296c8002620801b55001104801408253c7000fbc800a087650d000180808c0c381800101b2268006c1be790003c080a5e900a8a8801832236800020807bfd001b5c8024080e705003f5c80820834a41000078804e01d4cc001e0a6e6000ae030ce4001206bee0004e0817ba30008c48014080023b080028d00eda500b80802753036a2c8044b411e400180b83dfb000004800618a628003406f3c0006008004bd141000805c0901c6b000028810e0eda940264081aed30000ac813c,
  0x2a188001001df8800120800359422ea480180809faf00618c80b408000c1204a74807e08005db99ba008056084530500007c80100800065080009502646d0110baf22400820805a0d0057f087800802fa50311d0804208009ef10f40480720800025080002b0773b9000c080061f6f12308044081a1e3000748801e08009fd1738e4800608043a901b64080100f28e0007e08066b5000a14800837c6cc009c0ca1540060ab1f6c000c04f17400120800f0d3a0160801608000a328935c8008080c83900015480480800de501a2548046080025914215880a203b7e4000e08000a301b77880100e1e28002c107e9000060801475000d4c80402d4e9c014005d4c40366090ec8041408001af0174b080120416a4001c0b5134004a08017e10560c080a2081b4e70000c4803a080af57002c2880245289c0003229716c0016051630000e0800ef90282ec807e68a08800460801307029d248098,
  0x240b4003608023630468f0810a0809ea1000ebc801e08047710134608078c6a4b000760800f5b0049bc8008593bac001608029650033d8807e02486405460801f75003240800c08004cd4bf43880147efb80001208020ed006d0c80220802a0100055880380806b5f0003f8802e274e3c00c8031b44001066024c002a08036cd000af880440d1740001e0800d0100364c804e077ed8007006d998001408b05430000a0801e75df3c00480f5b9400346391a4001a083ba800721d503c00360801307013748802a080e1ad000dac806c080012508003cb010ffd001e01e0400060080024b717b0081f2029e1c02a60b2bb000cc0800d2d00275882040850abf00005080128f56cc00040f3d740006067c08003c0801d9f000d80802008000294c4b40808e3787bc004802096400ba16bde000320800c4100814c802201da180050,
  0x625a8002813c7b8008a09cb0400263e76c8004808010b100210880280867a99000108800808018b31c6678802208301db0005348078183edc00d20c6e4002d80801da7127c1082e00758d0018808000c72202408028080f0f70000f080ae027174006e03b0f8000a0804a4500e0dc80089cd94c00340800d69002754809e0801c3d0ae730804e0800259097504801c08057050002f480480829c290000b4800c03caec003e4ffbe800060803cf700067c802289d3d8008a1c6044003892474c00362c7ef8002a213d0c0036286dc8004c080135d15fba081d4080048b29683881020807d53008bec84b049b63c001e0ed468004a0807d330088fc8088080014b020ea4802c08013190234bc801808007c35ad18c805a082d4bb0009e880be0803fd3060744802c15851c0012080028331f240800a080045580037c80145e7f2c003c080013900e11480b8,
  0x2a49800060801e2b0039e4805402bfec0054081e03100161480140801945004b4484201505840076607b780048080035b0043688144080015d014c108054107b0800440800b570910a08016080346904a6ac803c08020630008f480083c0ba40124082db3500006c80123eaa80000c08009550160c88026080227300592480ac11541c014ac8eb3001027b5cdc0008180f8c003632353000580800083080010f106801002006b0c0001601f5fc001408006f182fbbc8042080391d01565880480a2c54900000880e20803c1f001e2482c60800af304bdd8800c08519a7000050801c0800a13a52bc88014081a97b0006d0803602274401e0319b8c006a08003b302a930802a08d66c0080080077303cd3c805e08008c37cb18081fa29e1ec00060ce980008a0801a2f1567b48030080564b001c3480040350dc000608001150dea08800c9e2ce000260800329080043f00b3ed00ae,
  0x9b38b0001a081a0c000c08000352cea0c80120803b5f04f1c0801e1d3674002a0803979003d90803008003730b52108010230070005413b888003808000a30276388072080b4e300451480280814b850012b4804808b31770000b480320800047051d10806c1efc980024080008303583080720800f95061354802408161270000a480400800c2f00a47c803e080485b006bf880180801fd300506880062321fc0078057a94003050aa04016e2f87c001804a1940043e08055fd00052481aa080089f001db0800a0393b4005008bac7100001480160800641c621308020126c700024080067fd134b880b22bbaa400426ae8a00030080003d080032b060e41004e080229d004c2c803c0802f81014d0c80140800a1f4f7dec80c0420764002812cfe4001a0800277008f008004ac31880080020fa8002a0cf91c00460800043172f08804e0800d8d03ef94804e08025730038a08024,
  0x8ed8c001608003290c2d60806c080e681000168803c08003d70e925080120804e1d001404804a105668002a56186c02ee16b898010e081cf99000afc804e060e9004b6079abc0016080366d00afc8801253cebc000e3119a800be0800c61019ee480140801db701801c801608e014300001880620811a1300012480520803edb0457208050080037108003fb010c0100100800b510826e08020080147503152080240606280010080277f000738800603d9140066229e60001e389304001a080074b002630800605539c005e0800e3b01156880663fbd6c003c080017b08f55c80a40800e95001c6c80285700cc001e3096f0001e01effc00180802a9d0395c4800c4a793c011a0800a7b00a4b8805a3a388400b011633c00d814e8f4004c87fa1405160804f750174f0828808000b30d9440800c0873b430000a88002d55fb4002808002c5010cbc8012,
  0x80470f0135f8801e023da4003c080076d4c269480940801d7104f434804884008401468af7d000ae0800f430013e481ea3ea1e00008399d1000660241ac002a3e48500022080d427006f24802c08000f108002b3024e75001008005770d26b48074b2324c00b8217254011a10000b321e6e8803e08173570007b480520471d8007202a4140020cc680c00120800713b720c08052083350b0000b4800c08029ab01a0c48002080b2f9003c80804033a80000c20bdf043000004804c0800cf7086ab4824013695c03ced6766800a0080052f5a5f88802c0cc73000480800923079d2080040800277061c0880740807fc3002cf0812608009d958f90c804c080016f15bfc480081fafe400760800c41045150800e08bb7d50000748018084bb1b0000d480602b882c004208019c701414080040cd968006c08db1a3000060804e080223903393c8062209f0000e20357540038,
  0x801b8311a7ec803e05810000b23e3a3c04e20d3a68022e080b393002494802208026c301444880c608000351ebcac803208004b129cea880360810ba90000f480100861b4002007eeec006602b810007c080092306db48801e0226ec001a0802fed0027b880123c9b44000c16adf4001c080300d011dcc80f001b9e4001e08053e90003d8800203b30c00540537c4003c1453dc0082138750000608020c50673ec837e983f8802ca0800f31002f4c80c008003a904b1ec8012080006d062c10801a0805e73003e0c800410cca4003e13518800540802da10081d0802e027b1c016201f530005c0801efd0f89f8803a025f74001a2111300012080042d00f93480061b8fc000540800445065858806a096f0c001a358f7000360299fc00480810bbb0012ac80364bbd5803820f5544002a20e7100044,
  0x9f810001408002573fdd18801c0805ebb0010b080560812c4700133480460801b650bcb9880ce082464100046c80b802afcc02660a8860010ea68124018431dae4002a20f658005c100000bd3843080180845ff7000040809a0311f4001208007450088688020029548000a0800ffd00903c80d208009f76fd7d0809c07ae080164080296500941080d808005db05b7c080040800449036ac8801a0809c010002e4801c03ea0c01580800cf7008594807e099fba300002080403d88a0002008018fd1b1460807841e0d005a40560280018080008b03f198802acd83b40008080309100780480341eb04c00440811ac000608024d9099e4880340800071080019904ffb100025f5afc0052080188f05e368806c9b079000140800ed5049328804808008cb5f48c880ea08002d7014e94802292dd2000f80803aa5010e5080b274550c00145eeefc001608001b108006550084a9001e,
  0x3ba54c002624589000d80d9e8000180803611000c10801e06bf5c010608032f9007878813408445c90004a08018080030507231080780800b038f6780808a080015b08a49482eecaa35001200820bcd0005b080ae0800b111f404481507038a4000a080d84d0009c0800c08002d738c4a88018046338005a1421940008080d55900059c8048080214f035bf480281aa29400262672680042556c6c013c0801efd01f29c803c2bfc440006026fe8002002e31800be10e3240110081acdd0002d4804c0803745001e3c8012103590002a04ca040162080314500457882ea479654001e08013df0068d8801c08068ed01551080426ce34c001a080013d042dd8800a0810f610013ec805ca13af4000c3b5ad400220800b231b1170804808032ed0097e0816ad96ed400b208012cd065838802009264800ee0802a89006b9480a4080042d02099c80fa,
  0xf5e5001ee0800949056a74811208007c9553d108056080199301271c80ca058c50023c05a308001c080009707dfa080120f5acc000c082b0e1000654801e32c148004408028510cee6080420de6bc007e080002f08000a736542100d0080351d002b8080363a28c40026096eb4500002880164d1f9c0080080986b000adc8270081da7d0012748030080027707684c806a301368000234c81c00640800035060e64805008006830b2c6480120800a67015268812408179050022b081806c759001680800083d222208030080024130348080b0081c30f0000e080ac080061104693880180814ebb0008888038a60ec8001c08000590bfb508096210bf40114277ca4030c08022db13353c807e080e80700043880080650f800063c1d5c0010409854000c08002c504401c8032080139d0048508012059a74005e0801c2d014670802c11f728002a209dec005a0805b4b012110800a,
  0x801349011300804008001853f2e80804e763bfc0066081ad130002e8803808000c7080038b043eb9001e097d740054080259d08a83c801cdae9140056080098f004360801808079b100629080a008003f10372f08002083e35300019c806a080a27900b0b8807879df8801ac8be47001800800119675fd0800a0805f09000f54805c08034ff0005bc845608006479997a8810e080032b080041b00a84501a2080d2fb00031880083b3468003408077ad000c00802a05529c001808007bb73104c802a0bb96800080801fff020e48801003b508002c08007c308c0e0800c28caf8011808006539dd9888014d18d50004e074efc0010040fd40072081385f000750801e6fc4a400026f2110007c0801d1b031bd8806c3cd38000c6089bbbb00003c8054083f85d00009c80562b80e0001e08000c50823ac80a2282be000c4167bf800ce02926400b81fdacc007403cfec000a,
  0x377f5800d208000350560f4803237861000a202359c003c0800125080024b00f095002e080003508000651fa2c9006e08328bd00005c800c080467f00062c801c080568f00a164800201b1480012080b5ff000184809001a5e400a2081b5690001c080600804919000a0080280803dc9007170810408049370004d881ae33921c023c466f3402f805f91c002606bff8000c019e800016080e90b0018fc806208005c909491080281f76400012080006d0ab93c80d2085cc3b00016880da0808b5700ced4804608400570001f880b404a250000e08038a70024ac807628d598001408000591e1ae08072bb6a4400100c2844000c3dc614000c08000c708002091641250026081a8f90016608024080035b4e87c88042922ae40042080011b04d5d080180806113001460846050bb6001be08857c022008004cd01bec480360812d9d0000d880180b0b980014080e3110009e0801208f4361000014801e,
  0x80675101dad8807a01bc2c0034082242d0006fc80542db3dc0038089209300002c80880801c33002a6c813e1642080036100009d11481c803808013df0baf4c8004c6533400140802bcd0037f48034be625400bc039674003c0843b0b000044802e080141b002a788042080010f018d1480608cf244015e34023801da05522c006a04b87002480800f470238408036097264000608002f500e7e8800a36f684000e02fb88004002e8480042393a2c007808cc311000054811c01b6a4000643d7a0001e68cf9c002424e50c0126081b6c7000170802a080b0530004c48052c96978003001c458018808065a50003c8801002ddc800020801763004574803408100730005c480c67898d001b63db54c038a7a19f000804c5170005206476400921583a8006c08000f1080078b019f31005e08001851e7efc804e,
  0x80020b4999a080121449c4001c08040a3000a1480aa08071db006770804606651c00020801639006920805208004eb0193a480380802e85005e4c8028117bdc008a08002570800287013f9903b0026488002808001cd1e0498805c026f800040081d2c1000c00804a080a1fb0002a480340800e2f00f80480080800a7500197c800a2ffca0009c148f68000208003e508e7ec809a01dc70004408020ab00086880101e80b80048080134303cf78801e48ceac00301d02440066080051104be10800e080094f1f0fe480e208108430002d0806c08002f5009d3880e0080720700e168815c080353300082080cccf0b3800240801edd000dc0801205c2ac001608021dd013a10802a0a8389d00000c803008004a900738c8026080300100d4f08010b2521000ba06992402060800829044f3082760801f75000a2481920802eb10008c0802204295400148c338c00220806ac10151b0809c082f27b0008588060,
  0x1d6e040010af821c00440800eed00f1848070059d9c02c015ae2c0034080110b0031ec817a2ceb30005c080d0bd001d38841e08005cf004884800608000530800427067891005a080078d00f564803608012fd00171080ba0bf3c4000e08096a90111e0806417d2280008081bbb7000178800608002f503c40c8036080028d024f10806003f9b0002498de7800360801f3900241c806408005030dc5fc805008001e702479480723d7a50000c0800773012ad88136080279d000c3c80ec08015672aca2480b808030cb0025a480c20a78c0000c79bc38003c0802c9f000550801c2764f80024085695700021080da080dc85001214808808013af0b3304819a08000e9080011918321901140803445005e70802e080d577000654800803b314005208000e3034080802a0c1104001e080013d1a709080fc648978026608aefc02be08025cd007850805808002650b3700803608003f5008724800c08022a3028d4c806e,
  0x8001c120cd588022082d56b000354803007a1b4005c08095c0024080bbdb00607c80e8077f64002016e44c0004080023b21f6fc800e08016e500d51080522bf1ac0006081c5e90003c0805002fda0009a0800d8d0e63dc824008004b116c8e480fe08167270000b08040949410002036d03000de305abc0012080582b00091081ba0802ba300699c8002080337f001a08805e0804e7900890480200800223a42784801208031270014f88024080169302d0d08078080f50b00020080a805f150012c050818015608135a9000724800a080004904d8f88006084336300003c803c0c204c001e08031430054d88180080353b00244882760800b7b00d2cc80560d55c0015427b6b800c81d45480070459348001e463b6c004838a8040054055bfc003808001f3181c04801079827c002a0805d13003bd080200802527007750801e081533b0001ac808208004e1004110800e,
  0x45c80007008004250b796080604048e0002001cfa000480801c4b131ab0802408021b3052fa8803a080403f01f85480d8081dc4b00009c80080b59c401dea3c848031815e95800d805041801e603527400c60d086000267bc604001871204c00222ebde0000e9bb1cc00700af49400320850c290000808018080cdc10017508040084e63500003080201cb590007212d12c000a0c5b38001a0508dc001224d340006008019a3010a808144080094900e2d8806c080011b0357a0800a0800107080013900f0b50044783934007208693cb0001a080a83c07d0009407e9d802cc080da770077f0800a0800d8b0e6b748012080035f018018807e02f94c00c02c98a400140800593987d1c803449dcdc0042080063d00427880c008015bb00c46884760800265007984803008029210067848016c56f10001a0801d95000f5c802a,
  0x800dd3006a48803602152c01aa08049ab018338800402664001b227949c0328080674500065481680800283008bec814a02c8080062182b04009a0410d0003808004550262c0809a0800bb7198f248020080026b026c84c0760800fd12a54608008b526100078080006703b9208040080c7cf00012080261208fc001208035b700109080228891c4005618e20000fa05e0ec004a668c78003a3427ec006c08019b50470f4803e0803a5101f61081e62095c4006a0b265000cc1bfe28005c020bc0014a06b3140372080179500978880a2080002907cb1c800a080f7730008d080a80855b65000120803008007c99af74081260798b400542ef10400600476dc000e080008908000ad037511002208003351f47cc800c268854002408614d500012c802a3f43080008080122b004bc8800c0310f0000608075eb0048dc80ac0810d1b003cb480b6,
  0x80335b009acc804029b52400140802273000c34808e080009708eb18801e080124700c984804a0800337300158808408000c10e44308072080035501b05c8012265828000a080051705352c80442e5acc00303bf57c003608000fb2f0c80803a02b05c001409048400960800305080042d00642900be3eed4c000e59bee0016e08a351f000064807802fe5402da08028db00096083c80c7b10001e0817603000a6c801008025010030b4801808001371a1504802a080006b0800593024811001472cab80036077e94001e28f6a000767e86ac001e08002e700d7e88020164668001e08066730024c48118080ad5f00150c804e0801d95028710801a03b5fc00be0803059060fc0801808075a1000750801208002a50a0b54805a080032913e9a8800c0383a0000241d9040024080025101cbc4803c08054190183448034081dc41000264804e08052810086888054080ae4f005a908012036c3c0002,
  0x801a21180500801c082ea3f0001c880446296c000d62d15840158019ea400100801b8302f61c80120800065033660804e0800293a9e354800e0524a8003023d6c8006a030954000e1f6358002e75bf64003e172640001e0807033000b54803c0ba4640094080dd570004bc846a08851004e40800d79001ab8805408003e50133e0801208009591ab17c800836fe84001208092cb0038a8807e6f3c1c00040e2164001404e0dc0034080119b005dfc80086249d400220801273002d60806c26518800020a3924001640a478000802be28002a2a5a5c004e3ab1b8000c266bc0001e4bc04c0010080ab5b000e4c803608000b302a1f88056265ffc001c13b09c076231f170002a08006a10268a480020800025094a68806c33f860001c075d6800182e1f28004233c12c0014,
  0x1218c4002808004a31a921480062741880032080a7230073b480340800bf5034464807e083260b0002a0800261ad1400662a3bb0001c0bf47800a8080202700220880060800751afe96c80143b747c004c74fb44001262b6380140027b98009c080281b02672083ac0d48f80024022380002a080254f015654805a5d0dc800420803b2d02663481049ccc04002e08002d710497080680807f63000440801008005abcc91e08014bb0f88011e080085f002db4814008001c92eef6480ee01f020019aa467ec003410ae8c00180810e8f00014480064afda8003208005574724e4808408002390072ac8010ace72c00380801f970903148040080b56700014485240800e4b0a1864804027fd8c0020056914001c080107b02dd14804808007ed007c748036080c9df0001b08026080067f01256c802e0808f530002b880540804bad005d0081a01b0ec00060,
  0x18def0004a080775f0034b4805a5ed52800100800407a1ea58807212a29c016207f680002a0824f0700015c801804f82400920802345000db8810e0b39e406a008009fd01e1a480086dae9c005e083ba13000270801a2da66400220800dff0024d8803e56ae5c00120818de7001a48804239b554007207c630005808236d5000780800e0804cfd01117c801e0800b150068a8800608009ef011d148030230e34003417b16400260808ec700027880160800713030bc4803208059f300f6b880226f195c004408026cb002f3c801608012b9001980801e080160f23c0f4800e5bec980028080031305cce88054134b5000380857763000040838a0851b3300010c80be08001cd132e10805a10e8dc00320804111009028803a08002d7356d9c8134cc02a400ac097ed5700000c807892397c007e0c3ee802c61e043c00f008117d10008cc80100801d23000ad48014,
  0x80f87100082c804e0915a3300005080220806c0500a47c800e631390007e080640900bee480b8080590300e03485f00805713000d1c800c080340108a584800a0801a0300f9d8803e0803167003ecc803c37eab4001c040c2c000e08007d306ad30804e11eeec0016080393d002ef88036043ee4000cb055cc00209728240028080122300566480080800653d7729c803406a56c002a0805a9500e0e88032080059539f3bc807e080009d104ca88022021b04004408001e7080025902e38500480816c39000b2481200802cb700812c80340815d490006fc809c08001bb010cd4804808f5d790000548378080023300738c83aa63bc18014a200554000a084bbab00027080380800035080007140f781001c0802d61019218804e0801fa5000c6c800e08e3c4d00001080600802a6d046e10800a0803623001a7c800e0d78a0003a080008902a2f480022e9bc800240800cb502b8e08018080048b01bc70807c0949a550000188078a24b78009c,
  0x80245f045890800c08006bb0237b8809c0800101018100802a4257dc001e22a9500016080b6290075b4804a080040f00da50800c0801c190215988066080824f01186c80280eeb0c02ba0aee980054c11fe000040808e910073f880240800409092d308026080246b001eec80662467a8001e01ffdc0006cd753000184394800004081a5af000198801a089ab430000748004bc913c00420812d190000d88080068f18004e080049374ece4801c99c114005406753c000808019330076fc80c008004a901b7b480820801df900e9b88404080158f01d06082c403aa180028080491900235880060800c9d01353c801e0806a7501cc80800e403a540006188fd8001033862801d649f55c00043ab8ac01140802b550056f4803c08021c703a494805c4fca84006602a6a00040080238300b2e0800e0800b99025f848088b6771400900800d1f016fa48014,
  0x80392302a5dc809c02445c01160803ca700f67081602241f0030042465000600806ee9000510821c08002bd01f968802c082b05d000ca08030080bd59000140805a080016f01c5d4801e151fd00048035b40002815e790000208001a34591dc804ca4487c01040341fc003408008e9002f4c801e4ce79800e4080013d08001cf0319210020080016102432081a20e775c01940805ae50008b4829403967c007e085db5d000190811a0411d4003042c46c003032a724009a08006df0e4438801e419d9c014a08168530000a8802a08008cb02fed480360800167028f08800c0801cb50012c08008251590001e11527c001608005cf00589880f008025810080e8803c725f10001835de4000240815a51000168800e4b41ec004e6e46400076080ca8d006edc804a70e1c000e20804459011ea4830c4c269c02fa054c300026080026500f244802a,
  0x3e3e14003cd805ac00860800e590031e8800601de54005a0803e09004928803c0a80e0005a08000e34df91480280eb20c01e608061b5007cb0806c08252770002288014080051b06edb0800a173514000e33b3e0008a024cac00584a6de40068080041909ef7480be61af1000120802287086b1480260873e050000e0802a3db01c00b8082cd1d0002c4814608058d500037081e408018ad1a9748801a0d8f7c00ee08019330140b8800eb4f8a4000c061744002e743718000c08007790064b0812847110000f4080055107bb2880e65c10dc00e40745cc015c080002508002092f0ee500840801f85002f44803002639c00102cd6240068080b85500af84802808719b30000cc80680ef4ec002e080015d0240d88014080035f0086f080400645300092080a5a3000184809a080260f0aee58800608fa2400b0080e8e1002e3c8058080067f00879c8024,
  0x30f98001608008ad003654800808005a70bb9cc80040800295022d04802c40d7ac008808031430453b48060080164500920483c2080035f006f888076be3fd40018bb05cc00140818c9b0016fc801e059be800120800a61557c5480fc080af430017a483e20a5228003c080ca010085e08014027a18001801bc580064080005325bb408044059b28001e080159700175c800a0800c07913bd8807a08011630156ec80166c6738010808d3a80002080259700b41480640803ea100a794804a70f268000a080368f0162cc802406f0cc00848e896c00a20825063000150809c08001af06f018808008007d301b8a880220801b590a8ef481b820f03c001e74fca8004606b8d4000608005d521a1708018080166f0015c0804208000e51caea480980851f2f00008c84c222be980082080582d0070d48036080b6470003d8804826aca800300447a8002a080497300abe4803c,
  0x8011d11f13c48320080184d0e1754800604c1000016080107b0043bc803ed6574800a23c841401f003e79c001409e765d000014800a080011b10f5188062028b8c000608012bf001e38803c41e0700076080468b008274801a080028700cc50800a08096d10006848006080001f08000670ae5710018080083f83214080200801a230de800801e3a370c003a080014b080018d08361100d2a09f8c00f60803feb000540803608023330262d48002080006b0387708036079bf4002208000c70800167039661005c400678001e2e7fd4003408088ed00c50481f427a064046052044c03aa03b2b800040d56c0002618ff040042080065302ab308004038028006e08004250c5c0c80302501d40046080463903cd208008d66e5000605bb8b0001c0818d6d0004f8800ca6f98000060803a2700b52c803e08004270054e8803c0806157005f80801c08003cb06aab88018080007f035fb88038,
  0x160724000a01de2000cc08000a703a128807403a160007808bb50008a8beb44010e060a00000c120958005a0803f67002c24801802a5b400306cb28400b4045134007e0804faf0038c081d208002330079bc805a08305050007c881202a58980014190d8000c0080076d002600802e0804f87002544805ca14d5400840c36e6b000004806ad0971000c2902f5c0012082ffc5000458801209ef115000014809005d014001808074dd0015448054081abcd0003bc803c0b855c001c093864005c0800167080044f01b5b50114080100300d6b4806410d76c019e08000a7028d5880120c7a4c000e31d7e8000608000d301bcec80ae080788b008a10804008006d33342f080660754a400fc0b6b2c02b408ac10b00007c801008003c7064b54803e689ee80042084d61700004480180800d3f740654801e0803d73042e48800cc850c0003a,
  0x806d99000fcc801208c5405000018800649b7ec000e0804045000a30806402d678005a08000612130b48092045110000cab0518001608020b900fcb480420810d3f004398802c03aa30000c0f7e9800e208003770ec52c804408205330001dc8070041eec00029d66b8003c08002510c403080be045bf4005a080047f1508a083aa07e89c016608000e50800565034d4101b20803d7b0307cc801e2a6260003408000df040248802c1283e000c422f5480116081b98300038c805808006550568ec80208ae564003408001d302c55c802c0844a910000348016080100f0ae330800c080062b004db880080554d8001c08006f101233080c0169590000e082f9e3000914803008017a505de1480420661f000fa043d1c012608124450001508456080660100321c804e0804ea100d908800805d2d8004c317ac00006040e0c00780800fd1376194808a08000590b0df0803e,
  0x6d31800024bbe698007c087c13f0000c080060800e5704050c803c54c954002a08006a308006d90035e9001408ee400090043ea000b402a4280004080bf89000270800c168e88006e08003df009ac4801801e73c00227b949800ea09477c003212a990001608023ef010d648072606600006e0800a930048f480a6080074b056f28825801d6b8020608149990020a481060845f1700009080bc261db801b602b444013e08012af00175080280801a7b0008a080060808851004d348032262070000a08062fb01b354800608001a500a230803c08000839cfa68806608695990000cc809201e6580004080817d00036080200921913000020803c080028d01a7c880040229e0003652d454003808033cb00049480705c135400da08033410012b08222080389900384484d808011a10141e48036080170f015d50800c080bf39006b5880200800071237118c028022cf80066,
  0x80020b08e6e080300800649028c8080320800071025634805262df4800126d49940002080875b00a030802406fe480034080001308000431627e100320800cf73b29b480f401cd9400060800f291f9cf8801e08000670f945c802c055114001c1542b400120801229001ba8801802a078004e57b8ec00b00800d8744461482020917b8012c4387b0038a14e9ec00c00908aaf00003c800201a278002a04bae400100800511074bbc803c3abaec0032187388001c928b30000c05d138008008017b90ab4b8805408026d501ae10804c423228000c0805df10003c08048709f5001f2080156700747c801493e374001242668000481bb750003c0872f61000028801c0b1240002a081395d003ad480201dff84002a059398001208038410050a4801e0a847800b4080da5f00161084cc0800a1f0034f8820608009ef1f936c8036,
  0x80109d004ba8804a4d728400d208007370035608034080238f010d8880260800f29014f8480607e680c006a0800277074fb8802c1ac500001e4aa34c006c05381c002803ed6c001eac0860006e59f20c05ee080122300381880160f46bc03ae0800fb502ad2080d808003ad173c70800808000c72c55a08006119d1c00180802a2f0049e4801821434c001c0811d4f00378c80200a4c6c00660801a35000a70802e08001fd0099fc801e08008f9147fa8803008004cd02b218800c72f060001e01cb9c00308114dc00aa080097197c730802e08010c900171c8054080268101b69c8042081c4930012a88090110d18000e0800de502615c801608133bb0032408038080c2ff001310803c080105100e038806408001d31ad3308464469b58051c0812e870015d080060a498c008429c5ac00040816c670017f48018080977f00096c80142971f4000a082cf930001388054,
  0x80d50b000a40804e081731100010c820471e1a4000404104c0044097bbc02bc0800ed5048954802a13d7c00038029ed000b8026be00038080bf33001610802208004551a279480441551bc0040081e04900048c800604f998008038cc6800220800a7f00c4148002080090701a53080d25334a4015c084fdd700004c807802057c0028020c7c00c009a56c00240800a990228e48090032d24027e08016b5167b10817e11cf7c00120800dd366ae308014082d08006a080009d07b834805a0800125422100805c0803b7b00575880160800d2b0275ac80380801c2d002c148006080d187000160805e08003cbb07954806e08013ff00c35880c40de78000e0080036d99db408060067600018a0cb4b40218087ca7d00002c800a08026270005e8805008003b3015ed8804607b2c4004e080032b0069608024080d7d1000198802c02b6c00028026af0000c,
  0x19e40006a0800ddb0310ec8002034ec8000a081b0a100033c8020100424000a5b7d000054b6db8801460897ab700001c805408004cf012f4c801e0804d410005d8820a080357702fa94819208142630013f0801c10000171ec918802085a7880030080e2af0009388016080bf8d007eb4800608d73e900006080de080018d09b67c801e080144d007b48800e02578404509fc8540010093661500000c800608013370099c08014566d28003410b510005a0b8c44001e08023630116408042037074001808009772f2dc4805a0803b9b000fa880b604a11c0100229764033c1121c4009688d208000c080280d006450800208001cd892a14800c01e554002202f610003e0292ac000a080045d018240800c08d2b8002605196400120800f470019488036b177d400ba081f59b000358805e083b0ff000084805018a0dc001e09d9c000c0,
  0x2c3a800960208dc01e01d2504034c0800bb90373bc808a046bf000385b83e00034081ade3000528800e05d4fc0010095cf4003c0390e4001e081b20f00016880b62a9b54003411ae94001205ceb0008a0806f53001374821c1bcd4400842d5b4400240b723400b008004a3184acc801208003f1198490801608d4fa1000024800e035cd8003601ba7c003c398824002a02ab50024c08015cd0fca7880d81905f8003cbc83900004080207d0058c88006086093d00006c810e86b5c0004a061394006c0801cf90f8a348058080006d21d074807e080021d1ea338813a0809d5b002a6480644cdcac000211b04800180614780046020664005434677c00fe080044308006850081b90076089f03b00003c800c0800e710903fc807808002c508003970240250134436534023e022e9001801212f00038,
  0x8005c90305708002080a46300054480344ad8040036068b68002c0800427114bc0806008016932a1180804608002930dcb9c803816eba4001e0aeaa8002e1d4ad4000e08012793a65508030051730006462c4a8001e07c6a400122ec9f800b457d6e0001808000e3015e70803615ae5400fc080007112eea48084165a5c0002080d4f90005c0807814b370008a31ee2c00a88e75c4001607e3c0001a08191690011cc80705c04cc018e08017cb041030803c75783802d408955002c416d0280072821184000e105d5800185f45c8000c082b1690000e080d001ec000056080e3e1001ebc8064511d1c005409a554006e08007555dcbf8800a11562c001202e590000e085484b00016c81c2316b50004e080608500052c8120263edc003a0800989003d208020080062b012160803c,
  0x214cc001c047c640024080003509e5448024097378b00000c801a0280a0000c01ab78006408a59550000c08002197ad400461a8b30005401b43800c80874b8007008bfc0f000078817c59f92003220ae474004e044ac003f2080017541ac1c80220802db504243880380808c5d013cb880300800e7d0d40188010087eb15000048800808004b101e548802a0488bc00040814f53000c84800e04c460008803a4700006080127d0037ec80b4081ab9d00015c80080807187008d4480782fbab4000c0897df30000f4801c08030cb057174801e0800c5b5232f08080d5877000840801c09000f0880120a193c004808008f90147148006024ad80052070a1c01220801b3708fb608474080059500eee8801c0800dbd021e40809c08055fd0128e88134084b815000260833418cbe8008c02ab60001c0800949003e58800c080033d006690801402d1e8001c,
  0x37fd5800f05ea2c8001207164c002a586d10004e0826b57000924805a7b28200008090f2f5000010806a5f0e8c0096080be7500279080420926c9100003c800c08066470002ac8030146f0400f0023ba400180613a40014080119b000dcc807804ba04005808003cb00462c805a729108001408030d1004720806c6c621801260c8ffc00f40806a9100cce4802c080026508004eb00ec750016080430f00ddd08006052a94005acb1510004e1cc64400320433d0017e0801f1b0022ec801808b260d0000548054080028d00660c82125fc24800728cc3e4001208d0727000050800c0808f2d000f58805811ff5800300800ac10180a8805a06aa4c002a0805c870014a081b80800095080014b3bf471017417e83800fc67ad1001d40874cf300008880a838f3380078081e0a9000fc8808e082d4df000504804e19c3500048080246b00eb208002,
  0x800a81018ccc802617403800460238740066082149f0003c081b2080974300fa348268cb2a64026a08781930000488006212ff4007408009a30105f4801e7f9798003c08009770057d0805e57f81c003808008832bc24480360808f6900bcc880280809d9f00e838805608002ab016bac800c0803835000434800c01da04005e5e0d70015002e4700132080096b05337c80980abc2c00162bb4b000141ed7d8007e091664100001480127e74d8002a0800511034f9480280800133477e1c801877edac000e0820795000a48805a5f75d400282988cc000608011a5000d0880260c5480d000004804c1dada4005c0801d2301345c817a080177702d0388132082ca1300010c844a0806cc700b4e0821c25f8b80024081ad89000ce0800c080187d01f0b8805808045af003288800e09ae8c001c0b3c04005a0802e9d003390801214f55c005c057ecc0016,
  0x34b174000e085240002805bdd0007208004c114456480987b08a4001e0442a0005425df0800400be7b8016802aca800aa08008270a8e3c802a08005ad00de8084b00a8b6000360932fc004003408c00ccce7414001e080094f064f20801e080183500df148042081ac0f0007e0801808006df0148b0804808c6e3300006080540bb8a8001a18af1c00dc080183b001ee4804201fd8800260808153000224802a0ba338003c08bf10001601e87c00b0086fc55000184807e08036f70017a8805e5e7094018c0d521c029a08026b30023a081b21dfbcc007c0800f470036e483d80800bfb0372fc803820da9c0018080a0c90011748016080048b053028803608123e90007ec800208000e30734388030081b20500009880240800b0303d3d0802408168d90000c8801e0f364c00040837c010006b4801410c2a400060800ce30128908046,
  0x7ef2f00012081201700080c8058080003d052c2c80021ef5c800040ca110009e0802069011564824407635c001203d068012e05261c00a80e3864004e070ca001fe087b5090000348016082668002a08062d70009fc802a080046901c35080aad003e4002e065d60002a08027d1000a5c806c0801ec502664c80f208016af004bd08064028008000c095430005a08008a597ba8c802403800400125c6730008408016c30026e880da080124100104c800c48d74400280807121000fb4802c046a240006031858001e740cd4005e042ed0000e5d090400b80e21f40470084fec0142a8be2000e61552fc0022051ab00030080299b014790800208032c902668480100800de500396c804808002330370d480020805957000308801e36259c005801e9b400b00801faf131d1480d808108230026ec8010,
  0x80099b011e18805286d84c016a0690e00088080001156685082600863a3f000170800c08001391b807882aa379d7c012c086e41100006c801208008bdd29d088008080881f000268806001fbc80024092bd000ae03424400a6080bdb3000bb880d2375bf400a4401644008a38db38006008016db08bb088010060e5800440809635000400802e03c7d400de200001127c3d88158082c5fd0000f8808a0700240016083b9ad00031880800803419000548800c01efe0006408050ef00a5d881b2080510d0003dc83100a3614000808055c90254a4800c020f0c008e08108110003f080540800761002808807408001b7119840800a3b8c5c003808039bf0054c48004a7a0fc007e29a798005a05a3840062080112700254083100801a7d000ea080241f8288000c040740005c07cdc800100c6468004808001a500ade8802a080005908003d7044f7d00aa,
  0x83e8a300009c80120812e41000d20800211834c0016c59eb0003808000356f47808012080022d047da4803c08f0a402440291cc012802a98c025c0800bc300a50c814c08023530a8034806408055a900855c8002080092bb8e830805808000530d14c08026080015108002ef00ead500420803db50158f080a00290d0017646b9c4003c9a5bcc0016080013308002c5010fe1001208062d50175bc80183df41c0008086c39b0001f4800c0811ce90000d48058080015d032514805404abd400da08e4e77000038807608000c70bda74802608000e50755e0805e09191403b608000a3029b7882a62e4834006c145e5c00285a8f1c001e0800be1629f88800c08008e1001d10805a1316f400180895453000024802c1c4aec005a198d00000423b7580014128c900106d2ea0c00ba08725630000f08020024850007828b620003a1205ac008a0800067456be88020,
  0x80179505e3848058077b8c0152080002f08002510835a102b808014e700ee90802e080cabb00012c80ea0803541000e4080387719b00046268cd40066b29e780006020c340056350a4000ae0810b2f000afc800407329c0012080008308001df027fd9002603a27c00ac08007c90025bc8014080b0e1000dfc800a02dac800120805e07001d048018080007f08001610290650042080002508000292df481002c08006490ce7c880de0c07f401fc08024790031448044213f0400040814ddd000f24801e0fdfc800540bcd00001808bd1000c608001eb6a773c82760622c80432080017f00ce648006080044f02c358804e080119b1780d4800e671ad000480814513000220801808000710a63f0800608033f100709c80600800e71040dbc801604216800300ca96800320831a2d000064803a06294000480800b1500d89080440798b800480857de700011881263870c401620a088230000088022,
  0x834e7f000378806e08bec6100003480062454500058ce8140000608029a70a81bc804440ae1c004e080046335c9b080e8532740015c08004cd101b9880f0080134513666881160800347393d9c80462d099005009f505000047dce980066080116300219c8006085f6330000f0804a709304006ac35988001e30062400200818ec0006080b663008ae0802a0800c1100832c802808029830010a48020b9fbb400a608004b10453f0801e0800d01002afc801a080398b01a8008012080dde90001848066080155f02435080e4143d28020aa8ea64002840827c003c0808fe10019d482ac22821c002c01b7dc002808002933109148050023a5c004e0801e170016d0801c3ff888002a08000bf05f67c8018080059f00f5c480a426faa4025ca20414004433d13c02b603f780000e07ed34000a08001cd00d5f0800c082d5930000788002,
  0x8000c508001eb15f92500140945dc000408006f7002604808419323c00a23e29e0005008005b30061408210081a600294080d76b006388851c0821ea50010c0803408013af1679e880360800b9901727480180b8aac00184cd52c0006081fff3000180800e848894000c0804ac300030480120890d91000038801c575670002009cb4bd00001080760803ec900092480620802e8507870080340802fd1064de880185750b8001208000bf08eca4800816bfac003a06b7c0002c08024dd0907d88016081de550009fc8012080095506c9d8804e080042d02097c805c054a9400e8967be400da08000f108005cb02734106e808000353376b0804a0800ec30aa204804c080071f0031ec804a2b32d0003a08030b900a0d48134b70ee4000c080ab5b0018ac8016080019908002c502c071001a0801d5312983c803401beac003c2b5894000237a60800282e39f8001e080170f17d1ec80aa08065a1000a5880a0,
  0x14b22000522f38ec006e0917553000020840c080def500013880a20805f3b003f0c81e8081a4c10004ac800c080094d00b84c802a1879a800520800abdb19834805a08041ab02fd90815c080071f0ea108818808028bd002a68807e03c1cc004605bc20004422a848002e080eccf006d2c801a0330680036080f76300055c801e0813c97001a6080280800071045cf08042080492b00d14c805408001bb0183fc806c08000b31224fc819210f458006203cf34001e069218007e0fecec006a0801271004b4880240820ac70000f0800876bbc0002a2ea3ec014e08058ab02a1b0827c080c103004d58800e0227bc01aa08006850d2a7881304a1558011c0850f530002b0809c02e8b80058080094d1b72a88008d381780018080634301e448802244943c0092080006702efc0800a08003297761e4803616dc4000680c2b90001e084161b00034c80281f92540084,
  0x302b2c00aa080a1ad002dc88364080125300c7e0802409b209f0000188012051984004492a43c010810400c04684789cc00c00804fff00bfd4803c080059514983c803608003a90050d880842547200034080650b002088802a0817ef9000414803608017b30275b88006440754000605da20002a0dbd74001e04023000600826500024080122923e0c8802c5eccf0000c198bd8002a1f06240084082998300059c801c0800449004134804e9d825802b40800061105b0080be0a524c045208009770102e080d60836bdd0000fc80020810d000280807a2300fea0801a60386c00220927d80038231ec80040035028009c4dd3c000260225f4001808075b9003164801297b3a000a03c9ba0002a08086390036548038080e91700589c80520801d7d0151f8802a10ade400021279a00054086c2c5000098800c,
  0x8002650a86688306080563f001e7480b808042c500a67480120273a8004a08002a50095d482bcb0be0c01460800fef0031108018b0fec0001c03f85800623e5fe4009408f7e40002088dc190000288040080178d048a6880140801d89014d5080460ed47400381dffec0040082252b0007a480420816e5b0000f08036080009502f7e48014824264002208287510001c8808c080c9bf0002008004239a180030080010f08001b706b50900b40801c4f012cf0801208001850999fc805008019b50f086c802e02b8f004b880546003900801ca50b908080221c1bbc000c080045d00d41c8080080062f01addc80a20846fb10000a08040080a3db0007e0803c0800397070db8801a2d98bc000408723a70000248042080138b00ccd880360800bdd00e8a48036080002b08002ef05fd31005a021d7400060813fed003d50806208009ad00313480125f2d7800461124ac0026080246b001370805e08195790004d4806c,
  0x800071073db48012450f100012c31634001e9b6c50007c081292f00013880080801aff03a0e8805a08001510f5474800a0800d790177008014021098000c0301c0001c34b8b800c045ca9801e008002810724688012080003b9c363c802008016250ab67480343db1a4002c41588c00360d4098003c0800e21531a40801c4b133805ee0815e3b0000e4800608255010004e08008074b100030223c1000341f98a800300811629001e78801408002e70053c0801202792c00060d711000240801e3d00773880180b8c4800189b490800a208a9c9100008c80460800bcb04c7e880360820cd10000cc816e080e4a9005550802003d6f000527d13e4007e1d367000020f37ac00fc0800347078e5c8054029c4400360800871264d6080be0801345004be4803808024d900491c806a025ce0005a08021fb0179c480ae14a6f00074,
  0x4afb78001c0801ad7041f70803ed7030c01ba080078b0028e0803c080015d0170288002dcbb5c001e0800abd026248805422bc40029e0800a8b00390c82009b7f1c00120800833008ea0802e080ef9f00036c80061262b8000e03914c0006080065b090d30802808000110d200085160bd24c01640bf5c4001608008c30196e0800c0803fbf0009a88006b2ab5c001a080005908001010783290042116944000c080038b08005e7009725001c1ce2c40054080014b046dc480e60802881080240802e0889b490000b4802002537c000a080474b001230803206228401a20807a4b00412880720800139080020b00decd009c08008ad04ceb4804416157c0018080123103de4c803c0811227000efc800c080d82b00019c801c080022d080041902580d01be2f3bd000161a861405ca056eb0001a42bee400601d4134001c3c1674002a08000171c59f0801a0cc40c00480824701000a84803c,
  0x85f66b0000f0806e23b93c001e08dffff000028803408060bb001650802a08005950b169c8090cdd51400480803d3702de4c8054031b9c00ec080006702fbac81260802ccb0005608094033198015e0890f2b00010c816008014e7044d84801a0350480022067d94005633dc180250080289704987881ce20892c000e080018508bc00801608000b50fac448026036cf8000408207f5000480802a16497c001405714c0042080037700d480807008000bf08000c509ca2100b62d287c00960b4b79d00000880726d2ed4004008001b70127ec81d4080ce4d00263481880728b4006008000b30800175019bc5000a080004714770880060538bc00260802cad0628c080ac0800fef0096d8804208000490f5c94803e9dead8001c12561003c2082d9d90000748028080144528344c803c068b4400440800dfd16ddac804e08008db002fc0801803a87000520800e6b01c26c807e080001f0867908014,
  0x22a160001e08003f10200dc81464b75f8023e1de734000e080856d0005c080160800ce5093c9c80cc19f20c0036080e09f000270832c07f82801bca6bc40000408025130010f8802408021b31143f0801e08003b906f2c4806001dfc4006627403800200cbaf80054d1bac000180801d6900fcb080580337200008686f30005e0834e6700054c806c3c387c003008090af00114c801a0800a8101a3988004080069d00a020806e080224f123eec80360800a3100fdb88148031a88000e0849c9300030480403407ac00680800f6b00bda485ca0832d85000968815c080071f00a6d0808a0800115cc03bc804e0338e000220800ceb00e46c80ce03a600002e0a2e1c007253b2c000540801871000a9880080803b1b002698800a08072e3000b0480120801b050148b0801804a0a0002a0a23fc000e3bf8100010052dd000ec080e1890004d88064,
  0x8017cb0053b8800208003b90e455c803608052b1009e6880180fe1e8002a08002337fca9c8034057bdc0030cfcbdc00022fa028004e0800b8d00418c801e849310000c094ee800a00800bb902b69880b408000295fb350801e080634301581c8026080002f0800503067d69001202152400b46ba8fc0010080199703363c804e0802dd30043e080d202eecc001e08002a506804080f005d9600008080125343c790812c32ecb802dc08a74003306248200010080368b0165c0800808016ed00551080a608267530006b4806008004fd07340480120836a4f000480809608245890000848020080114007e08002a50f372880281ab0080032126c04003a080177b005d308006080184d015774803208001a502108080a636405c0054080232f0059f480ba043d28006202a554003609ea28001c08007f7087c30800c08010b1237c48803009d0f800361104240096,
  0x821b8100029c809a031788001e0800ad9007bb48014080973900db7c807802a32c0028030e64005c193ad40028080010f0d8e648026080042d0069e080060457c4005408017950145fc80a608030670073e0828a1134140396089a43b00002080420801c9902a4b481300802fa5094e2481280826777000f94800c488c44003c08005290031c4800408014e3007074801e08004274e33a8805a2901cc00060803bd701b0a8801408ec9cf00005080120801feb015d0480543d61cc002e38206800600806511015eb880802867780064289e0000080eabf00064088bba3000078809008026ad00076880300800685049968803806c1e8002e0804eaf0278ac80180801885000e94805608003597eee00800a080704f0018fc8006080008308000951e79e1001805775001207af8b0003082005002240800665011e58808e01b15c00c60802983000660845c0812ec9000f188054080000b2cd9c0803c,
  0x8baad30000788086081acad001114801e084c5c5000070820408001070800551015389005264c17c00c804273c001c08029e30008348072a66518001e2ae37c00da0815073001528802e03b9040042555c180078080122b00a338801406da300030773e30001008000a30800137097fb1003c0809bf9006f4880560802c810022b482d0930ed400cc470fe400549bed140016088bf9f000060803c78b088006c024a5000320806cfd0007548058bb0f4400fc7ed89c00b00cb11110000048036064fa80138047a0800ba0ebfb401c072f2dc000c01bc24000c080006108000a3704ab5002a080421901f6b0807e080006d254acc8002178eb003fa080033512636c80360800049080005907e8710038ab33800040043e0000c208381b500077c806a082341d00037880e40802b690066608012636c6c009637dbb00072db7524001e085b2350002708032,
  0x801855004efc801e08174eb0000f081e8080ddab00026080c031a7e005d60816e0500025c8120458054002454f44c00601b13e40010020e2c001e08001dfc92610800e08ddf4d00004c80820204f0001208005cb033204806e14245000663ca694001c21eb14003c080075719c3ec8060080e95f000f0c80360803d0301a988802a0800dff4fe204801e089cbdb0000488018080290301183880b408000b308004d504b42100e008008bd21dee0802417b4f80018c18a78003a08003fd4a6eec8008162244001e08005c9dbe01880a00984d8010a080038f003f2c81f802f414005e32695800a80b5ba8001e0800aa9002cc48096862590007202e2b40018ca54ec02de01d02000c00803d2100196080c6777fec00880735540002424640003408000a3080063d01ca89002a399e7c00922c5a600048088ff000100802113000b70800c,
  0x8176930009f080560fa3c400283b12c4007408578bf0000648046080629f02706080b60806485000b6c8006770d38003c080cd25001a3080882dd1a001b879d3b007c25d52b40064080056500461480022d2f6000468e749c006008003f508006cd004b85001e08000ef573858800c08302dd000780800808000c13d5fd0802882b960004203b2ec0024080058f7c662c80260a76fa100000880180800655516ed8800c080018512e8c0801e0803ba70004f4800408039e505c96480500803f6700fed4805e0801979028c20800c0800ac100295880060800e8f00909c803c0800481007fbc801e47c5980078080d837003f48803c080010119b36080a20c2a84008a0809fdf004a88801e0800ab508a174809608000bf2cc220801408000c7528b1880040f2070004240b38400186b607c0024080228508f034801817bb5400260803e11002e8880e4815fb0000403ef8800786e6ad80006,
  0x8065a5000460807608027af0007ec801808016e101155c80120800ce306d920800866631000a60800d1f00240c80b4523dc4002c209fd400ca46ce90000cc93ac8002008002f901fca8809a0802627021c2480e03ce3fc004633bd4803aa08ba8350000148018080b9d100057480c60a412d700000880c4020ac00018072ed0014602cb24000a0800bfb016b90800c080285d0030488030328308000e0800db701132c80d808003fb474f2c801e0350f0005408470e1000058802aad419c004c083beab00003c800c2481e40062080c8e700848080dc8474e800080b9188039a084708f0003fc83b629768800540800cf71ae490802e08005ab2af95480180a55940036080035912fcd88138a8bf88003e08031ed00344c801e08004c102fb1080160235440024080fc95002f94802608e5b00066c534c400180800f5301d97480040c5ebc001e,
  0x800065024e0080220803b5900c81c803888115c00280800a75001914800c089a0c002a899f7000ba0b7c3c01ca080800300026881061979040014080290300832c80040ae1ec000e42ccd0009a0881f40066080052923ad508014080b91d009b4881200404f801fc0800a7f3565b082be0803b11007adc8188083d5c00040611dc000e08046b1045fe08028144d500026138b5c00dc2673fc00260acd800042b1d27c00dc0801a510019d480240d49f4003217b0d8001c08011c50095a0809208007c91e142c80060803161013ab080760b112c000c062b7400b6b99bc0001608006a3002c94801e29fd78001a04987c01ce0800aab0a7d0881505b937803300802afb07fd1882020801d750359c4800208018b3000c808028246f30003008571c3000030802008090c5011f30800a04ff7400662a2a300008,
  0x8001670610d485e231cf5003260800773266ccc801608000e5080010f0183d9007407c1b000341a5d88002c1e11f0004208005c90094ac803c0812a510006a48036080092f47144880180654080022080292300f87c801a031ee0001847a5b000063b6c54001608001c900b1a8803c08015d7008340801808004cd9a1f70802c7e64e80054200930002e0800551003c24801e080b9a70051a8801a133d2c000a081b713000db0802c08002e301b158805e080281b02c88c803c080ca9d000444806e0800fa3000e68821c0807ced00215081fe0805f7b00f22480a820e5a4014a08000c10d7a50801605237400ba081b025000090820c1d5c58018c08000fb03fee0800664c8ac0024021304000a082ba0300070880140800067045650801c08cb08003c08000d301fb60802408005add4cd48805408371c5000150800608000e5080028d033b4d0006080016701abf88012afa8740060081494b000d74801a,
  0x109d5000de080089bbbeaf480ca08000c101eba08044107318001e0802cad01e9ec8028059484000e080156b1590b08046080101f000eac805a080b1bf0003308146080042d08058480b2ac62c00104080020b0bade8807c0839e510000c0815e6f00ac008801aeec0036cdcfc8001e0dc8cc002002acac009608016af015e2080220a1a4a100000c800e08470000c00b408000b436056801fe08076f1016fcc80240807633000d0c8028080a463001a7c80206191a4007008018b900318c805a07f230001a0831ddb00026c823808341870001bc803e080010d01199081f26d11d4002e0800125045ed0808a0805f65010d6480260801f850fe4708070081ac47000090805608018ad001e0480160800599029bf8804e464dfc004a158db8001c08004d502c790803008000b5059bb080925dd86400284c2b7c00260f4c7000c0598630004e081b761001b048100,
  0x80566b0063fc800e0800c5f80bd98806c2af1c0003a5655e404280806fcb00085481b499954c001a173660001808035bf00467080040800e350af908805ad2b2bc002601d038000422a82000420800665750684810ea5ca80000eb5466c002e08000a317b308807a080297506253c80347f56540024080f1150029048062080121f00d820805a0801d7b0009a483ae0801541090290801c1fe2e8002a08000a71cf674805c99029c00b20816769001d88804a086ea3d000074805a12faa0001008000490a1b8080120814329002b2c8024045c6c00429c9ff0008a0800cc701c56c800608083d70128d0805407300800fc080009d079950801eabca5c00c80800e3b0188e4807c080089fb2ca7c82340c945c00060810345000a988080239888001e08a10e900001c80480800191010b7c806c0848d1500037c80c408021f1012c24800e081834100035082e0080060700a2908050,
  0x8140db001e6c801e08006a31db980800c08006c5016db880321f0f0c00300b56ac00160875b8033c43ce000092da18840072080091d15093881420807c73000204819a9c85400010054f6000b664ea3400460b4df80012082100500030c804410ec040070080042507254c801855e84c000e02e730001008017bf014df080140360f8001e05b72c00304fd2040016a245c0003c23bff8005408002694562a0803c09889801a60800e5d0067848220080094f0abd5c81be0bdce0010804345000ea0802e9d0008b482820802921004f88801cbbbd80000e18e27c003a21e0d000180815b33002ac08012043d7c0012080017500c37880180ef59800060812619000564803c359db40020080db6b00386c802408e16eb00001c80040800455004e9c8102080313902fdf080320b767400703082ec009c,
  0x95061300002c82f466046c04d84a55540024214044003c0801c3d01845c80540486cc00060800529915d20802c2633480018080179f000ea8807c4c88a0000c08094a5001f38804a080d69d0044cc80720800337007010802a08068ed0015148040080290501658480422de9b8002404137000720801ead00296480080800f3101f664803a036678000c375bd0003c08004a3007038805608142810025cc80463f4b00002008030370006408012292b940018c26fd4001c08029e90024cc8018abb9940024080fc73000a14801e080da7b0007808036097adc00ba080008b035520813401dca8020a080204d002bfc813e080a90700050882041c13600010144d8000500800313007b2080460800dab065d9c80960802a5f0054d880ea0efa0c003802105c00d21958c00064080b5d5000168805a03d6440054bf3ea400182a237c0018,
  0x3b29680008080052f288868800c08007d300d09080702070f0001a084add30000dc803c41b324003602e7380024080001d08005030a22b1000a0802ce9001194802641fc90001e080284900b7dc80100801fa500075c801208ee300026418ad400120800bc3606380800c928e9800340800115098400806e080090505dd4c8012080008385b100810e0553340004080103d00117c827e080061700902081c89bc1b0000c023f7800300802e190064a880be080950500a94482de0856a000160366cc002c48bc2c00f608016c30027508060080010114b6d08016087a2a500002480068b0818003610dafc006e32aa90002808c5c4b000060801294d61c000e054320001c7ece2800e423d2a0003c080007101fe78812e12d95400302854c400342f454c001a0802135000e3080400802beb0005d0802a031df4005a269a18000e,
  0x7885b80048d43578003c25d7d0002208018d101e534805a080041902deb8803203afdc000a0801bc500144080740c9568006c067d00005e045e4c006e23f228018c4196b000360807e730008bc83eec3cbb8003c1240b0000c09481800621bccac001093722400783b3c64014a147f90007880832000ea3a604400660800f2903e58080260800923001dfc804205bcd000401a14b0001e20958c002a59826000c20521ec00300806d4f00514c801c08285f700012c805a08001f76044108020082bfd30000d080a8080279d0026c0801e080058f0b7034804e0800d1f0434d880062c7a240042086debf00011882da0f918c04d0080f5950005d4806a0801e2b0041708002027ed40072080016701ae48804c2f8230001208012af027f3c800202046800540e89a000100ac4400084,
  0xa33494004a2436b8004808009a30218d8801e1d3b9c0040020f4c00060803ec3039b10800619995c000c08006170070ec815e02615000b278cc9c00780249b40152030298007c03870002f008049e700f86080060825cf9000104804608033b900b1a88012081fe7f000174802a06b67000500800a81098d5080b448429800184b7b8802928b893c01d60801e0706ba8880520800c610ca6bc808a08001675ca8d080500df330002e037a34000e021518001c09d80000301d0160001408203e70003f880480813e01000c08803a44832c006615d6c801160b1dcc00b4360e24020801e6b401a60802f41004ad880280808fab0018d88032080822500611c80700800869168204811a4c53300060080028306801080d208001c98aab2482c0215a7c004e091991d000010802e0467c4001e080df990003a88050,
  0x8002ef024fd8807a0801a050034e48012061790001601d844001408a44670000dc801e080b0bf001f408048dbd97000700526b000366625d4029008010a301ef2c864808002a101b05c800c1fb284001005d35400440cc9751000004800c08127b70013c4801c0d097400667c5df8001205cf7c001414f93c006411292c003e080202d00165880163f077400060804ccd02e110802408b6f6f00001880120805a85002c1c801e14c86800aa15b62c002408626db0000c48096080092b0187a080102817000030361da000960800a81b1618c802a080a7e30017a080803f27e000c402512800ec08010bb0461c08178c06cf000082542400070080f3af0001e080180801ac90cd590800e9c633401b40fe58c00ec085174014a046dc0026e0b484c004e0800191009fd8805c0220f00048080052900e8008022,
  0x80064d00bc2881d608031a900082c844a53c438009408161210000c080144d1bf80036242024000a08d0c5b000048800c0842df90001808018b949f0003801bbe0004208003fb1d6d5c80540899b4003c11413c0022080006d08000710a951900068907e400d801ba4400c619f170005a02fe8c00aa0805945004bb88036080492b00e2e4806406870c00200823ffb0005ec806a08231cd0001e0802c0800ceb01a5e8800a08053870016748074080023319eac480d608016d3096f608026091641d00004c801c080c56b002634800c080188f11e77c80d2c17ee0001a0806f53003b8480ba5d7c7802a60a6dcc01b0143fe4020e08000b508004ff015631001e07cf74004a09a7587000020827008033d3010700800a03e28c003c0800c31746ebc8042080259f093150807403bee800280801733000ac880480807a05001d2880060a35a1100000c801e080f8ef0004208024044d780018,
  0x5cbeb40098080071f011adc80040800fbb003eac80960801a8900e928803208002e314fad4801608002f5041a78802004c8280028080004706edd880020ce7ec00400831b8f00048c803208053f500e9f080fc08059030010b8800a0800f2500b61c800201a3c00028080ca8d0018f080ce0d6a5c009676c6d801860800823005d94826e30264004940802329009d7880061dc2b4000608009e3004000807c080037304a3b8801a0cad440004075aa40024081f6f9000d8c802c08596350000c4800a5ee4c8000208288c100062c803a080890b0017a0800203929c004001ac94000e0800355004300801001cda0003808016f905a050802a0bc85270000048064081000300059480a80ac29c0002024200002e0611f40014562d9c008e080013d017ca0803e080f2bd00077c808408051170007ac8012081da05000218803c080006b18b240801610419c006c0802c09000714814a,
  0x800955499938808a08022730cb1e4800823ef4c002a1c4a1000d00801511216e70809601fbe40012123780000e0805efd00f7dc805208016150a50c080560808dd90022248034080d5df000aec8014ae1d14001c3385ec007a080585d029ee8806c0801b2511c38080300804aef00b5a0809c08095b90048c8801e0807151000634831c08387401f40c9a04005e9d1b5000ae080030519482c808c08000bf08001a303196d0028082399b00039c801a0801ce100c03880306195f800e881718800789c1d88002408003a912e4908036080e6ab0003e482fc08031c30040548028080010d10209c805a080003b1aaac8804a080e1c10042d4804c1118c4001a0a573ff000008800608004ff015554801803f7ac00227399c800540800161113e8085882551b000142099080006080074502521c8036080c005005990801640c20c000209180bb000020802e08436490004a480ea080063d02fb50805a,
  0x10e6e0000405e968005a0800b99015fb4800e0800377012ed8805ac35df400400403a4006208002c508006b90054b1003a0804d83005a2482221eb17800800816e2b00042883fcd92da00030080073703958082ca080184d0032ec801c080207d17169c802408004c7265dac800608000b302cbe080140801b55005d8880420801e7100076c80ae080016708001cd01fda90010080094d80d3d88030080153d065088803230a2ec002e08000bf06eaa8803022ed080014022bb0001620f3340012080006708002391c1341001e27f75c000210cf0000400809161004c808020080040f9ce1408082080110502e5cc8032080023b057d78808e0f0da400088e24ac00341323cc002408000b301f8fc80d4080230901624c81c20803cf70007d0803408000b5b58af8810a4e881c0070080011b00e0c482300801aad05de448076081755d00097881da08016bd011ed4803008e056900003c8048080071f11f4fc807412a2a4015a,
  0x2a4e40034808013270098908010080004f03ae30800c0c3768004e0814add001a04800c1356cc007808ce4400500804c1b0004b482f8080cef5001adc8050080051701be5c8006080ffa700177880840c869000580802c870061e0800c080051b02e8d880902e24680038bb6c2800f437f830002c1b3da8002a0800061080008306034d00a00808ba900021c808a0800d21175cb081327f9344001409539c004208000970283c0803608040df016b04809056f17401125e3a1000c802f680001660a7f4000e080732b00275880340801e3d10ec308264080161b001c0883d201d394006c0800d8706759c800608008054cb4808026036e7400300824d070001f4804802356c0030276b2c001e080158f003c28800408fd573000060805004f30000185e4b9000040801efd000b28800c0f4e300024021b8800140800107011440800414a1f800ec,
  0x1723a400380800095080019101ff550036080010d0497d8801c079440000808018eb0009b080660d3e34001c06129c001e0840b250004b08012080e7df0002c4801a039ed8003c08057d10008608028180000d64c0b0c26a0805b4900393c80600f228c00320801b370055d8804613113c005008e09c03600278240256240cc000840b89680038082f5d30000888028020178000208011ef23693c803a0800f2502d6008020579040001c084a9800200803b39016378801c0802a6d0a15b08020080021d05c53080183942e000dc080003b061c68800850b2380010036d380296091df3500001480840328dc004807118c0030080a7b900057480162c1138005a094daeb0000248006080856d0038b88098523cb8000c08015f7005ea080580d2630002053b7b0001c21bb6800240805f5d01053080020800bc300d304805209628801c4,
  0xb001b800340ff1e0001467a908000c1d23a0000c081138900021880106cbcb800aa6a98d401a403832401123c802800685911a8003408192130000f080260808f5300b854802a0801d99001a9080040808fef004c088026082dc550001e48016034b90001289b70400020800137031ca88166080018d06b874805a080016f080037100f139023603652c03de0800d4f002680803409e4a80050096118001c0800443047940800c896778008408003a90068a080380818af7000110802e,
]

theorem S0 : RSFrame.seg 52999982000000 52999982997416 0x410400000110541154410515550551554515515554155555515455514455555515555114515514514415554505504514555154554554511455514554154515555150510554515555554515551515555514555555515555514555545514554454555515504454154555515515554554555514515514514541555555554554515555515515555555555555545555555554415555554515514555455554555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555551515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999981991808 0x0 D0 7526 = true := by decide +kernel

theorem F : RSFrame.finOK 52999982000000 52999983000000 52999982997416 0x410400000110541154410515550551554515515554155555515455514455555515555114515514514415554505504514555154554554511455514554154515555150510554515555554515551515555514555555515555514555545514554454555515504454154555515515554554555514515514514541555555554554515555515515555555555555545555555554415555554515514555455554555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555551515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999982 * 1000000 ≤ n → n < 52999983 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999982000000 52999981991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999982 <= b) (hhi : b < 52999983) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999982 52999983 RSData.cov b hb hlo hhi
