-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_58_b52065473
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:12:23.517234+00:00
-- url     : https://prove2.me/submissions/3bc1b8d2-1858-407b-a232-d19d7194ff2a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065473. Every even n in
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
  0x61456800020536e40064080041b116184800808c1fb7000014803a0aec48003626c304048e080093500be308024028fe80316a5fc5400180804d410018b480720820e550001f8800c0ef0d00008735da000880800b8d42d770801a04e0bc007e09dc60008a0800c61005cec80220800d032a5bf8801a1bc71c000c080094f0412e4800409374400060218b800123ad154001e0804f2d011bc880fc2ca8d000087200800024389e1800c6434b2400420832165000068800c0807fc90066d0806c08007f7011f4880060847ac000402535c005a20a810006008002832921d0806c08015c10a5d68801258221c0002081a0c5000e90804e082324b00049c802820619c001e0817c59000708803c0755d000024014bc003a08001c91a49d880020808d7100a5ac801208001fd4115908016080004f080013d0a728d003e671e281628,
  0x80e90f000c30804439d0b800f40800a990070208120080071300e2e0803e76e8a4014a392930001c0e81e8048c44b500018c080047f0057a8802a0800773002a9c800c1fdcdc002c16d41c002409b444003a152118004e6e4114004402842c0042080002b080002f06254140600800ec300140080ae01ec04005408016150015ac80100802e5b01167c802408000e508000e91e4b3d0014b386fc002208019fd1b7458801a0801d3f005ec4803c0800ac10030ac806c081d9b30016cc8022b190600032081222700013c80f00805a010004948030082aa2700044c803a0802b3d0006d8810a080e5cf00018487120a101000740db17800301a16c8002808002091890788038447ff8007808006c50356c88046093d6e700000c804e081293100129080120801273006a2c800221f5f8000c080bdef0001f0800a4b9cb40096080006505fd30802c20a06800780bff380160,
  0x6f56400aa080016f024028804202c12c0064082acad000054819a08000971548c883360816d71000a6481a490e0840036080507702b628805843bfd800021b5c140010019b540018081c23100015c801201e240003e0f1ef400d008a322b00009c81100911bc01dea4014800300ef9e8002c033eb0000650099c000a30fcf00030079470000e0808c5300045480c4080f7bb000114800c0524f4003237933002c8080116305e0e0817c02c22801b02bd0c8001e05d96400900806e77003a1c800408000b50194ac800c0897537000024802c03aabc000c3526f4008a099ed80052042f5400d20800833004ec0800c0804787003078801464c48000340800fef05b818801e080637100501c804258e55800621366b4007014c10c008a13992000060814aa9000324800e090e780034,
  0x251fc00dc091bcc024c08034af00aeb48164087964013c080ea7d004ac480680817a53000c2c80300811a1f001994801e0800cf103c680804c2d8bc803d406d1c0002208007b500696c8030080004728c1ac800e025280001205fa440082084b28003204610c00160805d17023b38802408000a70a758080c20805f9900133c80044358340024080aa4d0003cc8026080023b21b5a08042847edc006608000490c9130800408e095d000018804a08f5a9700001c81bc0801549041bb4812040ec8c026e08005150193e080b6424c3c0024080ac8b0001f4802a093cb8005a11e244003a080062301473080200800ffb002db0803a0723e40102080fc730008b8801e08040df0005f48006080006b04ce30805613656402c402221c01720801ca5022518806008026ad004f988032083910f00013c80068242b8006439a620003c081e053000708801e0247d40048,
  0x801e9500b680812c080025701e898801c08012c119d67080188ee8400006080011b05e914801e4c0d28000c08020470010e0802c08002b30800301016fd9005a1f9ccc003a0a43a00006080161323718c801a08013f30012e0806408016071522f88006081719d00111c80026aad6800de084e9f50003a4810e04531000580b72400014868018002e0800f4006601f1d00012080033700543c80320808609000f588432081467b001ef480d2b7d420001c08010af001068809e082589d000074800a080609d002d48801e0989abd00000c809c4a688c00620457a001c808013690025108028d66a4000140806139001d68804009c6d800a808000430ba7988072080035b007bcc810e210d38003808000471474188028080465d0209b8800c0800059178cb080080254e0007c0800e210047288062392cd4002a020c50006a0801b9d00c8dc8054082ad33000084804a0421c000a2,
  0x800e7116e9cc800605c25000060802d4300438c80f608009250bd948802c080080f003e2080721e4c6c008e08149a7003660800e0802e5703069480222c688000503d102000460806f8f005a54801a5d0b2000421936c40046080006105aa50805a02a9cc00861534f0022207b37c03de0804d6b0086b081e008009e300a8708034080174102a9788014a89b00006a08003cb869a548018046a04001a3e9f38002208002ef005ff480300e05ec008a4fdf70000c0801f0f006888804e72dbb4000602fe50000e0279bc00700803fe90016bc8068080be0900106c800a04b3900038073f00003a0802e330029348036080006d29be608012080119b02cde4800c08033f10117cc80f208003050a540080300531e000580818d450000f08018080655f00a44080aa29c5b400b2047e380218080010d0217b8823e082d7bd0006e481b80803bad059c0c81b6,
  0xcf8b98001e080236301c38c801a05814800160800e9508a804801e08000b3030c0080b60800e35314abc8030a98d6402ee91b838007208007ed001cc48514080c7fd00171c8024080017b66c98480ae0800b033157c8800e071ccc001e01ac500004962fe8000208292550000f4800408000bf032994803208003f10238d8804608008a5005d9c807801d21400780875697000024801808033eb0065c48096079c50000808001c102b700806c08045ad00c18880289f8ef8002c028480002a034d2c00240801c810058ac801208027ef00e5408022139cbc01dc0ca8979000004812c59a17c004808000c101976c80040832a40014040c24004c0811baf00012c81cec97398032001c1c80238080043f5968988098080b38100044880300833541000208801c0822937000900804a0bd4507000004804c083f0b90000cc802401f32c0050024a1c00101db26c0048,
  0x806781021840801e080999b0096b48050322b5c00301647dc001608004e101e8e8804821ade8005c080836f0005908012081a975000efc803c5c5da4003010a1bc009431946400504bcfd401b0080cad900116c80780808b2100634c81ba0800d8701924880f208000a7016ab4800a116fd0001226b62c00140800a8b0ef98c802e28060800e00805fb300096881ae1edb3c015608002ef03e8e0802c07aea80034080000d11fee0804a080457d00ea04812c18e924002e08000d301b46880020801ac900514c80660800abd704c38804608003fb123624800672fab0002c7c227800100800d2d001ba8805c080069d0a8c80857a080082904017c803c0800611002b74800e07d0d8004808037f7046c5880181cd1c8007c50acc0001e873ccc002a01c4d0003c0801cc9001608805cb56b80008402ff78003a080014b015114805c01f2dc003a,
  0x2bf8380082023ebc00149cb374002e0801279015d20800ed48ae4019808006079f2edc8174111ed401de080040907e81081e203b7940028081dad1000b4c80440565f4001c0a6b5400ec0802755005e34802e0800fb51404d880da080051b01696481386bb3cc014e09c67800140802419004780805e08054370015fc80140804bf70114bc800a0803199031d8880180e5db8000c0800905144e408012080b4b50079bc80060800137080033b0578d10092218a5c01720800f29004368815c14b17000020811179002c54803a08004d501be58803e0800851003f9480220802345016428802c29594000600801997070a00818a0800233a25afc8008082bd4d0003d4819c084685300009c806e081681300027883ac0f27f0000608006f1008844801a1598500024080073702a058800a0807e4300189c80020808ac7001bb0802a03bbc4009a703728004ad3fa6c0124029fdc02d6,
  0x1a697c00305636f4001451514c02680a1274001401ba7c01e60800de70210988070080094f63ae78807ab03bf4000a191100003808005d100b27080126009ac001608000ad033cc0801e08005cf03f96c809808070c300023c80820805c6f001110808a0802629053124805c0801aad003bcc80a607228800f002ff8800ce080163311ad34812008355e70005ec804e0803d330042e0800a0800f311febf4801e080020909dad081400522b0014e081605b000aa4807e0801d390242e8803208009c780af5c81ae080a2d700b83881b228fae400b20805e07005f1080a808004fd00c1208066080030504a58c800808009490832fc805429777c00040d6f14001e0816d750000d8802c0802cff03e000801c0800167080039700c919000229cbb400460cbf58002608006f1135c04801e080083f0bc930812409b3b800e4080014b1530608020091ec91000020801e07f804001c08047990062348002,
  0xae378002c4cf030003007ad5001a8080064167f44080aa0803b7b003844803a08409270005b8802a11af9c027e080015103c3f8824a05b43400566431a8003008000a701f94880a008af7a7000048802063e3a80006c02efc00120420f8002234ffec0080087d3400360800955003488806a08030fd007f44804e2bc9980060084107100019882160883cbf00009c832608001c901ee0080ba08023e30c71148004080cb35000f248026080704f0011388028080e0e30001f8803c0aa6d0000c080036d0554e88036080028d17133c80740803d75001d3c80d80736540046147468003008010a3492a6880f2080033b080047f00e36d005a0835b6900055080043b9d4800189c8a78002c080003b31ad4080f00894a0022e025b34010808008f90f845c80040b2f74000c0b9b2c004808042dd00d92c801e0801115420d08804ec8cae4005ac0e0b801c2,
  0x80039700997c801608003f5080055700b371005a53376c001a0804aef001fb8804635fe440090080013908001b1047e5d001a08024af01cb3888347275e000520800c830016a48002080aef50019b880e215e154000e0a1f5fb00000880183ae1d8001e0800ec3029e04804208002a503abc8811e08015050057e4802c74b174002256e95000246c5fb800080800c91001a08800a46686c003803881c002212b8b0001253d32400320801faf000c0880ae0635b4004606f480001208000656b83a480b00cbf8d5000004800a6a90f800c8113278010808f2d804ae08000f10edd1482c0127ebc00060c02600078080004707e31080121e68a4007c080089f785f1c8012080b0cf00b4f080200803653000ad0802a094d5d50000348010021ad400480f150c00420800f950011288096080014b00ba8480c001a52c00b60944b000520801f390618e48072,
  0x4a328001a0800b890fc404801608054eb006498800c0aa6a000560841b8500006480c00892c8f00007480d00802441000834811a080115f003ba082ae06a4fc00deb4219802800800f470a3368817a0b603400483ffcb40032253fa000940dd1d80066080015b080025f022075004e08007db038fd0800208000590519648012080356f004d48800a4567a4001a046660000608000e908001b701471d001c080364f00582c800e025dc000340800f593367c8801a0800665007fe4808e2f0ec8000c2fca9000240b6c880020509348002a01c3b400300be31c00c0080145912148c8358080001d08002b30a38cd00b608043c70004288052081e36d00008482a2102eb000f40808885000e288122081005d001c4c80a205eac0002e048e7c00121068c0003204bc040024081b9190015348006019f780028080130d0c9798803001b1f800020802c77012c8c800c,
  0xb0c1800b4080ea35003280803a08044650015cc821c1965cc03a2080027700ba9081d4961b1802d643e24c000e08c545500002080248c234800360cd7c4100000480100802b9900075c80300800d0f00129c8002629df800280800fbb1d7ca88008020548000c0376f0003c01aa08001808000970c2dc8800a12d74c000208000e91284508058080011b11ca0080061e30240038081880b00116c804603b9e800503e45180078089be8004607e0540014a390e40018050b34000a1768b00032c7ed1c00240800869001cfc820a0804021006bb0826a0800bcb00c47c84ea0800dcd0c67f88068079be8004c080081500e3a0802a8fe0440018047184008aa9b82800420813b490014948038231afc00181bff2c0034a00f8c000c0280bc0008080016f06688c802808002dd00891c802a0e0a90000c,
  0x54b60037c080017b46e0d880f0127758016a082751700056c83361f601800220800097080021d01905d00020800d210166c0801c091a5800900808bfd007de880240373e00002080760f0017848012100007f0331b8800a08048310265ec800208000ef023320807205e6c4004c4a874c002a01b390001e21099c00320a22a5100001080280269a000380618d00040b378d0012e44dca4076214dfb000ba08010c90042f480120809bcb003448807c0800067080006b024a8100240845c7f0002e880ae031e3c000608026530149d08032080a8c7000824801027ef640026036200005a083b1590000f4808208089b900e2c88006c1bce40006080007f43f0508042080016f396da4806e835310001c04db38000c0a2a80001808003370376508038080002b05df2080164723ec001a07c1800010034020006208012b920020c804c0800b6f004824800e,
  0x8033fd02022c80501f21ac006a08006170232f8824607b2940500080694700025480600d948c00e2084e5ab000048806c03b8e00066ce83ec00060834b5b000168801208045770014ac804a7583b000300479f0005408064f1024f08802e03c99c006c0801a210ba6848002019e10002a21af4c00640801f750110ac806008006b9089e5c803201fc90005a0803d9701c49c8024262f0c005e1882c8000c0800017080004351d381008c0800151553d68803053efd8008268d4ec005c080b2401d802ef14027c0800d8b00597c835c08064030034ac800438cdfc0044080f529001acc8030080899b0016648006082c6dd0000d0801c0800d8101a178801423e550000c3b7ae8009408000b30800281021ab10014081248001c0802a5500159080360800167c8019c8026086d8130000b8800608001f700b5dc80106fd944002c0cceec003408010c10033548116,
  0x8008dd4a854480300725cc020808007e18ebc6c802408020fb10ceb4801a0d26b8002211ffac001808021e50186248036092ae59000018801a080257301051c80160800059047bf8800208009eb00b9cc805a080289f002c20801608001c1080021d03c1d5003c02561400720801087031908805c019960000402bf380012089c5dd0000548014049a24007008000e5055434803c0800cf100bcf480620800137019f70800608030df002c3c8046082e3ff00082880385359b8003a0800067080007f0509950348b936ac051c0800b516082a4800808234c002a1b98d8008470cd00001e0800ac100518c801e094b853000038800a0800ab500cbf48030268a04001208028f7004b90801a09277400a602bc50000c0808dc500130880c0080312100103880120803b81000f6c80020802ff901805080542ed15800340800049127aa0802c08004cd006008801808378230000f880180801b470064e8800c080d873001b50800a,
  0x80221b018d80804ea5c2dc007a52ec7000e447c97800a2080007103cab480ae065f9800120f3e3c000aafc290000608332ef000414802c0801fd3053b84802e08000b30800119019e9100de0801aad043134800c0802f05007d0480120433c8003e081f11d0005d48010080354100162c800e0806b75000ca0806a2a426c01740800c0b01fe3c8062080078d004de0846c08003550836588318123918000c0800269080033b00714100180af770007e251064002c0806e7b000ecc803c08000bf01e4cc8034081110b0051cc80088059b4004808009d98ba81c80de959d80002a2825540022728f8800420c9894006e089487f000068801c0628b0005c080cca3000148801cb808600008080002f08000530569510016080024108002c50125650026080475d00309880de08017ff01586c800a03c4c8001404e1a0004e0718f400a20801fe107cc00814806a5900440080654d000a308156,
  0x802d1f01435880382f93d801c603bc64015c13494c00b4080050305c9dc80c608020c309aa10821201a644014808008ef0043a481562962b000120801aab1dc60480360802b5502046080080d8e50000c08db43d000058802a59e9640064082e15100014480923913b800040ae4b0001e080406700435c8008b80a8c003c08003d7217e7c809cda969c002424912400360911800054080015d03d3b88066043edc01680805e75002e24816e5fbae0006408001e70310388020067a080094080026b15f270812e0a474c00340803b4503a26c851e4b37700010021ed0004a08000e50189bc803a09ea7800425cfd24000603d2d8000823fb58003a2a98c400180801471172e0c809e0802e79092128801608849400243f438c005a1211a00014080232f105ce8807008004a311ec38802008058c7000c98804c,
  0x8006490a349c821a08025d903eb20809e080691701a00c80720848685000040814203ad4c0024367dc4004e17f7a8007808915a30000a8805604e8e40004b6f21400180800b4708301c8002080007f08002c50a6601007e0e7734000c080a9fd002834806c1195cc002a08021970085408030080599f01b76081de081dc0b00018c803208668c90001c08352081c17b00060c801801f4ac0032080157f000ea88066052da40046084318f000330800e03c87400341000017d7c2ec8090b0741400a407cb1c006001bc34003008035c30054d4806008001370800419021b8500beae0e880002020abc004e0267b800182b62f80078111808002401d6200006086c6c003008016eb24515c800a08000c508004a90297610008080568d000410803c29abf8001c166fe00068080085d002e30800c058948003c080029305024081da080474b00b5948036093b600034,
  0x8002cf12232080b808002ef005a9083c608000670b598cc06c08017950581ac80140a2b8c005442f53c00a264d698001e0197d4007c080044f07d964801e039c48007808002a512277880f2080009d08c0b4820208082b5003c9080328344b4004c0808d410051cc80326fd3d00036080a5f70008ec8030099c94010c080d481000294812208002a1060ab88096021c8c010286a5980040080138b0345d8805c0801279000e8080ae63d76c00100839f6100005480420f168000501513a000a2d11ecc022240d998007001fc980066082ba050004a4800608004a3005760803c03b1a800180e6bf8009c506ac0005408347d100010880303536580036080467902217c804a080017b043a78801808013370569d882d60d66fc00fa080038b0c93a880ec08000ad01dad0800a0800727002cac80360804efb0006f0801a13736c00c402790c0020,
  0x2855600028080022d7e627080a80809413000540802008002a1080047f01930100600800ad90b98c080ea09e57c002408cbf63000014803c1b39c4003409b66d100000c802408075e5002ba4802049cfb4001e08005932cfd80802a080260b01d8dc800608220850001a0804626a6e400660800be900c28880ea09ca00f00000c8128080280d00071c8304ce4edc000808085eb00e0748030024a9c007c0bfeec0020082e5bf00061c8042100001d45533080120802221001e2c802a08005150aa61880360805f7b00540482100857cc02460800ef900146080780808fad000d90800a01a934002602d6d000660803dbb00291480040800065080006d0683dd0006086e6890000308042964c2c001201a0e800780801d8900781880180848d57000138801e073ddc0012023c5800320800d1f02c614800408926090000fc807e2000007a455608018080220f014f7080240800905133788806e08076f10008d4804e0801343002b308048,
  0xaebb6800080801e3d01da588072788ecc000c0801b470a47d4809021da8c00100c38dc001a08084230067e8809008028d90010a880720836cf500014c8022082badd000480800808001cf080037100df7100340d0068003230851c003c0800511533ddc80060d74a00046080062f09426c801a08016c30261208088080276b033450812c080047f3b8008803e08004455ce834805a08002650800449012e99000a0803bb703fc2480440e347c001e164b300018080560f00044081d404cad800ac08140f300204080300803ec3000420820a0941b5f00000c807408002a505c38c81a8092679d00000c8234080199900453c800c0583a4000c08026dd0029c48002d5ed88001e0801aad00127c806c08020fb001fc48006080bf71004618800a9131340002080c7fd0008c0802a0801591000b0c80420800ce303bd8880840800b1b0083e0816623c67c028421277c008e01a9700012383c4c0060080030525dd248056,
  0xa5ceec001805266c002a08bcb7b0000208120aebae000280a2cf00066ce031c004e08007db004068800608526310001148032752288005e0800f1700372c80620802027014f7880122ca904000408016b526bb9c8012020f58007234905c0146060f6801565b39e400580852a8700003c82d2080a3801021289b4002a080247f01d660806a08000df1f2e4c801e0801b9d0097b08048080134f027d8080f8080045d01efb08060209c90017208121af0000cc800601a9a000201476a000d20e8a24000608000a720e5d0800a08001d3008ba4807a08007eb05e94880660800cb9001cdc803407dff40024bf8a4c008a0801499008aa8810808022b70238c880026990dc009a01b57000ea08000e30644dc84862a41d0001408000ad078cf8804808003470e3bd8801609ab240006080003b10cd40839c080128f050c88802c080167500a1508034,
  0x804465000434801c0800649c15d7480840bc60400260220e800dea58c440120bbabcc0034180001d197a84c04408014990f395c802e14c22000060803b1100057c8012077d900012080035f50dcb480360817cdd00132080600800c5f005be0806836a45001fc3e0ec803840844f2d00015081a40835f770000a880200801e4f008798807c4d415000209ee850003c080064900c0f8800a0800dff03062480c208018850014c08118080a76f0055b0800601d8bc00080802bfd00058480160800cbb533dd8804408001cf0800577010c4100100801e07044fa080440806fd7011d388030080b6e1000668800c01bd600006080334704e6ac805a0800aab006b60802e08013ff01a8d48026080094f0059a88078179bb8002408044bd00038080de13b97401ea061170003c0cd2a8008606a334004c03c4740194080135d000f34847e314c7000620c8f98900000480100801afb07ce248014,
  0x800d8d005830803a08002ef009dd480060834d330000908018080080f02bc208074080032900fb4880cc08044db011aa08010080076d004a4080320800b3f0f667480042049cc00b408052a5007e6c8030091884000803cbec0024085e90d00004c801208035710522d0801208000e5014e24805e08098dd0008d082d808003e506c880812008117310001408258022f100052080bd4f00024c808a0808dd300a398803008001eb08bf08814086b0a8014409017000280800905b29920800c080051108005d5003289001827f8b80032be771c00340801ead0025bc805a08004c108f0e8805c08000650237e080dc08000c7018f1880564f70fc000408da92d000024801a080179b001c00801008378670004208012080006708006b902cf1d0008080009508000ad01b09501ea080115900ceb883b6080ace70007e48238081544f0000cc800e08002c51ce6a0800c0490d80042080010101a374800401fd1c000e08a2f6d0000208046536e7400a4082803d0000c4800c,
  0x4fd5800022d352400122273b00054126758001008002930800407019c090032080022305583480b4084cce5000064818606d8d0060c09e941f0000088034080e0b90011d0805c2a8b580028080994900178880300a2cd8005a0801d3516d2bc802a080018d11e440801421ca4800120801d99093ddc80040b72c4003008091130002c480de02721000920837dbd00062c80220801efd00ae1880385c3a280078528668000c01a0b0006a62d114001a6120280010bcf1d80002080092b03c14c80520803581003420801e08000bf08005db02b405000657d398000c1554c000600804be900390080181e9f30006020df9000c80ffb8004240607c800480803c65008e088020084ae8006608094a5000c4c801c0801933000b1c81ac0800de70cdeec81fc08003e5416cdc801894bfe40014082332d0000bc80840800611a7b2a4802e0800cf13e42e880a4,
  0xc1d11c0064808d4c001e08103c300016880320731a4004608027d1000e88809e15c02c009652c16000540805623000cb8800a083a1ff00006c802a0b69d0000e08025ab0f9ae48082080768b01749080ae0800b3f4c3284801e08037610030d882280809215004c98809203f46c006c0800239060d54845a238ff80258080058f63b8f880020809aeb0022fc800608005d50b36c8804803f7a8002a16fb2c0028165f2400240e865c00a2080042501c42880380934227000038800408009fd9890a08030080023b02bd4080020801aab01ed948006080010d04cd90800c08053db0041c8802806a6f800a4080027705dd00803c0800bcf002e28802e04617c006c030c9c002a08001f3cf2100802008ea1d3000040804205176c00420800a6f19c0d8805a4302d40010080a07900030c812208041ab01856081180289b0002008529ff000170800670715c0010080013301dd248006,
  0x2c69240022080011b080016f015c19000e080283100184480700437c40486080166d0c342084260800eed04ba148030093030900000c80181f52dc005008004a9d4a7dc802808003cb00c87c80f00f57cc007e0807f33001e18805003ea98006408003590a329080020655540018080024108002930169c5002430c62c000c180000b3a8cc480060c827000349e28480036080025f093024806c8d5f34002a0800493016b90802c0cbc18006015f30800180b8d980006100e74004e65a5c00006080035b00e7d480520801529011a30800208158e1000b14803c08005db08c5e4800a0fdc80006e0809d270028cc8010704394007e6f3e58004a04ea3c000c0802d71001a2c80a20801f750a215882760801bef054b5485e208966d9000068802a0800d6900869c807c080142f00261c801a01af68001c080058114e950801e0800ae7005ff48036081183d000468801e26feec0008,
  0x532a0001ca45f9800540804c01001ec0821c01d65800620800eb1025d8c80ac0ef2ec042e08005770099d0800614f2ac001e08001b101a828800a080094900b634811c0803299045b84801c080025f7d8d7c806c1343c400320801b73001c18804c080115f055c50805411908800500802467003bc88018080015106b498801223404c000a1791c000261a4d940024080b629000c0480220cfd980066095b14004a049cb8012a02a5640012019d700002083cb4013208001f35f9e5880607bc99800940534c0025a080095f0096a4839c101f2c0052cb0f7000260845c3500040c80220821e6f00012080061b5e4400600801df500fffc8074cf739400220811b810000d880241daf60000e4e12dc0018080038f09619c807008037f7053a84802a07b7e000660812c1d00063c802608000b5080050303d319001e02962c0030,
  0x14953800983bac58003404b030002c080055d0f6538806608004fd003b24801e4154b0004e0800089080035f01fead003c08261a7000344822202e17801cc0dcce0004a01b9d4005a042a280066081802b0027c480640800d4f001b6c8050ce633c005208025010c27c0800c173bc80014065200003c0805cc900324880880800257041e38801801db98000e082559d000274801e12c430002a0800e1d0cec0c80ac080b6ed0083648078944d84022e08314a100043881a60800ceb05011481c2020e8801de080060d09e994806e031150005214838c0024080047f1a6bbc809808b0db3000014801ed6d558000a08065f3000f3c801208002872541008060b7a740006e080184d079a0c80120803437005840800c080654b0107d880243b79a000ac1ec078008a4603d4002a0801f67003720803e080fa2100340c802208018710874e0801aac8a940006,
  0x8008c3002400803208003b900505c802201ec1800024e13e4002a08038d5073700803a08117f7000f3c8078080033702dd5c806e414c40001c1a62680188080017f7c4b888220080078b0263e8814a0c3e64034408025930082b480660801efd01ce1080280801e49165f00806e01a56c003a066030004407a678008e08012af0017ac804e0804fa900cdb080320804f2d0022dc807205ce58001209eb95d0000148030080d82f0041ec80340800cb9110bd480480800565002cf480424d01a8008c33bef000ac0830df1000348800c3185a000604c43a000b68e5b0c003012fb3c00168e5198003c0d1970005008001c1756c5080dcc14508003e0800d3f029bac80640803517047394811a08d8a0005414c028003208000f101c87481e4958704024048762c000cc14904000e08005654e1aa8803a9b5e3c00f6080a22f0061c88138,
  0xaf193400ba080189d1759e08138080399500483084860801bef0009b4803e08018b30d7f7881663be6a400181048bc00e4083d2fb00003c800e080357702acc880180814f5d000178800cad5480008a5a70cc00240804d0500172c805a09e8065000010805406d8880004902940006e2fcdc40006080b62f001268802208026ef00b1548002576d10000601af5400a00888240020080a22300accc808a08001c90275b0800c0ae7a8005808099cd00025880140801079014f00800c0800df3017bb8801610a8d4008a08009d9001ea882f409bf4003d4080068369c0e880b80806a7b00e95881140800515005e80801e03318c000c08089630001a48026080089b07352080640814cf500055880200800e7105741880182384780054b88a0000100803199001ce080145688b800300284080030082358b00093880180801d9f007a4880181159a8001629976c0036,
  0x2635d8000a0801c2d071ed4805a080023b0debd0831208800e7000084800e080058f235ab0801e080064d02f414806a08003d17b5d608038080013d122870801c08006790d2f18800265269c002a2ca9e000b40800257006fc88006086346700003480060802861001460801229378c00120c0d2800164e930c0030080030507731c804e12c51000602372d0010203eed402000802f5700de74822275e4c8005a0e95fc000a08014a1036f60800e0a0954001808244e70000ec802e03b05800c23f26b40048080010f02db2c806c082e93f00005c802208030850016c880020801f4b0fee04800a080835d001e3080a8080f8770056a0808a20b5fc00300abbe6900000c81fa87e0c8000a08e6fa100002480081c03b40016080015b09d3088126080055d0037d4800207253800580806f7d000288800208001078be28c803008c954004c90840c003258f388003a,
  0x210800066695884037ec356c800ea5c29dc00220802225001f2080300803b1b005640805a083ebf900003c80363211e000380624d0005408005270cb1f880d008025930009a8803c080275f000cf08026082a1550007948028950e5c001e080132d048af8800e080862100d114800408000a75fbdac801e08029750142c88048080b69f007e188054212880042e026864006008091f9001f7c802a033170001c0f0e8800120867a2d0000fc82660806f5300047882223fff74001e0802ddf05af588028080cf9b001de880022a740c001e0800ce5004ad8804e725af4003433131400320800119020f3081080a7ae00022a7a36c0018080058f00bc04802a197d1800681fcf28000a28dacc0018080621d0005348030106fbc00262e7ed8002217b824018e08000c52c774881180507a8039c08019a907a010800e08003b911ddcc801e,
  0x800eed005e8c809ca546a400500800a3d09eedc8010717fb4006e08098bf006388800a0800b5719ad0c805a1e267000020803ea1002b24807e509c50008808025cd006660806864fcf00016080349702d384813a0800833002db0849008001cf08b590803c08021b5004548801ec55f740024081ec3100048c80027645300054080107b1834888054072f4001960800d790127a4828e080004f08000c137a38900540803d2d0050d0802409bd78000e086b9f50001ac8030080019108002e302b7b5002232c6b8000e02d8140066080017b08001b70387210004080531d0053b880188e11180032080f7ff000914803603878800301cb178005e1e006c001208039fb00937880060523bc002001ae64006608098e30014808048061cd0001c1e69a8009e08009550018c48174081c4510019f4826a082640005a020ddc003a08002bdab7e78801e0803a27010cec805006e8cc001e,
  0x5605d4018808009716a7e948030083ffbf000344800a08037750006f0801a08180bb0004548054167e9c00160801997009b28806c080bdbb000150808412a36800540e7480000e07f6240016d6f5d8000e08004430174dc8036b3d8900442080321d05b14c81fa1b8e58004e08009d9ccb32480240801c1300bd1c804c566c04000601b3f000ae07a4fc010a42d9c000520801a890099b480800802c41063704811a9653a800160800427003a14800ec97720001003f600004a080067905a9a480841fbe5400127b8b40003608027b900112c801c08014b7007e54809e083173500056080160c1584000c02550c009e01b9e000760b24c4005a080615501f440808c0801b550019a881c609a019700000c803208017cb01ef3882f406799000100dc6b0001a09b19b50000148040080146b000d8c80080824ecb00052480065dcce0000a,
  0x1a89c00044db29c001a4b03700070084f47d0000308008081653d000fa0803409806a900001880420800b2900149480380800b1104eb548058397a64007403493c00d251a91800ca10a07c00ae080080f004ea8829c0630a000641792c8006008002d70055f880060801f01001a648182080b795009c6880961f48ac00be0812aff0032a0804808189dd000090800681497400ae08006df002c288008082bf670002f8801e03370c00ac236034009808001fd080035f01004d001c0801b7f000bc48020080768b000374817808a065100003c800e5e07f0006c0800e8f001d18809c613040008e081003300099c807ac8f530002e0800dc90098dc80b4080010f0434c48032081df5f00029881180802195001788811c08002a109832080c055346000ba0df91c00ac086c26b000084813e08000598822288084080663b012ff081140a4ef800e008001bb080055700d329001603489c0054,
  0x869340084cc369c00080216ec002208007bb02fc58802c08051490003508040082d81d000150808a4c818c008c08234b300024480840823bab0003bc800c19a7ec01e00807807014d2c80360800265215d388052041b2c00f2a4ce7000ba30e5ac02b808059f302359c830078e42c00604c3f040004902844001a0802a1d032c508010627ab00030080026906c690800208c787900001c80040835df7000264802402d60c000603bd30001408018e500539880a2d9f124006a08080c9002e50801e2bdebc00360800a57b5d83880121f5fcc003608000530319688006080102500387c8018080050301374c81d0080e29d0005e4819e0801ec500a1808322ba08340060038b440014080008b98dd3480160cbce800961805f4005a080326f003888806678848400060df110011604c03c009c082db4b0000ac80460b9e80001a,
  0x801a11001518800e08007f702509c80c4080285b0041dc827608045e300499882e208000b514b0d4809253e000001e1b47ec00100800455003da480080878fd30000d4801e080052700347880402b50d8008c08043a903ea408114080d4270027b880420800599014d64801229c6f000a61bca1400020807e6100122080461dc694002a04e240007ec77574007a081a957000190800c35858800b208d0cc000c094735300000c80780803aeb02fff4803e66e4b0067608d54c01ce080078b04dc888032221adc0012080081520744080240809d6100461880300800517833848801e3f3f140024069f340004080085326c27480b60800b5d02372080360a887400360800301063458800c0d715000100800de5199bf0800e08003f5005374803c080085901aa14801c08004cd0921248030081b7bb00030c80260e0cd8004208001b708006ad00b69d002e0800f0b1df088804e0f6084000c,
  0x5c7d80020084838001c0800125080024b00fb4100140800be901c9a8800a02a1d400c001b84c008c08020ff00162484f6081fd03000300823c1a3368001808010514674e88034080c0ef00177080180800e090a56c08006080a529006e64800e081076900036880103578e800900804327002da880743501100054022e08001e0800265006ee4803a214e78000cc61800003624bf040066024a6800268b1aa4016c0806c7300ad948062080405d004a608084080298301bb7880060697340006211940009496cb88021201d7dc0340081b08b00009c80440252ac0124081b9050012cc800608004810034088080135fe8002a15f3ec001608006a1002fe88038080010d0593c88070080001d080065512f4f9000c08b640d000030804e2bc2e4001808025ab00188480261ccec800120802f29000e9c800a0221a0003c08a9b29000078803c08031210098d0803c,
  0x6a834c003a10f020012808033830170308252080165503f17c80640800059080050b045145001a08043a502d83082b80804297000980801c0816d53000318813408002773404e08012083a745000194802207c1580012080019108002ab031e0d001210f170002408009eb9e8d28805ad400f400060800043080006505566900c008512b700004880626f502c001c01a8d40038505d9c0004053244003608008a5353c588020080931f005818801e080166d1029d480ea082c699000088818c0803e77000560807c0a61e8061408cafaf000040800a0804ac5000324803c366c24003c097a28100000c802c080265906c4dc804808012df0c3adc80340800e2106528c803e0c253000047619280050034538000c080037307085080280203a000c6080003582af4c8096219e8800320802f270035a4801008001a5d884cc801204e000005a082d0790000cc80083189f4005808007db003a14800e080067903c2f0801c,
  0xc18934014a1975280072080052f01eaac8070080035f0065c48114080baf1002a6c801e0800f5b07aee08002080103f010b7c8028b4a70400320800649003f28804c0800ae5016a10803e4d81a400b80801ef709a44c806008018b3000e4c8026398a88000c01f04000160800b1b022f2c8012081c2250000f0806e080021d08002b300bedd00300713840036204ed8004602c9dc00ce08026d500206080de1d8cc403880eb434010a5ba5400004080a58b000198804e08053f30031bc80022f8e68009408011ef092eb08020080da5f0001f08114188dc800dc0805f5d009150803c20e6f802d8080c383009418802808228b90001c880380e1088001c0802ce1044970805a2fb7ac005c0830f1300004c802221fa80001e08001f7032f94800e1496a80024986ae00022375c24000808001010800167159ba50274077f7c00ae956088006c868e90000e,
  0x8000e903e91c8012081ed630005a08044082ed05000538802408165c70002b0804e080259705348c8052031590001e16d034002408002d73f546c80140806c2900bf54801e2b379800ee080229112aac48036053b2000d4050068027c49a0c000224d4ccc004208002770430f8800c080cd93005a60807816359000244051f800661799f400845cf3c401d6043e980030024b080004072840005008002a500bc60802e0614f4006e08d35cd00002880d2979474014208000fb0800167020341001e08027950515ac80660a6758002c080059f00952080220683c4001e0800a49010920804248aadc0014751f24006a1b3060004208003fd65a0cc80a408006831a233480100a6e3c002c568ef4007608005170063f082e4321958001208071210002bc802201cc80014001d90000460e2404009c0b32a40170,
  0x8004fd0056b880480800833008c8880060ef1e400020697a80034080477d005760817408030550032b8828a080030500fc7480a0093ba9300000c8272094fc000fc061ad800708de47800140cf1400024080089b013448801e080038f05ec7c800a610008001e08002e3004d94800c273f3c006ca20fe401b0045c6c001a11e4a8002808008417d2ea8804a08092f3004f5480100aac65b00000c8036d433880056080470f0009a480fc08013d9002c9c823808017ff0494648230bfaefc03c40806f2f00f144800227de38002eaf9c2c005c05cccc00162101c8001408013190152f08046080b99300186c800e080dc750026688040041688006206f0f400fc84d3f4001c0800ed50e775c803608002e76c3ac8801804df88000c08001850800581017341001e080020b3704c4800202b58001920818f6100019480d20815893000a58802408002c501b0d08016,
  0x5827800480ff8880048045fa800501caa5801e48d22200006080069d002574801a080017508006d3010ae10046080eac7003624805a080010f01c7a0800c5c6478001e01a1240074080dc51001954808e084b45d000078801e080478900083480142a317c00580614ac000e085c83d0000b88048081c2890000f8805808002bd0894d8804e08483df00003c80c009770bf000024809e85c00004fe081e257000de482d6080027718ede88010081123f0009d880200801105005bd8801008001f3abbce8800c8109c000140800c0700e58880be0801b73017f34800c665b8c001e1379580032037594002e1716a8002a2f4dec0026080f8350003688028a6d3b80054080092501aaf0803c080065b0059e8806018ceb8000c1fde20000807073000360dc2f400780808af5009214802e0800161721e48803c0802fc301812080860800823061064802802151c004e,
  0x19b360005c043388005a14b4fc005a08000ad080013d02d201001e4b016400ba0811b2100067081ae081d9510000e4809808000f10d7e24801e081397b0001b8802808e2d800361a847c0018082b66300041480320801d39000ad885fe080004f080010f04a42500060800b51003b70801a0811a95000164804239dca800900800175051c68802808015410142688042083b4df00030c8012042420000217e90400228b084800500c09e80028343b78001a080146f020314800c025d9c00b446e734004c081d3dd000a5c806e080e0e3000100809a3ce10c003808000fb0800305071a4500720316a80106080262905ecec812208018c700bfc8833c08b9d003b80800139080022301d1c100140816711000158801803e158009a082065d000ccc801a08027b9021b808016080018d0ad214801408000c1045b8c801608035ef0090008026081ad1700157c800a032be0001412f818000a0801855009204801e,
  0x806863003e0c80180811c5d000b8c80403b3e140012080f2930000f080806f40700046054714000608005d1047328802c080157d001a0080040634f80002081485b0029ec80a017142c0018080075700cf0c825a080075501f09082262e6f4400da08003fb1ac71080bea88a9c00fc198da40050080364f00501481360800409993f90820c08002510ee5f8803a170b2c000208006f18bf3c0801201ff6c000c08021a10008b480400570fc002c1082fc001608000df4f7580804e08000d30465cc80020808ef7005420800408c8d0d000048802426de10001808003f102df6080f2080a5e3000a64803077a044006008745670000348186042fb0043608011a5002d84805c08aa5bb00003480042e0b3c002a0800bf50262508002054fbc004e127910003a47df0c003c73bdd4007e08004bd5fc298808001bce8003471c9a0003604092c002a,
  0x428c3c008208000ad12c40880900800049056da88078063a08000e0708a4000c0800727002114803608022390401d8802e050dcc0038080002b09301c802808015970d55ac803208043bd0024b88066b55634016604641002d80584c002da3e289c00660ecf40002008004ff08998080420833cc700005c802a0d5638003029cab8003408078070001e0800c080016f14ca1880120800647058e6c80300800d79006c548042080046313c740802408005c90e5c6880ea080247904aa3c808c811e7c0006100002f508e8080ac080acf7000678800835f6d8019808009fd154ce883ba081116d002c14822e0b993800a0080067f4b1ba88002080446f000394800c249f94004e18efe00010080004f285c008084231d38002613970c0028080319108ac6c80360805d170095d0800802cf6000ac1c546800300803d9d00133880f0181a28005401a0a0006e,
  0x80e2af0002888078021d9802ae02a454007006f81c005c081309f0013b48004a83ce4000e0817fcb000b208052579da4001a02ef180004182580024c080227300754880da3eb804000a40416000360800e5929d954816808005c901038c817a08012cd01ba5080c603c03c002010f63c000c0801855000ca48010536a9c006e4a303000300800fd11c0210808e0800f531382c4825a038ce001fc080092517af48802a08004074bcb7c80200a7c6c002234d3d000021c9b34012a0801795029fe8806e0298f400041dfcc400f20801eef01b7d080cc0aebf1d000008800c0a8d40007c080051500367881080800f25003c4882fa20ac9c00020802db30023c080300a97e0006603100400600805f99000284800406d2840024306a140020193afc00640801efd0c3c6c80e001a65402920801ca307cff8812e,
  0x1c5ac003408028bb014a24839008000fb080015b04c59d0060663474002002fffc00605dcd9c000c26311c009a08010792b930880620800e9501dec482620893d1f000090830266ca0c002a0800af3003358800602a83c004ec2d1f0003408001f30161e8804e0801549022ddc802c0806b89002ad4800c02390c002e080006d08001df06d1a1000c046518009e08000b508003f104ff4d004807121c001c0800e09005c94801e08006df004c688030021468000c0800c9d004dd0800808040a304c940805a05fd7c008ea22b50004e08015250059ac8122467dd00066080067f0f5564814a02323003280800b9b02f2208218288ad0008208001df1adf6c80260801ad5003e20800c08090c5001498801eb7051400180804b070145cc80e8080183b003d2c800808012b900425c8078084d72b00011c807e08068170109d080880da700002a1911fc000802df14008e0801b9d001980800c,
  0x8d1c2d00001c831e08021f1101b708054080033d0cdb8880060805723003d04809a76b5e8005a3b969400383d6ae40156081fae90001a88016080052f219e3480125c7438009c03a1d0002a080004308000f11c06ed0050080006d2cb8d4810c0d51a400900982f6f00000c80fc01d52c000e08001e708006490086f1005402ca2800286b989800420812e770006e4803e0807a930015b88052042bc4015c08006fb00a4c4824c08070510011dc80c844da94003c038cb4005a080e77f00041880421a815400820800fbb02de40800808180e5000d30803aa2455401d023f20c0082080360701ae08808005097801a2088693300012c806e11c7b800543086b00078b45f60000608010251c918480360800137062038803a2ecc5c001a037ac0000408006bb004f08800c17b620003c945108002604c204008808982df000084801e09d6b00002,
  0x80a355007a20814a8fc1bc064e080bcd500967080a665b02c000c080103d000ec4800c3f37bc000817ec4c002208006470a52a0807408046e5040da88018366ad80036afff84002e0802f45004440803c08000e34ea0f8805a080524300399c80120f23d00030a72fb000680800ce50037c08022833cdc003608003b30a7610806008005cf01053080060538bc010404957c00a6080006108001673f75f1011c080b3e10064e880363f6c64006408570d700011480ce08005ad0545c8814e2f4e04002a098d78006c080043f4672e081b0080011502db40802c08074e100668880888096e8002008001330633b881d8080c17b00175880c8080253d0029d8808808013d9017ef880121ffb3c003208000d301c540802808001b70800755009271000e080ecc9000cd4802401fa5c002a0800e5d0aaa28805205bfd400386e852c00540677bc004e08196bb0000a080462613e400d4,
  0x80050900c1d4800208426dd000148801e99aa14005a23b58800d0080004f0800737057af900620f028c002e08002a5018a68800e08000a70379fc80282357dc002a036948002a08012c10b46fc8008359a1c00be080002b18ac68801e0801529035ebc806208008db02f1f8804008ec08005608022b70125ec805275ded80012080952701100483020ffa30008e080020b080023906426d000816960c001637cff800143520f0000a0648fc0084d1a8ac00e408021af032424812008004ff0231fc83900801da701836c806e0800bc30c98b0802a0800eef0c0e9c8016020f7000060801b470015cc802a1d4330007a2ac0f4003c080469d00188c8006080215b0b19b88036080044f5bf27c809c35294c00522ef53000205c12900018080e4a90001c08006081e44f0001e4802e080621700b83880660a0ecc002608023e308ffc080840800d1302a45880580802a2f0895f88134,
  0xdb3d1c0006081b133000838802a0806305009efc80fa081494b000e108012764d240038071aa401f01e5d84005c0bc9cc001608005930724f8801e0800a99009c6c80365aff90001e047814001e0800dff005388807201e714004203555000480800611005fa0822a01d78c002279d328000608029d70449dc800e0b8fa00042adfe3c004208ac0f9000028801c0800a3d0d5960809c020fb80032080149900a05480360800eb10017f88096083cbc014e084e68b00009080da045a240138281614002a085ce750000b882380805d65001188802008003b900c278800a02a534007e0800067080022d0543a9000e0803059026d748004088866f000054800c08001a50800623018025001e846de000360800cb3013974805a08154d500024080800800f47000ec0822c5fb368002c08005d1039f70810214d124028c07d45400568278580070d7d7c80096,
  0xe42fc000c08368ed0000c4802208000df0bc4188066080055101f28480020800dc93adcf8801c080188501f68080620803b9f0009a4801e8cc780002e08014b10054b48026080024b0542d8804c080016f00c0c080180804d5103ba9080380811695001760800408031ed0009a8805a7be9ac0060121e5400180558b40032081ad050004d08154053d7801c208006170086ac8020a67b1c001008003a10286a480140803277000e9c807017f6ac007a169948001001d08804404b0dd8004c910590001a080dded000104801c080017f01a6dc803608001af00fa08805675a8a4002e01a850023008efbb500001080282805c0001e2a40d40008080059f00d1e4800c0807a57000824801c080031351bfac801a9c0a70005e0804423000d44805c08009d9002f5c8382050f88011608026ad0134fc80a83a0cac01ae08006650184e0801e08c3e7500006c80060813adb00022880da,
  0x2bf00c007c2f2df400901c7664002442d65c004e9a4b50003808000471aca80805e080027708002e702daed01702159e400ae03ba5801480801327008ec8804208046c700f27c8164080952100275c814e07c7700176080021d00783480461b5598005630989c004009f068700000c8002082bcd3000c688036080246b00162480c008052130048448022086e765000108802424ced000442d24f800840817b930000a0805eb8050c003c087c675000024808c08002a108007d30055cd04ba66c1e000120d20cc0098080229f0021f4801c08005090a3fa48050d5be3c000a49ede0008408002ef8047c8804e0803a6d00c5f4802608007cf025f30804e11974c000409d4c3100000c802a67d62800440800c6104cf708064080045d051ee8804267b0fc007a5a5a50017209801c002c0800bc39ff5548060048d3c0082080131925ac10803e12d5c40528,
  0x85d8830000608014633088004608016bd07b33c802a08b8d9f0000788008083e1ef0000b88022bf7984000208017a5000d408006040f2400fcbd8b1c00464971f0002a08034bb01aafc80ba246a08053465cb80014a08294a9000114804e080130d0053708030025b3000060802a890007a4800808005ab14473c8006c8e4680054080064948a0a0804808000e30555d080240c5dc8001208001a500ce74802ad48cd0003a080336700f114806e080137b018080801608001fd03ad7c801e0297480014087dc9f000050803008046d502f6b08034089f737000078815e08022e50073dc804e08004093c391080dc0b8278000e080036d0070dc801c0800d0f07137c8252080013908001610179a101700458c000e855f6b0017c082634d000d8880ea1b398c01800809a1300019480600da644002807827c003e08039a7022d0880280ad598002a01e42c0008050794003c,
  0xd5e2d0006a1a25840096080003d218e50800e080c49100016c801008046090008ac802a08005db06840080c008010e728ab80806215185c00280fcc84006c08051d30142bc80180830f8f00009c8012080211304b0c08006080365302ba1c801e08044a10133c8803608111fd0004bc80d40817ed90006ac80120804787000340805208039dd006474803c0803dc9002e8c8006448338002a0804fff00075c801a793430006a1397f400141fa794003a088df110000608012080012500c3b48078547e3c001e0800d3d03a4d080720800233080028700db8500421f114800663cecc4001a2df86802a408029ed01cce081ac080a27900045880940800185a26de0808c0634480156080410b003ea481020800199009218800acf51fc002012b9440016080007f0800089082ba9004213a8bc002a0802c7705b200802408001010a6f98803608001bb040464800c02bcec006808002f904cd3c8118048da4014a,
  0x80e3ff000ac881342c14c0000c020008000a08002e702f634805a069960001402b7c8000a0854a610001a4803e0801885004ca880ee08097c3000d5c8012080062f0198a8828a0802173003e2480460d9bd80020080c9eb000938801203feb400467331b8019eaef2940032080181300f33880480821361000a4880120563a400f0088e7630000a4801c082d7e700012c80540800083080020b03513d00e469e0f400746cab34001e31a0a8002ebfdaa401be32a8c0016031ed8000200838e6f000040805a080849100048480281804bc002608012710021d0801c0800d01001338804808000f10184c8802408008050064e0803e0800a310067848084080094d01f18480d804ae04030c081458b00012480de080210d01da3880360f3484013e08005cb0040308094075fa800660801ecb003dd4802a42661800180800de5001638806601b42c00020811cf5000d88800c,
  0x52e8e800b003fe4800f00801c4f03f12881e4250ec00048080025f00c3f080a82543a0016208002a5026ab48008080062b0027ec80040823c5900114c80305cab7c00144fd1ec002e08005cb0e4c60803e080201d000f8c801203ce0000700802849001c208032080094311d53c80468f0070002c058d48004e08005951d0d4c802a3ee41801146ef8c00210080e819000520816008002a1ac6b60804a0851d030002ec801cb8d5d400141ff804057404bef40090080028d13b0848024047f34002442da94003208005030a1c908018080058f0947c080b4186dd80052080b5af001a04801e080037307fc38800c0800821002460808a080018501d22c80020e8b280012195dfc00360db488012a08016d901518c80b608007c9080094900240900a00800083095838814a3f467402f608004930033888046081a23100141c8014080049d1a4d6c805808046c903cb048096,
  0x801ddb000c8080a201ba9c004605b7d0002021311000ea0f0bfc03180800b8d958d3c801c306fe400a2080025908002e300d891002a031b0c001e08010b10019e080664c194c001202b410003c080002b07e9d88026083c521000154812c33d57400ea02ac8000100800101080015d04aa610012042ad4000e058ea0006a1129bc008408ce79b00003c802a247a100014100d68001635a684006c0800e7500492c808408044fb01982480ec080910300076c8018088b13b000134800a08005b307b060807e0805bfd000744805c3277340064026cac006c11754c028208000131b52f883020800e7d09dd5c804608094c300b5c8800261bcc40012080c6a90015d0800c154048004c70e720004e0809023003d74802c0800209024a4c800c08084610002fc8088094fd4000208001d33ec140801e2049f4008808008ad00771c805a0273c0003c,
  0x52e30c00261716a0002a802094004c083566300009c80680801ae30048ec800c080026900a55c803c6fcbd400360800a3d0024388064021f600090080003d1c1700800c4d7828000e080bc7700013c806408001d30800281027a1500d419443400b2080009d07ccc880ec080007f08001cf097a610046965184000608007c97d7dc8800e07873c001c08145070002c48084080118d00807c8086036d60025203dd3c0160080063d01e7ec80140a2cdc0004080101f002c0480386a9ffc003c097d40700001c8046084a11d0000a880600801c3d0040388278080228700afa882f408001f308002ab008f81009608010030e6be4801007bc240006228288004e080f0010002dc803c08003df005f34800e08056ad000ad880943bbb90001208270bb0000fc803c09bf1af00000c800c08012b901101c801235aeb8002a031fec00500466f4009a237330000e081131d0000ec808801a82c0092,
  0x810da70022888022a79eec001e0801f0d0a16b8804e1c79ac0014080a039004594800c39bd74013e0801d5301b9a0801208042530266ec804e0800b993e402080220701f4007a0acd6df00000880240438a0007008000490800061374f410074080052f055048804c0c69c0010e718cec01ca044ad00174080028708002dd00ea6904cc05955000120eaf9c00140801b2f0060048022080015110e90080720a148d900000c800c0801849031ca480480800259460a1c8030093b65500003c803c0800fd1000ec4801204b9a800ae0806c05008ae480260800191080023900a731009079d1d000cc943d08001e1b274c00429e7e48004e10ad5c002e08006f76f7da080060805a3b021b6480f60800851020328811c08019450154108018100000d12c2008072080483d00043c818689b63000829fec34005009138ff00001c812a19aa7801020d0e3c0072059eb00092035aa40310,
  0x8211d5000120807408000ad03fa48802839b2c800fe08015832e063480c6081da670011e0820a1a0804014e080015b08001a50303f10036518dcc000872e23c00228771d0001a0806d4f0013248004080061102d93c806e4ea0780088b085d80090032fe8008a08045d902316c80500ad39c00f608076030003f880ca086a1fb0000b480b6081261900239880882964d8018272ce0c00c6080201b009e688046174aa400d286c358003208016f701681c803408019a910cbcc800e0804bd900269080600809a9d00cd90800604a6b400160800ffd30d3088152363f9401a209453002b80800c772061c0801801c5f0001808004ff018a208032266c6c00a8080ed95002e7c801e1f49b000720651ac003610f9600016080057704932c800e085d8ab00005881d208005938d893481c208195bb0004b080de5d6ffc0026086ab9100002880480802f8301a3f88030,
  0x80696b008e08826a08036f70019ec8042080013314cdc0802608002ef2d3fdc803408df13b000024800e080006708000a3039471006608003b9033a7c80040819913000954804e03b5800002082753f00007c80f6203050001c131ef8004a08335f5000184801e080b0e10001d8800c4240700024087c7570000288012080188f002f5480248cb3340018032044003cafc394000617ef880036080195b0014e48004054fb40080107df40108080205f00671c804c11c75400900800161080029500d59d00e00800a97022d0c8330cf424c007e08009593b6d70801e46b9dc00160366d80038083f155000188800c6c944000b80800241080025f02fa91003c1f1688008ac4c97400240937d1900000c80840462e40054080e6f30021b48038421ea400c0669df4002e719b8000e0080da7100074080a20800d1f41949480f4080041957999c826c0811a9100028c80220537d8000c,
  0x8051a3007c1c805a080007f080033704b83900c40800f670015f08018080e869000720804a04e47c004228620800604229c8004c081acfb0004b0805c02df5800f6c7f69400f6032a20007c0854b990000488150715ed800080ed5d80006230dc4005208021e9009ee8802a02be3c00245c9fdc004a1aed78000ac3a5240030057f6c01c402d77c03c008002ab03e0248012032fc800b8058cf8010a080799300dda481240836fc700008480020bdf08000602182c00280830ce50000b480480334d4003008064270014dc8044081bbd7001b7c802e0802dd30b2ff88018d5f2880086232c04009c0bfa6bb000004801608002bd0115f880680800fd9002078804008079b700028880ec080149f00ed50802482c05800ac080d661001f5080323542a4005827e82c0462021e2800020800acf026dd4808808001a5546f3c8186,
  0x803a4b0028ac802808005b30a562480363788e8003cc4011000060af92c00aa1ddb9000f40663d800504b8d98001808142800ee0800295005ba48152080025f080065300dc4900e25f945400a40803b9b003e148072391ec80006080029301004c801608000250a3a70821008000a30338d084741f4f88002c0800e1d001a30801e080071f16c15480285d300c0008083611f0000648052080055d098af0800808006f70079408094b20cf8000e0d91cc000c0802897003344801c08001c9008dfc8002029df8004c080008b046d70812208001af080044500e1dd01bc16f6c40090085d8030000c482a008016d90010f480a0081d0f90000b4800c01d01c0006d344f0002a0801a4d1aa0548054080006108000b509b61d004e0800139011808803e0809505000fd48384b476cc003c03aa74008a08002574ba948801c0800199009e70801e0812cf1003d2c801808031f70293dc80ae080006502d3a8806e,
  0x80cc61000120801ad77d64002a53d2a80042080063d003c7c865e064b48003c410760001e080015d080078d00be45001a08002e325b8b082980a5e40000e08023c500a9fc80100e8d4c00240857a5b00006c8068d583fc002a08000df0307288036086f3b30000ec800a76ef18004e42d9a400842108ac001a5594c0001e0800f0b310204803c0f5adc00482e9ed4002a0828bd70000888046082f4250005c4808c062774001c0800a130432fc800c08529c00121c89300060080ca730032d0802a0809539006d7480441c9fb4006a08004c17d8ce08030081112b000240824613055400f60803eff014d48814008001b100dd68812a5c98a4035608018d901ff2880a008260330001c880080801c09134cc8804608001eb00864c80080803c9700104c805aca15a80024081429f00142080582fb6500098080001f0740008078080092b00257080640802d710109388032,
  0x4170380034021b10000208198cb0008a48048699a840046384db000365d585c004a452350008e08024050012548044081db210002ec801e03bef000c44c22e800f2080035b037eec813010422c021c31d9c4019808055a9008e2c808a01c18802fa0221c4001a01ee80001e02e9f4000cb5804c00940256ec0002080004f030200801e083247f00051480660804c0d0003c8804208024f700212c80240801163001d5c8010476f9400326c824800e89c1668001a08182ed0002b4801e0801df50586a8803408000c70800727011d01036608002ef03ba2481b208016130b15908012080058f126b2c801008b4e8900002480020ca7d800040812f050001808030037c20018608001af012edc80e408005ab0114cc806c082bef5000054802c080993d00db5c800c105cf40072080826f00aba0803c08001f7008ba88046c7f3a4007813f14c0006,
  0x3701c004e0800f29022cb8800a4cda9c002c0800e1d0016f4802209d3f4d000018802c083ad750000d0806a0800517004dc4800208004cf005de8800c0803ba70035608084019b980006080144503fdcc80a20a4eb8001c08000ad5705d0802008001b1080031d00d63100060803577009f2c800c23675c00700316740044842eac001e02b228003609eb5400c4389fdc000207b3d000421c117c000648ee40003c0805db901d1f8803008063410005688006080025f04eeb4801e105620000607c51c0006080187d02dcf880540800a1f00b1e08202080030126aa8c85467557f002000850581000230807027a2f0000c3e2d280006080040700c15c80080800e1731d63c800c08003a94ca144801808006fb984724800a0828849000120803c08057d1013ae88044346e2000240abe99100000880365e28fc00a81bf5bc00ac080009d056514800c080260b017ae4804a,
  0x54859800560804e530074548036080239504d900819008008db0053a0801206bb74001e08015d72a7c80804408f4c49000028809008005d50718a880e4019d9000ee01b6fc000824004c00220800059080015d1622a10114080094f00de18805c160300014e07332c008008fd5c019208001670e26c081b645470c005808004c700ef4c802a08002ef0241b0801408015bb0064888114080327b000880800c055c5800400800d010d9938801402f9c0004c080009515a338801e0cc9fc001e08007e1002df0803c08286c1000258802c0800527055ca0805803bbb000122000003b565e480505f22ec001813587400d6080095505601080ea080010d043eb4813808016970823a4827ea64270028008002870ccff0823a0787ec00060800599002910806e08003fbb035dc805402edfc002e5b4df00032084663d000254803c01e92c000c081f0930017848058279fb4002c,
  0x9be5c001e0807f63000240807204bbac00060371d0006e04d4ac000aa001a000121f3f8c009208008bd0e9df8800407e0300030080031d19f230803208036cd00251c808408002ab08002cf00725d02dc08005ad002d3480ea3bbf58006a0801723000da4800e08b47b500008880060801d7b04282c806046ea240046080010700f69080c60656c4001e0803cd101a3588054080048b13278080560973ac100002c84d427c1640040080044f78c78c800c08009d9007d64803c0313bc008c3c46dc001608000bf08002b3020dd900060800cb3010b9c801859cc0400022bc65800640801669000f3080240808e910028c8804e0dd724001e3f3d5001400264b0027c080d4b100062880220804a0f004aac8018338694000c08055e700b394804e080ac4f00b9d080080801a890f82008004080d355002208802ca800a0000608036e900680c80640808eeb000b94800608e4400054,
  0x801517055098804a08003d120242c80100800af11b9b0480f00800fef00adf4801a090950b000040801250875c000608055790011908048080061138e000803603541400a6080006d034ff8803c0803c1702be30802c080490d00e378803c031d00000a9affa400560800239987c4080a2061da404de0879c000980802dd30207b082d0080023b222950801208112990003bc804c069b6400062e8948008a0800b15004eb4800c080017b14175c801808003b9089994802c080166d0012f480be1d1798000c183c60000e0807969000c148006080015d0800199070829000a0815d73001d4c805a0800355050370806608015b5003d14801e08054a900364880500d66a80042081f7ad000a548048046514005808000fb13fc14802045b5dc012008004ff002e0c810e05ab98000a0811bc9000a2c80840a224c00b40803001087ce481d609200cd00002882e6080018d01040480da03cb680022080120d001074803c,
  0x8154ed000990803242955400060808ce30076608034030f480026102a3c00400ab6fc00080eead400220803e09005538809608008dd002e7480b00801d1b173f54804e08000650342d081083dcee000d0873fc00012080146b00b754800eb20d80001c0800287550fc8800808006790a6058804c073b600030028d4000b0086411700022083600493a0015c083cfc50002f88012024bec00e81a8164006208575a1000170804c2e04b800180800115080015b02dc49000e030f8c001c7ff29c002a03d74000061ff50c00180800a8b0261fc809204bce000a60800da30022bc808a18b580005c080a4d50009e8802408003590af28080401ae20000e02575c0004c0811a1d001fc8853a08013810062648170080df4001c04bd8c00420802135001b48800804b428000a085b1bd00006c8048080326f00126c802c082e0a30000bc8082,
  0x80f120003c0ba2a80006175fdc001008002bd1ecb34805406939c006e08008830124b8800408018b90ebe9080020800853002c248016080079d058e0080f203554c008a08043e10003b8818c080097788229080f00807beb0001d0808829730000420820f8300030c815227a558000408010af001530804e08000650d06ec8410088fe61000064803a08212770001208060583920006c08000d3080016f0193f9009e182dec000ca4bf1c002808463c0062080da0f0051e080ae080235304b7c4804009ade8100000c8014464c44005e0818f610007e0809ed551ec0142080028d253fe0803008002e3005dc080080800aab0771708072849b9c00ca05f8380126092cc4000e0878e4d000130800621d5c4007e20682801bc0789d0000a125d8403c608001bb0146108056080015d00d87c803a0834a870001508068080835d0155c080240800b65376558809ab2098c005a,
  0x8005c9080063d005545002608005113b49b880060ffcd4000c080368f0052e4802a1039d0004e0253dc0034080055702bbe4800203cb98007e08010af4c884481920835e8b000218827495f88000140819b17000208800a08000d30565a480020800251028940808e08009eb5eb7d480fe8a2288007008000e5028c0884d008001fd2993f8804202a2140082423c60000e02e12c001601e7c8003c080025f01aa60804e359de4002039571c005a0807f79005a7080049037c8000608001af01b354803803325c0028080009708001992047d5000c08110410001748044035fd40016080085f003150806c2a9e2800ae08097eb00017480862827f00048292520038e10a8ec0080080260b00578c81363ee2a8043ebaf744001408004fd0d8c4480280803eef02d6fc801a08001b700df708052151e840014080b2010015ac80060876280016022d940026,
  0x11c1b4018e080615b00a970811a16367c018a0800107bbf4e8814608000c12521dc822856f2f400b2082373d00115880b603049c003008f585d0000148028069d5c0002091378002e08263a10001d4803610bc0000200ab8c0005a0acafc005e08296ed000090801a68297c000a375918000e08d353700001c813224cf08001296a4fc00dc0805cbd00354c8078080166900d0bc80a8080199303483c80626f67a8004608202c005a080274d0009a880320802027002f1480160801a0502d528804a11f534002208017cb01c800816808001f308002810480f1022808015f7237c6083ae09559e900000c8020505ffc009608018670016b88018028778002209ab9c006e06d238001608047990003cc804e080122b185a008008027f10001ea8d874006c9d702c007e09716000040801e1305920880020823fd10000dc802a1976800016,
  0x129c2001420800133017cdc83cc0803c89013dc481140802069114774804a080cc59000458801c5b3470002c0361d8003c080008902dc408012081a8a500086c801231841800f40855b6700003080f80800c5b01bbe0800a360bf4011405d48c002a075030001e08000df080046901154501ce181ff80020266e2800300c5f98001eaaf9fc003002022400180801145002e0c81aa08039950051b88012058834008e0800be900a938817c08002d7033f40810e0805afd000a3c81980801c8b01063c800a08154d3000120800208888350000dc8018020f14026a02c938001c0800557002b208012088f3870000cc8084080067909dddc802a080020b48e8e08048080ce7b006a5080a82802c0004879143000da08016a9004474805a0800a7508d6288064080006b08628080480800f31002130803608012b300705c80020812d0d000c8080660801fe7000964803a08008bfc4be40802a08004cf00ee448030,
  0x116ac0002601d38400340804eaf01764c801e080022d01aa90801808008f5449d6080180800d130239d0800c0215e8000c0801b05029dc08066041fac0038898c9400d208007eb00686081da081a1b90007f481c20ffcb80004685f20001408011d705286880280800a9fc14f28800c08088670011d0803c08001f72ef51880360819d6500063c813e39c45002ea765d24000608012b300eed0807c080059500a878805a1ff8cc000214abe000162d30e4001a080013d02a3408088bd4d7002f608001a50236fc8028019dc400140802519000b3c80300801a7d1e89bc80d00bc40c001e080eec100513080060800e7d2095bc804e0816a95000138809c080006b0765f08018080017b00d08080f6279594008c31792c0006081acad000f70801e0414d4006a080115f163e608032058c3c002808033f1001914800807ebcc006674d1f0019003f1b00008,
  0x802e850011c880d019f6f8000208016690060c480300b144c0016080279d0efb0880300655080084060f300054080029300649880020fe4ac00fc080127105abb4803a080083f006b5880bc0872979000080802805085001fa0321ec05ec080041b00c9548008080137b00bffc800a031bc0009008048ef01a0a0805008001af135c808052081b3470001bc80a40634e4002808011ef026ae4805c0800061080006b0354bd0016081c5d10002a08012080003508003730645b500320801b9d001bf88022080105110adcc80140850f400180802f7d00f1e480601225fc0060ca711400180c43fd50000048208086e14001801b7d40014080049305464c80dc0a3614000208004cd00543880d0978fa801b204c64c045616880800286ede28002608004bd4915c4803c08018a7040394801c5daefc0006170820000827de7000a8080009d025300801c2f7e580084,
  0x1278300006080048b007d64801208005f3022800803e3522440022080137b00bac080b0080184d071a20804803d8d0001e0801bc002403ad4401060800c6d246e4084b29da1f4007608000f1015270805008006fb013330806c45336800180801bc500ada8819c08126a70014d080621000013548ccc800a08001a32b26a8805a0f708c002403f6e4003608035dd05b830802a01f764000e092620000c080d1b10004d880ee080170900a22480960801e0706bc4080182d2970000808000fb011a80805808008e11c8030801e0804e4f01ec3c807aa59ce0012c22e0e800a20930d4017e303c7800ce0802db300100480ae0802f05003230826a08000df0fa5f483c0080099b0e0a64801c0800b652405f4806219e340000408007eb00ae78806e0c9fa8d000004802407c324000403b694002a5476c8003c081ee89001740804e080249b003f3c8030080574700ca44800e,
  0x8005150a6fdc80182c58d4002e08b2a2300006080120801acf005ebc803c0846ee50000e4804e0804997003408800802273801c6080e4eb00015c808004e0d401127039f801686a3d2801fa0836dc70000dc82bc08004c7013344809e5128f0007e0f7ccc00048bb2c400360804643008040802630fd7c002a0358a0001c026c28001204490400560801bd9014a58804c0d458001ac08105a10038c8800a7ff77c00740eb77400300800761069994801208018f51cd3d88004081e66100072080180802ee7007d70805c0a8e08050808061c701207881260cefdc003c611bbc023c06425c003c27d04c00040801c3d003654800608003352231a080622977e400240801ca5000c34802808238c100054c8002080041b08004cf00a7810030082a5b3000920800c6d1618005e0827b6f0000cc8014ba2ac4008203db600050122a800028,
  0x811ca5000150801e08837d300006c805091d884003a0470a0000c8ca9a8007e080013d24c9e4801e08004d50089d08080080b52d0005308046347c9400320463a0002e08008c305367c800608012b909e3b8800808001fd028b3880a050e668004209bd3c01c2080091d08b3e081760810f6900151c800c027bb40090b0fc8c00280f61d4000e080c311003a3080640a2a3800180800653035508807e083d4b300018c80b0146c9c001c04db14009e0793d800dc080008908002e70af051013846506002cca0cce80010080016f080023b0227e900aa3e31bc001808070c701879c801607d20800c80d6e9800be0800359018bdc80aa08a388f00002881300820cbd00010882700b1c48000e0800107097e7c80ba1f8578000438d300000208427f10001ac801808b886100003480a6054a80004a052a14000a08281110000a88054184e900002,
  0x12d290001e460854004415640c001608002a500cfc0804e98a2ac00300906b401700835e5500037c809675431800cc176c2000280b9b50006c4be448005004797801ae34b9e4003c084bbe300003c80fe080215b0427d880a008000d3531e28802c080038b0206b080ba3bfa1400d6218bb0006608065a100030c802c080d2a300400c80ea0806ffd002458801002737800260800599013994800c082e5cd000724801c081a5970000cc803c0801f1b002c34802408003f5182afc805a08115190001c880c8080616f00104880180a3ff9300000886ae092057b00002c80c60816f93001b808040cc6c000012080292100e1e4804e08000c70800125014641003008009ad3b1ae0801e08043930042b48060080004708007cd03e1b5005067718c000a0802f7d0035108024197d78004806ad580032081561f000bec80a808364270003d480301eec8c004608c876100001880061bc5ac001e,
  0x804a8f0031b0800e0809b2f006904807c0828ecb00063c80380931ad100001c82980809881000174803e08001a50b0cc0802809c9f0002c08002ab0800599005a69004601d3c400c6080092322c8008534080357d029ef8800e0814059000844801608001b1009e708068080129707708080040278e8001833ded8002009dfb57000008801808077ad0198c8805e081d13d0009fc801a099b98002207ba8c003c54d614004208024fb014088808685f6e4001e36d2e0007e0889de90000bc800c080ac4f00328c825c080064d05e20c8056209c980022af5f2400384c25d40016052278001e0800b2903d104805c2b487c00d2078d300072081b54d00079c8186928180002a0800c9d012214800434695c0036ba56b8024e0833e4016c081a8f9000e1c800c08017e1034164801e08023dd00f810803608b863900006c80060800af300a068804406b87000d2103abc008e,
  0x801b41003f9c801208009a3008958800c025680009e0800c6d59e30481200884ec00100d4d9c000608013f91b5f58808a081a07b0000cc805c0ba25c002a0865e8022e09ebd0700001480660800bb90a903080341af44800a810cd2800120c8dfc004808013df3361a4801e2156b8003e080293f087ed4801e08059ff001d908028081eef9000a20801e080161901a3648224055864026448728c002e9aaad8001804a9580032dac204001c1b642c00300350ac004a4fd3d80022080a8b500a38c818002a414003208002f500ba7083f4080061100409880120801d090054fc8002102140003a180000bb90d6c803e08014d50705508006080675100862480480803925015454801008029a701e33c80508d28dc00160800fd9034a5880080800329c27aa88006080130d08826480064114a00034080074f060df88020081dd9b0000f880b4080526100b2f08010,
  0x80006d0800515056e65006691849000640ccc48005a081140b00069c80380807d5900022c80063a87280004023a30000610b0540074987bb4001e03ade000a0080cad90005a0802cca1128018a0f22d40068411884011e080049d5b027880e6270214043c0330e40012080002f080006b713401016a0800f67002fec800c612cc400460472f800180424080092082743d0001848024029d7400181304140010083307d000564802c082166b000904800403fe7c007ed58340001808060cd01e030804a0815b410000ac80b208028df002508809e111a5400061ea7f000b408026150279b881a408000a7370160804c080002508001a511a37900cc25713001fa04e73c01060803b81027450824208005c91a7c64801608016d9003e4080207700000010088c20008637b76c0022347730000e03902c00660693580076,
  0x8002bd180be080f6c92a4c00043ba59400a46d40ec001c14f424024e08008f900c71080d60803109019d7c805403e6f4006061cdc400180a704c002c0800449080045d00437d0010095933d00000c8066081b9bb000168811c0198100118338ca00038081cfa300109080942f7cd80054319ce001a60848b4100009480a82e6f2400ee0a624800123639b4003c01baa40006cc3480005004f9a000283777f000383fdd6000580802419004950801e03f48c001a020500002808023c50015f0802c88cc48004802d7a80016401fc400120273a8006e22ff4c000c080a0610001dc88e6080005308002510b4ca900146a83d000280747c0000c08019ed042fd880082a09b8000c612a00000a0498fc00c00800aa9008904800e0804cf100f830802e1b6654003c11d51c00b0,
  0x89a100078080a800034528d98001e057954000e085cd2f000040804008bd40002a0802f830196a4801ec24930005408003f142643880180433080084080151100b4f0827e08001e70800329009c7502aa080020b6a428080440800a7b00585880a00801ab900bb38801e740b5c00f20811780064080166f001590807a0802a2503d33c803006ded4010e080013708001c1022061003a5d93e4000c08005b32d3b4c80120810445000150800c31738800cc0b160000a40801bd1033d2880c0085f513000028820802b458004405a16000fc080bbed001e28800c179ed0003c9e1aa8000c08000170b48008022020bbc00720802ce3006fa8803062a4f800a80800cf7001c68800c792750004e0a9b9c00182467bc00e67ccb2800de479cd402107d022401ecbf15b4000a17bd70001e07eb7c0018080970f00465c8032,
  0x83125b0000ac800c08020ab07116480600800dc7002e04801e019910001e080019101cafc802a568fc0017a08066cd01d86c808e080125326f6d080301441500012080358d00dcd480140804d0f00070480400802363000984801a05eed000160811a95001a0480140804a570007e4807cd6b63c003008094e10003b4806612d4b8003008007510ea9d8803c041b80004e0818011001374823008008e1017764801208131530009a0809a38eb0c0020081c393000e5c802406bbac010208000c7080061702e96100340800185333498813e0808911000d14801e09378004e605e53c005081cba4000a08017e9008d00800808000ef080064701595100a00894bfd0000f0800846f2200022080c59f005bd48032079778000c02b060002890705001ca082fa4100064481982404dc00a808032ad0005cc802a5d3ce8005ec1473c000e0801763001c90805a01b524008268f5680014,
  0xce964003e116d700064a4a078003208034d301b94c809451a7340012b038c8005a4c4bd40090080187d005f7c803c29418c00242d7b24001e080031d0119888002070454000408064ab000324804e5330a000300802b6f080e8080440b27a800184b62c8000c084074d00013081de08468fd0000548206080042516cb288012027acc003407e39c006e08004cd1e898080120800dc9003364801e0805d790171a080780800be9059410812c63bcd802320801541003b4c80200943fc006c080078d00283c80b204de9800360801b310154ec800607758000ae080ce15006f0c801a0807e290049d0801806524000060b8e9210000048028c7305c00664133b8000208005ad149cec802a08432b900004080f60802d490369d48040080074f0242f480420800067338010806e081214300382c8036080009d039188809a04eb1c00fc3bf66405fc,
  0x80f241001ca88082261a8c00080d5f64001c080033706f48c803c08038b7000b04800e080067900c9f8802e78576c00a404d72c001c0e5b0c005c0806c9700df54804694ac58009c33f090008a08c0f3d00006c80ae0800d03689580841a0800b0359a6fc830008133bb0001a4805a0800089080017b0d126900140801021012a7080ae0808bfd00043c80180e993c00060800ae5022b5880580238680024045d2000069d6f74001e09063d5000048801a94e29c004804e874001c08001bb0ee3a48030031b6c003e08005a70251c080400521400080080017556e6c080160a3b6c00141b41b4000a0800d810018a8803808047870045888078214e68014abd2fa400540fe924009408001a508003c701bd750044041294003c0d901c005409fd84008a08013eb001048810212d84c023a2df4600322d38864001a08136c90005d8808e,
  0x100cf400820800337016d108024080155f014ef8801e080149f01e84c802c080004708002650ad2cd0052080269f003e10803008f265f000030804208017f5003e04801a06aee8001e0800b650038fc8028051b4c003879becc000408009ef03944480ea111900001e0910d4004278f2400014080243d0027e880282408e800060802735000ce4801808220ed0005c4804208000e50a75f8803c08000490c07b0804e080f48b000504808c080015d03833c835e080b3cb0097e0801808007cd8d0c308042080014b016b8480140f779c000aca75b0008a0807ba100027c803832354c005815f51c002a451bd800f80e0f98034e024f4402b251ab6800040802e3f0007508002084c61900005c801208000a309fa288010080480b001bd880500800871100be8801e080026b0b233c804606ff0000240729780018080074f00a0f8800608003df0050348032174668005e0815a4b000204801a,
  0x80025904ca408066205c2c005008000bf080014b01a0bd006408000e3080028306ede5008c51eabc002e02d558015e081180d00083c810e080003d04954081da08eccc00060283000018194cb000160800557003abc8030080179f2ab7e481160c50f80016080006db3316c80480f4104007434a5e400281ce4a400322bb4c002bc080a9310018d88216476fdc001e08001af080022d077ee1001e074bd40072053dc00018080049d804ab0804408011c30b4a7880840801a17010f00801608006535249048012080011547e1708050123d300010080386f00fd50800e2c27cc00100838233000084803c100f440006080004f080059309bd91006e022ec4001e0805117001738801c0b24a0003eb36cd4001c045654003817c8e4000a080056500de7880c8b7be88027621854c0342057b1803d2166cdc000a0800e593284d0803c08035090246a88002,
  0x80094900324c801a0444e800fa031d04026a080011b78e160830224df7c0024081759100196c8016080e27500016880180290e800123e72dc00140801855001b14804e080ba7f002210805a08001510800175024a5500161125300050029cf000420800b1100b7bc80340892f1b0000b4800e0d59e8001208173a7000e0c800a0304b0007a080277300124c8028080222b002cf4802608001d3018d00801c080cff100340883aa09970c000408508c006e12c770000c08014a1133088802e0800049080015d309c2500121bf948000258a05c000a08001915b2de0806c0800223029328800c20cb50001408000956afb588078842b7800300893d39000098806608bb52f000014807c080111502f5d483f8080b3e1000884801e0800e870c83988076081181b0004d4804208053450004f880aa085a4e50000348040080026b012ef4810808007b5003e4c800808025d900319c800c080ca9f00944c815c08000896009dc800a,
  0x250cb0000808001e70a0ac080360860d5d00004c802e08002831cb22880386ec7e8009a080074500903c801a08802010000e0800a080015d09c9fc801404913c009406d05c0006080475d0007508104d75888005e081859500081c804403a4bc0046081be7b001c9880a2024f6c07d0456c1400123ba290001c08002871cd8c8805a080564d00114c801a021670006c0800233272368802a0800d1f0051ec806408009a9001c74806e080075500356080040800d7903409880de08005ab00a53c801e02c2e0004493b9c8000c0800745a760c0801c0800bdd96e77880020b6954000408001cd08003fd012e7d009e0800377004540803c0a9688001236def400a80806c650005ec8042087a5f1000070801e01b4fc004208163c9000730801c08041ef0550f8801a0883cf90000d4801e154298002442ed2000900496000078081d647000b50800608006ad0d7e4c802a853550006a,
  0x1eed54005a080021d6770d0802a1038e400bc4fd4ec00c40800dff06e16c816201ada8075002d07800082a67b800040800ac10bd6c08002026c2c001c0802c5908ec8c8006080654d00b688805c1f1e400004c88f6800089ef5b8002a9ef7740018080041901abb480420800301151de080e408024fb0286788024081ed21000a10802e080021d05c3f4801a080031d00898080040800647004f9880140800e4b0035f080a8b2a500000c0844d410000b8806aa1796c000e08016cf0025b8800a8e96ec018c080832901406480f8951ca4011408022630253e484de080059384c2b8805c07c6c0003a080b6e1000384802a080025101d77880087bcb68006c04b0d000340800eef159ca88084080198100882080740ac588003606c464001030b784007402d404004615a54800600dac280230067ef8001808012c101acf8804c,
  0x817c03001cd8801e080034700b3cc8004081be1b000084805633b6a800940800eb11233f0807e08024b5000d8c805a08008511f014080240800b990131e8801a08009590a92a4804e0641d8000c080033b0b4b90803415031800326e8064002a0804555002ff080402b0fb004da080dd8700317480120811881001ae880140ee0100052080594b009f9c81ac076edc020a08010a507b160803608090370006ac80760b3898003c080330707dc70803c258d6800020a09f4005408012d10103f480180800d03047d04802808064c9021ce4802610c16000a208005db0084ac802a0c05980010080958f005118807a5f5544006401d58c001a083f215000058802e089253f000024800e0817daf00080080180812ae700071080060810f1b0048a4802a0800bdd095bf08018080004704dfc0802e0c5c4c002a97a190005c08000ef080033d03a23900ba025f1c0052278f40006c2899980012,
  0x8150c1000e8480701012ec006e0801d4100aa50800aa9b834000e08001c100c380804c080017b01042880329b79f40094080160f00791480ae024600003e1586ec00728a7c6000c0080004708000491a1b21001e0800e59005d34800c080800f00043480160c546000420801faf00819c800e0812c47000e00803008009eb04732080a008001253796e0800c0552d80008082883b0001d887b070500800fa080023302be6c801e08002cf0115f8800c814d10005a08001bb0149dc800c025b6c009c840774000e08047ed039cd0801808061e1008240804008002ab16f5c0801412a378003acb7b7c0018080001f493dacc0e00806fa3005c74802a0801349000fa0802a0803e290015d480be080064db144108006080007106608480320800427005c60819c08002a5117a3881228e540400e804035c03980809b400583553a4004aa6f0a000f60800a63048c7480160819d80020,
  0x6a648c003c0801d35040c3480460672d8006052c458001a4e96a4001c081385f000204805c02eed400400805eb7000f6c809c0800f0d18105c81a00802fd1008cb4803003e2b4005e080bd67002370801208013930015cc80aa0356d8005208002e3005d3c81340800c77008aac800c0310cc002a0802a73045e60802e080002b080006d423985009e080189b181f588042d4591c03a61dcc5801580801021058c18801601b1ec00240802cad046f14803c0804a4100030c80267a98d000400d0230004e08024cb0daebc803c080094d21cec4815e08001cf5bf900804008001d35518808044368c48004e02510c02440801d9f00684c81a60853bcd000058806008332d5000068800a08020c5000cb48006080005908003b303a609001e08000e30a7d0c802c080a5430003148024081bcad0006dc800408005810e03648014083eb210001ac803606c77000300baa90009a08038ff00051c807808d72c04a0,
  0xa23280030083c94d000068801808000e5080010f02b37900a60802335002244802a0807603019cf8802002ee08003a8701a4004e0fcc1800140e2d0000de09ae9ed00001480780803ee100076c80660802047000ab881840800a4900528080aa08053450019dc804622aa600030080326300dbc0808c63bc78022c280000767c650810208069bb00023480da08000bf08000ef76cbb90022023e14006c0dc32c002075bf8c013201bc380018080024b08087880d00805c47000288809c08034c9001e30814c0801fd311e92880dc080091d6e8200803c0308b8000e2a658c0040080226703a6bc801a080003d08000c5059c49404e0313fc01c01703f4001408003fb0419ec80fc0249bc003404341c01280b647c001e080161b253bb8802a11414c007008005a700ea3c8216080144d0d45388216068964001412bcd40058050dfc00a408013ed000cec80a65ccd300002,
  0x9b5c8c00320800fa7165b388030080085d0610588070373f08065602bf64007202a298004207cf3c006408056d5000f6c81220801fb503c388801c022590001e27b3c40008057b5c00300801d210072d4800637f4f8000602fe7c003c8b955c000401a1cc002cd2ea94000608b09ef00006880400800abd05f7d880060a3647f00000c80c608025f7030a50809e271d5c005a080010f044480801c6094f8003cbb48500060080074b0085b0800e5fc7640028080a39700363c80320927fbb00004080460800cb302badc81860812adb00268886bc270ad000461b66b4004404496c00281d5efc000c0801d41009b04800208001b7118930804221de8c003a0800829005448800e04bb5c0030075ea4004008152c90022a4800608074b100fc308032c20e0c0028080012500f30c802c080030506d694806aa117b00014,
  0x80534700040c80640805e9f00306c805c156a1c00be080001f080033b0a32010030080280308e4a0804808637cd0000f0802c080013d61c6e8802e080004708002930c3a8d003e1ed9a000dc08017d501f398803e081b55100090480605109dc01ce080e6c500469080b26eaec4000c03c084001a08f38c5000020809a13f41c000c08003d7003c0c80546a7eec001a084f38001e0800125080015b0dfdb5000608007cd0437b08030938e9004980388a0001248265c003a08029a10035e88096021534009e1a2ea000fc1b5378001c080027700b4908024080028d052c68800608049d300792c8068080211300183480220e0aa8001e7af15400022092480004080207d008040801208002c500fef480301a043c00180831e8f00018c806e0802ea505ff3080dc02a7980018028548006808008cb23d0888100096d6ad0000188066080025f0da6c48086033ca0002e43bf84000c,
  0x94e8340042080481d00cbd0808a0543cc00322020e8017a080024108003d700e9d505e608014330e5d588104075cb0004808000ad016720800c01bed8004e44257c000a10f128000c0803a510010808108747150002c08007c9684f888010080075518df9880060800065080017f04019500060311a000aa18160400040a8a74000608003ad4cf8d88026021c4c000c6c2ce4002212d89000180801dd70043e08060143460002608041f300036480100806439006a5c800e01e05800340800853003630804e0aac08b00000c8014492c1400d008015b5005ba480960ffd20031e0291fc037a0800ddb013b708028080042d8647e0800e1f0b8c002a08003df145510804c02014800e0080d925000178807c313860005c08017cb001e28801e080026906214c80400d9e6c00443d080400240c985400540810ab90001ac8060080320900103c803c,
  0x8001b720b5c0804438b4a801fe0870e91000034815a0800047138a98804412c10000640800199009cd8813406a810000a08000df3a60ec803c08000c505c63483d40800a7528765c801e08003b901c660805208007f700636c803c094899f00000c800602287800680806859006b38800a321ad4000237ba70004cc57588005c08006d907c400800a5dbbd4009eb64130001e08008ef031a24800c08002b304ec1c800c13253c00300bb007d00000480460600a80168080051bb56b78801403d760002e08051970110f4805476ee1c03fe021ee0012c075338018a08007cf01623c812e080b9b700a618801e06d8bc000c0806a07002f8c807006c0cc001e026448000e36073c002a01d308001c08003e50d9380800695b1dc003884d384001c06a1f4000e080346d03283080a2081000100086c800610000470ab5e0803409cbb80222,
  0x8261730002708056a7108c00240801d870f70f480420803833001d38800a08383810005dc8048080121f055404804259cfd000c007a85002a6080405d00260481440800dab27dbb4806e08279a1000160802a03bc5c009a0807f15000378806e5928340016055f5000140816033000fc880cc08000df00ff70810c126d3802e4080041904e830801c080052922ff38806202663c000c08024fb018a9c800c71149c00a01c911c0026082253b0000c8802a0796dc02ee24ab8800160801e89011574800608001c9008610801e08003df03ff0c807808022bd0d6bb480300805fb300183c807208006d300222081340800bcf075a58805e0808ed300a38c802408030bf000bf48026704a98002e0c708c0018080002b08000e30a728d003e08043a5000aa0801c3624480042573f6c00120800b030b55008044080035b043c88801e8a78d4002a03e7b800120768f4003008e09ab00004c8052,
  0xb6bc74009208005c9005b408018041270002e080653902592c806e0800a1300a898800a0801aab016ddc801815e4540024080030100dee48086083d5df00004084d44a7bf802581eff28000a0800359017994805a080014b06b3a0803c049db800140800241cb2f00803c08079b10069c88004065880006c08000a35bef48800c0800c5f804810804238ff7c00080c36e5500000480963f475000040800133080032b035b690006080123106c39c80fc0434f4002008001fd16a87c800a080c2e3001050802a731b14002c5d96040078a8218c005a916420002a083003100026c8052082e96d000198809608013691eef1c80080802173004e3482a6080d27f004ee085ca080064933df9c801c5b320c000c041e7400543df224001e0821bb3000fd880620203a4000607074800160804c15017d54803ece2c60003408003e5017f5880900801c7303ddb8800e080762d000c048046,
  0x800f4703fb6c80de76eaf00144509f180016080284901046480120800481007f3880ba08004eb031e9c80242ff814002a0801e6d00b86880020807211007f9c8028080018508002390adc350018083eec00020801597251480801e04027c010c080035f00d56c806004b7d4005408b4a7f00005480720800ddb008ee0802a08233ab000114804e0800751056430803c08000f105d648801e7aef140066080085f066bd08042080018d9a6a6482ba08046a90303f881b0086e473000028809a0b91e400080803923000fbc805208005e75c9fd0803008161050001b080240bcce8001e01be4c00b48142240006080244105224880240800065080009702b6b100440fbb18010808068d1001688800608031c7008c5c800c07dd5c00460801e010821b8801e020a6c00a808009250d3f148036080042d004a708056081ad13000274819e057ad8002e1da80400b408eca4002a1aa9f0002a08006f7098afc800c,
  0xcc3048000e10000110800035505a4500ee0a758000200802ab9052340801037bd2000b43c67c8000e09420400100dfd340038d0573400780294bc0154019ac40194027b84001608032ed03d4a0806c09cc4a5000018803826213800220dc0a4001a040ee0004202928400522d2808043808000c10202c881d433b760002a47f22c00201673d4001208049d3031198800cbc0870001e0810e4d00019c806a1fe3c00054080152b0059e88092090e96100001480b208065a1000db0802a08000c1080035501692d401208f8ee1000018801403c250004808001c90800301010ae10072830d1c00188b696c001e08d21e7000070803c080fad9000f68800c2dfa00007c08000970d7748815c2bf590007437ffe80160082c0390007f8805c086f0bf0001d081d4c9cef800780801025004268811a080032b010744800a0801727027db08032,
  0x80247d03bbf0800a08002f5005b2c80907d2dac0056124a30002820000077995008026081097f00187c802a080040f139ca080a2080017f1150cc811408051d30016dc82680801c0901413c828e080d5350007988066080133701cd04800c06d08c015006f27c000e0803ea1001258800c0801e7101901080061279c400c60805f09004c7880a609c6b40032249fe80006080020b08003a10085ad0036080008b0298908042080033b0100548018206a1c00d6080007108000a31d2c510006085a617000174802608000bf8f49e8806002f318005e0801c8b01f47c8228080ee2100225c847a0800d4f46f938801e4ec654008a0800dbd00655880320266fc002a081e29f000730801c080a279004c98800259077c00180adedc009c0800287009ca4818408001a508001df0f1f8d0194047624002a08003710777e880120819c1f0000a4802e08001372a8b0880201cb5d80016d67d3c0024510bdc0014916bf4000a,
  0x800199048b4c80260801073004d8080180801c3d0498b0803a1a907c003e1746e0000404dce800680800647028a188084107f800058090d519000030803c080024108003ad019ff9007a080747b001aec801008040db0017ac801e080030101cae8803008005573682c8801a08074b10021c4806a08004c700366080680a44d8f00001080460801f01066b7c8026080753b004a18800c1c88200102080276d001334802a080442900144880127b3884004208002b3008f60800a17652c0096193ce001dc7cb06800880808cab000438800208000d30e2904805802349c01ce01f63804740807825002e208156327cb4005401dd9c0032216508000a080100f00edcc802a0805a1f000780803208004a9022d4480121062e80036088ec570000ac803adb9048002c0806cb3003440805e0800a7b0534b480ec4ead84003c70cfcc0006080003d0b49388012092adc000c75e6bc001e,
  0x8006fd49056c806c01ce3c0198080116f00cc24859a087138003c08034a5000a808044080a6cf00ced8801e08a046300001c80300800d850527ec803c080025f010cfc80b20754800024103c08002610155400460461a0016808000896e30d0808c066a78004ca9752000860817819000484802a2b41800036082942f0000ec815a08009eb1141e0801e0801db30a428c803608176ad0000a8805a080283d0121a4803e08283c900066880900804bdd016e3880180800139080041900d329015657bd0400dc036dbc01ee0802e39002498801c0800a8b0a2cc081228654b4005808045f500b7fc809608013d500c4e08168080003573a73080201fcc90000c0802beb05bcd8801c080038fd2d2c080140801337060c388084080055108008ef003011003a16ab440008080136d0038a4808a08114bb000608801e080887b00122c80880803a6d0029c480ec4a05c4019c080da8d00014480303000005b2b7bcc4c412b09c0034,
  0x80044f00bd5880be082314002408000b50572dc804a178af0001608598c00e00806073004f0c80521c2d200026080b3090001fc8040431664001a11e060002a0808ac10029a48070080025949988480b608006c507c58081020bb3b0d00000480343b85cc0036080933d0002b8808c08f590004603beec000608ea4c900001887b209bafc300001c803a080036d85f9e080200800d3d0041e0800a080be15006624802402eeb4005008f93a9000014800a02ed10001e08002510173f480140800061025634805a4832f80016080c881004e3c80ce151f70004611fdfc0024081c70300135c801e0d81e0001a0806601002a1c8076080025903d8c0800c0800fa72a2bc8803e765ab40042080a1a5004108800a08044ab014214802a144240012e0885bef000034800608332ab000698800c08000c1080048b026d410072080f59500145c80c608321190003d080482f81c0003c078ff8000a,
  0x8000fb081b50802202a84c001e080016f059070804434aa68003a074a54006e12cf28002808001254a0bc8801e01f644004a08494c9000058803c0800935004040802e080370102952c807208001eb03078080429a6f8c0014083dce10005b48046080045d1231f8802a0801c2d009a2c8024080394102fafc80200866f41000064803c08c96d700001480400fc834003008001c908001cd04512d007a08031670018a080040801bd71de5a8803608041090003cc800c080007f1efc9c80240602ac0026080015b08005a701fa0100340813bd10007f8804e089cff500006c80f208003594d30c881720801fd30a1acc808a08002693937e080484632f0002a080397d012384804e0ed12002f00800e1700b7408058080018d4afb508054062b9802ea08b27c00160913f3b00001880a811e248002c080006b044cc0803c4ddba800360806a910018f4803c16522c00060801a2d0e4178803a0800313540ad4803825db640036,
  0x80dc6100022080f6080017f04a72c82ac04102c02880800871001a44804201c708001008013f32d7ab8801e4c5a740030afed140038123bb40028080108700b934804208007b5004368800e08006df3f13548016032dc0001e08002b3008034800e112328003608059450014e4803c0800e6b00145c80de0487880016139ac400d80869d5d00018c810a0d1408040202adb400161e37380042095972d00000c805c080238f00bbe4805208003c70522188032080345500386c815008003590067648004c21e3400d80801a230ed5dc800c08001f72dd5fc80021b5e30002e250614007a05c4e00046080489b02b1c480a808026b307e27c804a0816ebf00269080580802c0f07cb00806808001d301409080cc11b3d8009a080069d016944800c08095b1005d24803008027550067448278020ee404c808038c500142c80401c25c4005a02b4b8002acdf5fc001a,
  0x48314001e180ce000040801003526c388024080002f1d6eb0808c08063170005c88030080004f08002e718ad19015401f47000d871274001400f28c0048c080090700789880660808d23005654801608000c7080042503ef11000808021dd00172080300801fbb026cc08082080002f080028119580500061dee9000180800059080006d06c60100860c2173b000004801e25e058000608008c33e039c802208057a1003e28814a6145ec00260800de50070a8806408058d301b6c0800c0835f800a83ca39800120525cc00482c23ec016a01c8d0012c0810399000cc88048d760c8003a0800dc90c3954804803ad340012932340000cb0d34800240860e210001e080360806467003144801408acd1d0000348010080074fb61f0c80366fd8c0001221dbcc004e031380011a082533900008481200803dab00074480c8085bec026e0800071041d60800808082cf00cfd0800a080097701c50c800e,
  0x8131c50004108034080006d3724c88044194b00007c225078002c34123000480c6f2000ac080406d01360880089ea6380012094a3c00100804eaf001614803c080bcf30009548006080254b000ff080c808073ab00212080220807303004ecc808a06232800200d9e380226080d5650003e4820c08005bfd1dc94810e2dc3980252c6bd2c001c08271fd000564805002a79c01180800f43007d6480fe8ef2e0004c88beb80002220f54006a0801b3b1a8350800e080b107004a8c800a080003dc72000800c1a695800440806ddb0117e080061cab04003470812c006c0815ddb000ffc801424b85400700800d2d10f2fc80c2080184d00e88880e4082774b000740820e08047710104f4812c0802a6b0012cc813a0ea548000608027af00167c8046080385f0126c0802c1854b800160802b4f022dc4809084efc4017420a15c00860802d65015a288006,
  0x80061102e754801e0804db10007d88024080397d03dd3080700806ccb003b1080188909a0000803cc10006008004937b96d080a608005090064bc8374080018502aed480185200fc0010080420700063c801e26d5d0005090a0d0003608000c70d9fb4809408007e1053cdc801808000c148252c80740a918c00a823f584023eb88ca801500933b83000018805a9954b400560b32dcb000008804e6714f400de08005112cb2208022132a8c004808000d308001a30e63ad000803fe0c00220800107036cd88060080098909b6588048080c4f700025880302c8308000e08003f1013e74803a0ff1680008080004f080013905ebb9005408018850b8a0080ee08002d73d5cfc8512082bd1700020080220a2edc0024080024b080025f01a3dd002a01c7a0005408003b3003df88074cf94f0000c081d857000458801208005d5003f5c80b408002e395dcec80ea06bba8010c08004a32406008002077d040006,
  0x8021950067048018089758500001c802a08000a3064a00801c7bd578003632dfe400bc184264000a0e961000902435d001140730c803388ce07800ae0802a1300e9cc8040086dba100006c8008080008b08001a511321d00b4523834013edb7e88027c450850000a080183b02ab9480ba0801bef0534a8801408005b30618a080120282c4000c080978700698c807008020a100473480301ce2c4003608007570043c88018081b6cb000888802c080064d0bf210804608012d1001c2c8044080871d005c6c803c080144500dda4816c0800c8300138c832601f1800022080038b2ce59c80060800833002a3080480800b2d0df1a080240801e3d0020e88024080035f0042f0804234407c002033a7540006080467b001b40803c324f98023201aff402b2380400008a28e42c0018080057760315c803208005bf00f8388088849b280014c31ee0000c080030501dfd8802a,
  0x8199e50001708022120e640030080156503071480080489d400160801327256890801e0805c3901827c803e1154a8002a0805029000614803a080050302fd30808a085f50d00003c802056e19c008808767030000e4806e08003370071b08150081e60b0001d0801c081755d0000d8802a2fcea400e49e2a4c038c111a84003a24eb500020081a479000550801c30aba8003630000034a007c800c08047b1002afc803608007e1040c0880380867e11000088803cd871000094094e17b00001880320813bdf000df4815a08007730024c0809212bcb400ee085bfd90000c08206ab881c00a208006c50561b0808807902001680801df900291082c05ffbd000580800013080007f3073210066080d04f000174804809cdadf00000c803060b73c00080800301004a2480402dedb40012084edd300003080022ecb2c002408001cf3b450c803608009ad003c38800408020ab00f330804208010fd002a248014,
  0x800257008b108040080024b8b04d080300800b3f0056d08060080008908004e10471f1000e273f1400060aa1d15000008802a04478c00360802ddf007d48805e0801a8717aa2c815e915110003c08002c508003a100c18900544c9630009603f754002e07ffc8000c049c50001223774400604bb82c01f4337b5c026a02f690002a081d04d000124803a0800aa9001e4880440800fbb00b4a082ca5344ac006a01bdc800d2080069d02178c801e294078001e082e5670004ec802603d3d0000403fb28000c08002c500615080060826cef000dd48080080a64900126480340801d1b02a1d4800c0805f6500ba0c809c1aa63c000e7d2550003a12314400300801675006d5c80e687b0f0001008057e5002c70802c09a1d800065306a400d8a3a3cc01f20ab921300000880ba0804297009a0483669c7658002208005fb008e2c801e08e9980014,
  0x8000ad09b778800805d56800280801229328938809c0b9a30004217115c002c0800c6d0547ac80100893f55000054803c08001154fea8c80380831e8b0001cc80a00c24840012084c480014275e00003c01f9e8019c26fbb000480802285000e4080440800db75abf188078080125f0f5f7880be0803e410005dc80540801e710027848042080007108000bf035521004a03c47c00240802cb700eb6480640800449184b9c835a08004931630688176366ac400300801349004d448034080024bba0624801a0834c1b0000e080221dc4240008080f5fb0003d4806608001a308001cd04ef41002a080458f00a2ec812626a3a0002208010bb001efc8038080e01700012480045f3ab400480ab53fb00000c80384332940016080fb4d0035b8810408004c74bf1f080a2080110511cf2c80301c6f3401b40800aab0423b4807e0804f07009a088186080383500084c804e135000001e412254005a080092f006c908440,
  0x80021d9e6c1c8012080002bb0e140803008003ad0109e0802a080009d018204805a0801619014208802003abc8000a080051b7a834480067ced98001801de68001a025054007808023f900353c867e08816a700002882b20808f5300dcb48054a270f400220800a7b004668800c08067cd01464080120800059080024b319d6500600c165c000608008ef018e70806208002e30232cc8060080753d002ee4803c080a5dd000164800a080fc73002c408012141354004e31a100004a1d3fcc0006c64ee000041de9c80006080070929cc6480bc080999500362c8016080a6e700a398803608007db0302948054083b3230001d4800c18342c002a04a8c8003c062730000608004090081e4801e021c18000e08038cf010dd480520b971800f6080591701e4ec81100800c5b432634806608032cf0011b0810001b5d0035002705002fe08074b701218c8080140c0c000605f7280010,
  0x8004cd939198807808025bd002598800202329c00180213640096c0e9d80022607f2c00480802ba3028fbc802608005030277e8804e02600c009610b440002808000a70359d0846e56c10c00ce080135735a868801e09b0b4000c080160f00262c801208000d3061a80800a3ae06c01020311b8006008002a166214880ae0823f630002c48020124d14001801af8c00060817ee1000190800c06d168000c08084a90002608006080337901c91c800c080052716be3c800c0801a691cd8ac80040800737003b94804208008530048d881280800a7f019a788040869a7800cc080055774d45081fa080199701c7a481e6610df000343f78d803b6531bcc0048083663b00028c802e05d750002008011a500b650801c08034ff008868801808231cd000408801808012fd045648807804b0d800a4023120000c04cee800220800107405504801a08002ef633dd08076,
  0x80002f08000c11b61d90082080003508001cf04d81500502510d4001c0802fb303f1a480140812469001a3c800a081829300081080aa093124005e6011a000440801981001c48802208002cf026d9c80080807d330006ec8094082b5ef000294805c08916ff00001c802e0abca8007208109d5000204800608126ef000a38801e0802b7b00135c80180837a1d00015c805626c740007008001eb04182080f00800047113a0080120803055001224804808007cd002f1c80b4087d2eb0000b4800c0800f3100147c806c080247d002d3c802c080a2910061ac80a6cfa350016208000533773f483de11829000624ddb5c00160800d69010560806c21a7b8004e0800be10257c480080ea07c00a00cbc4c032c02227c00120801f970dd6e08022080136738037c80260800b110162108046080004908000e50dfdf50096080031d080041b00d369000808000e315eb488006a086ac002e188b200122028a14004801b3340006080015d0143008004,
  0x8045410473d080c208001a302fdf4800608000b5534a40800a404de40036080007f021cc0800e08cccc001e03a14800460808bbb002b8c802a085adcd000048803601d97c00e608005cf0cb81081720f1ca401b20803a030009e8808408027af03010080720803491003884806a151458003c0807907002790801408600530000e880b808001910194588072044f7c000608006792c3958802408000950f1800802c08001a518a7f8817e205fbc005008022090008fc80160fd620007e01b63c02180809e2300430c80c404257c00200801087006f1c8070080440b00048c8038bfb9cc00282437a4053008003cb00a73c800a0867bc70000d8800e7ffb74002e08021af0214e0803c19b288001e67863c003608360230000c0807e094971f00000c800e062338009408000ad622500804e810f0c001409856400523115c800809b8cb80036081c06d000d4c8012,
  0x81961f000938809a04995c00961468c8004ec3fa74001a08002690806688118084411d00019880381072d8000608005d102281c801608001331d4ea0806c0804c61001d88800c08002cf00fbd0801e080bb4f00194480de0803c5b04315880aa32d55400760800a6100880882309e0878005a0800463032fbc80240803dc900584c80a00803ec30008f4816a8cb97800ac54d0b000fc080024b2d379880144effb0016c0805bfd001a88815008001b1080035f017a1900060803ad5000c6c8044a9783c001019d4cc00380801c9903841480460803ee10045d8805406a740006e0807f43000454801c01f8cc0026080083f0d02a0800c63e1f80016141fb4003806a5a400ca080004934d2c88134037370014809c660010a080d8a10003f480e20820b9700160881944d58e000d80804ce1000b908082088f80d00003c800c0845059000144803806d2dc004208052c30048a08208,
  0x100000d5fd124808a080384b0080a8800c0800a1f019b40801c083b63f0000a880020808f69011c24806408005ad4fafc4805c10dfb4005a08017e9009c1080520816d530000cc814a1d7d080024080033d00b6d080142b0f48002a542254001005115c00140a15fc01420801933000d98808008005570800655003bf9035e1327d40012212328005c0805563007990800c080003d257908802e4a69f4005609abb00046080051104e2348254080637101dd44801e02b16000ee05144400540800d810096e480200800c070025b4801002b3a4002c4b131c00120869cdd0000808010080008b08000b3082b61003e094e08b000014800a7f9590001e0801115006c0c800c0806b870015fc81140440f400fc1c3d4c00a80804cf300261c82a8080028d019bec8048899054006c02194c00520b5b3001ee0803a510004e480c608036bb01755880240811e6f000700802e36f92401be,
  0x689f34002a080aee5000f188006080116f16d8bc8042055ea800245af2d0006608e0bf1000054811408013c3002604802a080016700e538806608030bf0454bc80122ddea8004e1fe63c00568699f0004698145c008c081de9f000914816c08034af0319bc8006080023308005b300cf490006781fa4003c6b009400180803775006e1c80120804969038eb0803c08001c924dc9880320800e2f1c7ccc818c0807af500077c826228f1e8002c5153c000100800329ce06a08086080085d32f7a480ee0ed0a8000208065570003a4808e08006d30021788038036358007c0800c950acdd0802c082534500026880281a32c8004809a038016211799c001a080281f03778080120801d7b003044800a0752280024804f00001e0801393002a0c80120f70200056080121d00467c80541a605c002a0800eb7004898805a01f4bc00400800ab5001b84811a0800259067e308212,
  0x57e4c008c4d40740054989f9c009a2064000056080059f00461c802e13def800800801ca50918088034d533f0005401c338002408000d30991e080680802ea302d3108072a86e9c003a0800b470106f880440801a2120c03080e20802fe7006e04811625ba0000280e74b000506e6050001210052c062408c0d400169adcb8003001cb1800620802c39005474801c39ff2400ce0800773acf88080ba08046df01471c802808000c508001011236e5003030ce34003201bc280022086b6c90001448008080bf89000cbc804803f67c004c11e92c003c080841100374480f6080326b000cd8801289a84c001e08005a7038988806c0800dc702e4a0800c080011900e0b8801e08001af3cad64804e0801c3d057b70800e20ee04002808012af000fe4800e067a18002a080315d00995c809a080019908001a303a561000e2ea0840016080abd30007f8801e,
  0x7a2580150080f2770011088190d0d47800b608131e7003f2c801008189dd000c24801e4fc230001a0800b5704fba48076080614b001170805068dd10001208017a50fa8d4805208002f509df9880240800223579f60807808010510010b0800c0801d35003d68803601a46c008a08008cb009b8882ea8e2bec00180800223057d94803407c11c015288a138051a080007108000e506036d0032cc8230002a08c197f000014805834059c000261b458004608000df00fdd480020876dfb00005880485bacf8002e08077a70140dc805401eda4003004dafc004e67fbd800020800641126e24803ab5ee100020533cb00028080011505448080600802905002f408098080051508007cf00307101cc0471a800c61ff7f4005c0801d21001bbc8054080d42f001a9c802e05e290000e08008211c9534802e080097111b368846408000590ce8d08072019bc40036080020b00a6a08016,
  0x53b08001a222cd40054025aa400100800b890654b480080431bc00180f72dc00580c4284001405ed6c012a0800ad900c0c0801408003a9034b68802408023f9001d30801e2ffca400460800e87296538802c080425501e29080060801b3b003ddc802208005a759fbe0808601bcbc002e0806f650136f8802a0801625000a8c8020141d7c023a080025111e03080a20800c5f412a5c8136080052f45a8c0804a03d424007803176c014a080086907e35882823c70e4019c2878ec0038071cec002808001b70feeec80360726c000380dc9f00022080080f0065dc807e58c1700024325f68001e08000e908002ab019735001e14103000447a6828000a9ca56c00380845f950002d4801e0800c250018e8805208026c9001c5c8014080207d001b9480d008009e31d399481140800373c8c39480260803f5900bca8826e2aa0d4010a0814ffb0020a88180,
  0x800bfb49997c804801a08c002834916400aa43af780060b4b3480070c087a800020332a4000a0822c6100018080068d4d1c005a08043b5001440801879a730009808056e70116e08130080008b08000e96189010194157c580024110ed0002e081bcef0002dc800e080055d0413c88252080180700162481140727e4024621f5c0005e0801633000d2c801a711bf000225f0e8c003201ba18004c08003f50177f080d20802a1302b14c803208005b3361e888004083a38d000180801808003b90057f080421bb0f400061935c00012114354002403a38c002608025f701014880423e71e400d6080153d00b6e880120caecc003c051d7401100812dcd00029c81c002d8ac013a060368005808005030376c88038086234d00015882fe080280300216c81da08066c5013908802c0837d95000200801c0848d85000168800c08031a904ed508084,
  0x8acdb7000040809c5f1b18040802a14800961ff694007608004cf3151e0806008002c51b5a60808659e81400240801b6b000b8c80223f625800600801997004de8801e086c3fd0000cc801e08005bf4279b080060800c731cfb24801e11fb98003008017cb0320b88018646ed8001210e12c00840802a97019bb4806208000d30538b881b614d7ac0190019f2c0018080060d006ef4801499e98c000c08011fb013f9480760b0be000200d7ea0002e02ddd400fc0806251003d14803208008e901e308810c08023c9004a1081f208054a9011e74831209934800ba080078d5f535c8084306624006007c67400200810d93000a648034080025f0080c4800802cd9400ae0a5a09500000880420f526c002a08009ad001ee080062e32ec004001a75400144bbb04000c080c3cb0008cc82442b45a401f885e0cc003c0808acb0003b4805c,
  0x802eeb0043c8801ec8fc34000801f52c001c39daf4001a08018670a67e0803047080000160210540038080b2b700229c807005268c0008086ca400400802047012eac80060424c8002a08000c1080016f0a2ec5003002c394000c0580740008080bb9d00247c805808008692879dc803608001070bd810800608000a303c9e480b60762c800400802077016f3880300830b050002b882780804bf7028a68856214043c001e0841c80030d3eca8004a0800dab01078c8004080236b017ba4803e03d6d0000c0807beb00e648802a3fed5c002210ff80000208044530330a4808e0802b310017a08102080b9cb000b04801808981df0000848036047340006e0809145001f9480240800c8901c1b48018080031308005570086fd00cc080ecb9001fac8012080003b40a8d0806602ff54008e081b6eb0000d8804424b9c001b00453a0006a21b1b400b6081bb830001a080f0,
  0x80d159003210800208070870007ac803c0823f830004dc8022331a70000e080033b008d948016081a4e300208880bc302950002a080a0f3000acc80180812ac700052c805a0a60e800521804d4015208019cf001fd083100800277018e10817c0806227000958802a081c217001a0c8040080062b1451c4802a08000b508006410168f100c02ee2700050056e9000fa08032cb00066c804208006b9a360c8807e01debc016e0804fd90003c080320807f61011bac803a081affb000108801a937ce4005e0c50e80006936834000e0808acd0010f0800c0800407026a98801808005db0c6c088004080007f08000ad02040100e607045c0036084f8f500003880640800cb327f90080aa623a8c00a6080015b069ba080480800a3908c91080cc8faac8007408002ab2dfcd082a086233004800800d3f006490802808000b501ecc0801a09d86db00001480d004f4dc001a48e4f800640ac830002cc870b80040,
  0x818b9f0002a880be10b42c010262f83800060809e3b00d86c80081661e4001208011f5003b38804e08016af00385c804208030c700429880400824fb50001f8801a0996a4009c88c8f404aa4cd4b801a23d7184000c084583b000054802c080013d00b61480a208001670a5f50804044ffd000060800161080052900cc2500800807efb00088c8036080138700a2e8807008a51c900004880320829633000344806a01c98000120813f2500204c805408223150003e4800c080a6b5000ad480c87e0854001c0fd4dc000c91d49c0012080016f03ca3880c02d3b58004e080772d0006b480140c4dcc00ba3912e0000c08051c10171388028080204d013d5880263f7ff4004608a7a4d0000608104080059f0c3dd885320811a4d00045c831879a4b4006208006d34505c0802203e0040006080037108008bf004b9100720800d3f01ef2480440804a89000d348082080031301248080440800779018c988004,
  0x80028716e99080365b6be4000c08115390002ac803cd3ad84001a087460000c080f50300014880460800251005ff481a0029cbc00181503ac001c01b864000217191000460815bab0000cc804e0800fef0cf0a880da09f94c002808030d70038ac80c208177a7000ca080dc0cbc8800a8080022302a55881162ba84c00428540d80022322efc008432c904006c3131c400b4080441700eb74827608002a12bb0f0815e0c3f1c001e0571a800707a64a8002c0be580001ebd747400068f09f8003c18000132a47c08070034aa0003008005cb005280803601ee64006808148d5000304802408179050007b4811e0808ef70012c08392b4df940178080075516a81480668e15e0002a0805e390004a4803601c0e0007a99e29c007608037f10036c0801e080807700114c807e080062b3227e8802c1ccdb00084,
  0x8000350cb100803808dfd0007ed66dfc001e080353b0195c88148080008b024828850cd0bb50000a08008ad02699480500840c0f0000dc80160800409006930803e0826e8100011c80544c9bdc00181a68f400a00a4c64003005aa8c0002250858004602b95c00123f03180008080207d095d88801008001c930caf8807eb62b3c00141fccdc000a080000d080016713fec100200801e71157b8080a208004930211ac809c30b204009a0801bc50ac05081440801ca50010088146081cb43001c6c82700808233000214809c5addb403d210000070800029bf8c0100700800acf0085e0808a08187af000fcc80060800115044a0080061ac7fc0008070a0c00280800f4d17b92c804e0801b2f0aaa7880080818f6100021880540866f97000040801002e92000060651cc0008080cf1900291480940859bc006208d818d000038800ab252c400320f69e0007e81d8bc054a,
  0x8003fd020c44805e080013d039f90802434dbc8001e0803145008ff4800e08001159ff23080040800a9f690be88044118000007c27ead8002408000431683c08020cd4980001e0818d1f00037480461344180066080003d08000f103af1500120800ffd06e6588014080b4650004a08046145e0c00ba081263b00072080ba080222500548480b408008230a221c8102080059981e1c0800808000e30800283014f51075c08001910100a8800627effc00960736400012042df40036235df000280800bfb002220801e080565f0040d4801e080dea10021a88008c3011800720628dc000a085c875000120801801a730009208a78400600802aeb039ea48016039de0001a080028d0147348064080b9d1000144802c080c18d0002a4800aa3c6c80044080058114c5d0801c0800db70055f880385d3268002e0963fc00b44f17e40282080004908000c11544410014080055100c4888030159cf8001c,
  0x800683a0d0e8805c023270036c088728700003883400800241a2af0880120800de5748a64803808151190007f4801c6bc87400067567e0001a081be5d001c548042080062b05e5388018081ce9700140880040800ab5334dd0800632ad74007e0800b29004c68809008001cf03283880120805fd50012cc80060c4638005c0801bef09cc2080d208000a70208b480580800f5b020dfc828a0aae5800040826ff9000f9080802a99500028053520004a08033ad00067481d4080028da09f04814a080062f0042108034080b28b00571880300800fe903a2a8802a0800269029f1c80320b9a10001e025ffc00040c839400563fb1e0004c03eaa8017606151400ea08059b100ef988004080619d005340801408016cf0c1a7880462262fc00a80801609015dec802c08154010001dc80880800b5d0318e4801408035170226dc85aa0800e4b6eb158808608010af0041248088173e8c00620db0280006,
  0x80165508792080100cbe80000c04d3b800483ed2e800120225e40060102abc00180804a0f001fd48030080025f0173f4803c9b77740026080cf070007a0802201e09c000208003c71dac88804c8d84c0001408002c527f0388022080089f1c3524807803f66c00242dcfe400c8061c4c00465ba4000008080d91b0002b0805403f4b800940800089080008b01f0e100120805789000ef4803c0802afb00d11c80e6080044f01fe3882080804a89018138800c08255e30000f0802c0285f8001c0d5f00006208001010abe3c82be864f4003c00805e0d00194080340800265005fe8804208005ad02682c8008080169f09a9dc80100804c2d002fac801aa1f6300012080597b01310c8010080020b4538c4801a08006a3a07eb880b2a0988400560802a89040bb8806a3826ec00ae080b90300055880a8080a0790009a880de0bc9dc00da0d0258007e08046d500045481ba,
  0x800a13001e148012080983b0020b08040081c8f5000db0800c08010690dfc68801e280bfc00ba08001750a6f68809e080010d01012c8046080e7f10004808006044cc400900aa39400d401e334000c896b940028081f83b0000fc80969a1cb800bc02d0a000fa080110502e3ec800e0830631000070847ebc26ec01f4d36a2c001c18f68400140c8614000a7fe8e80060093758d00001880d4080089f8abe708058081340500072080240800fb504f45880441e4630003a081244f0003fc806808003d7258ee480400f75b4001a02f0d8003a08010e7002f7c804408089d100049c800a080edc500025880de01edbc000802060c0066096e61f000010802e08005d100312c802408a342900005480963c282000380e231000ca04eaa400740ea884018c08005775538bc802408000531858e4805207da30003203c4b406ae08080650002908048,
  0x326740142b03640018602ee540026080067f015208802808008c3003fd8801e080058100a05c808c28b944013c8d9324018607344002946cfd98003e01e08c002a08116bf000b388058085328b000168804408001610c4070800c2e3538007c4c4b80000e78d01c003c200d340006084a8e10001a080060800067080092f02948d001208033730008b0804013b39000021fb58c00120b43b800281ab57800205c298800dc2558400062102794003003a96c003408069c500057c8008066134005e050b98006808008592dc218801e09d1540054080314302d11c800c0f8374014aaa03a800a0080061100d398803802dfc8003a080044f068c6480980800b8d481dcc81b0080034702d16483221c7850010808009710045008086110e6400160816a5f0000a880a4040780005aa09154000c,
  0x716aec00180899e40058080006d2a7e2480060803df30020708002081fb910001048018662ee4001208441530000b88034080009508000b501d491000e088553d00001c804c17570400360803d33003e70806ec83cec002a82e3800040080179b01290080240800259008868812c08069f701c020814c08010fd375d58800c08043bd000f1080068f2a140066080107b013d68801c080026b539ee0800e08001510d327c8010080074503e454810408ab24001e0800fd310a4a080a8080375d022df08174080e8af0002f882a60815ae100023c80066803500010080008b19bdb0800e080348b000a4c80900556fc0082080d0a3004ad08096080310300075c800204150000162652cc0062028ff0000c07deb800d008006cd007c38805408fc100024081942100016880080800aa90042888024098c30006408001251c4b08801e254484008a07f45800bc0800ab5081380805202e9a4008c,
  0x66b92400a802439400123156c8016008009fd004c988012119cac0050039ae400ac397aac004e080010f013920800c0892f7d00010880120800ac11a5cd480b408072c7001c5c8122080153d00408880d20257ec0064082dad300030c8008ce497c001002ea4c0006188c10000208000470657f480a6080abf1002b80807206ef1c000608005957666b080020814cfb0002bc803608c13df000020809408001016427f8802a263cc40014aeb254002e08127150001e0800c0804e79014e08800c034fb000360b4264000610195800b4080556f02d33080c60800133d89dbc808a11751000f805b780004c98be78001831ac5801aa0254ac00360cbad800320537ac0006080a0570002988018ab0db8005238205c0002b607d0011e053814043e0ce95800b408003a91c065080bc18b108004e,
  0x996d38009e01e004000c080136908b78c806c0e470c00e808018350c450c8026791590004e0806f8f0047cc803a087f897000060805608003b900c8ec805408006fd00349c8034199fec0054391134000e0265a0007e08011ab0019c480100ad5d4008c051c5c05e0080122306d3a4800e19db70001607a6ac002a08043a901bdb080c808001250800293058301001031ab2000b40817fdd000918806ec00bbc00480800d018535f4813e1c5850005a08205ff0002d480460802bfd000b7080062ca69c00244961dc00184b60b40006081589f0012c08018104610002c091bc8001824f0c8001c0f7530000e158e4c002e49306801ac02dd00007e080a3b700199c80823c1b0000548e0188002a4926cc001208012b9008460805c08005e7158308801c118cb000720f1adc00420800115b17968839e,
  0x80021d0486008006080138108e05c801e742c08001808000e93184c88068358df8001c08011154a808085f409b058001a7c6b7c000a08000ad23a0f0806206530c006a027af8001808008150c53b8800208008ef1e33f4802a080017f08002590659b10016080af4300015c803801d4d4003c080010708001150f48bd00725ae4f800107c459800080802b130087688034080cc4d007da08018089811f000030812c080072778577880e40239d000da039b0c004e2197000010083128f000060802603b98c003a08071fb00cc60800201c4cc004210d8d8000c0800821014c8080e40800fa7013c7886ee1ef48c00448d22b4003608035b7000c88800a08002330070d4803cac659c000608927970000f0803c0800f0d1f24f8800e085337b00020c804653e6b0003633591c004208002e7aa5bc080bc2881a8006a08e98c9000054803c0801bd701298480240800a6f0091a4801e,
  0x80004308000bf146279002a0800b3f00145c805aa1ed8000a80c40d0005a123ae4003a03bbc80018026058003c080174100a3e080320408c40094080095907221c805cbbdd2c004208007cf0091288022597e3400120470d00020a03cd00004080a0f30001f8803805108800ae081689d00010c809a08011e71832e8804e0801a2d00155480800815a5b000ee480c408001670b67b4824e12203800100da868000c5c8650004e080668b01f4dc800c08bc5c008c065aec00fca1d0f404ec5f61f400ee0800b510288d8802a080045d1d4e04800801c114001e0800db700128880060809247002c3c801008003df00a11c801a02a00800ca0801b9d0156548032c1c18000461000017bcc09480440804c1b0022c4802208c2b45000018801a0800a93006bbc80280da7b400200805b87003824800a080023b02a0f08012080061108163c816a07ac98022c,
  0x345b10001482e6b8037291ff3c001e080e0d5000a7880220801583001134803831818400520d43d0001208091f9004f7480a208000470568088066038cc401340201c400160800f7f006d68806838f16800a008026ad000eb880244a9010007e03519c01a40801fa50288fc817608006410188e0802275c80400860811a79002290803a0800a85c2469c808001d9e400f0081089d00028c802e08009890980a0817c7f72a800760805c4b00069c80380ca22c001004b42c00da091d82900003880d8ce4778003467e8a0002a0df26c00021254b8004eccefe40094080229f02f6ac804e08000b3035da8828230078c009008005b300705c817601b7580016331404000e080065568fb10801204da5c00be080152903b430803808058c100a7c0804c0823729000228826008076db0009988042084c14000c080028301a23480a2,
  0x2c95c010e08016db000d4880cc08002e3194e1081f808002f51422a080ca05858401380800abd070d3480ba062f88000e06d30c0058035bec003e08021a10561a080342b7358005a08090e9000aec80901f2384007801d8ec000208043570400108064097248000208003e500dd5c802acb141001f208010250063bc80ba08002816f8318801eb5718c000a080138b009eb88014bad7800132080015d0203e480400804f0902406c800605a0300060872c10020c0541b8006008032d10057f88400082a71b000318807422f7900058080023b00cf608018080263b00b6108024080fbc5000d68802a12258c008c0800b896b1ee481a208012d1006df8802cd21120001608282b300066c803c986f040042191dd8003008004bd0285a88092080069d09de1c80180802a6b08cc548006031c480078087120300015880128c1c4c003c419d7c002e,
  0x828ba700019c802e080009501db38801a08040a90006048046080274d0009d8814c0801db3001250812c0800371ba55a8801008175510003a88006080454007e08003fd00f0f0801208002e76ef574802a080011b014b688036080a27d0035f480c20801e8919aaf882fe080643900d2cc805427cffc00240800e59001ddc803608001df01197080206133700034080077300628880a808003d719d1d881108f5258004c451bc0001e08001512e95e4800225cd80007c080016f034b18800e30d9f4009c0215a4001e536ed80082080051500717c80780806df7000c24821208003cb0058a081e408010c91420c8803e080022d02905480280805fb300d584802c083929b00005c800408412310003b4805c0807a1b0011e480dc093517b00003c802610b4f0023e0ae294017a26c640000c2553a80020089f7d9000068804c080004f18d8f0800e60021400100346d4008a08000fb080022310188100200800e95002bc0801e,
  0x67ff8002c08036e3000a6080249261b806cc087e8000ae08010f1003e54802a4aabf0005ec9d9a40008080025700d7a480120854f350000a080a017e620001e0800191056cac800c080e1e5000504802408066470012e4804a05ac10000a0800a49003bf4809e083f48b000460800c588328009c0868f0001039b010007e709d4c00c62565d8009c022d7000306dac70015c46ab6804b02e060801e0d5bcb8001808014e7008ad8801a08058df003cdc80300806b95002984800401c5cc003e080008901bfb0800476b228011c08000ad0a3c3080120800f6b03b344804e5241b0000608008db001d0c80400acd0e300000c80380d7d2c0046293778008ca29070010c080032b046ea88074029b7000ae070a2400164bce28001e0809d3d00bbec80320801279020a288382082f02300006c80f208063c5000ec080ae,
  0x800bb700ba188062081cbfd0012c480543e8d9c00241e4fdc009c080325900418480a608563710001e083d8082dbe10001b08062080025f01e1fc8078081e34f000e0c801208000712e443880180e3488000a08014b1001584800e09c81800340802149007ad0808c01dc680018026c38000408004eb0888c0802a08227d5000ce48468080009701a13c8066080041b01905080140b3a380078080062305705880120801fbb0029bc804298aeb0001c080092b07ac288056722984001606d38000140c9c98000408009770f56d080083f1340005a04802c0006080003d1d1f80800407f2480008080035b0072388046080026bd41f84802c080080500dcc48058064164000c080672702298c80380800869055f6480a008019b1008304803e9d511000661fc0b4001e0803e630003c88076b36a6c01c20255480062080303b00682480c61037380046080083f004fbc8042,
  0x100007f02413882cc0818581000410800a080748d00038480aa268fb8003008075d900a978800a0a65e2300000c802014e6dc004008005fb002c04801a11300000700810549000ba08044d8a4c8002208054eb005f04806e3a0a6800100f5c5800082b7108003408003b303c5a080541f5828001203e28c01928e20f0033024fdb0000c0800359217a588030,
]

theorem S0 : RSFrame.seg 52065473000000 52065473997880 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100404114410005505515554501155504004554510544511545154514115105555550451145515554545145555515555554554515555545554045155555555555555155555155144555515515555554555555555545554545555515555555555555515555555555555555555555555555555555554555555555555555555555555555554555555555555555555555555555555555555515555555555555555554555555555555555555555555554555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555545555555555555555554555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065472991808 0x0 D0 7617 = true := by decide +kernel

theorem F : RSFrame.finOK 52065473000000 52065474000000 52065473997880 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100404114410005505515554501155504004554510544511545154514115105555550451145515554545145555515555554554515555545554045155555555555555155555155144555515515555554555555555545554545555515555555555555515555555555555555555555555555555555554555555555555555555555555555554555555555555555555555555555555555555515555555555555555554555555555555555555555555554555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555545555555555555555554555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065473 * 1000000 ≤ n → n < 52065474 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065473000000 52065472991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065473 <= b) (hhi : b < 52065474) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065473 52065474 RSData.cov b hb hlo hhi
