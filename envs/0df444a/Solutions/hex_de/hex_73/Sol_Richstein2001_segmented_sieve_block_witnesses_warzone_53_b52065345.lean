-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065345
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:58:54.21391+00:00
-- url     : https://prove2.me/submissions/648e5fb2-4a61-4b1a-8d42-745ff2ca16d8

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065345. Every even n in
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
  0x80ce7d006ed482ac08002a108006d30095b50018b6d14c005a1ee020001008005996d3b0080320800bdd06f91c804608375d9000150802c0801039003f888010075d38007a0821c4f00008c8064367c5c003c0800ceb00a2e48020084efb500003480820802fe70643e080800802eb1003f2080645e1c58001e10584c006e0346c002ec01b01801920807edf00021c83320807e050006a080046fd5a8000c08003370063c08012080083f03597c802a0814327000eb8808a10ccec00020802db30404f0816825d020003c082fd350001a8808a0846507000074803aba46e0002608013d900a4d48046436ab8000c041550001402ff08003a0807c8b00519c805a085a641000060801eae7f44002c08018f51c8afc801e15071000480800d6926e240802e080018d05e86c80264d5078002208da74000208003df0506b080822cda8c001a08049df003ea8805e9d776c1632,
  0x2e3e6400247eabdc001c1c8fb4011403ed0c000208000ef0ac94081364afc7c016a2daa80000c0258e800640404a0008a033e7c00260803e63000640801e0807aed0012d4807c05334c000611580001200801e9502c7c0802a080050b10836c80a4080046903853482d00800bfb02608c801c08089ff002f7c8110080acf900a3cc8030080023b4ba27c80460811519000240801419a60800102e52580024085965d0001b08038080095504de408082a99fd400a208086b3001278802a085cc090000e4807402bda400b45f2d3c02be08203e7000f88810ec4c9c4002a0237b8000a08227a50000fc8018acb984006601baf8003008b5dd5000018800c086feed0001e080360807b77000684806e0563a8010208001852c929c800a080017f01728080620800f5b0037b481680802a7305107c80fa0800137080046300c2890018d8577800d20800ad95df7a482e4,
  0x801c13024774800c5a30fc005c09feb4003c08037df0028048078039e44002a03ac58002e2992bc00ae080050b013230803c05fe68004e0803bb905177484b2080092f038bd8801e080766f00c8248078052a8c001e080160f1ea5b0802e080008308f82c805a08005db06bd00804a1cef3400180800ce50adfa4802a081551b003278802a030f4400960805cd7014a98801c08001a500c5d08036087c249000114805a954bd000900803c0100387080383f118000580803749000db0819217f25c0026080303b053260803a0b63dc000208000f1080043f0124790136033264002a01b6d8000e080661d0048748048080116f008f84800a0800bc328b888804a04bc7c01843468b40014086057b00019c802e08006bb7768088356bed2cc027c03376c01300800089116ba48012081808b0005a08008588250002a08008f51bf1348082080099b12301880020800ffb001a0c8024,
  0x3220100034080026b1fd0888054080f02f000c6080420698ac0086080ea35001ed08024080033705b1f8802a08ea30500001c80662484c8006c27d93001600805701000450802c50a188007e0801fff0b3da4800a0800295012018804408003f10102e080169d1b8c000e0b3a99d0000088052159b7c021202daf0010608000e5080037301a40d01c408002b3ad01bc80e4082ad850007dc81668735e8002a0800e35203c04801202a03000360805ba300045c80b40abd5c006c08003d1adf4b480fc083edb30001d481ac27736c000698ad5800a2028ab4004008031a90026c48044080014b0997fc802a084a3570001e8804608292b7000b348014053a14011208025cf0128708042024dd4000808000a305cf9c8042080267b0007b8800608002c5008b54801e081ad77000d30801008000590800061220a110018bb884001040800cc70e0af881d41b7310000a0aac34001e08022e10530408006,
  0x800e6b02443c800c08001df01e5ec8006976570000604f2d4009a0f7c5000240800c07002268802c05fe3000340800fd90ea94880480800101080010f011359000884adc800eeae3624012e01ba3000e801b6600066080b4c1000144800604189800660800137132924801a080134301dd9880d602a9fc02220800a8105f8c8801a044684000608324590006b880040800d21001d70803203065c03d28abca80124080dc3f000fc080060f92f40018081b25300015c8032080403f00856080040b944800140800b111de030800c022d0801a408004e101b8f08048080008906250080a20776e40042080205100ec18800a08002ef01485c801292d9000002223e040064086d6c020a080102b10296080ec080068509b73883100800067080006d05dee901e608d72c000e7c1e40004e0286cc0004984f9c00d8321054001e1ade700080,
  0x35410c02283dcb44003408039af01efe480600800fef0e3bd4813a38e5800096080006125424c801261e830000ad3f0ec000c080006d080019904131d003c4b7adc0006043080002a0800125017e2c80420803c5301d028800c0804ce700a5f08030080065b012a508024723df800c60802c23000abc80240e406c00de08004a3004d5880200cb3f8001008bd56b000018800c6a00e000a20221f4008c080363703b0d480840801f0d02bfdc82160804d290006508034082f9750009d8803e08882e90000ac804e08002ef04cf9080fc03ebd801540803b1b0500108024081f66d000108801e0800bb70ccda48048106ddc004804fb8400d20801f91002b08801abb6b1c00280bb2cc000e080012539a6d881cc44cfd000980e0980000a7303ec0038082ab530003ac805e01ca4000720800cf7137fdc80b60800d0f0048d0803008034af00083080340864d9f000078837a,
  0x391d8001001a7180008081e7eb001178806a08008bd002d9c800e0386c80042082b9070001b4806408003a910686c800c1dbd340026080210d0009c8804608006c5004644800cc807e4003008021b3000aa4808408010c90288fc803c2aa38c0066080040955ca8880060b84f400a462c74c00a00807e9100669c805008006650067cc83be1ed54802100920ae5000018803c082a4990000c080322feabc003609152e5000010800c080d9a5000db8802208017cb09d23c800208001a30118f0800c8be878000c08018c700ac60825c0801835020d1881320810e470008dc80140868951000034807c01c6a4000c08063ef00873c801808d2dc007410b1fc000c02305400c408141d30010bc802c4aa2fc000a0800371007938806e25666400a2c0f8a8003a08127130000e4801a080470f0008e08024d8287800a0080e7530030d88038080364d02d7a8817a130a5c0264,
  0x80078d00e108808a0823321000f04801e080092309ab88801605739c003c0800737346b84801808044ab0063b4806e138578007e083567d00007c8202080043f003cd88014081e431000680801008013430a72e0802c0801ea100078880180619e8002e0800e3b011064802a08002ef093828804e0935a3f00000c81820842e4d0001e8813002d28800060801d7501a274806008000e9013e0c807808014990114cc81ce023c10028811cc400026080c2cf0018f480720800fd90fdff0802a258e2c008a08001190851c8801608026650244bc81140809199001e3c800c458fac003c0800e710f32f48080086aec002a0b4790002408016070032188048080a75900147880580397080066080016104dbd4808c09ddcad000014836ac042f000500800a9312c7f082b20803ae10003dc8036270a400070080023b099660804408005c91d1bd88084049930001808016bd04d7e080187c96d000e8080001708000830a6fe100bc,
  0x80087102cbd0801e08022e501acbc806674393800240800de505474080a008008330ff0008020080026b1db04080700805cdd0157e080f0080251905c100804a0800a81128d8c8006026ae0002e143fac000c08036050205748042081595b0000d8807a026e1c020a0abf2002aa0dea140018080078d214f5c802008000ad01462c804e5000002cd3850c0220806053001bfc8042080102100298880361666a400ce1c40b0010e0582d4023408006b90079dc800a026838005602a1c40040080193302cf64802a0804c7f0006d8805604478c001208016ed2e0cd88016080738d0013ec811001fb14002a01aaf804681c341800107ecaf800067818b4004e04b270001e08588190000fc805a08000d30463e0800808133bd00023080a01f6530003c0862c4d000078802a47892c003019053c008ab4b8500018080067f01ab208030069f00002c,
  0x22fe8002402fb1000280800065080009504824100f00803acd001b6084520803703002e84808a1c5398000c7e113000041c65a80006848ff4005a082502d0001c8808c08008cb029ff0801c0808c6f00067880487e66a8000e4c192400ea08005fb003d88808a0641cc026a1a26f000100b75d0001e080386f0025ec8096d357f8002608016d91d13648010d12bb4000603a65000300811ba900045080783cffc0010a08086870002a4802e08036e301daf0805a1e1c8c004438c48c00060e6018051405b3200018080290501eed0801206db3c0002025628001608001e702c46c802608003fb041e908012c78d3c005889127c00c20800e35003028801c080003b08001a3125e810032080b11f0002e4809008008dd00970c801208032750784b880d22fed0c00160308e8001208000e9044394807e0802a13000978802a081dbc0002,
  0x971cd90000188038082b6b10001488004080059f0118b0806e05f48c003a0801633001fe0803c080009d045498800808084950025b88006030cec015013fe5c001e036830003a080023b02a63c81b2082acdf000188816e20b54400240d2484001c08005cf003d748024091ad5b000024802caa7d94001208001fd37bd8880040f117000a808003471570e0809e165b84005a082e2590000508018022cc00060136000006408012bf00f34880840810e49001bf0807408095350003c880cc5d6d90013e0decc401da09bd8000a80800f4d437bd0810c086e7bb00007880140800017151f30806608050fb0034248016080c37100358880308ec818009c0806f4d003d20813205cdcc0120911bd401ec58aa24005470746c001ab209480010080019904c60880620802627023824806661a648000408d80df0000308044080e1010016b8807008126d70001388008,
  0x800823019d9480660812eef0027d8801808012311d6b98806e0801f97031e8c807c082d91d00006c800608003b904b46880180800a21009cd8803643848c0012db5f880096080137b079c5c800208002230092c8801c0801b5500555080120801a210009e480420834cff000498809e08009590021bc80600816f1b000c64805e0af17002d20a583c06280800737708e4c801e08000590410a0c07a0811fcf00095c800c87f73c00040800c890027b480181565c40030080847700774c8044024c8c00180d273c00460f5238002602231c0022080d0ff0064988054080af27001c80800e081949f0003748016080166900e20880e6080059f004234802204fc080036080107902a48c80500800233095a04806a6cc31801d61ad90400d21174d80018114c68003008003fd008b88807c0843add0003f0808c3b27d8005e0664bc00a20801d09025e18801808019b101e798806c0879bdd0000308474,
  0x80aea70001d480244ae4f401b89824b402bc08015c5001c1481be08018eb0187708088022b000048080cc8900165080660800d2d00a68c805a2f1990000e028264000401bd44000608002b309a140803808028f708c2f0806c992ba8018608002e700c2cc80340821d5b0012e4804a3dd1b000ac08031b105200881e8080021d53231880ac0800cbb00159080360f1e9c00181e0edc0042080004f529bf08006080d8d700021c80081cde040006064688001223da1c00780b2c0c0058080055d02d744810808002cf01c38c80e40a99bc016441c90c00100800eb10068048072820740002c08038650038f88354080067f08006d3004641001e080346d00743c8022081fc4f00024082361a346401da0800313018aa080284c221000202c6e1000049694680068aa6eb8003c4219c0000c493e2800040473a00006080496d0005dc8030,
  0x804445042920803608016e1003914800a08033c1000ae0801a0803ba70012bc80160800011154500800208007cd0c46c4800c1560c4001008018490344f48018089cd73000024800e2b451800040ae210001201cb24001208008dd007818802a0800065086a2480b6583be802280802d61003c0883a063c8e8008401af7001626b496c001a080fc4f002d3880640800617002790800e090c6ff000034807c080900700d56c800c08000650efab4801a02a85000b4072268001c0749d0001e080c81d004494801a0800dfd00382080f00800a7b065d4080d803b0b0002208070f900267c81280801f9904211c801c08098e300414c8128082763d00037c80ba4c8380041a080030508d0a480cc0f34fc0010083e70d00003c807a080149f07e8e080160da5ec0024080001116e93c8054cfd1dc003008075fb0004a480062075b8000c080035fb50e00804aa0e99400360888c730001008022,
  0xb6bdac001a0a99480034080091d067c8080b40803a1f0005588006080013908001df045775002aa9ef48001208042b500e4b48114080574700d31480120807af9004cc8806c6c4530001e05850c000816dcb40006080435701fc18806a021c3c006e637658002a292ae40042056c30007208005a70d3a74808a0801237000e38800c0c5680028602bddc00ba19cb0001dc080076d86927883d205836c000c36f22c0018083084004c085d33500003c801e7456f80068080021d008948802e08003b911d5dc800e7cfb40002e08008cb02c934804e081f22900136880380a2190500000880120f998c003408002e7060f8480c2d90ac8000a080095fbaba2480200801a170b5c84802a4324a00024634e980244086b50700003080b63fb8e40094db464403da22a978017208001f754e07c81a00807ce500544c80be080003b056ec88044,
  0x86abfb0000588042080006d08001a312a265001c4041e4011a870d98006c080013d01e090800e0bdf9df000004807808025970005ec8120924ba4002203aa40001a081673900035c80220412680008081005d002d98800c080078b0974e080362e288c01367dccb8024008025ab002da884ce112dc4001a03540800041f4b500038504380000c0856597000158800a0802d8905c9c4806207fc100070080236b0006f0800c0800493025f68800808072a30018f8801e08000fb0fab148066150980001c0ab9a80026083dda50004c4804e057020001e08122b3001e048090080ba41005084804207f280002a0858eef0001f4804003bc3400120800dab004398803c126c30003e086f24100002c80540809a13004ba48004080033bad4ad480b408303df000144805a2a7338003e0802653000d6481bc08049e50015ac811853ea7c00b60cd61802e26f4ed4022c,
  0x80327b000cd8802c2daae0010001e360009c080101f0585488032080011919b5a4801c2e8354001a081bd790000b880040803b9b0030f080b60800359072e84803c08011a700283c80120802a830109d88016066d14004808001fd080026501209d00120e2ba8011a0804d8d0004d482ee08141a300028880301c09f8008a15c57c00ba080fc6100093080920801e8f00628480040803d7300126c82360bc22800123c9a1c00540404a4004221717800362f0af4000c080678500446c801201eb20006a2fc34c00f005a5ac00200849ef50002e480780816c67001a2c800a08005db0121388014196b8000a208066070004cc80a02d93fc002a0b51280032084b443000314801cd8a7940494995bcc0202cb2560003808041b703d3d0803a08001af0e32a48002046ee80004103e30006008005d1167c10804e2a7d4c001a0800d03004d208024,
  0x1a2b002825267dc019a080011b08005c900e6790040080586d0153a880740800fd302e9f08030049d300036022a2c001030de0c0090d5ae3c001e08006cd00d7b8801420536000bec1f284001409dafc000c08039790016ac801e115d68002847fa48000808024050f0ef88034080060da586a080a8080315d039330809e08043a902f1ac82aa08045ad01314081ce080890b00183c80da08713cf0000708358ac89c0001a0800eb70022e480120206f8000667423c002e080014b150000809e080023b02ded4801608013d5113448805408023ef025050800c0805411006d3880180804cf3000558801a08002654b493480160811cc50001088020080b7f50072e880040800d79012f008050081a1c50018e08078a72d5000240800d87165bd88040080055702bab8807e080040916485c8008489d0401e042aabc01560864d0009017cb70000408035bf001668802a08008530368dc801e,
  0x800151019d00802a080001f075f44801804541c000a08002ef64afb8800674a57c001403e13400480801fff02d224802a1592b0004ccc2a1800140800a57002e908034080017f08002d7025c69008408079010136e0807e0800061232ddc806e080dae7003868800a1c96d400185ec7c4002408b966900003c8068080cf7900022c828e038210045a0800139067f44801a080968002a08003a1091b2c801e08001cd059e48803608010510115c480040800101146c4c800204772000280812e050017708018080064103f4e0813202475c00320801cc900b1088028b456b800500800293018a888072094f95f00001c80062dfcf8001283ce9c000ac7f080000c08015cd0199388048235f68005a0800bcb20aad480140daf54005a0800aab0b00a881000800a6f002028830e080016130baec80d20f5fc8008a0800e17003a648010080013d037df480060b3538004808003a909bec88024,
  0x8004fd005438805202a354000808005b350f6a48138080075713640c807808010f100790c80b2b278200264078678001208006bb01818c800c08244930005ac8056343ed000c0080003d07a210804e02076400480800e091f18b480767b6c48003214d4340028084fba10000cc805a064ad001a4080120d00cd98835602e8d400b20986e8006208004d5014a1c801608048f7045858801e08065ad000474806201e4e8000c08002813505708022514404003c080079f014c04801408065ff0012648060207a240090081531d0003bc8010c23184002608081df0041e08018069170002a86b1ec001e080edc5002060805e01a01c0024381c6c00b40801a2f1aac548056285c08013608ac0c90000b480084f2adc0066080013700bcc0808e0802429004a1c801408005950248fc83ac0698dc0354080078b009c9c80a809ec1c00308e50e40026,
  0x80031300639c801e080186701bc6080ae08178c90000cc80243423e400360d47f000a4080358d00b908801008009430cf01880260808c9f00031c801c1fb24c002a323f10000820cb00003a4edf8c003c0aae5c000608036b90004c8800817cd28007605c54400b646e7a00028080a7290009308170080465d001bd0826e080015d01e96c80300801b371a5374800c47e77c02880802b8d0022ec8026080003d08000b3130641004215ce54001c17184c0008d136fc002207f2f000320220e4006065179c0096d07960007c0da5c8008005d148011e5f6b2c0032a28c7800480512480028080018d46c878800c0802831060cf080022b1adc00060a85c00120080025f60e380801601ded40098046a84002803bba4017c0804f09000df481fe872d2000b202457c000c0807ea70067448026,
  0x39ba0002003d5e0003c08004ffd6f808805a0802afb01f0cc800c3c377c00d0081393f002e2c80c808ddbff000014800c08162490007b480160af0080024100001db531a0802a080b62f00150c8008080550702ad3c801e08001f7080060d00ba4101c20808153004d44823a080235909ea9880660802069000bbc80340802f6f00207c80062be0a8000c080145917e650802405e068003c896df0000c08002830ae1c8806c08018b919d4c0801e08005ab010a948036081410d000858802608025d9002ef480400803ad5000c24807e08020650134708012080ff7100216c802408011274878fc803008005fb01cecc805661b3580016080010703a23c8098080486b00ac4c802801caf4001208000e30116e8808c08001cf00e150801e0816235000154804e2c35d8036c081cfe50002c0801c09c789f000018800c82d1f0008a080040900381c81be0800167d9082081c833b1d000d20800cfb1825e4802e077970001e030624003c,
  0x9893dc00080802b33008c84801c65c0ac00325aed80006608060110004fc80b4054b0c004c203a6c004a0360e000762f75c403c2080733d0003d08010c56f10006e0810777004ebc8028080064d007fd4809c0806a7b00947480080802543004c94804e3f1880002214b6a4000e081e1990009208006058a540060080028308004c700db75003c08002234d7bb4814e145bc000e4080184300091880083c741800120801fd3006334803c80059c0018a21d5c005a03f00800b2bc6394011c080a04f002c0c802e08622bb0000f080fe08ebec00ba080010f11a0808058080316d0884d0828a747ea4006496bbd40186099e067000018800208054e900178480120801c270172c0801612f53400780c64bc001208000f1080013d0a6f810122080469d00234481e643e170007e65c944000a070da000da08003590086e4802208014a100a2488024,
  0x800655019f40832209fd44006c0c1cec003e058b8800040787e000081a7590006c01dfd80090080e161001778806408122ab003e1081a450e1e80140047eb800220369e40054035a2400200800c6100a90c801c08011050049ec802408004491c350c803e080bea9000e60807808000b501d650800c08012312e69e880c408562b5000030819a080094d00babc829e082bb2b0002a081880818833000230808216b3cc00260800191098b00801802c9b0004234b4c40060083110b00031c8018080544900d6b4802a02078800480800119080015b1957b90094072e70002cd22168002278726c000e0802d1d022a7880880809fe5000f18800608010a509f21c8006080028d2a9db0804a07be14006a130b78002008004d566084880481960e800b208032cb00200482a00820c4b00014480082106bc000a023430004e0718a4000e4d55280046,
  0xc29e4b0000048088356184005008029ab030d6c81f2080060d031f28801c4c89c00026081cf3d0005a48070041b2c00120800ae73f843080180ad4c0004804d370000e08392cb00018480340806bbd003624803c0801073310f748044086690700007c802e08001a504a4f08006080125309feac800208192110001c0808e0800b930071c4804a080016100ad50812c080187701b398809c080005908000f10682010376080181301e6cc817c06e9ec00161de290001419743800280800c738dc1c8805a95544c005604c588005a0801e1300374c80100801d6902924481e60800cf10352c8808a0800c77194ae480c20800e4b2f6c208006021a94003608005db202d988078083e96b00021880106c02e80006080ccd10001ec802408157c70003fc80201997140060a3bb74014e0801021006ca881a602c0b4000402a2dc001a4d8160000a0815ba5000b1c80360833229000120803e0a03fc0012,
  0x804db30007888046252d8c00840801cb700a44c803208019450a8bb0801604e93c009c0801a93115b24801e57c090000e080dcf900703c801c0801faf0d79c4806e08006df00230080de037694011a08096310005b081f012cc300084080022d02a048823c0bc77002d40800593004a58807a0472fc00040801541005574803c05c3f40006057198000e02a2440024080739f00035c803003b3b400ac746cc400c004ef240008a70404001e03fca0001c5bd928001e0813dc90002f48002449ff8004608000d3050ba480e001d1a400dc080219500485480b008974c000406efc4000e080018d00a66080ba081395d00032c801c2115e4005001ebec003c45d30c0058080930b0003848014028a8c003007180c0052080035b76f200804866915000b408005e71644d8841008167ad0004a88120019f28004e,
  0x82e771000834800c7719fc00120811f4b003c008018477270000608011d108889c80301a4624006608013190065b8802c081df810005c082d4089875500004883260801ecb000f4c802e080574d0060908014132b0800527feb34002623fb1800220801e070011048012080c9af0090908008080f6ad000460814278242401140800ac10072cc801808005db190b84800c02b794003608071590003008038080155f001d9080e20785640080ce29c4000608005c9aeeec080a6084cc49000384805c082bd6b000304802aba06c800060812f9b0001048040080207d00314480920806f85005398801e0801393181c6c80a80d191400241310d400060800bdd400f8880be080080f0023648050532424048c08003b30a11c481865fa17800100800f0719732880020811fab00028c8052033cf00078086e4a3000060802c080071f7a4b48819c080fd510000f080200556f0000a6b9ed4001a,
  0xb23c3900000881ae0801af30448bc8426080002f60e640c05008010a30870a08022701f0400082547ec000a080267b000a98808c08025f9000c20800663b1440048081302b0002bc80c6036ed800280800641003288803e08ef677000064805408014b707c124804c0800071024c84805a02d43800e608029e30007e4808e080671f01d610809208054190009dc802244dbb800120805a01000b7c80800800ce3013dfc802e08000d30cef58801a08003f502911c80f008001b7041384802a0802197027e0081ce08148130001e483f0bc4a3400462690280006080c6850020dc80360800e7d004080802a0801e8900dac480180c8bbc000c080aee3003ad48062092fb890000208018069a10004c0800779026c5880781c1298001408007cd7108c080360984bc000650049801a408002dd0083808192151abc00cc08027b30143a4801c08009771756d480606f0bdc001eb0037000022614840028,
  0x78d558002a02261c03f63341c800480800805003368802a096b01300001c8060084670f0003748052072330006c504b580066080044f004524800e3e79d00006080280d0500b48046414fd8004805ce3800a2080062b00390c8092113aa0001c023bc800960803533000d748018081acb7000204803053523c00263c9da00064080007108000890b7769000e05d90403d29d74980306068eb40004080067f3cc08480240800a930c3fe480421aa888001208147a10008dc80360800e8f0c61f8809c57e970002a08168e300189c8012039528005a08000e904362c804a058f3000120810223001c848018080511100b30c8046080078b00ce1080c208d1fef00007c81324d0ba800180800c5b134ee8806a1ac784004208009ef027060803c080025700d548800c0814b85002250800c0805903000768802c08075d10006a0802802c850001812c7e001dc,
  0x800b570b33e8807408001cd027cd080420bf6e4007c0eee0c003209b36cd00001080400800a81031c50803c080be5b0007688020600e78001208c2e7b00005c8010081fdb3000354801403256c005a02a668002e080049d17d2348002bbab88003401a0d0001202697c00d208087dd0001c8802408f76000060802f45029bd4804e0807a590015d880d2089a1fb000024817452431c01d4da04fc005a04053002460800527059b5c84ac081091b00015480360805f270040c080100800407198a20801e08d5f4000e2924d8001e0800be9010db4801820c15c00240802f290082f480040800853085efc800c0de1d4003208000e50800209015131000c080bf5d00036880d80845be900012880723f9074007e08009ad409798802236bf4c008a0823be7000e1080124f803c0032086087100003880189300880094080561501cc50806c0800061080017f063b5900720830bff00051c833e,
  0x805deb00d650842234b40c006004024c0046053e20001e080f0d90003b4801e0802b550017b8803c0800dbd0043b080200800dab1edb108064087d243000168803c0800c952b04d0800e64a20400a60349680002080006108000b508ee65004e0815fd700011880a808073570008f8800a095a840110080267b00869c80460800593018768800c03a680023c0334b802a40802267003fc0840a02b4740012080006108000831cb2f900100836b99000798804a6049fc0030aa4bb4006c020a4c006a52b6a800180806a8700b0e8800c0800061080008905208100445f6db800641c4910000e0800b8d008be4806c080016704f63c8040080028707095c801408008dd1035a4800a031c80000609b1cc000cbf87dc001420d8bc007804614400104355dc000608001a30440288042080aceb000b7c819a5150e001200749e00570080100302ecc08018080013702ec90807c,
  0x3c837c003208bb8850000a0807608029d704f4f48084087d5c006c080577d0213b480f60800c5b00d7e88080082a8c90001d8800a256ecc00140804ac304339c8034045bf40026080074b00a0e8801ca9fb0000480834c45000090823c082241d0007788018bed2a8005a0800d0300359c80600abf4c01f807cf64038e0397f80014080946900392080280804b31014430802008030e500433080480800065ac400080e829e1d0001e08002950800599011485001e058b4800bc08001bb174740805aa848ac00480802a2f00e5848054081f069000bbc801608007bb026e08805a1c2b7c005a099840001e08198eb000b04801e08015bb007ff8805a08004430dc62c804409697c0016080033d05dde08120021d20007e06dadc001a08a2767000050801e0800869076e448018080067901e34480b40480ec011408075f500512c8276080491f013448801e080c0130006a4802a3626980124,
  0xebea8028406988002f20e65bc021e053ce0003c01a458000495ec20000e080044300740c80b4080035f00f55c801c0804541028dac80320805b1f007940805e08018c100129c803613b0a8007408003b907b490809a0800869004a34803e074e0000ea1553d40030090fd4d000034802e08a0b67000030802a0806971006b1c804e0800ce376f38080060808b130003e48008080050302e54c801c0800b5705c5bc8068080047f00884c801c041b8c0024080010f09537c8014164f8400040801393006abc8024080074b03fec480028fdfe0004815b51001cc794838018831df98009c02c510003a58260c003cc344940020080078b006f04800c26273c002e080e35f000570800e368fec003c30e5f400280510b4000c08024f70009cc802608002231788c8801e080138b00223c801e3533f0015c0800c737f47e8829802c6e80132,
  0x2f1480004e080087107761c80322ceb80000c08001a303e288801e051f2c005a0957b8000c02a7a0000a0800cbb00f7d480d208002f500c76880202b0f88005a08047350034b48042080575f000b90802a0c0824000c04ab0400ae080003d03be18802408009ad055520803c6b07f8007c32c790001e080033d008cc4804a0801ab9177560804c19bb8800a4685300009408001eb2876e8825208031db0028bc81d6027b0800060800287007a448070080b6b30006fc806008006f109639c8042716a78007403a9d003d6113f4c00a2080dbf7000a80802c085ee31000278801e0807825002a2c804203b3d8003c0cb050005e02a1a4001419b50c000430fbac0014080040f0084f4802e081f79b00018080740802a2500b69880060d3694002808000d3080015d07f40500369e2e30007237aacc008c01def4005a08001a308001f707ab61004c,
  0x80004f0767c4800801c43c0010818bec0042080107b001830815e08009a37b13dc83ba03ad60014a3a444c00040a01c4003208029ab000860806a080a6490006248078cdd9c400ba27d51800060be53c00980be27c00280800cc700333c8024080e56d00011480ec0d4d5c01d4060bcc00168c7618000e0803a7900220c80407ad3cc00600354b40006080032b02b2c0803270264c003c08689c001001cc8c00d20230a000c0080032908006a300a1a100b44105f800243b799000020800e4b008b4c8022077fe800fe0e03d4002a032ed8016c080001708004c129580100bcc89b8800be0800283118bb481385b440c001a080977f001a68801608015cd0c72b4801423009c000a0800517004e0080062e848c00180802063003f54805a0671700354217ab802d07137d8001408003f10558e08010,
  0x18c0300036080003d0aa46c808c0802221056a8c80700801d750ab23480140699ec0012b00fc0006a08004490065c4801e080112d029f70803679437c00b65ed5580016080009708002330c35350048af2a8c009295b34800c003bc4800b258f32c02c40e375400c2104728000643a0cc00040800737597d5c801a0808be100b9c080aed03534010c0800649003a5c80080814b39002354849825b6dc0010158fc40066191a60002623300c0016080baa1005b9880660814c6500039c80060809b51000ff0803c023c58002c03b200001235174c0024186cac0006046fe800ba02551c0012073b700006080668b009bec8018080de7d00230c801008013af03411c8042080eb39005eb080806c9d10002a0801475000dfc80163ce6d001e87b7b40000a0800ffb3fc92480807ac76400fcc27fa400b8,
  0x19364c0004098cb8300000c80080e95b400c6080298f002ff8816c096de000120accb3d00000c808a08000ef01cea8800e073eac00d602016000360fa77c0008212884008475f97400a809a9fc003a028e7801446a09b0014c0802a4f004bb8806008039010007a8801c08004630621c0802a7580dc0122d41bd800ea081213f0001ac831e32bc18003401eb100078187bc00030080269f062b2080380fe2700018080083f09ea4080242d2d98002e080108503203480184ed05c002404d2bc00380800139011abc80de08004b132e3d8833a2a1d4c000e020b58004c08001f70b1ff0800c080139f0022388086084ba3300003480100800a3d00443480540351e4001e08002a10f90188018031f680048080149f002f58800808001cf2c49388034080069d0024908002cbde0c02ec07559402300800bfb020d648022,
  0x18db5c001e27738800904718f80004da74500042c6a0ec00cc08001250613bc80ea080074fb65b008050080040f05282084a208340e70000cc80ae08420d7000240805c08035b700d258804008001e703754880420808f7100186c818208101ab005500801e088b8d300006480400964d4005a08008cbc70110801a08154510005b4808ab89d780040080af2b001d58804e080052f028bcc8008080667d00034480e2080109100a368801212953400329a4e700016080178d0c3ef4800608009eb007878812008063e90009a8800c08001fd8424c080020807faf00e20c806c080253105b48c8154329de4007808009fd287544800e067e1000046c934800f608044a501047c804e0851e170000608452a7302400ca08006d30aeb2880e09619a8003c01b590003a8a14f4007e08003d1038940801e0800b5d004c5c81a0081140b0000d48024020e04002a043e38004e08ffd850000148078,
  0x82fd59000134805432452c0060080350900068c800c2fe75c004e0805803000dd88028371aa8000209d2740036080074b002908804e6fb3bc002eb6fc70004201f32c00e00801609000a4c80960937eb50000208070030c00001208305fb00087c803c0804b0b032634807e0800239035c58802608027c50015ac80640801349001254800c09c63b500000c80ba080089bdaa048802c08001c1080029500c65100721debac00ea074cc8003a0800ed50c7434802a09c0f000ba209e5c00060802221006d5081e808015c11f87a0837275838c013e30ea4001929bf1ec0028080c39d000ccc8012084e1130000d88060080031d007068800e0801d4b02441c80349cd20c008a145350002602c6b40018090f04007e1077c800280801993012a9880180801237000fa8803008011a50a22e8800c0804c0103e82080620653840010266c1c00b60800d21001e50801e,
  0x8fe677000010803a98f184001e080016f00dd40801e01a1e4005c02be6400160808dd90040e0801a080023b012ebc801608009ad4962c080300801693003de0805a0802d4300378c864e01ba50000e0800515025514802815d1f4005c08009071c20dc800c119e0c00300803bad000e24803408001eb0800779009ad5035a034698003c0800313024ea0803e486d4c002a08011e7001430800a1c3a34001808005110089dc80320abf65d000008804202a4fc000a47c130001a253a8c00040807d8f00063c806e08017ff009f9880720bc4f4000a06b640004a0a8b0c000c01bacc00b40f2c8c000402be84000685642800540800ac124e670800e08875b300004c800a08025cf0588c08012032c94002008014e70049e4801002d7a4002008076f100049c801811a574008a080031d2c76288030c0f5f804d208008ad0ced3c8230088f9c50000348018,
  0x800b2d056b988038019e28001008003c73292688066c0f03c00480803d9d004ecc809c498a2c000e0e16f8002808003a126c3588132089e7710000b480a20800b9b004fe0805cc2ee2800280800ceb003c488050175078004e0806cc7003464853e3dc9200038040150004608000bf028c44801e053e08000c08000e9211230803e08029a707d65c80643962f4007e0800287ab3e70810208004bd01335c800c4d74d4002a080e0e30004e08020087f88f0000e0801808ff3950000108006066784004608029230038e88038087a63300002880a8081928900071881daab772400c00800d4f02d9ac82b668416801d0080094900203881720802a4f0087fc8030080041b00aa64812608033d30004c8802601ad140006080038f00e0f0800c0212c8003a12e64c0020629fe40034088f19b00002480240838f710002f4800e0801c8d0051288058bee58800263ce3240036,
  0x164bf800962be7ec000c080366d00180c8024080041b4bbafc80a2082925d0009d880663a6aac006008006230028a481e601b48001b22788fc05380800f0b00294c801804fa1c00180863daf00006c801407cdb4004608006f72177b88020080035f0aedd880460257940038080258d0108ec803c098e40b00001480300c5734008213e18000200800f17001540800a08266a700012c800c821b74000604a0b800140803ee7000e2080700801cc901770080260814d0b0001b4800c021214004808031db0031b4819886e7b40352080015d038748803e23713c023a08081b3001a48800c08062d7021e9080040803a03053f5880720800b1501ce9c80da080493700ac3082a6080a59d002c2c802a07d87000520a1d3c0002a48928001c0804f63000630801a0802fed00307480100800eb703d65c80121c5ee8000c09a6800030754aa000084664f0001c,
  0x8004a9a7e374804a07105000ee080015108001a500c30d0056045568007020c7180102080125f02ed0480fc02c93405220800d1f0394388074080002508002f50e5f6100040257e8005673396c0076080017500e2808014080149f0621e8802a0759f4001e0800ce5002ff88162046694002204f2c00104080569b0084e88004080033b0067b08026029e640012080a3db0001c0804c0800abd012678805a08098c300018c80060800d13018c188026080003d04399c804208018c1021cb880240802c590070d0804608003b300fc6c804406823400900bec3c02ce366000056608001e706329c800c080034701c97c808a43ac08001e0597ac001c0801ae309ad1c807808bac40012080e363003d8080240800e8f00289880380800b936501f880165a069c000689775000023de2bc00ae08053150006b0801e080187700109c802401a6bc005808001af0954b4800c08043f1014d84801e,
  0x813ab7002a04802a2ee04000a605cea400020800aab04b790800c081c79f00017880369fe684000a0801d531aaac8800c1fd4c0002055f48000485ac61000180b6cc0004c080326b00fc4880da0807f4b000f048028080201b0098ac8152141b80003a5a4974004a88b7a801b002372800f6b79a6c0018080226300397c86340c585c0024200a0c005c080022d03a354802a080c811005cc08070080013d9c426080120802011000ffc80020800e09053a5880280909949000018809608014b100732c8030081037f000e64803e08012bf265ea080063f85f4000a080134907b0c080960801aad0021fc80020b903000765fe43400c0054ad400480282b400aa08009891a5b4080be080c739000204804408639e9000074803c37ec34009c090e98b00002c8016080017b053ca0805008005bf0116c08018067090001e080283f001ad4805e0449e8002a,
  0x1a520000e080c57700102480180800eed02ea6c8058080014b013ac4802a0807fc900171083c80804ac5000500800405a4c8004205067c0002021470000c302c180006081b03700042480962d71200018258d90005e61323c002a08020e7022ce0808c080474d0205a8803603e4dc055e080518f000560802208000e308002e302898d0012080ede50025f8800c08011150feca08048080258d024a50800e0801f7501522480540800bcf123eec80640ff4a4000c08001c9009e4c8062081e9d70004b88012068fec004004521c00560230c80018026ca800f09fe5280148080002b080010d813979014c14ce60002e08002a10376a480120802c35057660802008001eb4ba820801e37f0dc000407d54400060802309024630806e08000fb129bfc815408026290053ac813e05b8f0045608043e1000594803e4cd1c80016080007108000835f949d000c1ae73400061d9a480002,
  0x1a0200004898218001a06f9c40042cbbe20001e053444001e0821fbf000118801c08000c77c3b30800e080082706ce3c80880aedd400200815cb50002bc805e0800b8d2a2e3880320805cdd000cc4803608287290000f88016080016700d14c80c0080095f713c94806e09b543d000010804608003470619ec816a08021f1021cd083b2086d56100012c803e4ff6d0000c080029300f9288004082fabb00009080360804c1b0005c4801a0e5b7000661d176c007208115f9000e80805404bb9800ba2ca194013c08003c708005d1005c1d020008ad24007008004270055bc801a134e58000417c8b0004a0dbb84002a068038002a019aa4001008009430d8f9c80181fdf1c00604446e400023b9980004801fd30001608000df2900ac803602bb78009c08343f700006081982072d003720815ddf000444806828d56c00240a89f4000a,
  0x8129af000c2c80340804717000ce48020c26c0c00520838980026080803f005a2c80120800355080051b005ac9005808001190f0a0880140805cd70002b080240801d350020c8809a6d916400140201a4003c129004003651bc0800a205b5dc007cc7b8940032d7bfe800a008044bf02bc68800208004070062d480120440000138080038f01c93081ea0c42840294088b6c0194034624005804968c003e156c4000100803cf7022920800e080b1190006648076082598d0000d880260800529445a5c80b401f784000c056f3c012a04c158002a5af6b4005008008ef017fe4801c03eae400623b336800040387000074b7d6e800b8021cd800ec08277cd0000b081420adb74030c477d2c0002038c5000288824200020080115f0101e0804001eba00200080022d022f608130065c400050,
  0xaa6b20004e3c2cc4000c67e78c001e0a9950000208005815fa7dc800608017b9068f60803008c84001d2329eec046a02358800225959a4000e080013730e258801603a1f4002c0802c410175f4801e6075f8008e0804e4f020a6c80a432de1402b203e2a000940d9a88009e08011a10025e4801c34ba7400360860b470001f880600801d7b00724880140a49e4d000010804003e1f000c808198590001a0806a2bef540006080e53700018080380baef000280800281015540803e08007c903eefc812c60c70c012408029f30251dc800e51eb28004608054fd00b31c805408ac895000084824c0891b2b0000b480e40800139152d9c801408082070010ac8054080313903c02c806c080274d007b5c801e067070001e20fc9c00d602224801e00806947000738823401f20000180800bdd007230801a019d3c001608001fd0152708026,
  0x1e964000169ff36c00d21bacb000323909040058080351d00696c80c008004e1217c4480200202ac00100586440018c6f2ac00800260fc0064080051b033324803c12d2fc00180800af10227c4804a08072950148a8800a4b97bc004a12c92000120bc174010e0276a0005e08017ff088ee4815208002dd89ba00812a080166900605482c0083b1590000948004681e9400140806cf50034c48028031b6c001808055d901b41480ec084191d000044815408011fb0117b48176ae5ed00016080655300045c80240801c19000ec4808408012b900633c80142f593400e208016cf00352880380cca7800040801b25002190803e790cfc004e0802ae305d2d880be145284012e08020330602c080de897d64031608008510021a8801234c9d4000e08db1ed00003880460800e216851c480620838dcb000188801c08001a303831080aa04b58c008e,
  0x2dc380028080a0b50050e8801e08765a100006c80080800469065af4802808003b9003f0c803608006550085b080ae080050309c96c80180253a400080800a9302353c80287dcdb4006c080036d19f6d48066090240045e19b2b402940800593003a0480480894891000064801806adfc00580d4cac0042080009702218880c008003a9007b4880e01ed108005a08003c7030ac4805e0800d79239958803c08006b979d940800209077290000148018046bd4002e0800355219210802a26d444000608005d1577d10804a02e75400280800a132909948170080552b01d59c80cc080d89100133c8378080649f000e44803a08001b1011fd0806608002a500cd5c8012080047f0cde608108080015b00b250801a08005030066bc80040801a2100510c8054080018515f90c803e08005db7cb0508004968f580068029df800fa01debc016a1081f0002208054550027e480060801df5080ac0805a91b1440026,
  0x8041f30040188060080136d066ed880ba083d1c300006480b2090870000c0807019012138811c08002399895c08648083f44f0001308148793920000e035ca4000a0800a990067b080120815e3900132c80620800a8b00b60880400942d8003c0815695000c90802c03abc800240800283320e30800614fa8c0028b3a18c00326f42d000640263b80012057a74005608c06bf000058804605e38c00301130340056080028108007ed0095010036199e1c001c5bd5ec0014c61934007008031a9002cdc801a189b20004c0802dd3007f98801203eb74004ea76fe80062080508300589480b8080027705be9c81e20eedb0034e08001a500dffc81f20802029000dd0802208000e9097f44808403644400180800e4b00522c80e66c0808003c080064d08149080e808002d71f734080960801e6d0007bc8014080083f4f234c802208003cb1fdf588026100e34005a,
  0x6e2a94009e04059801860801d5d05680c80d208050d50004a880060800de503af4c800a080013708001a5031a59001a081ab1300058c837e6357f8007c0802ac506dd70800c0800d4f08176880720800d1339690c8042a3665000a4080038f12cf6881c607f08c000c080181d0cd014804a0801c3d076a508006080026501366480340800611004a94802a081d15b0005b8804a0800683044e0c801608001fd0800455017fe9001408009c73a6a608004626e6800080810e710001d880c408a59190000c0812e66153401ba0805125003e70804e080179b0056f4800c08049b5001104801a13f46800843b0d80031808200e10002b080fc036fb8000a0215c40014c5e55c002e0800b8d11b5c0806c08047390003188020081a3530000c8805e08001f300b1548006216f6000180801b8303f150801e2043fc0078061cbc008008023450f6bfc8052080335b0163e080b002ff80002a0803383001f348010080728f00252c8032,
  0x49b724003009f0ec001208001b7712c4080be0465cc00144200bc00b408007eb0090348048080a913004a74805270db80000665964c00662221f8007a08000f108bcc480481df884003cd51ef40024080551b00d8a4804e08006d901b5388060083021b000058827a03bbec0386068c1801b6156a0400dc08079d9012d5c8066179e680008080afd50001d8809a256d64002a037f80003ccd7c58003807280800de08000ef0800665022bad001c080008b06d7f48078115b0c0008217f1c001808004250285ec806a0812b8100042080180a69b000500800fbb4b6d908006256a6c0010081d4ad0000e480301263540002083189b0002c08028080232700621080620801bbf0057f48024081ce47000e148040096896d00000c810e221718004808024170147d8805408011f5002a90806e080dd150025cc80d675913801d608004c708e9e4810c,
  0x801e0101f2fc803e080a3fd001940800c48738800540800aab948880801e080035502c44c80ca36c27000540801a35002838801e0801511324d8c8026080980b00098080de080bb9d00047c802833873c0014081512700263c80d80800dc702d44c809a08001cf010818807208026b300375c80f008000ad8a86c481bc0800bf500d1dc809608004558be000812c0803ec90033a8810202513403a2080048143332080320e2a2c000c0809145002a5c801208023a7001cc080e805319000300814ce70022b0803ed9fa3c000c080058f003ddc8018289c24000c03a8f40018080001d0b131c80365f2748003c17d8200010073080003208000a705095481d203cd9802be092b8c0096080000d3d6a70806008000c5080098f0141f1002405314800120be7ac009e080002f080004f09a269006612f52c006015faac000a32ea58001a200294006a080015b6edfc08036080006508000670368050008,
  0x803edb05acb880300804b490006b8800c0811e6f0001708010080300d001170800e6ea0f4001c0800239008dcc804a0803bb9000b7880420800dcd11ddfc801801a83400240802cb700051480180806fe9000314802803324c008a0800139080045d026f290044080bbc9002530849008003a906fff0810e32ae9400060b50c800600802221041d48805a080e2cd00119481d4089488500006c81c208025bd04c2a8800c03d950008608030fd079954800604008800660612bc000c08001cf04d4ec800a08268000060806c9101287c800201cab0001e524f9c004208001673c6370803c080090704efc8806a080107b2b620c806272346000640803991000d6880ec0ae20000c00807f3900758081660801ee3000a4480de0820d2b00007880800f94d800de0820cb7000a3c803405370c005a22746001e87e62b001ea1d7d74014c080f5d1000dc4806008001f7009e2480100800fd91702748024,
  0x1fe07c009c9042dc00ca08039ef001398801a0800ad980d66480100248040074543d64001208cca69000058802e847c140096035010004e0800dc705910c809209d582500001083342325d80140712ce801780800097080009d0188e900320801f4b058a6c801013a0c4000e0a0c780022080ac570003b4805c0800b9308375c8252023e7800f008042e300ba288054080151100157080280803a31002c40800208003f5025f94802818a524003248ec4800340e8020001202ca9c0036084fdfb000030806e2ed74c0060c6776c00b208013ff10bdb080380800a1f8ba8a08118080159b0099f08024080e545000258821c080032900e79081260b6d240144af05cc000208073810066f8801e0237bc000a03e8c8003008005ab0099d88014080017b8244408048080006d073cd08046080454902dd5c80bc6c119c02dc0245cc000a574860005c,
  0x802ff5003f04804008005bf00efdc802a08000ad1d0b508084080006b039d08801a8f79ac00540c6e9c043e08167810012b080063f2a040030242cd4000a0800dbd01b09080200819fc1000710803c08da78006c0803b39001580803402b39800080800a2101f44880ee0800b150128f4800cb1d764006e29fb4800120800125a443f4806408046090057e4801e08006c5016170800c12bce800240eb77000386461c0002e08002e30f704480f824260c00041775ac0098080701f001fac8136027f3000e608003ad0044bc800a081f909000090800e1cf7e40190a6092c000624b4a8006ec48f2c00720803acd0010588028183f780434080071fc8f75080c608001b10502dc80d008721f700012c800208004813627808076080029345711c8014554434002208015f7004f98800e08e32b100003480640803e6300054c805a0868a0d000210806618647401d0,
  0x6ffbc0036037568002808010bb145f088002080b07b0004c4803008000ef080040f03487500f408000d3049f14807e0800293328bc08002080df5b0059ec803608023c5000970808a0803b53005614807e0caac0041a096585100001c80220800c83280098807e08025970022bc803c080800b00108c80485644ec008437cbe4006e15f16001008690a000381d327000360a424c0052072ba0000843fcd000fc0802267002918801c080d2e9003360805c071278005218b31c00081096cc00a2080348b000c10801c04f998001808277cf0000a88050c7fcd8004608017c9035c3480ae0803a79000600805c080affd0001b8827a0800685016f2c81a001e76c00be08005ad003a9882005a73b8001008001395ef818800c08096cb0058208012080007f080008b1d31e5000205b388000c25d1a00016349f1400141d81ec002e08000e39a94d0813e080eadf0001448218,
  0x8d9fd801aa6eecd4009001b96c020608014cb001748838408009850299008066080143b0026248028081d3dd0003b481140d43f400060821cfd000210801e08001e731d04c80120800577007c5080021d41640094080689900593480303fca14000e0800281014e4880540815901000100803c01bf28001808018df00506880287063c8000808026dd000b18800c08001fd01d8a08048193eb0000a0800cc72376e4838c31d4dc0078080adf9007844800602db78006408004435f44e0803805e25000040800265080037101f2790014084443d000040807e15c634001c083d3c009608000532d3f6080140b393a90000088006080110500a8a48028057a2c012e0803d1900398081900800335080040f00492102be080428504311c802a080467f000d50800801a780002e08016330053c48006080cf55000f48804a50acf40124080004706ad4c82580801c2d031a4c80200802a55045bbc80300802bbd030e448054,
  0x3fabb00022254e44001208000e30ead38802604b26c007c080011b0800287016555001a0802b4f015ef081b002221001ae02c4b4010a9bd2e000240803f7d002e28803a082f0f50002048020040d8c00300800a9304f2c4802e08097eb0007c880ec08002d70ac13080060809f61000d348004080063d01ade4805a1ed308003c0825b010003308038bd24a002f203381c0072080d141003c4880780800c73001848804817347800508a31a800a009da5802ba2c2574025e083d4ab000158804c0777900044033458000608011c5181574800a0d0c6800544b19e000203a2e60001e08150a700010480304c7f8c004c080092305e1ac801a0801d8700287880900deb6800460801d0900204c80ae1cf0b000844acbf80002041dbc0042080082700896080640437e800180803eb9001638802a081e053000174809008059e3002c348036,
  0x5c57e400181d098c001e0800101080016700e541001808000b31011b0803a1e909c017a0802cad0014e881be12863c012a0803e65004f68804404f790001e0361b4001209dc425000010807217d394001c03ecc400660806011007c68817003b2180090081403500194880360810d5300064c80400802fcf03c8dc80d4b1b68c0006812ba80052082ad570007ec8038139564004608002e703808883440397c0004c9c24a8000c08009e301c410800c734ec800740a0910000c08006a30108f8800c080101f00d12080048865d80048080015d080067f0126d90032320744007c0569940078080090504babc83c608000171729b08158081106b0001c080181f5f50000408001d30238f8800c08d5100056173a2c001816255400060805d1901f018809008004cd00e828804001eb88004808002f906f108809e05decc000c08004090cc9d4805a,
  0x71691c00540803bc303d01480980ecad40010080006d080010f101725003c080078b14535c802a0800b5738d798803801dbb802340b5c30025e05f614000408026dd000c248042080d415000d38803208127df0008b480ca080061f19df70806801d0e000c6027c6400c68c2238027a08001a504386c802c0803c17006d5480465ada10000e080014b04e8ec8006080044f010e6880640803b1b001d40805a0800139016704803814abec001c156f24010208036e30367e0804808014990362d0802a24dd64003008006bb031d7c801e08002e31687208026077704000a02850003c2083b1fb000044803a88b828006c0818fad0003f080020805b3d000d0c806c08015b5001eec81ba83c1600032065e3c0034080011508001cd01eabd005a080337f00162080f0020b80004808016930190b0800608018d7006a2c8032080398b03ef80805a0497b40022080fadf0002e8805a1183ec0014,
  0x800125032d60803208003730111ec805e08002dd08002f501a701006601ad2402d20800cf1002ff0807e0801349158b1c8018d0cc5401fe08124b5000518824c8b60f001fe91a5b4001c080434f00590480202bfebc00580913a400180802e7f04a73c802a0801d3900f94880240800b23017520805a258744002a08009ad006f78800c0800b9b34a4c0805408000e30fb238801a07e6ec005808010c9000d2c80080a0244000443242c00300ab4a2f00000c804e080001d08000b5229b610018080399b00cc90804a7da0f4003408018b9000ce4807808584a500021c8036080017500b8c884a008000df0effc88010921fd8004a08e304002e02614800e40a8780001208000a709494480802ef45c001017db34031e08002ef021900803e08052c701c45c80307bcb3c002a08004ff0081d08012029f6c00de085ec9d000170801e0c9b2c00241291fc00820233e8004e,
  0x29a5c00be0800fb30028b080b408003d1003dc8841c0800e950801b082aa1a8f44013e080003b080004703dc2100080b39f00010026670003608000b508ac6c80fc0f69b4001e1673d0004a04e51400240800a8172cd9c800a080015d075c60802008007733a1320800c08618490000988028082017700013880080805f570056c8809689eb0400423d52d8001e36e9cc0040080b0b1000324800c08040db00041480a439e9e400dc14871c00060803599007758803805151803f40c4740019208002b300d194826c0801615005e1c803c0800d7900518c804080b26c00320c9ed8003c080597b001190801e08002a198eb8c805208001b7336d50807208089db00035480064be2e0001e0a76ac001e0806887001d88800e080792b0080bc805e080013d7f7730802a145cbc00321bc358001602c9c4002a080159700a33880060250bc00260800f5b007fc08010,
  0x8571dc00100c1f7400f2081534300093882f2023d24008c080264b06b9148024080051b0443a4800c080031d00b9a4800a2deaa8005a08011f503f32480b4080021d1a334c80f0080b477008004800258e6f8001c02220000840d9e78007804b198001208030cb0099548008080a9c100049c8066081bd2b0004e880240807a27000340802a4a953400f40800053033e948150080179510163481ee5e374800068c8e1c00288e47fc00fe9e36f0002209ba5400e60800f310068e0814a08008f90b0434837e193ab0006c08004d500d4f8802201e2dc0008085c36f000044801608012d10122588030036798000c08377110000c080900801337001260800c08003b30057a8800201c98400840860401000094801811889400043e2584004208002650084c080320805827030dac80163d7d9000fc0349c8001a20abbc000a081f0f10001b08032,
  0x8229cd000fd880600803b39003d08835c08ee10004c080008305e698803c082232700138080321daf94005403913c00040802b3d039a5c8050134ef400169c4020027c7ca268023a14643c00901d5bcc000e08184df0017088010080052f08005d5004bd9007441ff500018057a40008208074390005ac8026080491f00595080660a915400181543f40016105888003002af78005a08000b30188f48006040a58000e080266f006184801e080110b043550803604124c003c02359400b42b2cdc03462677f801761a0ac4009608030df005b60809008002770b4340802e080684b00054c803c47826c005a01ff980038080013d0752d8809a01f17c00c208083570051108132094aec00100814d5500012c80722da7b8004e080007f04c59c80260814fab00014080c097f9c0001602d18c001863a47c011c,
  0x6b3dfc01ca0800bfb5b292082820902cb300001480d20800aa921ac28800416fb9000180c81c0001e080083f006c9c8056080026500a6d880040806f53000330804a02be04001c08005fb1ae104802a01b0f0002608059ed0003348016080363b00217880480801145007158804e08003d107ccec802408016b50925ec801a08000a3016b1080580801c09003ea080a2080e1b5000444802c01ed9400366aa90800a0080ce990037f880241629f00218084848700022081de0802f6f03639c80260831a4b0004d8803a08025f70566ac802a0810f7b0002d0856615104c000c03008c001c080808f007d4c802a0802a2500282080080801aad0d7330806c0d595800400facc8001e083543b0001d4801a080028701cd18801203fb4400285cf0dc003802bbd400f6124b9800ac08001af02e320803008001332b2f0080320800eb911e93c804e167e00000c54d3280040080823100d0f88030,
  0x26f434004008012311761548066080ce210007f8802a085ffa10002348042a41bd000180801bf70a28408042080092311118c81220821ecf000878801623f7e4002a0800b3f59fce8802a08021c701553480ae08025b1001878800e08993c001e08009850d02d080240807ded000608804c01977000384a07e0009a410394002c082ea510002cc803408006bbd7d084801202a168019408046790026e085e6025cd4006eae330800300800e3b0016a880d208000bf2789cc801c0800373093d2c803202fe48000a0ac04b300000c8032100001d080004f35fc21006a08010af0028a4801a080c1010012e8803008006cd0c00e8807e84e7ec000a080007f02ec08804e0805551002d24803c081de4b0001ec8012080032b07f8f08036096bf1d00000c81320801ab90c6660803003c540002437ff08003202c0bc00ae08002cf08d5988016080f763000e4c801401b01c00ae080092b003c3880f6385e140334,
  0x62304008c211d6c00223391080092c8a17c005207a5b0002008009a9009a30802208041ab000aec802408003d7032b14800896ffa4003c080201b001e1c800c04724c002e0800133016ff880d203942c0264080069d9c3cb480080b7c1400120801051016298807e080079d6d69f4832a0a08ff300000883a00802a8b0009488048080092549c878803608000e5080010144013d003c08006df02033480240cff8400563b86700054b69138001813f7a8000c08023f90fb72080048fc1d800a808000e3080061702b5a9000208058d500b74c801256eb20001c02afa8008c746350003425f6c800200802e25002ed880900801d7112d3e880e20801aad0048248054080183b001c14800208812e7000118801805bad80012047e84001e080157d1e4c8880a829d9e801e002c12802e6b2d01c0296088f765000040804e02ccec001e0e4b48002a,
  0x243820002e0800c31001884803e080215f002288804e06cb5c000408024410014948012080008308000b302f941008c70d70805d608019a9004444810e08008bd03e660801877e5d000a2080263f00184c80282d5154002c0c0cf25000004802251678000a208008715f27c4800c3577ec002a8b101000120800fa300590480060800a9fcc8a60803e08b4373000014802a52edd0002408054b301ff48807e080063d0b971480120da918002e08008c39f82a4800c0803dc9013ac4802a6ca1a000f0217a40006c043968004e15b85c0048a29cfc00840b567400b005579c036a080075702dd8080421784c4000c081439f00047480a808005ad051f6c813201f5f00008853f600042085f9bd0000c480ae0523c000520808b9100764480240800b5d0150cc80fe08050a102ff98808808093e500025881e002adc800441ea400000c080c3cb000488800a,
  0xcf2980010080d28b0014e880120800e350060fc8030080374500567c8048080059f43da6c805008003df166ef48082080003d7a6af0801a0801f85007c84802e08020510e84a08030085f3030000c0800c0834e1f000048800608009c7003b4c801208011c30616c8802a0d7b2c008a08008f5009690805a080074f0310a4802c44821c0010030024002012ba4c008e069d0800240802e3f064bc0816231adb4005601d7b000280e9b8005e2080074b791c7c8030080017f00ab3c803e43e46000722e2344002417565400060801a350395f880d2049804001208007e100626080042f0d480008082cc2f000118805e080b2bd003fb4806c0801c4f19449c80120800bb91277d0807a080dc610001c4805a4e6748005808002870091c88026a1f8ac0024962a640004831804003e0800ef90028a0807808018d10069508070223050010e080224b0c5394806608eed80044,
  0x4ddd2000020808d0d0007b480100800e9502a4ec801a24fe680010080001d1036c88026081e97700052c80480800e9b017cb48012081154f000418807c0819621000150801a080101f04041480b4502984004608003ad4ec828801408884ad00002080280803ba501221080660338c400c2080890b00020083840d8cf802380816da10000a881467bd564026208010850023e8803c564e400002080e16d00125c80180ae644001c08033730010148012080028db6fdf0800c080c5a70013988050b2296800280802eb70020e880060803ee102d51c801e1217a0009608005950097448048032d0c00020818c2b001ee080be0800c7706f624803c082f06300050480261860a00028080011b10419080200803ec50097d0805a028bdc002e08092030006c0804a02546c01027c3cd803cc080a4ff003af082c408067910002f8807c0807033001470803208037070044e482400bfb6c000aa92f180008,
  0x80069d0065fc80280801d2300105c802c08010a50011ec807807324c00beca44a8007a7c748c03520802581000e1080b6080188f001f3c803008002c50272a480960474c800720800c914907fc8054133d9c000a080100325c15880200f39f800b80804bb5006fd880f808003cb0800883003f39000c22c060009c08442a300011880ae08000ef239e54817808005ab0029f48026075c500004225f4800140ddba000ac0edc480030080127d002688807e080247900984c803c081c3df001044808606f998001608018df0d6ddc802c080023b095d2c800434253400328a0a7800be03af7400fc01fe0c05640800f0704c05c8062021a580030082dc8b000a7880a20809931001474806c067ebc00160802dd3001710801a499b440090c0e38c017e080008308000f1262801004a100000dd33e6480660803b530006e08046087c2a700012c800c01e86400201e1ef4002e,
  0xd8da800a60813c930007ec80380802b4b00a91c854cbbc36c01660801a3f040758802a084f34f00003c802c04de64005819a4e4009e0850c0f0000a080182f7190019008007c90dffb0816408a4bfd000028805408196f3001060801e0800a811940bc8006039508000a0801021001a04802a5478f0000c08051970032e88014a452b0002e899694000c890a0c0056035c9000180af8a0001c069618002c080015d080018d0b9271004003b8500054080202701e4c88552052fd40396080387d013b18800c0809521002400810408004a300b648804608182ed000d448018080163d00131480320800107106e58805208001a31c7d84803e0a86b8004e080045d006914803608042b5000490801e0800eed00154c804e1746680034085bb73000030800e23fbdc000404de74000c24024c000e08005d50219688006033b54001208000df012398800a036e7c005c,
  0x80144d00a18c804208020ab010c5880640464a0006e080052709aafc801608046a9047478805a168924005a080059f1e2df0801e08007c3069744803e977ee80058080009d080011903ce89012608084650152f48146080e609000b9080280801aad010c20816882e510000e0800761003db48006080075508009890023790084080c1030050e0805a3c89b4003a3b3c88008c0800abd024d6080340802abb0005e8800608043cf01634480501e24dc0052080008902c1788018034bd8000e08335470000748034503cdc0050049ad4001e1ad718008408000ad024350814802fd00048005220000200216400030080079d1249a0801208001fd1c1ca48012083ee8700005880160807895004074805c08208e70002d4802a0800e3b001c60804603405c000e08087a9000338802a0812a51002fe48030080b91d00378480880800acf0adf7c805aa94c40006e0809815000ac4803a080749b0050d0802a20ebcc0062,
  0x8000b3c4e4ec80021214780106027abc0072da7e28000e87d77400640878d3300009c80200800ddb010de4806a08006bba6ba8080c8081a6ef000410802a080494500fd24802801b54c004e204450001e080047f375834800e7a6948001e0801297001b0480a808003d70335bc80dc08003c746593c80fc08003b3057e948654ba9e7c001a05cbc0001e08157c10003ac80180805bd5001bd480103bf5ec000c08033c100627c801e082552f0000608026083664700008c803ca686dc001617b950004ec8da5c0026080238300780880165ed544004802910c00120801d7b000bb8802c0b2fd0009a1a090400500802987004814816c0844413000054801440de940012027d58008469fa10009cae4dc800f408002e30152108168a2e46001b808001eb00895080d808261f700074080425dc4340006106fd0007806cd40002a,
  0x80327501214480240384b40026080096b0035d8804008007db007338800208037a3000cd48018087ea400102f34e40056080846100ce6880ca08003fb092e44808c08001d3011a7c801008001b11719cc806601c5c001e808000d308002e7036d71009c08001cd0116f8859a7e205400480800cfb005a64800c085182f00012480460805e7500033080141018b80016080134302eb9c80c8c13d540010084591d00003c802c2ea0840010080064d05eca48036080325900337880781643e80030080007f0c1cf880480400c8006208109f70004cc802e01e2b8002008000d3482ee8805404e50000100801e0705bfe080182a4cb0000603c03c000c082b30700069c801ecd7d300084919938001e0800bf508c19c803c411cb4037a080faed000a60838a0800233c891dc800a1121280020c67808003402b230005608000710517ac8094020d84003c898524000c,
  0x80acbd0012c0801208000c702600480200800cbb0046b480a0080871f00030c804e08000a701ad0082be2cdbac003e7c6928006408000c113b54080020f577c000a167f58000e0800727020e648048080112d00238c802a0801039008c38802802c29800141f1db001ec08082fd00d118802e04284c003008012d101f7c4801e05496000ea0800e5d2a2ba48044085b0eb00017c81b00949cc01d43d41040018080909500f4cc801008006d335d05480627b4438004210a05c00101a7f0c008a03fa500050096307f0000108070080008b449a3080200c95b0000a080933b00770480380802e7f001d8c80520800ceb14f9888062080013d08004e101b035004c0800c41023f04803c080038b1139ac8042080033d157a70817608036590004848172080a0df000ae083d808008dd00d1d08338053c80000aac638c00140a24b4000c080b7ef0003648042080078b0069c880300801b050d99e8802e,
  0x8d4b3d00001880320800e87047f0c80060801615012ae88072a32e6c003608043570014a8800a2e4c34007403cb14009401da6c00c60800125057918801808000c103cdc8804a0cbccc0004080352d00141c803e0808249000590800a08034f100d284804e080010102124081160f0c1c001e080585d018218800c085640008a1e6f2c003cd34e2401da080dca9000100847201be4c0080080849100869c802808028d50038f48002a55f98006a0801229006ef481040c644c00360801471019580804e08005cb64f3fc804608006478db6e880140800bfb00361080b208024cd0029ac8048080151f00d32c80200804d8d00ffc4801c08010a5008bec80260826d290000b8803412aa70002a08136f1001044801a114688002e370aac00420800029134ef88008439af800548dd6d000520800ad9007ee481dc1e993401e403702c01aa081e8dd00007881ee0802ec1025ffc802e,
  0x8003ad1ea4a8801e08009e311b8ec801c08018d1042c848048080038f50c034805a2fe7400066080b2f900054c80560805e57001b0880b8080311901462880180803bff001b78807408003550254c080040410b8009608043af014874809224c7180004080276b002e208020058de0000c0ee8e800660d21ac0094a61d84003010908c003c0230dc00120834d800ba0871c6300005480c608006fb0f7f688038274a3802e80802e07008558829205ba7c00f80800125080074501031d002a081123f000230804608006ad071ebc80020800727377960803c080b9ad001178808408032b300aca08024170f48005211078400aa019d60018629e4840046bec12800060803703003684800601a1900024080179b050e3880504562a8002208063c500045c8054085daeb000084803e047fe00028165d50004a8bf9b4013008017d5131a6c83c6080074b003d508294,
  0x803bcb002670833c039a6800060811ccb00023480360805fa100e040808c08028070eaf68806608028310eb9c4804004218c00360283b000320b4b4400c00806fd7000ab4801e0800445229cf080b40818d3d0001b88052105bdc006644dd98006008069bb000618801804e5b8001a080fe6300535c801c080016108002f50166ed007a0803775001bf880400b3478000e0807415013144802e980a9000f808005fbb80b40803c08003770778b880520370bc00f60f313800b60224ec001e04985000168d4ca4000e0813099000c38804c031950000e1a216c001674740800a285af1c041c0800fb31ea64c82d6080232900fdc0804809aff0000c0804b0b000ea8801c0803c71001ce0801a4204c4009a08018a70077b8800c080521f004f208030080004308000470a5a8100081b42700054066208005e22901400060800e9b0705008036265af4000e,
  0x8004bd00376880a2080090500857480063350b8010e273864002a1d07d8002001dc98000608002e308004490062d5001e080074f2fc150800c1da758002a8b7674000a0405f0000eb5cd0c000608c408000608039cd01bea4802206418800ea08086b70016748006080136d0321a88068084bcef000418814409807d500002087320807f190029848150060d9c009a0801bf701039880060912c1f00003c800c06a7640042082ec3f0000c080320800b15006334803604799000100800035080003d045cf1000e0636a4003a0693c0000c080094f135378802a0800269007c5c801208026b3003a50801a1a9d2c0040a29d440030080024105b02c8050024f7c0012071ba8002e08089f5007d4c80061954b00012080095f0bd0e4803c1a619c003e0800653033f6880ee080ebb1000a5c801408003730056b48018080283f0006ac80fa080658f013ad08218845c0000e8,
  0x80008308000a30ca83d00900800257027ef480088252b4002a08117050029008022080cabb000414801a33c698003608025b1000914846c2f0c4c023c09560fb000034800a08054d1000378807e81321c002a08000350552a8815c08005a700ef7081b20801a03003b3c8016048660002c026678001e0842afd0000ac800c72347c001e08013f9001108802806db780084082fb630008a0804e062214002a4554f0000c08006d3009438800821a8380028019c68000c0802cef000f60804e0dae5c00200800277927a048042080001d08000253a660100820800035351204802a080215b007ab8801a0800abd02b1448010b6a4d400148160f4004055bb4c000c0803a0300137480200800ce5035ac48052056b5000a80800821c2a120801a0810bbb00099480c4080091d07cfbc808a08007130022508276080269f05289c834a080326f000710817808010bb030a2080260800bcb0319cc802a08007d304ad808034,
  0x355ff0000a080a54300050480440806427002d74804e0800eb90538b880220ce394003c080006dbb8114803610eab0002a1cd3c4002c865d74001204700000280800101010a108044061468003a096299700002480f008009a339f4bc807a058520014807e4b0000c08005930c3bb8802c6b0e6000ee08002f90436148026080dea7001018800c080504500e620802a0547c400227aa01800500701d8002401fba000d8080550d01f6308622081683d000e4c800c10e0240050082e1810000a480660af688001c028830001e5edfdc007e0bdd68002a0800be100300c8044d91024001808008690476fc807008004d5006abc801e0800dd5007f508044082570f000db880580a5708002c02bd800114080013d0114b8803a0802329000b9480720800977043b00804208595c3000054802c080635f00038c800c0929f8900001c805e091338f0000308066,
  0xcaeb10003202d9440058035ea4006202078800f008017ff11a5a880ac0800283005d00806c062d1800fe080b6570069448064080359b04ac1c8018083674b00009c800c080025901bc9c804a0801d2302dcc880c4080112d16e900800c04a8c800502fcf9800106068e8003c080ab05000ed08072080055700744c83e608046090203008072160bbc00a60812175001ef08002080ce210008cc801e0801997004910801032f43000540802acd006a38809e08002e7015644823a083c9eb0000c880ea08a7d170000a4804c082f95f00021c8014053e6c003a085cca7000030800e02358401420800269057c90809c19da48002c02962000100800509033540803e0804c8d014f2480c6080048b0b6788801c076f8000060b720400180609cc008402cb14000c08238370004bc80060904f71000048805008009c7019738826808016eb00508881581000029982f2883d608034570030fc800e,
  0x83e45f00004080181e4eb0000c0806251000328807e3895dc005416f48c0010782e2c000e1ee368001c0800b470352e0804e04b5dc003c080799100e664805a08000ef08001f711c9e9004e9521640014080055d06aa0c800408002e30106d48042063e28005016bf3800167c31ac00ae08001af282de080120b84c4001208001c9080022d05e219000c08000e522bcc0801e61dea4006c08e4a3300003c800e08693190000d08094345df800960818c4900063c800c1ef6fc0030080010d080041900fc2503783b093401ac6a768c016c0800bfb00597c8008043d140040080259f00117c80320802f29000850801808a88000a21f7444004808000ad08001df07154d022e1246700046da1ccc003208004c706586080040800a9f001b18801a2caa9c00d053f76c002a08001dfac7d3080022bd08400529351d8002408000d302ea40800c713cb8000c,
  0x81d3b90001c8807808a7d65000018800c080019108001df009901002431f03800140836851000050804e0800fef086b9c802416b17c00100800239013ca4804803d38c00aa02e4480060080835d001d4880780bc558007e1ea4d4067608bad430000308002080002b27d9f4800408000470b5bb4803208020e70009e0809439f9d8000c0548a00042584ae400a408035bd0005a4805e43204800240800445024ff0808008000c551a2508016138e64002408019a9003a5c8068077a0401125468b800600803f6500c708802c085fa1f0000b08028080007f76bb40c01e0805fd501ed44800207aa800018085bb0700025080100800cc70672f0801405c46800540819e000c4711768002039c57800ac0812dd30018c08030080045d0127208026023bf40034080149900179480085ce52c001e0c8aa002763d8fc402280801d8906e40481d4080069d03253c831e,
  0x80092f071cb48028082e9c013a0da06000280800af10040508050080e6950071908072080143b0c894480d20ef318035408071e1000c8080a213d2540490087690f00003c803c0c114c004801eb94001e080411500d9c88032757874002e0800a8b012258800c0800515106800800c0800133038d488012080006108001078fd75d004a08074b1016af080782324c0001e16deac00040b0ba400601adc24003608003a1006390807416551800060800d1f1089ac803c0800c77009b3c801c03693c001a080038b080043f00a7c9002e08008ef00b70c8026084273f0000708048080335f037dc08058080020b76227080b008139970021b080b85baac005060800ad97bd1a48162080a7590007f081bc09dad8002a08002f50109e4803a02fc70003880a940002a080215900481c80a20800bf50021288010219b8800542f5320007809f5700012080446f01370480962ce3e0000c,
  0x85985b000150806e08066b9004ef480d8080179b0b28a484a43eb634000c08003d701456480040815a5b002c1c806c0399b400420802bfd09ca80802a080015104bec4802c02377c0010082a42b0001a4802a080032b452ee0805a6181140012395aa8002a0a27b7900000c805c05fe94006a080010f0ae94880b608016c30d8fbc8172080108702a078802a0800a99004e3c806e08377a10000f8811208032630007ec80200fc01c001c080160f04242c804219bd980014080007f08002a503b261007e6e26ac00040801ead0059dc800e1739c0012c14a218003608929ed000074807036a884050a0d82b80072081a2bd000594803e63c29800580a3998001ed9c5e400201062c4004835e2040060080534b00be84807c04911c0026080024b047248806408003e5108420806817cbd0007212443c002208aa94d00001880120912b0100003c800c18c45c0044,
  0x841459000420803206616c004208029a700d388807c08031030081c080482dcf30000c16b828009c12bbe0009c0286f800e01b233800880528d800723107c4004a2aec60006c05d2c8002a0801b3719bcdc8258080085f02433480a2080062b061b4083640801613006e88806008008f9002778801a086ae9500007c803c4cb32c0076080008b42fde0807e9ce43c0006c890b8001ec3e3c4004414bf9c0046080009503a128800808066070021988052080b49d0012cc80120814a350020d080f2080496300c07481ea082874d000558819801aec8000c0803599003b70805008018f507f9d0808e1eff6c000e0800083c71f0880400809287003a3880b09e19f8000a03705c000268fce00028080003b08000951b8191004a08005992367448006224e300126080c13300429480d6073f3801f413cf3000a29c5414001c0802f29013ee48042,
  0x4079ac00360804f670015c0802c0dcad8000c04f5d0003c04feb8003c080c18b000920806001dba0003a08024df008fc4803808017b30083d4804c01ece4035a192e1004940801fd31031c880300806ff7001fd88036102914000c037094001008003d1011b5c807215a620001830e7f0003816c540000a040f44002608001b100a9a080780802851041ed080120f2044000a832278002c0800ae50049a080182ac59000060433ac005a0801f39189970807208081af015e7480240806f65017fbc805808003ad061914806608002e31fdb38801806feb8028a35a2e4015a080045d0491d0823608001370754f4801807d024007608015290023e880080800fd102cc6880040f477000080800c410059e0803c9ad1280138081a82b00104882380809efb0005e8803868c67800460801a89025b6c807e080383500b91080068205b40012,
  0xb4e12c002401b094000a01d628001408039eb0230f0800a08007eb00d50c808a887358005408020b1009de080f80811dad0048d08022571d4c000608612cd0001e080da080166f09755c800605ada00042ab679c005801ebac001e080353300051080d25aaa7c007e08114890009f08086080e1830020b4803c080065504ff1c813c207954014608014b7209248801c067b30000208024dd000f14800c20aa3c0096149f08001c59bb90003031a370005c087d575000028802208001b70347f4806c033dd40084080110b04e3e483b00807b550006bc81563ac70801420800c118c0ae4801ea54338008a6967d400a408000e90428fc80b2080063d002a7881a6080560f0046ac807c0809497001b54805401f47c0012059358002c40d720004e05cb540006034b880004282ed0000c080149900109880680811563002e58802e,
  0x8006f700ebbc8072081ee5300012080380806317000a90804e08000d3076d74802ad49440000416c458002a081762d000294800eacce28001202b7840012321680004e182ffc00240bcb46d000004806cabd57c00240f7a3c001e02d5c001180823fc9000db080560800265005f0c802e080f3410028c8800c37ad90041009643d100001082100800aa902963080fa080018d0363e4802c26c3a4001e153c8800542700800046080085f01fddc809c080036d00699c803202d4480028080904f000798804a4236f4002410f0fc00120802e0307b328800c08064150069b080400774f0003821d60000040815b15000138802008022030039f880180b4aa800220810d2d000114812e08024a10020f8806408037ab0010e0800e17b76c002e485d78001208003fb16af4c807a080792b0087508058080092b01506082ea080025f01e22482f808015c1000a2c8014,
  0x12ef3800dc08278bf0004208026a1d5b40042083329b000710801008007bb1136108026038b3c008e08000bf10888880740800047038720808e2e3e24003e088e67b000088804c080b40d0002d08062047584001678ec4000260dbd3c00285fcff4002c12f844002e0804e3d01677083f208042f10018148010289df40096019d400032052a14003a080556f021a68818c080058f1d1990811a1f32cc00861d8c9000e4b62f58001e0801ff316f5d4800654c7000072090464005808004fd0083048018ae24fc007e0800dcd03b4c08012033594003204280800100802c41069f48808c0800727011c8080d208001cf00c2d480dc08013570fac2c8042081aa5b00096080c6090e865000054802008004d50d028c803640532801501e0a78007806a56803ac080031d063d8081d4cd096800d468e250007c08005cb236a48805a,
  0x801f5100373c800404af64005403257400841186a400088239c400540f1c24008a042e780018039fe8003035eb88004c0a128002ea08002696254fc825c08006851a019c80a408040df000c74801c0c330c00fe3a9b6800180694780034a9d3a000180800e59035a90804e080115902643c802007a0740010080023b162a748012080271702169080500acf70002401f85801a408256190007a080880810e71000c3080546b3a18010a54581c00c00ce0bc00fa0800d790167a080c00222600008080067908d07080160804e0501856481aa08006b900429080300811333002f7082940801949197cb8805c08000d38f3590809602047c001e08173ff001bf8806c166ff000343f08b800180800aa911aa98803201dda40042080026b006a90802a04c3f4002a55bb380024d8e6e0003608206ff00155c82ee,
  0x80040901a6dc802408000c101ddfc800808701c00d0080038b017994804e09a89000484bee2000206e9aa0004808038470076d080605d13d0000a080062b003ffc8098355504033a099d249000018829603f5840004a73b8c00260372880024082e7950005308130079230000804876001b0082d16f000bc08006080747b00022c80523e8d70000e20aee4000a0802507021d2080c608001cd080020b01d58d0042080dde70008d0800e080ede3002ca4802a08004190080e0808208040a30088d4809c0839c0500012c8032c11740000a080049d2f754c80362d80400006080c51b00657c800e0800be14de13881ae02c37c04b8080089b019e1c801608010850037e080140801db300111880780801349002248807808060bf005cc880640801c19010a708012100004990875480420800a9f0a20d8800e09f02c0058080715f01bef481262e8ff00108080004708001bb058801015e08008e900a5c4800c,
  0xe0d3000a202c4e4002a0807e910004f880123ea174003204291000780803b2305fae0801e0804453007f048042127e20000a082971900075c802a080002f064cf88080211e88000a316704008c08003f508008bd004335019e08009f50c30d0821008098b100023082920802c350021248048253b54002c0801327000e4480cc0204640066b0f54000180802911091f70803aa024ec03120357d8002a05ebb4005cd5f0ec000a08a50530000d880304a1438000e29b1b4001c084a90b00018c8030569eec006208004b1006980809a503604000812ee0400ac08009d9003894806c0800fd1006c0c84681b915c003e08002237655c080362d380c002204f5f000860807673006f9480420e168000060800cb906946c80c45ce89c006813804c00540d4e4c004208003350044b0801ed46d14002e08dbdc9000078808a,
  0x804b6d00089880040809dc3000a208018080de3b001e90800c06f5b80018023ec800ae0800a1f00663c80500f8a7400240a04b400760801c27009ca88128883d48007e02125c0288080bcd10056e480f6080450500623080a20800853008d0480a2614b1800100801c45001fc8800c08006f139f5d0801e08000b305ab0480080b438c00165cc088001e08004eb00b16c804e08001cf5dea6080180808a770002108024080067f005e6880067202c400260800fd107d7108058111a2000ea04faac003c1697c40042080107b31821084a008034970007708022080007f023034800e116bd0001208011d1002314802a03792800100800d2d341a7880d4081df270002308172024d740032080001d0bc54882e209645400900804f6d0006ac806002828c00047d1744000208003a908655880060b5a2c00160812ff5000cc0805c08018ad006308803a403fec0012,
  0x3698c40068a4407c001e0c90f802223366c401e6043828001eb6623c002a0d8d78003a05058c00440807c8b00025c800a0800d87003a6880ae08a2a1b0000e4804e0c82800036ca5114006008000f100fdd48012080015d0800161045a51000e0818e290001dc80060800ac100515880842d370001c2080025f03cab481c00808939002eec81800832e4b000324812c1f5894001201e78000020b58dc007e0800c2f0f1d80802408231bf0011c88012080684b001484803a080c9050001e0802a01e39c000634d1c0002a24822c0014080b8f90001f4802a0887b00024082d4cf0001d8811208028d900e5bc8056080432703c8f882020801583001aac823c0488cc000608008590109f08022081143500123c80600819f7f0000b480c608013270273c0800e083683300070480060800bf5007fb88048084d0890000c880a00828ae700016881b2081c17b00079c81f2116000006c,
  0x7ef60000c08017bf03c348804808034bb00955880aa0c01dc02380284c402c00803ebd045f948030027eec0048080cea7000ac48004080055700423c806e08018b9060be0801008008e9097bc0803208003552cbf8480900801619003004800a0c7548001408001190365008004080137b09ac38803c0800107049f80806c2b66c800549fb10000ce14288c008a0806a9300173080340800c11001338803e08015250033dc8010080149f036dec80024096d8024c085daa90000b0816208000fb0b5814812a1000061442cf880e455059002d0080175d02e0b0804820ca60003208099ad01057c801278b918002e0802443004fbc8012080214f080f88801a080c3830004dc80363bb7c80010132a980086117cbc00120801433086768800c0a5772b000010801e0ca67c0064083018100050484b208028750135f8803a08009053b2764804408029bf0a832c801e080042d005d70800a08010850016bc8054,
  0x1383fc00c20803eff00a4908054080021d0af928801e080933d00097c81500800dcd002dbc80160800a571cea80807208125d1000b34808a08015c50aaaa880020801aa7023c9c80b8d81e9c007a0807a230015e081da0801ef701613c80640810c670000fc80aa772910036c0896b93000028800a01e564006c01cf74000c511a1c006208048f7002fb08010041bb0003c08005ad008d7880503c71d8000408004a30afa70802a08002330774fc80a808c8263000084800608006170027c0803001afa000600598e0000c080642b000348802a1486440014397bbc002408bad9100001c800a11187000140ae9580004058680001222ccd4006608042430410d0800c083bf590000d880620819f4001c231edc000c080db7300117c800209172002f40800abd002a58816c082287f00012080300800c25051840801e0a9158d00000c800c0800df31e11f480f8084bef3000134802e,
  0x388ad000e606284c008e0800305016ab880500313d8004005419800487ed8a8004e080033504e0548014b2dcbc004c0800fa708c97c817c044c54026226988000801fe88000100802e33003f60801404aca8000408000f1014c10801e23943c0012080485b004a10800e08011c50017a4801c103cec007445328400960803a310146c88130080062f008718838c029b300058080042721e4c080026694b4008208017e1009ee88012029c64002c080264b03e074801ea76f800006438d7c000625e02800049608a00038080019909b09081480383a003800800bc385b2608006062254001c0803bb700462c800808001d3080034703f8cd005a080a2430004d88076afcd7c017408000471a4a8c80a8b86524003e0801a0303509880eec4dd2400020801d990193e88054080103900bb70803008002690549b0800607e9d40088,
  0x8217b70001f480220801e0b02dea086fc1f417800141448c0000c0abb380024086f53f0000a0802214eb6c000e0cf7000016aa59ec00c20824ee9000130802e085406b00012c8012080035901d430808408001e70e66b8803c0800f4705433080620810b610001c48028080221b07d7548050882e14005e2d2460003e0c8c8c003a0427b00032084cbef00009480240802a9d001f3c800a057cf0000c39ded8001e18c5f40242080ddbf0001288052080aac900855c818811afac02bc98e8cc00ec02cad40192287cb000282ead60003c0800a630e7f18803e0346c400060801933004ca0802e080067f0ff444802402ced400540800d3d0043a4804e080186703d2a88014a683b00006892e14000a0800c0700a89080680e986001328d04fc0028110f04008487774c00ae08552f70001088134082c8b50001608118,
  0x80089b3a4388803204bdf400100cc54c0032c12be000a865fdd001aa62b9b400a8080082714bffc800a09889510000188044080082900b09080166e77bc00380807a1100250c80cc0807b4f00f7ac803003bd1c002281fa98009c0803ba7012fc0808c0974cef000028810c890c70008404ed68042e08016d300777480402935d40006080110b002ee0803e080d23b0002ec802808000b506efac827209f530d00001080a60800e750025d4803843e5a4001c08002ef08f43c806804142c00160801ca3003900802c082c345000068802e02c73c006c080345500bfc4806602638800446bd02000420df32400108e26240012080006d295e1881160803b03033194803a069768009c08028510031808014080024b0a67c8804e11755c000aa9a0b80002082be4300076480122da880003408000e342a698804408003df25e05080a611d36c0110,
  0x828b7d000a0083ae0bad6ed000004803c3ce5940024080024b05f264805a0de97000d6080297500849c8012080003511fee080120802ccf011ba480180800a6723778c805a03ac98003c21daa00012080013308002e301f4650066095c10000866f26001f6027f0c019a0800d8101084080d269a624002a0ba39800060813fdb000e9c8016080002f08000954381b1006e0801cf902ab8c8070081bfd30002048006080044501498880180677b8003c08091db00b3a081022350bc00060800a7f01f0b0801805d1e00030080006506978080320822e9100051480ca0801b4100f7c8814aac55f401980800277a8ab9c80b4080302900146480120802027123768802052fcd8000c08000df517e20800c49a70800180800fad0069b880525971440086080082100315882ee080143301aac480120800c070013b8808e081087d00153c809c12429c00ae03a3f8001a02114c003008012230021bc802e,
  0x8004cd3cec4880240804705028f00804603afd4000c080011b1a7a8c80380b8da6d000004809608008a51f9340809a5f2c44002608008270526c08004cbe818001a0820dbb000c44801678562801321a154c005a0528c0003808025f70012b0805441622803e208bd6b5000024801e0b566800b606bb64001208079cf004cd880160801ad704335c803208934250000b880300800107013ec88058027948006209614bb00001c80185e2154001e03065800d80caca8001e080195b0505e4802e8f2800007e081580f0006548002081e62b00010080242664b800180801f91006ae882100843c800760800b11005d6c80180802bf90c10a4801408000df08001e70bb6c5005a01c3d0005820f1c00072080107902352c8042080052f0cc0d880ea02157c00b008000a30188e4811809c23402d83e6684007005364c000c2e4bd4002001a03c0006,
  0x804735001ab880442155f00010335bb0000e0800dff003904808e0b9c58003608d894001421a8ec0100080010701953c809602d9d800bc10002b3035ba0809a0826b7f000f5480aa2c9be8011e22c10400ce773500007c08114eb0010f881440253800140080036d481f00830c3f4c5800700801cb5000dc8800e0800985008864800a080015b014ce8801e0806a4b00033c800c080064d046974800808034c901622c8024c9cdc4007217d448005a022684004cbcba34007e08005ab0078008054083a373000108802408001c100a9b0803e080004f0954c4801c081a47f0022ec80a82fa39c008c05c00c00220ed63000d209cdbc00622e038800848b2d40019c27331800c6088036b00008480aa08012d1387dd8841208001c100b0c4801e0808bbb002808804a0ca58ef000004800a0801df5009ae080a40802d890007b8803008002e300ec688018,
  0x805d470034d8801809cf8fd000008800408002cf0194a08030080003d34530080ea0a0fa2f00000c825e6ce2b000023f6a8405140802e1904eb7c809c021564001a0801e2b01fc78803a08028db0019a4803e06f598001e0806661004064801e5f6f500028322b600014081201d0022e8806c080004f0785e0801e5f86fc00240afb8c000486eb6c002a08005930b0340803802acb00036080ecf300226c8022080003d08006230424e1002c080305900ab28807008002c50f8b9880140865db3000040803001c060004603e55c0008080094d00e614803008369c0054076e8c001c080042d029964803e0805fcf0027f8801e19d5b4006405d4a40002a66700013202590400d6080755f003c9081940800a310018e8802e0871fd100009c8212080071f00e3c88030023b780006080254f001bdc807c14d30c009e0d3108002808014e7032988803203675400be,
  0x1fa7000320801c45000ac480040394d4002601f4c800300800c61005a3880a6081bb5900048c801a886eb803d258329403ae081a4f10006b8805210000c5016c8c800257ead000043c3fa8000e0583ac003c09445c00068c540800160805dc70233ac801882c91400328ab34800c408000d307a3a0800c0c2658006608041bd004fa4801208006d3039e5880140809c65000df08010033c30003808001b709d1e08060080368f06bc60809a0a68e4004e080006d08000710d5a51030e08050030005d4838231dc700042577dc400420804b7700556880b0022bc800ee08aeac0054068b74007e766fc80014a560a000060a569400300d9f3c00060800b9300762880240808ad100f6a080106938400030080006d08000c506e8e10014080113900f908802a01ba9400540806439000c148096505a900036b8f0040006,
  0xe246400540800da32ccd548018027744000e2cb4a8000a080e54500144c8060080098f01c71c809808001c10098e481da02e34001d438177804f808005ad2551788126050eac0006b692f00004042498001e2a047400d401c8a4001208119a50005c0801608004a9003174801416fdb4003433c15c003c0ce76c002408055ed0025d4802a029e50003608011630c414c801e055218004e080d2890013bc806001b714003820edb4004608026c9031110801e116484001208004a3043a1080480800be93db900805a933dbc0006080017f01644081bc08008f5004368802603934c0204ae5c4402c808001670d95e4802a0851c2b00009080b40801951003d9880080ca558001e085d28100015480160c0db00002145cf4006c0801c4b00c14c803a08183a9000d2081ce080062360ff84807a08012b5038c30802e0800c251c104c8012,
  0x8004c10070b0808608089ff000d54805808000b3029874828e30b23800c8080044f0045c880100800d210091c8803218d9f4047408001cd01471c800c9712ac00340a9a7c001e080386502f220801e088d40d000054804a0802b3d02c950805e3dbad400b4093976500000c80d208014990078d88014019f60004615a2e400143c0254008413f42c009602e2f800cc0750200162b9f254000a097dd2100001880740876733000020806408004e1006438803c860be00054343e7800122bafac004e0804fff002958802a0804fd9006aa4805008167ad00116c8030a00bec002e0800a6185744880360805a290137c480508a7c0c01fe2aa340041a0800e8f005254803408035b70087b48020080417b007424801c080087100387c8054416034009008022a303af74802437f2cc002642bb10004c08003df173c88801832f71800440ca580000a,
  0x8034a50021fc801203ca3800740802f2700469081d40805bb1013d98817451f8e000224dc00401040863ca700003481261e810800c408000f108001070582c100660488640018388fbc0038045934014223dff0001a059f14001804417c007e080560f0005b0802a08000ad080014b02650d00040838c3300008480f60e0628000c403110009c463a280036080004906cb94803808055c901879c805a09a20800a6080094905ad4480f008109570017c4826a3190f8003808014b700c3988018082b351000508805208009a306f53480080801d5302f444801c0805713000b04805c08025430007fc80760802ba3000f78805a0818cc500021c80681c7a04009c08fe113000014800a080094d00d72880860eebac001208039af035018803c0800d8b091520809c080022d0316188024048920001e08009851c85bc8012080067fbaddc0804208085510003a48016080015b01f1d0802a03f3b40006,
  0x22c3140014321c1405b8026b64003617d3f80046080091d4f88f48006a009e0008601befc009c56ceb4002e080009dc84000803003a1a00048037ad000544716a8003e080699700fd848034080082305e9a4800ca98c8400aa080069d00861880040871ba900009080f60806c9700669c801408f7340022081c83d000138805408cbfe700003080141267480082080029535c664803801e92c014a0800be1004de0809a080566b0130d481f4094525900003480e205b20000900338a0002603947c001e6a88a8000a32409c00e46b1fb4033e15ac0000700806d9901a2208002161b54000a08225fd0000d88024080002b080006d0b2bc1000e08040b700385c802a08011ab073f10810e0824493000bb480b20b1810014c08005930109d880240801c5504a8308046080025f35f12480360523380006162894000c0800d4f036234806c,
  0x7ef480032080082100f04c803008060730007ac8024274dbc01ce0c3820033c03c3f800040823dcb0004e080a8080008b08bbf0803c28066800a80863f1900022880500801ec5001138807e87dc9c000608161f90000a0803a0807a1500c144800201d58800403ee2a803f2080025100884c80066d49a8000c345d60000a040734003002ff94002c0221a4000a53244000180800d8d083190801a08005fb1385b48130cee47c02c68e415001bc080074f4eb668800609af54005e0803a79002b5080300f62700018333a200042af727400120a0518002a080023927108c80320800ffd005b40804002d84000181f965000203d4d700048080006d031ac0805a06b3a400b40800a67001b64810c08008dd152fac800e08005275ee0108082080049d0049bc80a80c7aac0152080078b05a20880520801d71001c44800c,
  0x1fb2ac024008017e90013bc81620d59900014080026506cdd8804e07711400640801d23042dec8012080b7d3001380804a660b6c00240811d25000bb4818a0c051002cc66b7e800280800773d4b69880480800977511698806805234800181a6368001608006830c1494806c08100330004bc80563b226800122c04ec000ca31fb40006080153d0bb760809a08cd60700002480060800a7f00186080980803af30169f08184525dc800205dd868003c02c45004361ae26c001808013810a340480060802f11040c68804808016972c1be881ec1c0e6001a4080011b00fa38800801bcb80058080028d652db88068080b9ef0002988018257978002a088bca50001048070042bf4003204d540001c08003ad00e268800e090f00300001c8022526c98005a12c0e400600800d2100b66480260800851089518800c08002d700f1d0806001ccf00004,
  0x49af68000404e45000180ffde0000808016f9144b50800cc14a38005808008bf07fe1880d485b3a000760c293401100821127000ca4800a080326b005c40800c2c02c8009299dc84002808000b508001751caa85002008001f70800251026b05000c256e6400420c0e68000408a14f7000030804e44d174002a0fd0e0004a03ac4c0118080003b05b71c803808229a300032c816c0815db10000fc83080803fdd007c8481320800035080009d515c2101b00800bf525ea008010080010110f7a080840f3f480002080006708003a1031b0500060809f7700ae6880180804bbb0008188030080061f002738815613c7e4001c0800137080017b01dfc5003e01f3e800be080311900bc7c801201a388005c080904f00298080100425a00020080028300ffa08016080285d001a34804e119748001882bac800062dda34000e06ad0000d608020e7000d1480740800a3900907c8196080001308001d31bfe410066,
  0x80027700e560812a14825402840940e0d00001c813e191d380012080080f32165c8004080082789f2bc8006080235904ee10800208001672f3bcc803a0608280092036a1c000408005b358c374801e080101f001350803e2536f400fa0801c8d100a40803c08002950083b8803e4042ac007e0816f9d002110801608008e11d9dcc804a082e3370002f0810c08a4af70000488014080013d04e23080dc080264b00130880f21cde4c00b20c009000de0ed54c0012080285b001170844405be48024e0ba22410000048010054d4400181da384000e080006b666e2080280800053080005911b171000242f7ac004801c86400300804c610074a4801c66897c005008013af00133480c004e28c00640800c6d37baa4803e0e710000420807a5f0023a48016032730001408001c10132b8805808019fd0682f8803c08024fb05d300824e4458ec037008009a902bbe4820c030f2c002a,
  0x80018d065ed080124067840010080010f093bf48020081ce7f00062c80120804ee9017b488016083df7b00012c80140801ca500233c800a0806b930005a081020811ef30002dc80ec080835d0123dc80120802d9d000b60801ebb6d7402380800eb715a644804a204160001e095c44004608010930037088012258774004208012fd0f49508002418f340034080f11b00266481ca0e4890005a16fa6c02160482f000c408001b108003d700c379011605194c006a4982580012080004903e9c481160372f800cc089c4f90000208006149eac0046080044300b74880080801e4d14c6c8804c080112d0147608078020790000603a3a4005408065e300035480120ce718004208026dd04eec48048080433901746c81a6081df4d0005a8800c5502200058d76910001e33333c006c0800665039594805c02fad401000589d400980504c401c63089580164,
  0xb17b9400340804d27000cfc80122939d0003008000ef28bdb0818680990403600801ae30100ec816e088808d000078802c029690003608011c506faac8004105ad4002a075fd800320374bc003608196370018c88010080ecf50001f8800e0800449004d54804258b7d80042034ea40004080c8e300723c80260bf7e0001c080481902c628805c068b3000d00801ec5004fb0803e3be74400ee4d01480048098d6030000188222080089b00a68c801a35fe90001008041150019508032033d9c0012090658001e0800a7550063c802a0805bc90003e8800c08b5cc9000020801e038bcc00060261f8003608a131b0000d480c406150c0402aebca002880801a69007050800208005e765ba54800a46c8a800320819a8900148480060c17780066033df400300801c0900aba480123c4bf8000c1848e00012080247d02a3a48006,
  0x80006b170dc0800c0e4df8000e0800a13aa554480cc03a49c001c0486fc000e2dde20008a026e34001031f1ac001e083a2e300015080980feb00000412afc80036087e8690000fc802c0802c770284e48082549bd0003c08003fb00d8d8800603750c00180e41440006080031d0226b080060beaac0078781b84006c024bac003085e7ec005c0835abf0001348042145300000410cf08004808a7645000018801208363af00042c8434705f34017202abb8008c0801b4f0012e0806408006554d6e6880680217180048080636d007228808808008ef01b738800e08028310007cc80880803af300092480a2c2182801f422c51000460937a7f00000c802a0800abd098430806008187210006908014084aa5f0000c88066046a6c0042080011b050d88800608006a30040b4801e0837bcb000070802e10799400cc080050900c57c8080,
  0xc3223000b2288dd400380811813000544801e2624c0007e08041ef003a6c80cc0334ac0016034800000c02a018003001e7f80080412e88005ed76754003c0806ca900597c801a0802141033460801e01b5a4004c080565d020b8c8054098e6d500000c80560808e010003b8809002e138001634aae4000c08167050000e4802a0d92c00144055f680578080115f15852880160802e37062a0c804a0808ebd000a18801040486800d2087268500003c8102c087c0000e08071ad00d2948006056fd8002a08005cf0db7cc801c0d218c00420ca09800307540f800744b274000100804cf10016e080441feab8003a08001fd05759480fe080457f024f888042080073700599c801243e700001642f054006847279c0360080f7bd00025c836ca20f1401fe0916de30000108028068820001e08000df0105fc8012,
  0x9ae78009e06b2cc00060368900036d796bc001e0809113001138806408001395e4d608110aad28000300b09e0006a66b22c007218a66800121aad7400de0800e350f5268809c60927000b00253d0011801ac4000420b1d8c003ebd38c0011808000595b22d080b00847adf000110804c08018d108d7c8800671352c001404351c00460807e61009df882a2080028101413480300631f4003a08005d1003fc080260803f650054ac81ec08003ad93a33c80d215f8d8014a37f0640076080394100a9688018080030150d588808a08001af013e0c802c0933d400220209280032086a9400181771b400160822b9d0001088024037f50000cb210b8002609c46400040a23feb00000c80180808b070004d4800e32b3280448080699700172880b008002ab62411882c4080b7ef0001a0804608002e700b6048002,
  0x8087710059cc82520804639000ac083f6197b540012080108700e470801e4f4444001c01aab4000c08053fb000654804e080254b000e28803208030a90004dc80107672d400240800443042c0c800c080337f00e8ec8048080039702316c80300805cf9009c2480120800371009e7080300807877007b3080560800b3f01a38c806a082a7630004b08030100002b08000530aeed1001e0816217000b648020440c1400f40800d69001b9c803c2d97d4004211dc30003c080107300bce8802a08085870002ac80242b56e4001e082686700006080020800b5706c214800a3cd818000c764d90006e0808bdb0004e4808208029bf049bf08014080222b001a388012080134501e58c80a003d5cc004e08007510022f880ea784c8c00f66453a80048adb99804143fe1f001ee080ab4d0080148018080065301e454801005badc001a0280900030080037724e170802409ceb7700000880241929a00064,
  0x8086cf002678805e08007570a5e1c80d80813d8d002c1c808c09ed4c001208003b3054a008012181b04000c08073bd0004fc803a01ce3000440e90d8002a08048470003ac802247e2f00042d296b4002041d5bc05d032b0cc02d4079d0400621f40600066080ad3f00047c803004fd74001c01cb2400200ba50f5000004806c080317301b634801808010bb10cb1480100801c550009248018080004318f834800622e408000c7bf240004e08010af023b2c80022356a000a608000fb01c22480564e389800880804c990018d880300808fb3002b08802c0a98a000160ec184003c08100c1005b44801851a404000208022750007a8800c0804fff016270804caae69800180469680186031eb400240e43fc007408024af007004814a0a9d575000008801c0804f2d000ba0807e5e3d1c00860811a1d001448803a080973300434480e0,
  0xb418c005008038c90179fc8016815328006cbe5c90003002445001160849e37000134802e02878800300fd008001205dd2c002a080004f1cd19080062b902c001808029ed038dfc807408074e7005eac80780800a9f26407482500a1f040188bacc7c030008010c100fa3c81b60887000252080799100185c80102ac294001e0800d557cb600801e08004fd015d2c800c0525e4000e362c90000419fff8000639e4e4000e0804eb5000c208016640f8c000e0800107049b6880402031d80006080026b184be48012080068505af18801e080528100930c80a8197d3c00324a3ff800ee36f41400b002b90c0268c9f1bc02e80803ec300114c8018080011b0639cc8024b02b84012c082bd0f00096c802c06676c0004080268f007f2c801a0806467013e2880be06cc9c008c08006f700412c802e08000f101af288050,
  0x8124870001f8809808004270861888058037068009e75cf74009459fa0c001414fa94005205557800aa701cb4014e0805ced001a28821c08004ff00561082d6084444300003c800e0800f25095d9880900800a49003f38805a0800b2301dbcc802402879c00120800a670023f8806432e080003e091de81000044805408018eb00140c806408068c50036cc80840810f730007448068080130700faac80223f0078005408008e9039b1080080802c930017c0800c0825771000f5881e60800355048c4480de0af5a00232494eec00120825349000078802c080692901abc08040c627c0003c080013d2734f880740801a7b09e6e0807e75e8c401c20361a00264080152500104880d8080401b004f18800c080a8c700d7f0802808002770f9600801e080395b005ab480180802fd10008f4802cc9dc4c0010080036d0cb57480360563700060080132d0d6b3081dc06c7780012080486b0003bc8040,
  0x800e1d0032448280080e66f001c8c800c13a1b4008a08146870000c080060892bcd000084801a08005030750808018498fb0004e1d1bbc005a44800000c0063080002408006c5004718804657374400540801a110051b4807e080319f0144d8802a0940bc0030080036d0d4bd4802603035800360800397045d7c808434d254004e041338002a0800e21014954805e081f9a300010880061014b4004e06cb40007408049690018b880b4047cb00658080004f08000bf02e5c1009e080566b00062c8082080003d080004318060100120800fa12a2994804a25d368003c0805945001150807015f33000321de6ac00121e64e8002a1add54001208012df0113b08016083004f00039c80362b6818005c1153a00036081076900056c80fa08000f10903c0803c03346800387f613800402aa21800180800c5b011088801e080038f04f2b480480802cb70328d4802a,
  0x8f8e00050080004308000b506a7c1005a7e532400780a1cd4020a08002772c7088802808002510e2cf8800806ba08001c0802ba900e2b0804a0803cf1026fbc8042087d1f70000588016b0976c001e080296f03fed0800c080253d006318801a070744000c0802dc7000d84800a1ce648003c03cf00004808051a3001350808415d728006c0987f0003e01f36c004208127f7002b708082080c1970023dc806e13ca90035e09d1f40204081b6a900159c801e08000e5073650803c080010102b338803601b8ac001a08108ad004ce8802402be10001c080f9fd001ff8803c08016d90247e0802a16944c00900868daf0000548056082053900008080b8080136901e51082d20803b810117ec802a08024a10036f8809c02de20001008000df198e408008cec270002408007c9006988808e036eac004eb382900060080044508005d10056d1006e05b654011e08004c102140882f6,
  0xd6a7000386b6de0001608007096d10f4807e080089b108018800627dc8c001a0802c8707a288801c0ed90000020803df30090c4806c023dc4000604e248007201d294009613b7d8001612f624041c02f8f40066057e08006a08030e5020724800e145a48002203948c0024080830b00383481041000287055a84806a0800053c8898082600811f6f001ac0800a0809bdd0008dc80740801319009df4805408ed44004c503de4003c080002b080002f58b9cd00440800dd50aa414800608178e7000098806a37575c000603eaa8000e0803d91004dd48006a7c8d0001808024cd000940802208147c70009cc803601c6500026080181d233764801c0800dc700261c807e080136d003c3081b8080155f151ba081cc080011505d5b882c08237180028080d3fd00037880320800161009ff4802e72fca8002601f1ec013e0800fd10223d080160403ec0012,
  0x8023a70006bc80421f50500046033d2c004826b34400440801c2d03ba14803408000df07ad3c80c60848d6d00004880060948b3500000c8008080360705779480be080915100be80803008000111c03e080360800b5104f494802413932c0018080023b01413c80120804903004ed88024072d5000b40dc42800ba080617900024c86e608007611f67d8800c08005a7007e7080303df31000220c897c0090702bc40090080202900b3dc80240807e2b00df74801e0800fad004098801a08045110042d4801e06a0a8002808090c5003d08800e080082911ae44802a082888f0005788048818ac8004e16b8cc000a47a018001834a3580008081a1b90000f8803a07199400f00806859015a2c80020801c4500f8e0809c1c5d4802400a472df000008800a38097c000e2a2c98005208072fd003ffc81b80813b2b0015a4803c4c90b40076027e4001e65b911c02b2,
  0x800bb9005f3c80782c02cc0052024d2000740800a75071c388018089fb2f000058802e37ab7400e029c81c0076044ac0004a0812b6900023c801ca0da24007a08001fd83c68080181dc29003e441a148033c3cbd5000161cfd34001e080ec4d0001c8810e0806fbf01a81480c2bac608002408030a3007040801208db7a5000074802a0803dab0014088010080080508f958806c08128890018f080185ce560000806383000480e6a80002e03011400024eff2001363653940018038a3c0014aebb4c00a834c75c000a0197e8008a08000f10267b482ca0800779378810800608088510014dc800c047cc400f20800b93005738839c0801307183d708240080074519f010814a03af94000604baf0002a0ba5b4002808000f11866b48030080038b04d184803003df5c000e0b4b50001c085bf330000788002,
  0x1d6bec02f001fedc000c5e2bcc000a027a50004e0800737002f94805408011e747f9348090156ce4003e0800b151b26f0800a0918fc005a2e6a580002cb7a9c00520800cb93a2720807ecf3fb4000c080363b0153848092080069d199048801608394330000b4800802860c000c3fa91c000a030c0000140803277003728802a04025c006a0474300072080007f02d23480ce08dd8030000108078080817d00044083e401ad98006a080009d08003df0277a50054097b240012023ad8004209e8bc000c0800eb13d7c6480122f1a68002a08027950076d4803c02dc6c00d23a9b48002a08005d11565ac808a08000ad6cf0c08014089c505000028806408442b50000f0800808024430043c0801809e2a5f0000108028bd594000a8080238f01ec308156081583500311481a00800347d148bc80280802afb01ee7c8002080d4590081b0801608128bf000aa48008,
  0x801147002aac805a133948000c08003d14d54508082087b4eb0000fc80384a85bc000c04346c00100804229011b2c8038080071f0120a4803c16d59c00220b2ff8004a10003a1008cfc80120800287010d60801808001cd022c10803c0412e8004ea41d4c001c0800907002a6c800e0841015000068801208000670579ec803474ae7c0054080b683000144808c08910d900005c80169c531005fa080004f08001e70b886d002c08017bf00203c80ae0d56680034080101f19398080aa08063410002e480b42fe9dc000406669c001408005e705ba24803a28bba00008030a7000040801549023c2880540ce2e000181005f0003e080006d057d6c8094080cf370001bc802002ad7c008208008dd095958806e081aa07000614803c0801a2100596c80460862ef9000108801208002570256bc801411e63c0094acd6f4003e01c208009c64904003c608011a5001d6c825c,
  0x8000ef0146ec80220808e7300dcb08008dae760000a08b989700003c8072080224f13f3c881be0cdf64017412a66c0028200000b2e0b24805631bc680034080009732b4a0804434caf8004c5fee00002453e1e8010e080969d00111c808c0814107000104803a08012370da55080f60ab21c0014080109d002174810c0801e710218c4829a08e7d000140710f8003c026450001806c3200084080049d0094d880041bbc10002408077ad002358800808005930046888028c477180044096aa0002a0801e8f00e0fc80a00800b896312b4812008005e700e7548224024f1c033a026c10001808c160001494dc0800360c0abe50000048066080092b011680803008000c7080055d01d32100ca0d2f9c02b807e6e4001468252c001808038d700c40c80047076c4007a08036e9000f28803a042b0400244cde440006c210000002,
  0x1fd0802d6080015107b73c800c080189b16d584805a31184000162f3cac001808020a1000e7c802a4832d000141bbf4800120802f450752d480820800e7114ea4080060936d4700002480120801e2f10d9d0801e080e257001d04814a051240000c49057800f0073548024e026384032423e91c004008000c512ffcc8014055b4c0070048b7c003c0ecb5c00264886a8008834c968000e08075a100180480c6047860009401d1a8005c16d7800040080006b83e8008026080adf3000e4480580800fd102bfd4806c095c64000216d578001c0800665002d30802cc77ee80010082bc2b000318804808001370128b8807a080158f00223c80c408016690071dc803608003df007200805a080244301080c8156080059f937aa0809c080045d00e35880f2024e9c0364080204705ad5c801808101f90015e4800e0b0350000620549c0018,
  0x461b8000e0800af100eb6c80120827e9f00015884ba02019c00320479b004740813f87000f08800c1e5950003a08011ef00bc64803e0891de1000080800a0804efb00059480140deb440046080446500be08800e64c214003c08004250111f4802408287fb00041c807808042e300a9b480300825a470000f4805a0800527019808801c03a7a0001e080ea71000fb48002080753b0010a08048084530b0000b0803c1ea978000a01f0ec002408005a703a49480121af9b80002190ba40046a1a97800440801b37079840802a0800649009ac4800a100007f028de8800808003715f20b880a00807115006a38800206340c001c3e1594004808007c95675ac800e02266004c2b55074004c0228b4001a081cf3d0000d080d2080094303bf2c804234e388005e080983b0030b480123e7198000c068910003008022a3069c908060080028d04f890800208029c302298480ea,
  0xdcf4c00060806e29003740801611a60c0044080154300486480244360dc0010080021d3246b4801e0801369016d28800e358d8c0042087fd2100002884626b585c005a080128f0556d080240d2a48012c7c5b30005e08002dd24c36c800c031e54001a0800493011468803c0800907086dd0800a080eb8100030c803008006d301c07480060801b2f019ef0807808000659af140801a79129c03c00800c6d640a3c808208000ad98d8e8802a08a182b000054801e080ab0b000558802a0801b7300f1ec80120876d8d000180800608005e7030384800608003b900ad8880a8085f29f000198802a4a53140014080074f00370c8082addb8802106dfd88001e0315e4004444454400300801a2f016b7c80900db94c001609ac0800ce0800df3001edc8058ad6c4c000202ec48003a0800449044b2c80381d681c001008001a322dd3c8026082d27500008880401315080030,
  0x8000c108000d30634c10390035da0000a08012b5007efc8002945ed800120913d3b00002c809402a594000e080010f049c608028261450000e08006a10495148036882d78003a0797ac005a0203a000300800043068340c054290b68001e039b940002102158000401f350000608c5a5b00002480d80800097080074f0273e5002c0868b01000044803a08c98d1000018808a080c1e70006cc80448362dc001e08045410006508022359514003e2ae8f000100a02300048080057751d80080501b596000340455e8000e11d34c01420802ccf0b0bf884a40802da9013cb082b8080091d001920800e0802ac50163f4802a0978b0003408054e9010c388080275a3800300c41d8006a0803d2100aac4800804b2b4001c1b98c400b408034010721148008080beb70098b48024080c48700172c809c08057c5000604801c0a29b4003ead3c20002a,
  0x8007c9138490800c081bc610004588078080135d0014a8801c08004c7003390800808019c70009e0802a100006b941ccc800a138fa8002a08006fb0031d480b008efcab0000348010b9d8ac00540800593017fdc80c208004d51426a8817421f73003e40be208001203038c0034080365903a32c8050045fc40216080328d001250816e0c493c000a080454901644080365abba40018082761700035480780ddde4001460da44000a080033d009af8800c080143b009ba0803e080b61b00059c8076892a8800081a4d1800400800d87002e08801e1db11c000621f4200006088a385000024807205c430001408007270d7968804c0800f951442708038080004f039d00800a080440b0077c48026941a20009c08542690000588010080016703bad8804805734800082f68b8003a0804e0b0377648060080208909e244800e08004630108588046b936940006080436900fe408380,
  0x15cb10000e080371b00056c8018084d249000124804c12458400069add000126080009501d55c801a08008a50eb780802a085213500004480e837ea5c009e3b1620001c67f638003e0800e3b07b1e4800a3bcb380078037248007427638000040801b2501c9c88008733598009a08005c9032e44803803d7fc0036393778001c04d5e0004e0801aab06354c81b003e58c00440d8f0400120800a630030f8804c138a200030084da1f0001808204080826f0005e8848c0ee1a0004e4ae41c006608004e10153488002080260f00746c8060080025f080094f00736500360809b59001ef8806008023a7000c5880401706280024076d40004408018b3005788808e0800c2f00fec4801e076f2000260d11a4001e0802f6f003848805a08020fb11dfac803408006a118c84c802c08057d3009c34807e050ac8001c080003d3062d0801a0803023007b7c8006,
  0x83c6e900008883e208018d900165c800219e94000060800bcf0ebb7c800a080011bc75ba080544cfea8003605c0ac0042080052f012fd8803008000f108001f707bdf9002610e49c0016d02d50003ea775bc0004316eb4003c0809c4d0003e4803e0805e39009f38804e08048e50012a48004080016700c87c808c04ee84007e080017b08002930563010160080280d00e4c082ca01d91c010e08005fb0194d080680575c000280807a9f00039080cc0b0cb8003e08029a70006d480242e78cc00f008009f731e994805a024680011a08018850029e48082bea6e8002408005033d290080243bd4c8003808000a308001c90dd2e9009a080095f0029c4802608003970061b8802a08ad5a300004c80c6080409100b768802808d6d59000018811608003fd14fadc81cc0802dc50891fc800279c0d0000c176cc804de1293b4005a0800125086f8880b63586dc001008009a906350480420ec4180024,
  0x80b5a30002b4803c05638c002a08002f503da908034ad764800e406dec0006c06c6180086034edc0024080082313c29480480805b1f00373c802808007d300db9c80aa098da001bc082a6802340800047059080801808001df17ecd08010163ad000fc05c8c8001401e5f000941572a8005c080377f000410829208005990fa4dc80ce0804159000bf08010080a5c50026708084125aa80026053c8c001608014d507173080420a44cc000608006c5717540802408065ad0017e8812e0203bc01664f19100008085b81700004081900803f3b0330608056080b7a9001ea4801c1fdd0c002a08010e714efc880385588180016a4037c005608278cf00056080046aae9800200801807086108801c0805957000720805a2d8f1c00080805441035624808208008db89f148802c08058f9000e80802203006c0254af67ec0294a54a3c0072,
  0x80585d005a4480300800107030d548034080ff1d0000fc8012080207700ca80804e5575ec001a0483d0000408004fd0040f8803e0800551007ef4847408009ad00303483c004711c00825e614000260801499003724805a491440002e5c6814002c08089c300fe448046080155f1ac2808018b9ce5000201d19d0001cab6bb8004208002dd00a314800601efd8001808df30f000018805005f18800162509a4006c080b9a7000dec8024080030500ffcc823008025810ec7bc82160801b050029608010063180001a02f2c400d62fe7a0000e080085302d0ec800a080e3390048f08038080affd00170080580801c8b02fe50804208040bd02dccc801e0e44b0004208008f5715adc805a08427e70002b88024081a5df001770804808024dd001080806208ac640016cc9810000608007731ec57c8024080042d1571ac813e03e4c0010a082a3ad0003c4805208002a1048cd88026,
  0x7488e4027608001df0d522880a208003f101f35c80240807703000414801a0d72b8004601a634001e0800ce3146fd08062080040980cffc801678c9600062065c9c0046080d117002010801a08006b90b5ec4800c080015b080018d12d0cd009a82b3f0000804564000060aa6e4009a1564800048080002908002cf0d1c71016408000c10f782880ea7bb74c01082a114401aa0804243009d9085100e6870003a0801d09023c4c80381aa23c0022080045508004ff00a30900020a9394000a1fa6d001380340200026080108701205c8004262554001e8936d000189f6a2000540810ca30002e88078104238002a5174640042100000b2d51908050080040f049610803a04a2d4002008009ef1f034c805e287e20000e1184b400105664fc013402965c0042269888004001b5280008023c08003008019ab001d0880ae,
  0x57675002760814a2900012c80625033c000ba08279470000c4818a080178d05b78881440fa170000808046df039620808e5fda2c00204d8e04003a080a3a9002cd080080800517389140801c0801327004638801408006850027a08054093458005a0800ce5006584815c0a0408f000014805e023c1000120802861002c9480b608186d1000100800a080b8270005f4811414256c039204d42000be080023310347c806258a1a0001208b3e4000a080025921d9c8810e08354af00012c800208023f308f1f8804e081de4b00008c808216519800443ee5200070021c0000c21520ec000606775000a2344b9c002a08013d52e7b58804c0800f591caac0802a044b44003208001610cb9d880d21c9ba4001213cf4000720dfd9c001c0801855037a1c8042080072712efa0800e496a0c00345e9704008a1850b8009e0800cb30059248424,
  0x9b66c040cbadfa4005a10000970a351880062c42c40068080cdf10006348034081b82f000ec4801e865c6800c80a7738005a0bcad40030081123f002084801e0224a80070080c51d002f58800c048cf000260802ec101807480360254080006080122900440c8030120b0c008221ddb8006e080125f0058dc80062ced6000766d1bd4001e08006a3020ad8826a080004f4dae04825a08013ed060d3081982a29c00162083f7b100007c805a01c6a8009408011a70373e0800c01ca2800060803c6b000fb4804808006a1016a7c802a0801583019998801402249000240e01c800940800059080041b0ac201019e05e11c002651ecf80018043808002e080094d15bd3c806208012b300adc88106080e74900335480180504fc002c08004ff08783c80189fc0bc00d80307e400360a552690000088046d250ac009c1ff35c020a,
  0x56d900038080bf5f00280080fc2eb9f80168080958100212880be159e94003c08001df0a938c807e0573a8001e494e44003e0bb99000540adeb3900000880061602ec0058dbd8fc00140800b89006ed480ba05a170002418d91800160c6dec010e0800dcd0a9e0080c6040344007203b67000f60801709276ec482a643ed0801260803f7d00f9e480200800dc700f09480880800683125cdc800e0a076000220829b630001d4801a038f3800120382f40066080172712f268800a12adc400a4021a9c0072080f503001d08801eabdc6c002a08a0f8500003880100847e7b000168803208158c3001f7c80722e010000065f67d40048080246b04c9cc81920801241005ec080f6080dccf0019dc80ca0f3e40001e08010030011f480243b8d7c004808001eb280f8c800e06bed000180801af30639a0802a1c1fec02dc,
  0x80120d016ef480040a5cb1300000c801a0803c5b016a8081120577bc004a080013707757880280288a8002408025cf0048f08074080015d0c7df8804e0c9d640028080559700186c80f608496d5000030800e73f42c00220802983000ab081400800bfb11ecf0810c08005ab00cfa8808c080011b023320814a13d864021625be20005a080015d080045501b615009a0808dd30099d880140807ef10076f08010081cc7b000510801a084b467000064801c02067c004810692c0008080066500b95480400865dcb0000fc801e0366a8001ac4aa14004c080c6a900081c804e0802a2508f64080120aca1c0174080125305645480de0c5a4801b8081d5750004b8828608003730673a4809608002510800655006f91003c3685f80014080059f002e90801201a72c00724cd708010c6a99b0006c081acdd0015a8801845f4f80074380d20005a01d19400e8080006d4f72d4808c0800443009e0c818a,
  0x836a0d00005880060800443023f2c801e080279b002c30800a0214ec00d20800c6143d1d8803801dde801180e95c800aa023e0c00460807b77008f28804a08050d5029ef480960800049066338810008011ef05daf880740679d0056e2a59f4001285245000203115f00018081b5c50001c0801269a07c00307ab714002208003d1003ac8806c08000610d2720803c0817e870002288044080326b011c608004080c5a10002b8804e080055d0800745003c25001408017ff000d6480d841ba9c00f40804f6700348c80120820c4b000078800e07e04c007e06c700000c080040908fe18803a0800257019e24806208005e7002770801610000672712e48140035854013608006f7095e988206080f31900679481c60885000230080232900ba20806c0373e800040800377048240803c02440800680803c0d006758801808009d900c868801c08011a511a210804e0806109002a3c801a02e9400042,
  0x393970013001fa700044056e280046032c1c00aa080048b003ae880dc11ba70017c080127d12603881a8082ed0500037880f60e94e400300f7cd4001a0802a55013b58801e6091940078080013d01213c80060d0bb0002a081410d000afc80b4080170f00cf74800a080010704fb60800c0801df5001ff8800e6e723c00160802eb10477c0802c0800ef92f7a78802e62ba4c000e0810601000130809008001c11b9230800a08055510145a48066080010dafacd0803eacf73c029a02cbc0032e2f29ec0278054bcc00180801a6b006c6480540800151017cbc800a0738780020080022d0132e8802e08000df4e654c804e03c510005c1ba6e800e883c5380060080d65d0003d88024057240001808001f700711080180ada60000606bb74000608015370eb008803208001672e6f0c803aceccd00006080095f1abf14800c047d9c007a,
  0x8006d30133b480280800c8300f3e4807e036df80014080041900a280801c0e8038000207f3dc002a861a70013ca58328045c1c2240001e26142c006808467ef000034801802e9e4006c083e0d100053c80660802c87070a20801c08001250182b8803208000b302a364803408059db0023f4821023c094003e080008b0682c0801c082f1550001688084c94b00000c080496903a69880a4033ee0009c14ad88001e181cac001802581c001e080160f170ec0809c43635800b8080130d01a9b8806805d60803b208033c100150c803e14b0b8005a089c24003a080006703924080600801247047580807e4b29f400500800107080020b03faad000c081abcf00057480c008000e30299ec80b208c0a09000018823a08234c100026480064281a80002234754000cbb014400c008006b9005f0c8046080181d00e1c0800e0800b4700816480189abdb40042,
  0x9784c0003624418c00040dc98c000206d628001c081c513000210800208007f78d9b2c809062d6ac00b208015170019688276081054300356483c008002332823e48084082bc09000084801a4bad20001c089ceed000018801a080e72f00031c8042563290001c022ed8003808016930019b8803604282c001e0804b31000fe0801e080132d012a7c801e02c1b8002408033a101b22080420278e4000a08027d10026e88018165d38004408051cb002ef0801005be90002c3edf68003048df28003c2b264000640819a890007f8812c08023dd00816080f85de05000701000007080003b6067b1469e2c4394003a083a9c900006080240c9e880002080976f000244801c08756dd000024801a0815bff000518801203496c007008020ab00c294810e0800bcf001d28801a082672b00017c800a08000b508005cf031b01001402c948004008002bd202338801a08140fb00337c8018,
  0x801ca5021b60800c02e2b80006d70e1c007e0805363002ec0800a081f2d70000e4803c0863d1900009c804e080007f124ba8806008001af14f0b88014081282d002050801e09e954000a0aa52001b042db00044a1731cc005008038c9000c8c8040080026b080060d00fe7d018877845c003ab6b2a800020801af30017bc800a01a250002608023c50040ac80960871843000148803c0801003084f4080240aa108004c0800a2106fd208008080035b0448d0801216df14002202d4f8003201f9c4000a0801b2500c0f08030085dd21000030802008002cf060cb080ae0cb1ac001603f408005c0992f3b000010820808002570c27008300080083f1d010081bc080268f0026b88096082cec0006128c700026092eafb00002c8040080059f02d024801a2d209000720820cd1000124804e081c5ad000230803608073030151f4803608017f3004298802e080136d00d2fc82760494100038,
  0x874acb0001748042080022308003fd00b209003608005bf05d93c8006065670003808031450084808030ae8d200028c467d0005010bd70000c121cb8000c080023b198800801c0806cc7014898802007aba8000a082899f00014480440805c890002bc80300b75ca10000048006080580f01058080ba155fcc005e0ff75000800801795018250834e080130700109c851a0800059085080802408001c18fe4b88084ca0fb0001e080022d080033503324d009c0489e4003e28f6400016579f9c000608000fb04fb488020080a8e500a7a8800421924000140801835086a68805e080006b140afc802c08003710ff1dc808a08009715fc9908018033dc000221dbfec0018080033d08003f101e00d0020080016f080029501361d004e0801d95008770802e20ff4c00023d2890000a0801f97122154806e08006a3a10c20809a1c4214009c06af2c00180800eb101cddc80422dd9800036048aa4001a,
  0x2f190002609f8ca100001480dc08003a100c06c800c0830eb30000548006019f98003e080018d080035500eaed001208038a7010d988004080024b0a07a0802030ca600058080f7cf0052b0806e0804fa900043480520804283015030801808005112e908080060527f400082310ec025608000890a1fb880a2d42fa402b8084237f000324808608084af00a1388106085ee310000e480420512e8003eb01cdc00300804c9900033481f608015d71319a0804e452f7c002c100006d10d2fc80040800137023b74800c328b9c00aa0803c29002198806680d364006c0fbc0c00360800f4346d698802e080a35100774c803e080090707bfb080840ac6bd50000088018059bb80060080035b0162f8802208003d708005d1003edd003808008a5cdab1c815415834c019e0d1ac0000e02a86c000c9066c4004c1d9b74002608025cf0cb578848024fba800a00868195000078806c0761d000d2,
  0x8006790272b88084081dcab000120805a0800985c80f3480200808ba30034fc80600426940012152e88004008024bb004938801a08017bf002f848096076d480016022f740002084ee050000688010034fc800862e669c011a072db8001c08003fd00ca2080baaf62cc0072086690700004884d004010801a2081ebe70001bc800c080ed8b00042c80120800ae51b1d588006087ef55000114806623c0d0002c0807e47000fe8800a1621bc003c08000fb01209c80147942dc003a08056170039f0800c24f7080026a6d1740058046794001e087f000080080044901b200803c6dc55800165ee714000e0f77c000120801a050009d480f608252cb000c70801608126590029f480725980e001040801b050722c8836a07131c001a13fff0001808086c300a720808211487c008408464e900003c80b60800b1b01767882880804513009e988034,
  0x25448001093ae7800aa02c8dc0016,
]

theorem S0 : RSFrame.seg 52065345000000 52065345997352 0x410441040110511154011514111410414451455411545114410441154415015555115514515454510445551455545555450515415111451515551555555555454555510455555551455555515554555555555555555554555555555515515555555555555454555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555515555554555555555554555555555555555555555515555555555555555515555555555555554555555515555555555555555555554555555555555555551554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065344991808 0x0 D0 7648 = true := by decide +kernel

theorem F : RSFrame.finOK 52065345000000 52065346000000 52065345997352 0x410441040110511154011514111410414451455411545114410441154415015555115514515454510445551455545555450515415111451515551555555555454555510455555551455555515554555555555555555554555555555515515555555555555454555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555515555554555555555554555555555555555555555515555555555555555515555555555555554555555515555555555555555555554555555555555555551554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065345 * 1000000 ≤ n → n < 52065346 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065345000000 52065344991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065345 <= b) (hhi : b < 52065346) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065345 52065346 RSData.cov b hb hlo hhi
