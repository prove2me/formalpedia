-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065273
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:47:31.419152+00:00
-- url     : https://prove2.me/submissions/ae0a3ceb-1d98-44a5-adaf-7ef1b98cccc6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065273. Every even n in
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
  0x387ed800221bb97c000e080217d017dc880063eec94001834baf40028047364000808000e5080010d09356d009408036d10036cc801408005770589dc80340807195000b048026080201b00164880361b30ec0046080051b02bf50803e7f910c00461227d8045c0800139070e908180285b70028e08002330800259020035003807dc9c00a608003a109ee08804a080285b01c274808a0801e0b00d270801209dba6b000014802a0234b8002801b168006c08000970791d0803208005a70e59ac8016080413f008dc08042043ac4001407bd4c00180803995001484805201ee4000680296900018080b4dd00074080060c7294008e0800175080040f031a89002008028c10011788012303f2c003c062944000c0802e19004eec801008010910cdca4802c9d8fbc000c32363c00300801b2510f7548012078b900028080020b0ae9c080028c7754008a08a519d0000289618,
  0x105c90010e080006d080016705046d0008080486d00512c801802fa04001e08028df001b9880401da318004808008ad92542880b60410a40160080457f00f324832a06b11800564eee7c01800824be7000d64809aad31d80014086129500004080b8080102b402f30809216287400a0055f74003e080b6570048d0801e08017a52112a4800c03c824000a5d7f680056080026902e00c8018080388f021074801608006ad009180801208b5fc0008080052700b8c48046081649b0021c0803e15c9dc002a0395b00012080163900365c802e1b14700014032798000432394000268f762c00123820d00052080021d03d98c8078080051504a4fc806e08013070033e084d2080745d00719481ee1644e0019c0206e80194080556700f880803c4118a8000609504430000148022080ba2b001e1880420800f29009dbc805408001a30800281019855003008022db04335c8002,
  0x67a8800b4132b40002a63240c01200e20d4008c8619940016039858001408037df02fa40805408003f104ec88802a08383d5000154804e0800f67218fa880ac080026528c170808c080006d08001a5057c890124084c96300015082640803e2f0010c880920f9d6c021c0801dc501c46c8126080031d030400804008028f70076808042080016700c7d4801808008f902604c805008032ed00515c8034184d7c000e08004fd02c438801821a29800be0800b930056dc80320805ca7005048822808077c50031d8802808001010160f8800c1c94a0002a43cc140012080141b18130880ce1515f4024a48388802600801df5003e98805a2096b4002e0aa4a8009808015cd012638806404c590006c08f76b7000018802c08001a5009f408052044184001eaa24a000ec08001c10de238808a1cee5c0040080bea900287480a80800425005334803e08322690006e8803a08010690a2c2480a2,
  0x804a87002c10814003a250000c040d4800120387d4003004506400820800a678fab7081a6080045d013f4c80c6080e5a3004aa8816c080109d168ae0801a08024f70f737c818a0dcab801100809f95001198804c3000003d7bc208008685df0002ed8aadc0090080112d025d1c803608422530000488006592efc000e1193c000ee0835a2300030c8012080006505ed40806e01ba2402a00844f17000154805208049ab04110080200800097017bc0c04c02dd9800320800b7b05233c801c08004eb014e5c8018d670c4003208849a700005880241cf3700070081dc1b000e10808a2b0224006602067000c6125c7c0584080043f171fec8076081631b001f508018c8c340006e05096c002e02c778002a10be04001e3a3f68003202141c000a01e000001e24c00c00081e85940052214e900110080017f1373f08064,
  0x4d64800781608c805aa095a9c0018059d54002408040a90033548086786b5000100859b430000f08030080021d26d3f08048056220000e08002bd7c5784801e0821f80028099858002c092f6b3000020803609a78c00300801613000a3c805e03052800c2080094f5e529c800a0801b47000c0080a405fb48002a06c6bc001208006f103c740804c336b58009c080010f126d5080c621150c0788066bfc00120801f5100ce308018368480008e7fde4400060813c93000258800e0dc1d40046080071f0aa9d0800603f2dc001e0800e7d0036d88084070f20002a10941c00620b31e800121311f40022080a0b70003608006674454003e0b207a1000008801e0812afd00045480120751e8003a08003a901c0ec802015ad9c00481ae324005208009c73db2708072bc6db4013a08014bd0261588184,
  0x82a1210001f884c208076df004494801a133de0003c0263a80016132c0c0026080039702953080520801655134a84800214d06800243e158000d8080c3650089508004120528002a443ff4001e0800a31005d488012048e4c007a08002410a316080be3f8694014c0800e4b001e74800c021c34003c080116f14f734801c8b0b24001408069f70140bc804e080306704b280802a9e09a401f008014e700c8c482e803969c000208000a7080035901e179007c080121f002e80806807b550000c1c4368001c0be860002008089d1000260816c02a16800064f9704003c05ad8c018608003972375e8801a0800515003fac8054b2934c0010080281f007b0c80aa08de96b000028801601ee64005a17c0b8001a080073724c3d4801e081e38f000f68802a08cb8df000014803a080038f00423080a408003d7005d68802a08000c11e61c4805804fadc0206,
  0x293b8025408008db3a8ef0801208010930c1d5c8024080011908005cf00edf5007208003c720de0080720801b470a0ff4807808a00ab000044802408041f90071cc8052080078da134c0800c1690f8004217d1ec00320804b0d00734080540823df50000988076080036db38a9480ea755ad8006808001b10096388024080127300c140807608003d7c7487480ec9d859c0034080006d08000ef04446d01b0080007105d75c852a0801393001120801e082b685000734801c08003a103ede4809e08000d33d8fb0803a080033729775c80a4115f84001e081a4e30001e8801202ee640028281e8c000e1502c800240800b9901f5e08108080023b0953b080580d6c20000612063c001413172c00ac0802327046bcc80aa0a1a400016476214001a01e7a000226e679c00080800c5f00fb2c803a08003731e5bc880388fe498011e080003b08004d504aed500140800d3f0165948012029660004c080312d0031f88078,
  0x98fc7c005a080004708000f189298100062387dc001e080004908001152758f9008a0b8644002a03ca500020080c18b004e50806479cb480024080009d074e80806808206510000b0812416a74800ba080ef9f00371480de080029508002a100a63900020805b25022d8c80420801e2f0dae3080480dd0600042080321502162c800408c73c005003d904004808006530550f4800a08eeb1d0000308024b537b800620818c2b000184806a0802203014d908054080036d0c079882ea01ae5400ea0a256000842971d8000a26514c003e1b2cc8000cc0ecb0000a13eb64000e0c2cc0000a410dcc00cc1f0f4400c00805cbf0002f4803808000d3080015d32100500720805c0b0009408060092900007c9e8e18008a080fe0300015c83120803923000ab080f05abdf0000246382c000c0800dd30012ec8076080010100f25880260800a1301198c8052080059f42d7b88180,
  0x4b2cac018608006fd5ab61080a4080059f006a4880040801c4b031b608080ad6f60003627bbfc002e3beea800b615da5c001608005a70031808012d554b400440804223026624800c0816a1500013c804808002815261cc80a03c6c3c00e00804f3f01d6fc80360805dc700724080640803bad0600a880b4080a987000ed080240805c39001de880140803f370012a086763521dc0006080045d00acc880060811cbd0008948092080037300444880122d863c00a6081411f00022880e608005e7045c9480d2080045500338880240800aedb7e710801610bdd400f608001a308002c500c049002c08150e30005208094080018d04fd58805408002dd076b908006080629f0096b4805008002ef08fd7c80700800c5f40f674802008001eb080022d00e0b5002801e54c009010cc7400426d25d0001a029d74001e08039bf0038e0802a359b9c001e1635b00088080392f0168c0806615471c01940cc82c01cc,
  0x8000f1354954802a80d2b8004e0718a4000c0800cbb02049c801a06cbf000460b32d40090269bec007e080021d00d5a88002080078d0075bc80160801cf90274088026034c4c0048029e7c0046c032700032208034001201f478005808000fb02f0b881d00800107019f48c01e364cf4003a081f16f0000788036882564005a080789500c7c8803008005ab0d8558814c083636b0003d082bc01a3b801ee097d3c004040229400b608000f10178f08022080399500188480360800db748cae080420737f4004a080009708002bd043d39008e080021d024bf4801a0d41e800040803e7705ed708014085d22900006880ba0bd86c000c0419540046c7fb30000c25d9b8007208472d30001bc8092079930003a080083f0a6794800825c54c005a2726f8001ca18c2000780464d000d8080121d01d7c082ea4275340298,
  0x8013490359b4800c054bcc0060874574003a2c6c10004808002e3077880803008952ff0000608006080152902f9c4802629bd4800280803fe90107b8808c0800c07067ba0801c08006ad0b1af8802003cf080154102b40021c0800025100788808c05ab300370080042d0087908152523f3c004808bdd4004e08000535990c080943c3618002a0802735003ad4800808097b1001ffc800c09296e9000014805e080240b04e8a08006238ee400020804c7f00a4f0803c0801763004fe88028080047f02e36880800822391000a78800a026dcc000e08001eb37bd4880b4080018508001c9041a11016c0800af10040c8808c080014b161080804c4b8bc8005609b23f5000014800a081b5bd000438804a8954fc00060808e510028288084080035918ef80801e080003b080016f3d19750088080089b007d4c8162af28100024080029501cff881648fbd20000608005ab0058fc84aa080cb99000d0080243c76e80046,
  0x8003a94352108048080049d007a40801e143634005604b778002808002ab01bd9883f20801f9d003efc825e08008cb114ae880f608011ab0182a4800c027d0c0006080006d080008304b80900160801051002db480320800a9700746880940801d890142e0805409f2e80006080085300f87c810e064ef000c8ce3bc000d8080014b0213d0804c080070909f3a880481139580084080064d02976080127a8344001414d7ac003c080030139741480a8074af4000c04a2c4000a08086c50031e0807e06236400060814a2b000b88806008269b10008e88018026ec8003602c304000e08008ad006da0801e080172705114c801c01d6dc008409336eb000024800c0800a67006c3c84e0bb07dc002032b7a40006080202d073a0080d2080534002808009c78f85cc83b608008534fd260801214593c000a080dc510012a880380956f8002808f1979000018800ea5e6440018,
  0x800095080017b049e91005008018ad004850809c081cf15000c98802a5b01e400485788dc00469ec628001e08047a5033c3c803208149d5002ee8801e0810f610000d4802e081199b000390801808001bb06132080026ee004001e0801db300086080120803d210019e48042082f5130000e8802a1350c40012082fc090002c080880803f0d0015f082a2080121f07cdd481ba019c0803a408008a51e187080fa0830cad00015c800c080019100fbc4800e0800455012e38802a080009508001c1141c3500be0800061580f98800e5a40fc0076080249b03ddd080483c56a000260802f270005cc802a080007102fb008036bb8b840046080963d0014b8805a0800b3f0235a4809c8a08340024080f1fd0025bc80aa0800337004d80801c08010a5000eb8805c2797f0031e080b49d0023a4802e080035b58f9c88054093690001a267ff4001008013452e089c80020781d8000c084d6e70000e0804c0811cb90007f88018069d080024,
  0x27788000608018eb00376c802e85d010000e0802e6f000f74804c69699c004a0803a51000f38805e08040db02f1e480d40801b3b1a3b6c8150081294700024480c008002ef009f5c80100801ebb008f04817c08019a909c2bc805e080024b0225f081980819cc900168080c601d73c0014ae8834005a0a0eb8b000008800c08035810046008066080069d08194c80a004557c000808000c701250c80f40800a13006ffc800678ef10003c049908006609f582d00000c8048082f3a70005ac802416830c0086316858008a080040f0b5304c01c02583c01a40800c731009148266376688008208007099e6b44801208000c501a4c0800808007790147d080120861ac00cc0bae0c000a1cb96000d20800191008d9c800808084f10019b4802a1a0288000c0f7040000408010fd009978801a096a7c500001c82800800175072da481c204488000720800f170bcb14810e162a800018,
  0x801b65021744808008002d700547480400b9fac0036500a60000606962400869f02980082112014002c0800db73528f4801c080003505ca6c805c0800335004bd4800a075d38000608021b30679ec801e0802eb1021f6080601a1a20001e08000650800209233bd50036222df8012c1309e000e0056ba0006c3132880070041aa8030c08004810224108168080006d08000d306600100921d8aa400408e87ec005c0802ec300820c800a08001af01c290800e080008b095fa4801808002f9046124803c5b7d340024081a0ad0001ac801e05d66800240800dff119c00811e2475fc035608032b3004f7880ea075b6c00280806d0f0009848048a983b4006c1300440006080063d005580801a082557900035c801e08004271cd590800a08010033e7dbc81101f8c8c00ee06db00003e080a349000254802e0803ba501d0e8809cc9a710004e01c0bc024e,
  0x8000f103d47080060801f970250a48018080158f00aaac808c08007cd003b848016c03870004a0809f8f00778c80e2807bb8002c0800e87007900803a09c03c00e608004b1181040812c1544c8002a01eb44009c0801ab100125c8040080062f01e354804203d068001828d9b800360ad07c034e0821bd500036081c8068b50005ad75adc00260801a8900187080f401e40800440442a0001801ded0018008001cd10579080160800df30052bc805a47d330002c038b28001290889c00060809725000178802e080555101751480060916e0006203feb4000c331cc40030080a70f00356c8004434ae4001e08020b9019f20807e0800e270073748048aebab400bc0801613003cd480700f9dbc02a808006419708c483660b5ae0015604e6f400168801e800320342a4002e01ccc8004409bb00009a,
  0x8003cb0099e4809079e024002a471738005a0800bcf02b41c800e0800dfd0e31c8801c08069d300e580804e080010f018c54800e0801741003748804008d411f000018809c0801c19003870801a88d9d403d8080010d01c2a4823a48f7e8037e13fe1c004208018d10e5f78800a080002543ad248054080028301c7f4802a659b68002a04ccbc002a08017e1002e80806008013910189c080022707b4001c0804e8b0067d480200c4d84001c08099fb0015cc801241a468002c0803167009910802a0804a8f0008e480300ce68c000a08004d50050b8800c080560f019dd0804a08042850016c480727f5808003408021fb025a708090080049dbbee108002192a94001c1e4ecc0006104b38003c082646d0007b08024274ea8004e35ca54012c0e240404bc5bd5ec01920808d850011b88278083833b00005880367352d4002a080027708002f500a989000c080e76b0003d08010,
  0x80002b08000494bac81006c3e9cb800200800e9b0154288004087c6000420855a7b0001a4803c038d24004e0800a93008568802c543410002e60e52c000208010a309ba5081742591c8003c080016701903082aa083c4d9000054800e7525c0005ec50694002608037a304deb880161164fc00664f80c0007808186a30001b081c89bfdc00248080013904a3f080100803aa90011d0802a0803085070f2c806c080064901988480200800a7b9242ec800c477ae40060080667301d27c80f4080139f068b2c80500800305009fa480285d5f940014081077700184480220800989005d18806608004eb003ad4801e20e680006eaae2040078080769f01471c853a080871700094081da33d304015c080028159176c8018c7d7f4000a08001513d1970801208002a1020a2480080800bcb058ad480360800335007f108010dbcf90002c051268001210000974440a4807008087cb00180c803c,
  0x1140ac0006080b7050032a88078080026505c618809a08000b302e1f481a008917ff00003483e843cfbc00e40c09b4015608044c9002f70809c08000d308001f705101900440292f0002abf0c840048b1e14c001219c738018408002330333008002b2affc00180800cb9010e5c800404ed74000c08000bf08002b301a8ed0002080169f00cce8802806a998001e08003e500edb480a20803119003588804a081541f0005248042019cc0004008000a708002230894c1001a01d44c014a154508004227eaac00a2102dd0001208148630000dc8030070f3c0042139da803c4080566b000c60820008000c1128c2081020800f5b010304819038634c001408002a501f834805e0800209007ea8801208002950198fc80544bd3bc008a08021970009188012080028d08e31480146d4e1c003602278000400800f430039008018682f500042056ae400540975bcd0000248012,
  0x10fce0000604c494001409d0fc0234044924007e31c35800420800e750039d481f008010250218f4815e080035f02aaa8800c2d3370002e0d1ae4006e08005111885b880160800b6500e8448008082b6930002a4803661129000520800d8165c0dc806c0800cb507992c809e08005277332c880341f8870003013b0f0003608cc28900005480ae08001b7040e78810801d32804bc2b95600008954850002a0895eaf00007c80a80f1d6c004c4dd0fc005c0dda2c00960800251006c70801e0800e0900eb64803601bad800280cd9c8009c08015cd0198c080801d92c000420882dc002e080dfa3001c208032ab69a4003a08011ef0d9ea880200803c430528c88078873e08006408000df73965080f8080089f0058a08004084c48003ec9bb540040080023b00d1ac800cc0b91c0002080062f2f7b8080340800dd3006288804a,
  0x80294700d428805608041b7014254802e0820d590013208014080102502b238802e024cfc006808008e1045f1480240806b89004c04801805002c059408a7d250000348336090b800006ca76b4005a09d940000a1d23ec0084cc0cb400120800125a6e7808072080563f000aa48006d7f730003e080ab050001b4805808005771cc80c80360800dab008118801445865000b808000ef03762080182abb5000244b56e800140d6dc00052830d240020080139f2b59a480100808357000894806e0f892000520800b6f029c3480d244b30800961c90bc01345d5554012685a068008e0800bf501a844819a028d0800d0cfcbb8003c506610000c0802629006918802671faf400122899480036083c6e900014c800a08001c94c225880aa0525dc047e037c980012069e9400260803e090020f8801608122530001ec801e,
  0x24d50012808007bb1c7d808028080195100b910805a080092b1ae20c85ac144aec003208002cf0076c08030833c60000c080050b039e68805e048804003021ee5c000c02b89c0044a6997c000608000b51b7280803404d50800bc089726d00002080ded29754001808bc4d900001c80120803277002c508030080061111b7508012b0f31400183fc214002e08005950da880809008018b90d63e0823c0801e130033e880366a495400a60f7e3000081173e0004c3bf4780002080023b8c882c801808000c7096cf4804c0e3b5c01260801d39000db080080ca7e006c008c0ff10000a08070080085100b100803246e6c4003449775400240801e8f02b5fc8044082a185000194804c0800ceb02229c8006174e400020080810500ea80802e04b1d4003e082a677000668805a214e04002808010210e00c4805a08010fd00fc30802a0819be9001044805a,
  0x8019ab00aa948024080077909b97c80aa0801d09004300859803a2f0002008064ab0012b0801002cd900014080a0750066688016080763d000bf4806e080035903b240805e811734001808b66bf00009c80180e3bbc003c44e5fc00600800f250069fc802009de747000014802237a26800262e4c9c0030123374001e40538000360802735003e5c80465e9f680060060f18005008000674d5468812c8d17b00172080007108000b3057595030e083bc2d0006b082e208069b3002a9480780806a8701b9f48058098d6cd00000c8014415eac00728f2ca000100802e5b009b40800c045c18001851928800300805347000d0880320eaa84001208064750003708016088ef4f000084800616831800b40800db7005850811c08002bd007c5880061d9d640004080c3490024e4800c08003e508003f5004dc5000608021d702c10080080809aff0004d0802e2cf55c008008074890002548262,
  0x802f4d001770803e080025908006df00c9c500a2080058f07e7f083240b69ac9000008800c0803a1500221080280800281070620804a0290440028080024b00999c806008005c910bef480140811ba500268480220800029080012513af71001e08006d30040a4806008b171b0000b48014023884001e579590009a360d74000609f330006208021af000b24801003243c00060802abb045240801403b99801200b207c700000881302b00380060ac921800061a7e7c00ec03ce9c0064080184d00c60c814008000df1d9e1c80de039f5003f00810f7b0023f080780807ce50002808082080042d0d0aac801e080064d0111c080780803d3300b6d080081a05c00052080326f005ab480180935f4002c080c8e300086c803c1cf40c00060826fb7000d108058080092344eaa0801a5c3f84002208030ef00529880deb3df84008c15dea4019001c89c000e08006cd45ac28804c083a1d50006c08012,
  0x8024d9001ca4805411aaec000c71ffac0026080092f006740800c08cc6bb0000288036120a64006c02818c001c080069d0d166480360fa7400008b0d7d0002802c9a0000801eeb0002a01e7ac0042039538000a02550c0048080085d004074804420ebd400721b59c8012c08455e10000d08238032fa001b8080049300fd7080a808007cf0d88e084380a3510000c080001f080010149595900760818b150016ec803e080326b03f25080040800a7f141f48804e080a5850002f480600818a8700009c801a08027530021b8801e081140b0026748022053e3800182073780012080063d036bdc802a08002dd08e470802a4477d4001408c0a2500002c80120801145006890803498e998005408034d3078a8080720803c35002754803e0809d970095e0808808016d32ba7f08332b53154010008023b100e994803018de0c004e13155000e008024cb0d13f08010,
  0x8005bf002fa88028080074b00b1a88018be789800ec0687e0001621f60c000c07bc2400e078e9ec005e0800761009660808408042910003a88008081b347000598803455b1e001f23c6a5c051008001cf037fa481c808072ef0007a4810208160330001c8800608004cd080094300350500140801c990008748016080087102d8e8803e051df4001c36789c008607cbf80012080011916cf34800c0802867002b54802408fa8cd00001480300803c89039b248004080048b287e5c804e0801337004ce0805008011fb098bc0802208003f105121c801a080138720e65880640924000080080079d00850080360800b9919faec80300829b4b00026c807202173000240833e6b0007a880d008019151984c88086344ddc053e6ca4a0032608153fd00058c802808125b90024cc803c08082df01674c802caf684400580800c730b2e8480240800493015444802a01a0b8006258fc4c00060a9ec630000088046,
  0xa048680006080008b02ef74800e02983000420800a930491fc802229794800205238e8005e085bde30001bc8036080161501ef60800c08007272b8c48800c0242d00014b28e6800de5c178400f45debec04740239dc0246a1b8f0005a080f63700012c80261c6db0010e085c3570000448016026ef80054080048b6f3f00802608032b70008b48034080ada5009f6c8008080135d1dc264803c08001010f5c5c80820800c0ba03440802608005b301999c800408001f709498c803205556800642a6e4000ce096514003c0a6b1c00720ab868001e3f079c0006991600000a030a5c001401bbd4002a080006b08000c503a911002408024dd007cb88070231a68009e0eef4c05c4041ecc003605f7880060080b5e70009c88040029a7800240800a810028b08026082ed9f0000a480a0098f7cf00000c80200800eb10084c48006,
  0x837b670001e8803003c3f8003c0802479003b3080060dadec005a080b9a10004908036080033701be44801204bc80001809025000581aade0002a08001b784c6fc80600804a030021fc803208013d50165088036081152700019480c608022f700251082140800101080023302be49010e27a62c0384064bfc00a40802ae3071d64801854583400760807a7d0016808014080183701038880040d1c10007e0800a1300468c8002250ab000c6080041900535c80400800c8996168c802c080022d0139948046081d5a90002a080de0805dd3022164804433900400240803a510004ac800a0800259006e40806202c8cc004c08147b300147c803c081246d0004a4803e021110004649965c029639a13805ee080064700274c807236a4d8000a081405700051c80560228080078116a98003494bea0007e0810567000bc480544fa34c001e0801b4f000900801e0a0f39f00000c8006,
  0x7e372c001e08006230089d0806832a220009a08221b7000084800e0e8db0005a08002f53e6fec802e5a39c0001a0801349000fa48004080443b007e3c80de0800119017e08802a0801db300555c8002080444b003eb080b808178d500018080cc025b1806b0037c1800300800ffd003fc8808e09856b100000c80080822c7500007480240802669044dbc802812b19c001a0826081001010804029cb50004204f1940038080080501e2e4802a080358f002f7880480801345003338803a080083f002484803801f7440042080098f001ff080040800cb50021a8801e49d58c004a349af8001c0800209274020800e08091990001e4806a0811041000c30800208006b9004fdc807e080014b08001df0117710004b43c18001e5c98a4042040d30400180808c8f00a50c82220800425038e3881e208007f7016d3c808209ef700002a9fd8c001008002cf32def4810e0804243015030814408edcb90000188020,
  0x80009d08000fb346ea900260d66cc001608005e703f2a0802a0800acf110874802a08002830405a8808cc2c42001a203d8cc003e080092b0b5ee080369cdf04000a02baa0001e0800d4f0097ec80a40a291c003409b96cd00000c80260809539003748800a08005ad002b448002060c50000a1334ac00cca12c7401500800a8b73460480260800a7b003ad880428ddc3c004808002a1080064100565500e409e554000c08000b339bd7c807c08019a907a994811c083933500022c8064089815f0000cc805408017410a5c9c8006080038b1d4f188006081473d000714810e26199002301a9f9001020810181004a5c802408001e709abbc80be0800925023b9880069f3924004a422ff800221fa394008a08002770bb710803c0800c830dc84880b4080080f032190803208059f302b1748228026dbc003a08003b900a39880c20812f8f00013c8108080622100040c807c23772c00561dd6500052,
  0xfce8400845c9bac00880297fc000c08001a304236c8080049804003c02461c00182b7f9c00040800d2b06c5dc80488afa5c0014080afa300058c800a08018fd0031388036063654006ea5cec001e008050c9001c00801213fe9401a406554c044e08001610f358880e00801efd00d708809a0ee524003c06bab4002608000ef2a6ac08046080014b0e76e4804a08004cd003c20809a08018131edd64801802876400261ef910004e088cdc00100809cbb0009fc804e080db91000f1880060813c870007a4802a0801085331ff880081932b8003408000650684c080300806bff000c608054092d79b000018800808002ab0429c8800a62a00c00320217f000040808483008028801a695b04008e06fd0800500800d3d01ba18800a08027a70087fc80200836c670000c480100805abb00029480200800ed50fb654804e08012b904d738803c08432bb000050858c,
  0x8001c900a428808c312500004c01cba801d42145c0001422a0c8002435573000180800985001ca08084863318003002fb7800944735b0000819b9800016080ec1b0053ac808451d0140206080314b0035c080c0084e8d700004080520222fc01764843d000060801c8d013d2c80e4aea94c01ba08001eb080020900f769008009f96800340812eb1001080801a08034c9004ccc8046080091d09ccc080080800265080028d007a910040a519b00066080137b05a8c4801803e4e400540a3468f00000c802a0806c19000558804a0815f5300059c800a0fca50001408000891c128880460ab27c00840807cdb001734800e2bbde800640801b550a79108006080011b080017b07e8c5003e08005db00285883ac6dde50002a03f48c00600319d401ec071724006e08128cb0010e880a008a46e900001880260a80d40064080036d166fd4800e0800e1703b9f88012,
  0x196c40012083e479000080801008003a108e6e08050b2b1400016950de4000e080b1190084b88046080591b00c69c8024080358f00300c801e080398b0029b880081ea1f8008e06fb9400e0d9828c02880255dc01c0029f7c004e080089f12aad0800e0805db9009afc80340809faf00b4fc806208002f500c95880460807e0101545c83bc0800b47002cbc8162080006502dac080300802a0000a08001b105a5dc80140800a990a5a648004080098f1fd8d4803c08004cd0054cc80240800a6f00189c800c0be0ec002a08c8e07000090803808002ef077600809008011810323e08348080800f000bb080363cb224002208041cb007fe080060242f4000c080083300477c807232b878007e08004c701442481b828ad34008a0800557691f28804608530a10001d48018080b4b5003b94802408018d7004d4c807e2eb2580036080013900b55c801e33fb1000f2089a6a3000064801e027b50001c,
  0x8018d7000f508054080013708003b9012a2903a85614b8021a36ec3400320abf20004008069e3006960803258ee14000c080082700677c806a04fa1000a85d2f4000ae08000ad0782c480060320580108348d0800120804bf7001194803c0804e5f000a14800e080092f0039b080220800737002cdc808610d44000961d281c01067445b8001eae9744000e080a6b5000f7080060803b2d0007248018d92fd4002a08440d50000a08054077698005e3a932c00e019c8d4002a08137f5000638803c067f1000c40801d990fb928808608001d301afec806c0801a030013b4831608001751538e880e4647a30003c080016108004bd0152e900140699b0002a026a74001c0807a5900d0d4802cd4f63c056a080271907e6f8801c0315c00018025fb0000c0801b9d0023b8800859e2e8002e0806b05000da4802c080227f00f934802802b0440020,
  0x62f8d4006c08030790036fc82961f9df802ce080001d08005c909ae9d006e079dc0006c0801b410d4ff8800c0de8b0001c0d0ea800022faf2c005a080156b0030a080600267e0003c049a08000a0d43940048266f4c0048b1acd4002408004a9157284803e0589d000ee08012470084548060459f24001a0519a0007202e864004003222c002a087fca3000168800208154430001dc801c08032b7001f2c812298edd805ee081c35b000374807c080069d21e15480ce080c6590032688154274710001e084d5690002ac804808002e7161fac800c1a9cf4000208108eb0039b880720ce8dc002202d9000030080024108232080540803dab0217088024ba65d0003e0830ec0094080289f00173480301d733c0018c4bf84000c08006a36329948044080008b05270c805a080020943f8f8806c0800907003610808e01c47c0062,
  0x80026b015540800274a2b40010080b8f7003e348006080031308003e501143100240800359011508804e03381c01282a9274002230ed18001420fbf000ac56524800ea083e653000504856c08003372db50c800a0c9918004213e4a4003208036ad02bab0807e09fe2c00640818fd7000144803204cd18013e091aa400c486c4fc0018080017b024b7c804e0831d0f00016880020809caf000374802a16a6e0000424ad28005408022e108f5b080c8060b600150081196b001e40827a0821c530011ac800208039bf033548807614a204005c21447400641802c400180801f4b00138c8006371b20003c3020e800bc09f83d3000010808a0800a7501c3f480580c360c0056080049d002fc081322d1d740202066b5800060803c89005c94802018541c0028080013782890c802628ded00012080201d0701ec8028080585b010fbc8060,
  0x80c88d0053d0801a04ab940010080071303e54480500800a9f00305c801e01c2a000460801d2300d6ec800e0801a230060e8804c08005d10ae7e080180800827022ad0804a08000710abfbc805209bb6800140814fab00037081fc0801bd90e42b8801e0b41740528a5f66c009208091db00a628802e9c75fc000e0800d3d3ff41080286abba0004a080018d00ad1480182ed674001254b34800c612a414005a4f7ae8004c0e8f20004e3dbb64003208014b70b94a0800a081e185000aa4801a0807aa5004ef8804217a31c002ed5e23800366a24a4004a0ac38801540802fab000d50806608001b102f3dc82eeb2c1b802de1b1454018c087075300008c801c0809c350006e4801a0805afd00ff0880280801db301ae688024088b6450000f08044080cfc50062688024080d28b0002c08030080021d032ae08082080271902dbdc80140cd2a4003008000ef0146cc800a,
  0x8003b9004ec0802a0816f130010148006080049d0600608020188da000762584d400183f1a64008408004d5007854801e22a040000e639d2400be05617800ae0801aad000d8c803c0801c4506432c82c60b78c805d00800a7f00f93881020801a69000c7c80660800977135f38801608923950000fc803c08221db00042c80500801369034234800c02113c0010080001f0c5634801827eae400120800f07015dc88002080122902005c802e037de80018095adf5000018802c35dbe0000c080289700e308801c07047000181832a0003c08000a30800151024679006608026350011f48006080187f0fb310802a5c47a4001e080025f0207c0803cbaabd8002a0d704c0062083e30019c65590801ac04942005dc0da018006a0800a31054b7c806017be24001208892a5000030807a08069b5017524804608000ad0280b0806e080663b000404801c080040900426c8006,
  0x80011b075c9c80b6080319100b990800a0804e7900062480b07b4f7c002e4b5520001a080037747bf6c80125184c801c69ad31c03001186a40020080045d00648480840cb4af3000004805a597ac002520804cf1002eac82b60d7bb000080808747000aa0800a080028104b4ec806c0809f61004134801408247f900007c8016034620000c01bac8002008000d30168b88042080017502c4ac80160818a7500064880320801e95008b1c8016080227502fa488026052d740016024330003002a750001208143fb0023648014080392301c4e48016c5f298003c08000610426008014055e5800c608001d303113c846c0806e89002c048060343a1c004808008ef00be148062080606b00eaa0800a02919c01a6038e000054a83448026a6dbfa401140523cc002808017b9000c0c80060831aa5000600802c08b24fb0000b880062d4304001e0b67200010,
  0x83d5170000648018080a1b70002748120877f5403189d9c940196080048100a7d08050080023b081bf080220800833160fa48018080485900090c8090081212b00167480780800cbb0d6e6c8042080e66f0001c881640f5080009c09052b7000028800a02ea7c008a134fa000480b0c7000540802813000dc88044081685b000e208046186894002407002c007a3fffe8000c08049e7000380804c93f7c80020098811900002880dcae33f00066080038f080062b007cbd00480259bc000803c5bc012a30f750013a0800409003b8c81cccfcc9c0102080011b01242080b457da88006e1203ec002e080019906a980812608188ab00015c80320891e6d000070800a0a1671900000c80d408005fb0171a4800634b68800520801345010df4804408002e32655ac802210327800320377cc00c6080b46b00603880e2038afc0048028dac0014152d7c0028,
  0x8025d9000c48802a02aaa4006ccb82b400020804bd9001318803a3371ac00060801ec5000be88074080048b0651e08018081a02d0000b0802e045e940006036ee80086081dc1b00127c808808241510000b480026a4f48004c024930003e17067400043e208c01ee5eac50005408018c7025a7880a20806da50010e486ea0737f0001001e4b000360802467010a4c80241cbf240008ab148c00220802f09000d688008091b0d50000288018102ad800400800c77008088802c080035f2dfe308010080793f0077708114162fa80072080071330111c802008012df02353c809a0808dad000db08018082865700006080cc046db8000608002ab3c5b8c8014080904f00335c801608013930253c880300807ed3007cc880240d4ac0002408004ff025a58802a11e5e40024062754000c02531400aa65ea50001c0801da70c7c98802a8ebda40014,
  0x2c44c00010080010d115e60803c09324c1000018803008014d5166128800808efa800160800599003f6c8026080004308000c731ccc1003c08422c30000c88034038ee0006c08042b501d808800e021e3c004c0800eed026994810808003b300c7d4812631822804be1322bc001608696fd0001b0801e03c624001a0801273137ea08028080043f0800449009e7100260800e954549cc802a733b100064080006b426eb881921ed47c00060ad448000e08001b100b17c80121a5ce8003c1f43c0001ed5d1e4001e3ddc68003c0804bb3009f10802a0800f290010ac801608000a308001a30814b100ec0801b311e48f880782cd1e8000a080049dc154bc801e080010715a6f8800e080007f08000bf20488d001204fdd800c008028ed002678801c0882c7f0000c081040749d802bc08011a70027c0832008013910dc900804808004ff05db508148080c133007320805002efc0002a080de5b001aec8028080033544d8948012,
  0x8021e5062c08804ccddc7000da43807c00282a881400a246b1380014086746b000040803012f9a000104f3ec000ae1f45a4000c081ecaf00048c80260801c13001480808a028d5c001c2a183c00b0080594500592c80d20811a5f000110849c7b7d58001a080026b00c8b4801e08012971907a8800c080015108001bb0414510012081d789000e74800c085cbbd00014c808205de100134089a580054080c600130080382105fac080d2052194001e080a24d00072080780802e33001bf0813808047fb0007808096cd268400304d7bac000c0326f4003208002a509f2688018080665b004f28806c08002dd0193f08034080040f00ea78848208089db008a2c813059b1dc00060800269051228805c0245e0001e1854ac00184549f400280800dc9004a6481ee05d80800d81109c80018080793900425882040800805076120805801a8500038,
  0x800af10042cc801e4fa9e8000e12821c004601fd700018d9c2600038080335b000fb0804e0808e51004304801c08005d13e28e480320803e2302bb38800a04185c000e080017b40875880647cc5c0000e0817d730001e4802808004ff0313d4804a080008906c7c08094080306703f22880720800ac146047c803c0800dc706f9e480a40805aa3004ea4800c7ca81c005401b55c00300bbfac011e084a67b0001388024283710004e080007f022944839008050d5001d3482300849a7100016c808241c3d000140800bc305dc088088a638a8003008025f9001368804a702dac004e08000d308001b70f3189001eaf59c40058355be401b208015cd26f668804e07a13400220800599003ca88074080037743cb50803608012c10022fc80220800ed52dd1a0812c02e9f8003c08018350ad4f0800c0f61f800081a555800060800779066af4806c0ad924001e0801183001fa88060,
  0x9324db00001081200807c07000370801c233b98000e0feda4002808108f50002dc805c08044bd000d6c809008186d10000c481240f5424005a080178d04d418808c0800a9907e680800c0800cbb02658880240339e00016075abc002c0808b13001f3c801c08004d541865c80320800095080051503e201006404522800506ca6a8016008002c508003a901ea390074025fd000700800b6f3bded0801a048d1c002e07ba8007708e762000280816145002f1080140805077024b788018042788001c08016db0012c0802a080015d011f0480f20800593003c388022094682d00000c800c080011b09dcec802aa8a608000c1cd1c0003808099170048d0801e148b4c0030c0400c002a08016ed0b9d20806c042ff80042080174105c8ac80726654a001320806e4500253c80587252d4009c98fdcc002c13c03406e208601f100010881be1094ec000c0800a6f002bdc8058,
  0x805ca700064080a8080002b5dc2f0805e08e1835000024808a080004760a4a08054082d73300049881b806c968004008004b11ecb888122081ab5500029c80822133c0002ccaba28000a080098f2a3a2c802008033b900281c809010832c000cb7b86c0022033a9800620800061041a7480121000011211c9080520455ac042e0821c850001d080e81f4ee0013408e82f5000058805854db48000e0804faf00b80c8004080056512858c8032080022d0e78c0803c08022670010488006082734300005c816c29442c01c4080030100931c800a080116f0032288002083ec8900005c801608008e10484c8807e0800013862554813408026830ff55480340800905d6707c812602b380003808002a1007210800a15ff5400800801f01008324801e08015490016408024080038b00585880047566f0001808002590800517015e410038091070005a045694009c0c014c0076160e48033c080028d3f7c808098,
  0x8334fd00037c800408023ef00e58c801a265ad80034080033b02139080540800061074da8801402af4000300802fcf0009e0802a1dc624002e02175000443d46c8002e0a2a86f00000c80260801105004d00808e0a300f900000c8060080156705abf4802a2436300056080194913d44c80162b9ff8001e08000d308000df90edcd005a087bc07000168803008018b30050888014080071f37b98080961374c4001e0818b350002d8826e0920f5b00003c80900801669037af4862608023bf0729d0800c01b6980052080119b00239480020801e490012d0802208002efae942c80060800af106ffc0801a0800653007b5c8058080079d005ae4800208007d306a2e88028080008b1fb918802610f174001e0800151080016f027401006a080158f04f2fc8006080135d1ba9e0802a0801b91128ab48008028654003608e82550000108042085dc310002bc818608196550001408180080201b01a7408028081f7b7000270819e08009ef002a2480488e59cc0032,
  0x27ece0000a79218c007a08021b5004568802201fac40072080110b270ff0813808011fb096c00817a6acddc001a09c2d2b000008811475e75000120802e57015f74802e6ffd500038080033b0a7840801c0e3718008a0806c0500981c808c1a76ec0078ad302c0076080065508b9808180080327b00a680829a0802c87002ed4800626acc0002608005030f84dc80300800b1b20d1cc8004041184009e0a4649100001080a20827b45000284810e0717100334bc5e78002c082670004c080181307ecd88018054cd8004a4cc424006a7c1d00000209fb9bf000014800c080061770a11c803a08014cb179a3080500802c770025d08028080799300078080080802f51000970808408251ff000a788070417b2800303333a8003608018a70055a4804208002a10126d88264080004903993080b60ee2a405e019593c0002080048100a640805410fd680072,
  0x757c4003c08001e7422084800c0800a57006a94800c08016eb00298c800a080403f02133080140863973000128802e08002390100a48036080010107524080800800761b4d9c080d005cb20003c0800883032898815e4ca19400cc18835400060801dd7005578801e0800e5934849c803c28481c00e408651c01ec0800a2121dc34807c082f4e30000fc80f893320c031201fe8800042dafe0004808156070009f0805455ed98001408064670004008006082d0e9000b2480642915ac001808001a315f90c80180802597036bac805a0813a8f002208805c080037101192080b20803dab00a7348102080a03f0057a88020082c26f000bc881920804b65031094811262ba70003e080010f080071f01983500540b78e4002208002b30b85a88002080046903bdbc8012181520000a08aa5570000cc810a033de800280802795025c08815864f1c802080a13b800baa3e6cc01340492bc0096,
  0x812fa30001b480a03325140002082225f00113080b8019ec0001407f2e800300b11fc9000008802419cb1000dc22c908005c02008003d6080049d080b14839e0800edb001a788004078f90000608001b7616704808c080156b0e0324802408034a50089cc803a080061703c7b08008532d20002a082fa7d0005cc804c0800a4908fb44805aaa9700000c0804be9008868801e19e4d4000e8362d000ae08091330017a4801008005998ef10480c2657770006003bb3000360a672c000c04fb1400040836c4700033c803c0cc14400124ac2f8003008012af003f488018597eb80008275c7803a80a71b1900000883accd3ce0016208be5bb000084801e037da0004808027b30cb5b0804208006cd06b2ec8032928808005e080059500db8480a40805e2100550480040804e1d000e1c802001a62400465de1f0006e3510ac0024,
  0x9bdffc013410d194062203dc68003c060ed000b6256f34000a064f50005c0800b1100ae5880100800d870603a8801a08005a76b18ec800abb7bb0006808004490dd48080180800e17009770801608048ef02ce7480140800593018d64809c0800c110d4b34807208b7835000020807818aa5000640801ac9017f88800843a938005a080bc83005dc4801c0800f4d002634801eaaa690034804f92003f6080010d022e6c819e01bee80020036538003a06fc54001a06b230006009eb10005408010fd0011c8805403604000281f2030001e080665b000414804208000bf075db08056c6972400360809ded000d18802408483a70000508004081315d0006a88006080082703c56480b6083b7110000b0801001eb1000320bbad4002a197a580004156570001a021304000c081034f00554c805a0cfb30006c0801b9d002f088012,
  0x80ae8b0004ac8210031174013608010690601508048080080f49a3a08024080023b245658801483b49001c011415000a2751b24002c0800f31023c3c802408017e12654bc801e15c6100036088fbc100004c806ab786d0004e0eec2c001402c8f400be12dbf000ae02940c003208008412b5d10801c0801c55001ab8803033991801222ba37401d8080322900d674806c0800337092a9c8092080067f2905a880a834a3f8062e0821eb900009c8032080060d1c094880420800bb700562c801e43d1b8000c278420000a0800b2911ebcc80080f97f4001c0801021100dac800c08127fd000294800e08005ab1f0cd0805e0800c07016014800c082b9b500021c800c081d6bf0005ac80240805b0f0012cc80020801025004c18801608072cb00579c806c08665750000b4801e0800025068bc8808408012d10966f0801a0f4b1c007e080517101352080d002958000e6081045300470c80d0,
  0x36733c000a08003a116ed80802a963dd401f4080462700ab44805a081808b001850812001c4b001d204353c009216aab8016c0b337000060be7c40006afdc2800329ffc2c00120800bcb0f2470807c2c98c8001e1509e4004e08006a10021c080840384a800128d1e54003e024368001e080c9cb000524802e0800f6b075000813201ad0c01580855b05000034811e0800199008af0808009e5eeb000010800c0c3278006a080042d1b95f480200800737001ef481ae0800dd5006be8803e08026b302381c83e208011a1002c28801e02daa4005008007cd0f803c8066080011b1bbd40800a87db9c004a0a93280030081a5c30002188024290e30001608001c90659648032083fdd9000320801602355c0030080328d0012fc80680801c990e872c803a08026f50f16b0816e0d9dc4006e269ed8009a02b404008a083608f0004b0822a,
  0x8002a100fcfc8014047f840060a933340018080017f00e0548052080020b03ee8080120801b2f03fa14806c02207400202f752c0028080202d05e85480020814db500011080fa082c0f900005480600804fd902c394801e08002dd006900800c3e0958000c06e0700054080017f00f64880021cd144000408029e9000aa4800808012b32790f4800a036c4800c02cd8b8009e08057c502ab6c806008039010112e4815a080010708001190a2f490030080224f01906880607314d80048125958015808077ef0002d88184173fa0001e0802eb705550c800208021f1012fa08060d37de00064371a18021002e8a801ce080264b0031ec812608020a1003ff08032080042d003f94800a54dfc8000e08a803b0000c48006080282100eef08094030d98001408008f520e460800a0800bc301d36480020802291003478806008144730002f880120b68ac00064a53480010c780a800f2,
  0x202480042080a24d0016e48018080a07900f0348082046560000608001e79f54fc8008080071f349c24801e08006cd01616880060d46e400460865165000030801e1bad1c01dc02301400d611ca30008001e47002040815ef9000598800608002f9086b4c80120a7bb8700000880460203c4018811cf44022078bc940122932db800de0807883002e54803c8bc9b4001c080109d0025748018080834d01353c805a164268004208022a309936c800c0886bc0012083ad8d0004f8802c080ec7b002870800c01fa38002e08007e14b819c800e02e100001225b13400821047d80006036b04003c080045d0c180c80ae0800ceb051618804408003d12143f0807c0800b65019038805a08041bf0333b48036080823f000798813808228c5000078817008008ef010c58836c3536f0008808001b10c26a080b6d8252401980809fe500e07480c61e62d8005e,
  0x840a410000608072be4b4400020800ad906d2b8801cb86d40007a080c719002c74805808036370008dc8020490a0c008e0803d3f0444c0800c08003c734eac8809c08004cd0040b0803008002570695108020265570009608024f70cc484804014c3ac00f60800f533aa3b8800273e85c00f6080624100032880340804135006720812c043d2803f6080363500066c80383e489c00400803d2d000fcc8062085999f00008880060fafc400220800805027648805c087f073000020800606285400960ba38800180b81f8001e0806e89000f74801c0801e01002c64802608007092c166880b23f3b4c001e0826173000ee881ee4bb79401b408001cf56ca3c80a49bd7f40048080016f096aac80100e0fc4000e080298f0280c0801e02e8a4005a1a9cb0006a0800aed001b6c80502955a401660342900330080a985005010803008000df08002a50203110024080015b5bb6a88038,
  0x80253d0053a8801608001394d192480f60800fe90673e0802c080273703ca488004080031d0800443010f81002a0322bc0078080016f06cd2c803e080060708008cb002cc10096080570b0008ec804626a6a8012e0800fa701268c81080823fc90004dc82e00b9ff402d8042b8c000a0811680024723c30002c2fae38018c306e6000b803de90000c7f60c8003c4474200038086d3eb000050803c0890a800120800d01009cbc8052082c3d10002d0803608004eb0037d4801406b4d40024080082749825c8034088ed15000024804e2f6610006c08023dd005ef8807a046ce400b2085a54d000120800c080055d0323e880543f4c20010808007c301f8908020093fd00120029c9001f030c21001520831a0f0002cc835408034c90009ac8064080003b0800095a5aaad001e32826000182d585000320850c9b00003480be155d90007a08037f10078dc8018079ffc0046,
  0x82e5bf0004448056080082104ce80807c0802ec10155e8801e6d07ac00aa16895800d866e55800d8721c58003c0e75e0005e080730d00a34480c208003fb0818e0803c5be53800e20a2dea300000c804a093197b00001080221787c4003208028d90007d885620800abd05427c806e080001d0bb198802808054fd000bb88008080127d0c8f48800a036a14002c197af40048080019102155480940807de90016a4801e0811213001578802408002510413408014089188000a08092990045fc80060bfe38004e0813751001344802a08002c502824881580e888800060a8ecc021c0f294400ba08009350181a0802a08002d7008bf4802e08001fd10ef30800c0229980054050fd000440c5bd8009408000e308000f1098d01002a080035f04137c80da6ff478029442b17000180879e0016811de300028080001d08002b31765810026092351100001c801c0800fd3066a448002,
  0x7f0c58003a0803ae50097a4803601cb7800180801de10fb77880600931c80008080b875006398800619450400104c3014003c04629c0030081ce4700086480c81465e400585ea1b400480801fb5010704800c4e993c0018640734001e08005031669508038050860002e08d5f400c808008db02ce34835a9e5e4002a07b9800003008094c3002360800a080019100d71c80ba1457880006080319900c594802a080005308000ef4e9ac900320b68e40228081fe3b001034800608000bf2028588034080010d01dc7080022c147c00823bcad8000608000f1022ca4807203118800060816b1f0014dc80a808017270a8edc803c055044002a08001750962d0814c08017b9000a1884181f8c18002c080045d00fc10804c4aa0d8000c594960000208005d100446c8022080de5b0001c8800c01fa40004e080afab0048cc8032491840000a,
  0x8007730a34c48038080045500565480b80837f0d00006c8032080684500a3b8801c03f9c000ba0803d370034ec811a01a568003c08024f500c8a080128f004c000e080312d0005e080123ba8e4003c08007eb0119a48084195e540042616d480048080048b00a898808423e960003c080160f005e4882fe0800f7f000f9c80020240b80046080025703e2ec80840f07d400081f976c00e818813c02000836cad0006ac811408141110003ac805e037a10000e23728c000c0369ac0034026934002a08084e3003c6080620803dc9014cd4815c9ca32400780800119328264801c121a7c00c014ccc4000c020c040014080cf6d00802480a0100adc001e01ed80002a26d9cc00e4080955f00e25c81be08005ab0a3558819e08005997c033c826a0a18d800640801fff0013b08018080dbc7000f60805007ff400042021d04011a,
  0x30aa803c44130d000380804c99016e80806401b52800542b1eb0002a081a2810000e4801808013df02cba4800e075ef000c608002f5004d44805e0803e630469c880d80801c8b028578829c080010da80c40800a7632e4004803177c001e0803923017ca0800e054bec0072125960007e0805a0d0023448010080014b01aff4801e0801a3f002e688008080123101ee98802a26b9340106080002f068fb880da022cf4017a0803ba5042d90824608075b9008d0480840254b400b42742440064081be1500009c8032080c3e3002f6880660800b93316904801c08003730170f4803c0314c4000608007c900d2c0800c0800cb3084198803c0808ce90006908018080491f017b80800608010e7000d5c800e3f3098006a080060700a17c801808000c70170dc82c08de164031008feec001e08f359b000018802a0afbfc00720bdfc0001e080131900665480200805f7b007f948004,
  0x803f5f000b4c80ec087f541000064803a08001f71d6610804808022ed060ea0808c08001d300c2d880660859ec700005c801208007bb0095d88184025b30012801c600007208007f71df8fc800a0b2ed8002c5dd910008a081174f000d348012080023b0064d8802a0800a9f007d3c8004080224f00adc480140807183000be48010080107300111c8002080011b17e130805808131950001e08018080027706a110801a16428405c22aee0800720aa101500000c80c008021e5002904800c089385900006c80740b941c0016080008314a9d8802a077dfc001266d230005005267002560806e4500672c801408006790ec92c800406af44002608075250018388028089b3990000788012080163d105dd480180800e3b0084b4805609be28001e08002c500bf8480100801ca5000b1c804408025b103656c801e081591100017880603a23f8001808052970003088024b91ac0004c08003732bacb880569ab3d40102,
  0x80b5870009a0806008dd7cd000020802208014450010d4809c05e74c000e0800665004e68809a08007f702922c801a080107300af608036261154003a08001df08001fd01cd4104409a55c0002a08000953fa0ac802208001b101ae3880d8027b28015c0ab6c0000e0305cc00b208cdc0001408004bd016418805211bc74002008635c00e4a564cc030a0b0ec8003008018eb214ba8805a08006ad019584801e0572580002080010d024be480181e23d400580c096c008c08554d70000c4800c083eeb100013c802208031d501b2d0801aad6594012a0800061080026506a8a901101fd188003602c3b400dcb03f34000c08070c700021c803e03aa50002404421800280a8648003c0800b1b0a14c0807a042874003408169570000cc82b2080bb970009008302080d1bd000644801608a48010000908050080048b01e6508018084d19b000200806a0800b110061148078,
  0x163cb8000c080189b000dc080120398fc00429cd898006c5c5cc000060853a2900002c80960800eb100447880647347c003c6080028700a92c8290081172f00094c8018115fc40006078b6800341b40b0000208213610007fc802263f198000c2cff10002601d86400060807f8010007e5b8000e02cd5c007221470800e2080253110275c801408032e908f75c80240cb0fc000409e206f00000c803608006a3002bb08002087f1400703194040056082a18b000b008028080023b0abc90807a080102b01142c807008038b7075c6c8222080059305212880960800515131a9c83360801ac902fd0080cc0318180038080016714e588800a0801ae30050dc800e080055d00927880cc18d6f00010080010114ea708032ce951c00043b3b74001a0801bd70070108040c6a5f0002001e370007008005ad08c07080143d35980024,
  0x1b40cc001c080092b00db6c8014055e040042025820002e0800509037d34808401a2a4002608a9d002b6ab78fc01b60800083080010f02455900e6084331b0000a48042033718002297ff8c008a08007b5002490801e41922c0018080279b0016a4806e081b9470000e8838e080010710fd34803c0878cfb000024804405d31c0012239998004008063e9007068800608212e900012c804408003c707fe8c802a0802ac5001400801608030c7067044801e09192ab000018800808289070001b8801851af48001819a1580036037bac01fc080744100fb048252080e0d7005b2081d401f84800483545880014080cf790003408024080006b841e08805a080575f000ba4806c08000a3080037302dd7d006008084050091cc80100205bc00b676eca00016078cb401a408425e100033c80560800b5732f780800402e5a800122f318401322a4cb0005a024c3c0032,
  0x8009350182f081de0800cc705d8f48018bed6340108080048b6d260c80aa02c84001d2642bc4015808001f7009c44806608005fb004420801c08017b905daf8803880661801140d9670010c080032b062ce8802c080040f08db60800ab3436c0056032260000a818004005c08016090081c4809a0800d7900252080262a05cc001c080003d080006d14cbd50014029be4005e0801073004338801a022e5c00c608034d3004618807c0800059080091d032881001e5c86bc002438cb140006b17110003608007c301f1c4807e080051b00a8a880920a0c593000014850208040eb00612080c80f26900024080109300e6f880220800409015cb48044080452b005adc8004182ed400140811e2b00308c802430f0340022023100037a02699c00220804783000948802a08006230236f4806e0800bb7088c48801c07f56000e0080fc9b001e20801c27d4b8001e080002b05a12c8014,
  0x6d870001c080694900ccd880d40801979019450801e9acc64002801fcbc00bc355624009a4b541801620807dbf0014ac81a423874c0162080134f01a2c8802658e97c00e43e918c0016080a74d000f78803c080128f0026708036051aec006208010af0055c0803c0800b470013b8806c080236b00dcf08028080020900852080140800e1d108cb8808e08001510814ec801a7adc280144080064d1140a080b20800f590014dc839296e018001c01e4e000420206dc0020080544100229c82aa08f53801523c062c009a08824f3000030805608066c50056cc807c08013450025748008080283d04909480120c483800581ad168005014db480052080038f0e9afc80440d1284000c4a266c0058080029326b1c48074b28ecc003a0800e750f2d18801492627000480e7c4000181c1d7000f00997425000010802812f9600068,
  0x800125194930807208053230029bc801208cfd61000028801e080283f00cc4c800c468b1400e42598c4015608011590d4a4082b002ec200230080037104fd80808a08002650bccfc808408003d100d034800c05fef4000a421c98003c080012502484080384934300010084d44d000030802cd05f88009008019a901a188800608000c7015814802e0e9d300038081c26500032080340800a130051d880660802be700068480186608f40272080a7b900092880c40800119275010800808015d7001f008016081dee70001a4800c0e08d4002419356c0068ae3eec02740907e6f00003c80868483300298080047f8920808222253644004a575168000c0800713018d3080040800db700bc888018080043f00a6f880320819457001fc48028024834003e0809c01000488808e08000b50ab33c803808010c9004304802ed7c0400038043990000c02b298010236e6740192,
  0x80214f0295d480420803a150055c8818e1d686c022c0802b310067a4810e08a18af000048801802317802e40239f00018109c400094029388001e0800191017a84800208093c7000c98808e0800f0d00addc80320802519003758805a64377400be0634c8006009d878001e08bf7400140457f4001241e8e0004c063e8800ce08005f300cf1c801e1000013080003b40d031000a080045d058b9c801e080004906f360802c0802e1f0922a8801008016eb012e5880f208002ef0055cc812a03f1b00078c47e80067e0800059ce2f2c802673a3480046080024101566c803c01a8ec00b608000615e10388012026c3c000c01c9dc000c081bea70007fc802830d9ec0012080013900d800801a0db904003c23f77c002a080bfe1001900801e0800c310bbb3480340801e6d048054806608012b900f210819e0801edd02ff7c805a08069e5000420803c1a33b8008c,
  0x3fbd0003c080950500f288800c080037128566080b008006fb004240801e082ec40022a5204000380806bef00055080162e96740032d8cdc000340804b250140b8805414f1300020080acaf0014f080de080279506fbd4804808903c013e020c4800a20800377080047f00bcbd02a48309dc000c0803e2900045c80fc0660840006069f0000140be4d8002a0806ca9006f5c82d0080a9c100091c81c805575c00a20809e510005f08016576b6400060800e2f00ded8804208006fb06aa9480121cdf7000060802333001e2480240806187003b1c806e0800e2703e000802408010a51fec58801608029470008948042073b4800d408494390000a080160800d5501119c801e3e7fa8000608140590025a4802c0241540012099110002205c7cc00800802627066d8480880caadc006e01b5c000400213c0006c08015c1051c48800e080a20700095c8028,
  0x7f70000f408006fb02c898817408014d50021f087bc45a5780054080125f05835080320802c170011b48016314e80002c088c78b00005880061600e400c61f8d9000040800f7f0027188008a95e4800360a66cc00040804f3f02b74c802c22f9e400240a106c001008039290027cc8056080139d000e38806408001e73ea990800e26d8d4003c072f1400782c78bc00b401febc006a08004a3280b90802608a657d0000a480360800c11003d788010080640900094880a2084c77700021c800808032cf01161480160803037003a9880360805413002e74802c08063c1005eac80060224a80010c6a9f80116082ea5f0000d480b4752f3c013808012d1003a0c808208056e7006cc086540805c2f007b48806808004810702c880100e7f18002608015491de90c80040cca5c001e16c7280042080035515a7c4800c1b61ec000e08000bf05146080460393e40012,
  0x80004f03b9108116080240501e4b483121bb12002ac08001c9008d988010713268001e074814000208425ab00048880369d8284002e01bc60005a0da034001410b5e4003c21d61c000a42db7800189d1e980030a73178000208111e90040b48054080016f02ed5c80ba9ce22800b89a51680032071254002408000a313352c802e080014b0103b0801408002f508d0b88040aed578008c400d50000a52fa7c0030082405f00068480380e2dcc00280a1d6c000c091794004e1250580020081f3800300831a1d000058804c0818c01000c9080062f3c94001808000c10394748036028188002414178000628fec6c00240808c81000fa4802e027528008c146200003a0aeffc0042d3e5b8001a07a96c0004021fe4003208070c700b66880040440a000b0,
  0x802ed30251e080520812667001794806e3fd820000a080010d013c4480260800053080900804c72991800240fd4a0002616717c000a0803aa900a440804408001330450388094035550002408040f90007988038038798000c08001a3046f40804c080958900055880240be560001eccde0c00240800581a247ac80e60800971300250802a85cff400100800611006fe480840812b7b0007bc8012586b9000c808001c900ae20802e413244003001d33400060804963000a0880963ed9e406e41292ac001e08186e50000a880120801849000c6c8054137fdc000ec35c0000480232d000900806bdb001430804c08001671191a880a201ebac005008069b3004d74804208007d300305080180905e000100800599743d008140653180001e08038dd00040c80601e895400120b5a60002e0811641000f0c800c0801b4f0dc014808c0800aa902303c8112,
  0x801855260558801e08023ad00c3d480606a5b24008829c58c00622e81d8003004f948003c0444d0003a080246b000bdc802401e90c014a0801ff30650a0803026574001a4095c88000276859c00dc0800a8501266c810e0826c930002a0816ebb6b9c03a40c029e3000004801208037a9006e78801843ddb80012080a3e5005f0c803067f534001c08276f700033c8014321b14000c08001f7080052f00b89d001c0ab344500000c801402f9b40132020a28005484f740001808005c915bf50800a08008c317b4f480c8c5aa0c00ca08a02370000188090080285b002b38807e08080e100048c807e0807d450003c080780ab0900014080022d37b7e880280806be1001158802c813400000608030ef0028dc80042a4b0c001e353610002408005290036d8810408011450028a0805a08002a102df1480783fc6a400360805083028670871a66e704001e,
  0x54c34800028de0b4040008000710dc55480561655a80030080238300b1988024058220002208022e500087c80567d9950003c08092a1000748822c08172790001e0804404aa68004608022f7006c24805608001670936e08036737e8400fc3a771c003c099c64001218ade000400800b5d0028e080667843d4002c08017e100283480240896e6300002c801008002a5102e94805a0800f4f02256080b4180000b2d8ef8803208001a500b0cc803a080146f079e6080f23cf3340652cb1b88001a19316c007203518000367117fc006406e9f4000c080116f000da4802c0800e1701b784806608035090025d080d603815400061f09c8001e0804e91003ffc8012621018001a02fdc4000a0800949001dd0809c080007f08000a301dbc9001808000895822b8807401dce00102176e9c0024080ba2b0009bc80420802803001a9080dc58ddd80020,
  0x8006fd00f6c880240637700022080b2f90016d48024831474003c0873229000024807e7331100026080e16100046c800c08110e30008fc800a0801e3d0457688044080015d0ef530800a0800b512215d4802008124690028b480220800ec300826880ba082a1e50001a4801e0834357000078802c0823a830012b0801e09ae4c001c0802329001bb4807a1b62d8010008004070417a881f43b59c00390080577d01f66081020800d870035d4800a08004433f36a880b6080a6ab000664802a08a5a8018401bcc000260801da5007a6c802a081227b0001a080060eaa6c00240f33140006082109700014080340974e8006e08017e902a9948016299c70004e08005172f8dc480120800859009ab080a83dfbc0001a08013ed001bec80600800b9b0027ec8004025b5400ea0803d21000e70800e0800a1f93851c805808000fb080013307fecd019208000a7735600807408021fb031eb8804c080015b08003cb01098100e4080172707a4488060,
  0x8004e1003fa88044087c5130000a0802a22fdcc004608006ad002340808a01e6cc005c0810259000a84804608059e902458880842ddce000321976ec002808013f3069e04806e0821c83000070803a0803ec901acc4801e08008bf09ba6080243f5e68002a080067f008a84820608007bb1bec6880720800851001f648082026730031e080a03300056483b67712f8002a03c1e4000c0ffc7c0010660c2400326ccc08001608671270000e480260800013080004339e681003c08021dd0516f880160c162c00bc098f68f0000148064080b17f004164800c01c8fc000604e078005c1048c0000a03b9340002080351d0009e8806c08000d3018a1080305d9f10000a0b9bd400c023a29400fe019ee0003606634c014487e384036608002a501e3e0817a08025e1002e7c81a808676c10000e4814a08084910012d88024080107901ef00803001a7600014,
  0x80069d0ea2dc803608004ff004c08808c06506001a239c02404fa0a74db9000008803a3cdfbc00121311900050032c300004023778003c0800a7b001bf0800808121b10000e0801e0801ddb001abc804e081152d001ce88030080029300f5f8807c04c5f0007489ccc80064080003d08000b3089101003c08135fd000318800e0c03c4001208006df00a2f88012068b94000c08002e709d904801201b1b8002e0e4e04001401ddc4009a0207f0006001dc7000420805deb000294800e080040f040990802e08000294b9dbc803c08027b3000b04804e0b7d200032080015d00df1c80240801529003b2c8006080031d048ff88070080038f00fb28806c3de2d0010e080370702295c867a080b7d100052080360800f7f010ae4803408001b1035f94803208013f90ae778801c0800e950294308038080076103640080ea08012370067dc8006082326d0005608016080277f00a53c8048080097700d554801e,
  0xa97e8003008223f900007880781ba008017c080009508001019a4021019202d364019208006550027c8809408b1d0007a08000ef04016c80780800fad05533c801004b384001202a7f800180801343064ff8800246e674002e760188004e24bafc003208053fb006ae880dc0800107080028301b5410018080207701e21080b60cb276100000480a0083e7f500026480080824fe300065c802a798a000028354c900072032c040002157a48001863b1e8001022111800a8080468b0329b882f408031f7020c40801a0800eb70a0dd480120806779003ad88226134a54026408000c75a57e4813a2889e000460c6c9c003003a70400020802089017d10802e159654002a07f8c0008c0394a800300802a010085e880e40800241a6b38080c004f10000ac0814ccf000498802008002ef015bc8815a56c7b400020800d3f109210806a08130cf00015c803c,
  0x800161492230805a0a693c00360819cb50008b0801e080025f01c8d4801e0dadf80004340650000249bca400541172b4007e08009ef9e4d288054035aa0007cd5a4e8001e08fb1cd00002480a4080015b08002410149a5004225b820004818dfd0010208021c112fa6c8016080005903552080ae08e5fc03960800dc71f17a8804454b0f00012080124101829c80040801b6500d08c80440807b8b00853480700800151080025f0384fd00024259d800066f3614001201fb3800160717b4000e080005904a5408018080bafd001d90800606310400c408009e300f29480aa08013bb000e3880fc08030a9003170811e08017ff0010448104080230900091481960807dad000540801a0800f6729e49c808a544a18002a0826a010000dc8018080037305d844800408aa4400aad7eaa80006195994001e029410005a080061750a69481260a121000b4271c480040,
  0x27fa4c0306036b98006c080974900bfc080340805a17000af88062080026567a074800a01f380006e13b9a4001c01a4b400720800eed0052688014080268f000da0800a272c7c00060800833115bc0803606a95c008a080033b00bc4080d447832800ae05131c002a08eea1d0000288046081cac3000474815e08005270236e08256292c44003e08003a130a778800414fd3000120800335289cec800c0df164006e394b38002e08908b90000b4800e793de0000aad9b740008022214001e0805cd100ce00801605e37400127d733000660c4e5400900a3853b00000c803208001f30672208072cab04403402ba49c01402bbc1c0036083f2470000d08048080392f0075808040081081700480080240804d8d0017e8800c1015e0016e0e0064003608121750008b881e607e8dc001e135090000e0365840012,
  0x80b46b0001cc80163556800056080059f02e094804c0819c3d000e04825408159c100088480400801d5308103c806006ffcc004a8665c0006c08063430065c8801e095386500001c800608037f30035e0802e03135c019a0800233015af0801e164ee400600808d29002e7c806408002a13a032c800c080059900aa4c84ac02f1040018081f06900028c80460802239003ea080240801d89000a3880d20208ec00960800b4707a8f8819e0801bef1604dc805a080ed6b000108804208b6d4d0000848054113c64005c94fc9c0024080280700116c804608002dd0367e08008080244d001c908090061750000c080008b021a58801e47684c0024080332f027b3c804e031c58005405e2d0001c080539f01eca8805c06a1e0000c0801c8101a398802e08019b10263f480d208002f5080031303379902c0571d080148080de4f00379880320803a3101eefc80060802e570022188024080010108001fd05d08100e209287cd00003c808c,
  0x7e2958001e57669c005008046df0006f480482922f4015c083bd7300006481b004b4b401140cb6cc00c013621c00900806c59002804827c0801a0302f3b480640817e970001a4802a01c038002608001370b8c04801c78510c004a080d51f0021b080421bb41400100800233241adc807e0801a2d009510809e08031d50755ec802e1e72180060080031d00c46880180826f650001f88012083f46f00018c80782254bc001e4f93f8011402079002c008004b12903908058643020000e0800269603cbc8072b8dba001c603866401e20a9930001008004490800607008071009008004a900f99080182e1820003e0800a9303578c80b8080020916284c801a03520000f008000ad3035e0807c08000b303df088024080a52b000960804e0800dab00fc54800e182df80012080013903cadc8016094fb8500001880200f07e800600801a4d017098805e0621840038,
  0xab36600024020fb80014080045500a03080180801b7f001840801c08028d90008e8803c0a8b10002a5502fc004216b738009801aab8021608a97b900005c830606331001680800f95007a00825208385400100807bb30002dc802a0bd678004a0800d3d12ee1c803a021ea000240800511011da880202d0758002a080021d018584807807c724002823e1ac000c02bbe4003608081af009b4080d808004cddbe8b08024031218006e08037a30005b480041e27cc00140a9dd4018c080016f01705c821408d6915000024829a46594803a20800de7096f6c80720802e2d0af4a0800c910cc8000608006170061bc80020831a4d0003c88006b2054c001e0800b9904da7080721a899c00760800053080029317c0a1000c0803c650003d8805006bdb8002e0821f7d000e0480140815f9b0000ec8042080bd59007e2080be0800ffd02eb24804a08010af0013d08034,
  0x66b7a000722fb5f4002408013af0cc7f4801c5bc224001a081170d002f3880540802b33093160802eb540940026080531501e90880e29f5cc400f27459f00426082857f0005448046215e98001208266f900012c802a3cf600000c0802c41006c1880500805c87001ca88022080643900c03c808608005f3738c088028089598f000018809808007eb0028b883420895a6700004c803404b924008a08004930045788002080e0b90003d480d20801b8317b1f08052080c88d00042c802475131400145d23240066080051b0083908046080006708001b103b755408a08001af044fd0802a0801499003ffc802c2ff524008a0806b5f0027d082aa13d58c00aa084a95100015880580800b8d05b668800c0800a6f0446a0803c0800e591fa5c8806208004c13ca90c80ee8d8808019415f9e0001c4c6668000c080011508001fd1234b10038182ea0001c31e9d800685dbc9800a80395f80034,
  0x80b9990015d8801ea533fc004808002596ef03480141cc3640030085ea1d0001e4801e084cf91000038808e080f5030001bc804a0807fcd003d48800c08008270d87c08018080178d0c36d080300362f0000626752400040800c95029b5c80201b003400300873740048560f1400185f1e84002a080c3d3000758807608008db123ccc805603cfb000b8081a7f100042080141cf6e8015607045405be0804df900073080be08004a903b7cc8102080078d0fd7108018080224b0aa220804868157000783b2e60005601ee9c0070080147100177c80084e87340012036260004cab89580026173e34002408082f9000994800a0803745001620804208142c90001d480080804f870137bc802e080d9910014d08032027c6400180804e9b005d14803a0800d69004998808a0801b4f00636c804a0212c0009602195c00fa034c20015602046c010a,
  0x8001190f9b008090081c3610003e081c00ee320007a083e8bd00004480421fa158019008bbfc3000078809008001cf0e68c8801208013eb27cd5c8320080012508001b705e9cd00420800af3012c408010080021d07de20801e0803cdf0107648024081621100189c80620800ef9253dc8816c0800269013080803e02a3440022080380b007740802c086475100018880d208009c7064904813608000530b87e88038081406f001f5880dc071790018cab4db8008c30b80000186824b0004c08002410164e880140800e95002e30801e0830049000094816608006df0d79b882a6082fc950008ac801e0800011080016f15888100268df5fc000408015cd03912c805008120d70035e48012080285b000e38801eaefefc000c0802ea5000efc80600c6fdc007021e094055e02a34800260ae08c001cbcba4c0080949484002e0801a3f009738804e0a7ed4000628eb70002038c750002a13552c0082,
  0x1694c8001e08005035d9d64805437541c00b83a008c004208001a51f01a080c216ee0c04600800df300116480060816903000d5080ec0800e71067138800c030ce000343e93e8001a2702cc00b808000b3080045d03eba50014025a3c006a08001eb070f08800c0b31c00008044890003a0320ac00420801b7300136880ec0800b11004a60806417fc28009e080c99700029c803c6d4ddc0004d1ab04001a2f3b580048aa10b8015c080109d0015208178052bf0009c217c08005c08008052bfa00853a08ae75100008c80460800139096f00806208001f30f0e448018080006b0a153c808208000ad04a5c8807e2be5f400060805d05009000803246d2fc007608003fb140790803c021e280008047ba80018080eb0100233880581051c80048084c78000e0804aed0013fc8024080031d299e1c80a0080790100423c806005669400aa,
  0x11b8d801700801d5d01038881680801079035458806c0cab10002808000c184edc081fa1032dc006050e04c0034080028313cecc802a080006703e730806e081911700082c803a03b4000008080011508001cf163e1101ce1eae1c0076080004704e13880180fe4a80042080b051003da480620800e7d00d8b0806a0800d5514becc80260323f00100033ff0001a446cfc000a08002cf08002e300b329003c080562300f4508042681bf4004808043af010c2c80740823845001204800403e2bc009c0800067471e3480e60828e050006988130080328d003918802608014711877fc8034b9bd1c02b408000610eb88c81120847dcb0001c881b808026ad001948800c31a1a000460802ff504383c8014082a791000d0c80960801a870041008154044d1800120ddafc0036085fc29000048807e17f1fc006e08050930008b080181f1cc000840812f710000e8800a52d7b4003010e6e40026,
  0xb22e700062080d4e300620c803c492b540034080048b39bc7c800c2dbc940044720724006c0893799000064805a0844a7700014080282f5cb000260a3154003606144800780800aa90dbd1880100800ec300127882960f4ed400649cc87c003608003011456388272081a6e70001f4802808018e5004704800808dd8400244c8f5c00420800a8500db888126080184300a8dc8154081b4d50001ec826c0800ae7159d3c806a030e58001406653000a012fb1000082d49600018288bf0000ca85c0800221807ec000e08001fd3812188012142d3c00220801a6b0079b0800608000c7080010d076855006605221800324206d4001c06750c009e080009702a9a080521afd2401ec080052904c83c803002547c005c080ba4100158c805a0805551001328817208033f10467ac80480871af10000fc803808000d308002c50506cd0058081c6750013d48036,
  0x655d7001be080732b00242c84bc08039fb00559c80ca08023dd039e28809e019e5c00f60800397a8ba408006082ae05000304806a622320003c080006d080007f8b77490012084b80b000414803e080071f0be16880040e8a400018043d10005619f184003a08000f102529080144f52d80006080bb43000d7c804c08217ab001134803008004d52aab6c8056083506f0005d8808e05184c0066b8a550001e4c10ac03de080329903dd588534a7ecb0000e091e04001609f948001e08000e306221480142c4c14000cd69ab400d271bca8001e238c84000683df20006617431400120807a05004d9080ae0807f790003f4801004e66c000623fa180012080047f0c16bc800208105f100358080100b8920000229ea5c003c55bb54007608005030063d880080801237066de8805408098f500f4c08030080227f005d208028080279d001ef080c0,
  0x7657800489220f80024208140003c080016108005cb019ed9002c4c811000a68fb7f4000e2d0dd8006a08011f500288c80bc0bd6a4007e0803b45000f4080420636dc00fa8fc11800321bf134001c01ef8400420800347a4b8d8803204a8c4013008001bb02f34c80064d3e08003204353400040802b13004a34801e0827afd0001b0802408006b901cc688032028e2c001817065c00780800f290047fc87aa036b5000fa0802f6f01f89c8002080052903cc38800cb19e80000a08009d9046914809004791c0042080022d00e3b880440253400076080002bb4102c806c0804c790008dc8038080123100820c8030082e7c90001ac802e05e3b0001808014d5042f60803808000c7062ab0802e043c2c007e069438002c2b2800000438f5f8007a048ddc00460803401002d78807808000f101e6188020080d28300014880ac,
  0x5220c002c3e836c004608004073cbd308020080fc950022d0800a080112d005e2c806ea9ade000a602736c00722dbfd0000e0da4340072185590001c0e36e800905b435803ec080580300d58082a410af58002408002bd032190802c08005b308c968804c33bd00008a37509c00182e3a7c0030138e0400bc88213c00a2080048b0123e0807c080074f004ae88024080018d080051b012661001408002a58e4d38800c080134505236080582a909000140804c61010a18805a2d4dbc0022081596b002d30823a02ab0400140267a4001008001331c20b4802a08000d308000e9029ac1000205c4940012085a0d90001588030080029500ad9880b803e4d8007e080051769c9cc806e08002832fadf08082080047f023eec805c08032350005e48240080fd99005ac4804c0800e1701e6b480ce3000002080003ba267a141fe080b69f0001548168165a6c0034021864005a,
  0x8004a319ed1481c408005b31549c4811208007c9d769b880320220640004082e97500048c8036080067f4bb70080022aa6f40036038f50003c080064d0024c8804c08001f300a68080062a411c00020801741001e70804e08008f50030d4808208000ef192b70804e0800bf50059ac81740800377080046901523503660806bbf00258081020808a85001524805608080ad0120508018080032b0c5920805e0217ec001a08002cf0d64f080241455e8009008000670b537881c20801bf7003fbc80060802c8700141880220844cb100009c8020080078b0020bc802a0aa2600238080753b00a41080c2031684001067a5d400900263dc002c089a5e9000034802e37b558003c0800011545e8080600803c290012c08054962898016208004c713bc8481c40802b55001144817e0812475001d708020080028705033080300d2fb0000c0816741001af8800a6b93dc004a053c9000640df2d80024080c95f0002a08036,
  0x8cb51300001880188a124800446357400022080029502a57c8018080083f0062c48006080a6d50006c0800e10c574000c0a1677f000014801608069c10047a08002080052900e13480880800e1d01b51c80500aa53c000c08006f1660f7480ee0800f0b23de588198080050300652880060b37e4006e080b73500052080460800eb70032f48008080011b08004cf01de5501180809e81004b6c81860802011003f1880c62b16dc00cc080640900810c81160814ae900036880580803f790009d8811043493800a80e7388002819c5a80116c03f4c006041be4c009c033b440036080d9d3000ab8800a0b829c006c4a238c000cb526fc001a0801d35008840802a0418c4003c7728d402e20800649002cb0843276381c006a0810d9b0039a8800808011a70028e88010aca4d800323fd55c00060804a8100c328803a04b69c00421907a000300802fdb007980807e,
  0x2008740020080bef3006f1c8018087408700007480eab0a218010208c431b000064800a5d69c0001e222fcc00800834b9100004481b008000e5080031d015cd5030401bd5c003e08072770011e0800408013933d5df8800208009c70fa1cc809a2474a000120843e0d000504800608013ed007a708060048e10003008009ad0b6bb08002072284000a1973e800500623a8006a022614001e087cd81000078843a8a4804000a085f105000240801235fbec000eca1f0000960fae94002e08009ef0a26488012080244d078ef4803e0809aff000cf8805a460e4c003a080a40f008c70801e0802beb02fa9c804a22a720001c1d8a5800323bc734008e08017e1067a28804208044a1000b6480d80800dd502bd9481d408439b500041480aa6de328000608037df01529c800a08df4800de0801ac902d474800e0800241008e00805aa5e5ac0726080c5410007008004,
  0x1c2a4c01ce4cf6580160080025701183880b40803a1505ddb0808408007eb4f50a8801813243800200805123000488800c08006cd0f7460800c30bb1800040597c0002c275ed800520674dc01340753f4044e08003015de7c08122080091d00eabc803a080013708003e5032a49000654cc540096081b37f00015080200803b7b000550800a0800161080043f018ead001e649ec0002c0c509800ae19e9dc0010080003b0800061066385004a0803775004d78819e0839365000124809c08000470c568c811208063eb002dc080f2080413b00111480064d8910004008004c711ed70803808006f1d1f1a0802208796010000248018054c84001e08029a7001b90814c080051b01349880e8098bc8d000018822208889d3000114800608007cd00b3b880140a7650009a0aed8c002019ee0c002259740800140808cb1000c508024081167d0002a880fc0804a6b0027708382036a74003c080d1810008ac800c,
  0x802c39023ff4802c55a1740006376f7800180804c07002728803c08018df0022a0800c08092bf00cd78801e080076d023d3480760968a0003c2cf0b8000208001a5072b3c803c05a58c0028081b1490000b480320aa0c8007014c8f8003c08112610013e0801a839fec003c08024a10a250c803404c98c008c031a9c028813ace401eca74e14022e1c6af0000a42021c0050459f8c0042180ea802d00809ba1000328801065d588003ca51a40000c08016bd0078d880420800b7b0023f4807808028d5000bac80360801d1b000ee8802a080cb65000954804208003df032730800c080076d0bf6e8802a0fedfc009e08000e566abf8800a0e36dc000267ef7000103932d000c00cd4700030080042d05b1d080c208713c00100792fc00440800e9b009d048034080154900d23c804ec6bb80007820ceb0006e,
  0x800239045d80800e67f2bc00f008df76500004c8046080132d018f4880a80801ec50245e8801408003b908004eb00bd81009c078278000a0d99d4001a080ce7d00770080720809f6d000224803c0804ad5000554800603ee58003c0800aab012220806c08003a9106408802806928800027056ec00040ebac4001e0801a8903f03080180801609000a80822e0e93f401266c484801080800cf706fa9883c6082b0c019e08003e50606008068097c0470000108058080002f11d780804862169000080802f4d0024e0803a080033505b74c803e0807b170009b0806c0800be9005978801e01c7a4001e0801181001f60801894c3f00006a6fa5c000a080397906fb70801a08006d9006db48018080130d0a59ac806a2c02c80026028ae400662d65000054080015d080085100b2d9016e0b7e74013c20dec4023417511c018e08178df000f8081fc17644802820efeec000c,
  0x8f688000ea31b04002260ab4800e00801edd0029a8828803a4f8040812c568002a03b5ac00580802479010974800c0808c7b0043148056080020b0398f080281ab8000084080739300adb8802a049a6400060800115014a78822a08004a3003844807e08003d1011f088028080e1fd000438802a8636640002089f895000020800608004e101eb5480340800a3d0018cc802a080043f00e77880081230f80060080035b008fc8802e080024b080052f0140f500380800ae7019d8480820815dfd00025880a2081c63700039c802a08562000720800ac10929ac80b4080febd00044481aa08002d757f60086a20824c3b0001bc801e081e2c9000d8080ba08003fd08004bd00dbfd001e1dcd300002080008b080050b032cbd00540d44640006240c98008a08001fd9a8734803c1a1bcc001804e704003a0235c8000805cd68002a080547100d3cc8022393fc0000808000c503adb0803c0817ffb000308801c,
  0x1a87e800a449339000660809cfd00e3b4801e361e680006227284009a0801f7b0202c88092080036d0161fc8352080004f1492e0812ea4b81c00c4083bf1700005480ce08005510729e080ea0800209007514800c2d242c005a1432000004081cd11000b28801808015b5116aa88068080003d06a95880dc4110c000080800397032410800a08000e508001070b8165000e17f300007c7c1088002a0800065080024b21a05d000e8e35e8003c9b9260006a080014b15147c80c20800e9b0217e8801c0d00b000a21a0a6c010a080107b005078818a08080c9000a4482420225e001e6056c3c004c080b9470002348074520c4c01b0bba414002a0801aab0603208010080000d08000255fb6810020190540002a08041f9010bac804c0812bed000e4c802a04230000f20219d4000a0800223080044900fd39002c089263b0000708022284004004e09411000301991d0000c,
  0xa3eb400180804ac50033e480f00542dc00080800a858e8cbc808a0801df909d51080220800125080017b1b5bbd00060808951002b80809c037338001e323d24009208021f1007fa8807c08006bb61b8108024080139d043c388048080074b01d2088032031d3c001c080a5a30001a480660801127020f10802408092d70023b88024080cbdd000360800e0801145008a04805a080933b000f1080a02abdf0003210b64400a20801433077fd8852c0281d0003c0815a1f0011e880263ff01400d208007613bd668801c27a830003667dd6c003064329c0038026d34004c080013d00c12c801e080010d102c6080300800bcb12bd00803008007b502ac60805a0800c73137964804a326008012a644a3c003008000bf080016f0263050026080d8670001a8802e080387100066c801a080077993b638804644945401380800c310069cc812c0800a7f06a0ec8008060be4000c1dbf5400280905f2f0000548042,
  0x5e4ac001411d42400522d18a8008c9c0d300010080059304ce30805483347801dc080047f23f89082c23232d403b408447110002f4802a08002bd1986f080ae0807b9b0003cc803e080010701bb9880760824b9b00060c802a080e833000258802a08000f1016f148002080058fca06408040080012518d5c08002080025902edec8064080047f0b1d8c8044121b4c0036080013d08001d3160a01003023fe600076080048106917481280800d851587bc801210b2c00076080519700092481d408001cf1c36ec802008008dd834eec80cc0396dc001c30795c0074080abf10011cc8096080035f0062a8808e2081f4000c08000711c365c80263dd2b8005a03db44003a08005cf00f120802a1f3d94006e06f4f0005208009a901a10c80061e630000c20807685000ca4804e08272b90000a0818608d9b6500001483f00806f1700aa7480f60255b80036080024100943c81c8082e7950004ac8004,
  0x80009d08000e505136100540801faf04d3b8801808080a5000798802c080399b003670807808001af408200800a9bdc0c000c1945a4000e4e5348001808636e90001a880a89fc1580040080151100481880180800185194c88802007d0c800786ba7d80012089894000a01b420001402cff80054080011b015e90801e080554f0035cc80240acedc001008016db08af6c8054081e4130005048038c40bd4007c08003df134fdc8018087a8f1000144807a08b482900005880540801d631a9fb083840512d8052e08016eb003a9c801804852400400806a9300d3ec80020800b3f002b5880400873999000108801a0975c4000a5904f000542c38f8002003b5d800520517140042080015b0800239023761002c4572080028080038b00f738800c08000bf19a2e0806c0800af108c8c880321069dc001017565c00026e7bc0003a080044902e05c807e2a0b10007e,
  0x80ac450007808048710b50009801d840007c08000e301870880240809fb3000180801a1b5a44001e84ab70000a023c94008a08002e302a8e8802a080d37500012c80680800ec300fe8c803a08003b90fa650803c0802051000df8802609486fd0000148028080006107e57c80440263b4002402a2cc0030084044700010c801609f2a0003808092ad007a3081600800607059cd0849a08005db026ee483902e091c00121ba508001c07aa0000ce0b2dec001208002594b52c0806001e98000540800f59001498801c0802d710410a0802a036e1c00243db02400540804c5700033c80060800c73197f70803608020e30e07e48020b072ec003008033c1023684802e0abfd8004208036d101dc94801e0801a21001848807e31fb3c0012111af80002080061f2f0864803c08026050006a4804e4937300088072ae0006c8643480078a0b04806fc,
  0x80116300bb2480600802f5701967c80042a09fc003809694c0034096906700000c806e0220d001f008000ad080023b034c51003808005b338048080240800679079b08800a080de7d001af4800c080028d0558e480782d3c0c001279cf98000e7b1b5c002e0806689000780809608025e100d2b480080802851049dfc807055035c0018a3676400a8025854006c08005c977b2e480186d634400c608018df0c351080a808000a33cb400841008007570465a080360805e450008e4807208007c3001f70800cd08fb8005e219c84002c50f32c0028037a7c00143614fc005408088fd00507480c4bead9c009620e8f0000e0800107080028702f2cd00b2081b74b000870806213cea400720844b25000388800c080031d00797080ee038f94002408030df008154800e0801499288a10801e019b3400a208299ad000070810c0800e9b01483882100801d9f00b0b884d616124c0016,
  0x804561001cac8066083b761000070808808548f9000180805c10fbf8003614dfec007804a39c00180807ebb000464804c083a915000174801e080138b00964880ce0800bf500157c8040223434006e086bd0003608003292118f4800c4b13c4000423a7a40042080004f1b44a08002085381500032c80880801849009c6c816891bf3c0252080d4e3000f4881020804e6700254484f808032b700204c80200803fe900581c8006077218001208005ab33acc4800c3d264c0048080261500640c8042080149f002e588048087932b000118801e01e3ac00360806aa300e770801e814a54002e12c528000c11cbe0001e212f34006608079d500364880060806113000294802c080100f003f14801803a4a4001e08133810000e8806008002b322a45880601d9818035e08003a90391bc80620805945000cf880280414d8000220bf24000c08016c311557c803001c9540138,
  0x4b7bb40018080efb3002afc809e527128033c08009ad116bd08654080f0f70001588016089cfeb00003c80200800b99045c648028083a1b90000cc804e100003b0e03d0804a142a24006408087a1000d4480062041f8000c0801c330012f0800c08001f33c3d38803cd2cfc0001408067c100119880060804eaf001b948034080574d00228c8014a7d9dc000a08013451e652880144ffe4000308eb8e0007c088b8bf0000488008080d523006668806c0800fe9001180801c317508000608008830034a4803c080a213002e5c8012b4f3600168080061702c8508048640d40006034d2800012049464000e0806ff700bb40800a080692f00051c802a0800aab0f9258803c0802a7307c86080aac5809c01360801bd716e7e080080b3d1000102c0910056a08001df0bbd4c80125f2bd800420801e4d0010148002080abdd000d70803a08082cf0063fc803808094450008148042080089b027da88096,
  0x803217002db480260800097c07c1080700801ca300e5b0802016dfb000e207e3b4001408015430ce09c800c080ca07000154801e2ed3300054486898002e76baec000286ffc8000681151c002e0800e17001500801a0800907d5b894800c4b3434001c0800e3b0543e4805c067a2400a80bdc2c000a0e4de000ae07044c041008001cd08003970221d501960d87980188384f9801021c28d400c6208d680052080e6110017ac800209a9b19000010800608ae9b90000ac802a08005110037f080a2410fe400280806cfd004cbc800c08c35d1000054801208000a303ec40803208b463d00004c80e2089451d0000a8807408000351ae3f08006055b2c001e08009590156f88004080062b0119a0806c0f6c18001e08011ef0055a480429d42c8003204df74002208936d300006080080800083682e5080220a381f900000c80080806fa300272c8010315fcc00b4,
  0x311f64007209fc1170000188078031f98001e0813af30007a4800e0806c55002810801e01da94000a0819bad0007208050c4e94000ac080518f000618812e080c9370021a4801608020110197a080060800ed562abc48018526b6c021242fb00002e0800e5d140ba4802a54d9b0002a08003a9101e14805617b8d000e8080092389988080a8021ed00108085f19d00006081580800a93009fd081f00b75d0017cd1a788001e04e97c001208022030cd5088006083724300010c802a08000490800139285c090058c75a98003e30a96c00040804a390286ec80140a5d94003601d5700072084a79700031c8010a3536c016e3312300030080d2a3000390803c06e178003208006530188d480460203b800500801ff300ef98801608000b3080022d014875084609e730001e081774f000864800808038c5002a1c80185604d400220849ebb000030805c08006a308d51880be,
  0x7590a8000c0800af36a4af080982c9ba0002e414d5c00b4080019122bcb4800eafd300006c08004d56286a88028068ad80050082e8cb0002f881a83e9178014a1a580c013e0818c7d002178809853d3580022144714000e3bbfe800c4835140007e021abc001a059e70001cb46bb80002701e1c0112035010001408a03800a83dd1f8000c55c820001c0812f4f000a6880082ac268001609f1d400780803d9d01ac04803e613c40004ecda2dc01f2080242900104081485f0f70003e1eba0400a2b7227001ce08063ef0026cc81fe08387d30000b8800a60d38c001208001cd0667208008080004908000534eba110040038a30004e4b321c00f80800b930d1074807201e9a0001c0975d80012080008b08000f18f4c25004809408c00260800dc710df38803a08008531d6cf4800c,
  0x8015f700f770806408006ad3191288032080002b50bf1c802e08000590542b8803e22a26c000a0c526800249e5b30002a08003013ce04c8206899b10015a08068990007ec81b6081b4970003f080a80803c6500b7c0802c239bd80118080017b080076d00e6b900a81eac98001a03e564001e0b48d3d000008804808025f70094e8800c08001d3071530800c086182900003880820804e91011ab48030081f57900165c805ac7a8200008085397500005080461228d400140800b29001f04809a293328006008000530edaf880c80801e4f002a08808e02d7a40020081dcb9000be4803a0805a11002268803e0278a4013e08001615555b081540800191080032905605903c208bd63d00001c8028080283d000d148038790b44000c3255c4003006769c017a9e40c8001e081185100025c8022550ab8003e05dc1c000a0800ae70259088024081d4a30005a0801808020ed004c5081320802b3f077de48012,
  0xb0f50500000880400800c95005e68807a02b4e4001c084c81d0000fc80500dad9400042fa4140002025de0001c080263b008568803837d288000a0800469004a64801e08078a1001308801a0a8cd40030067dfc00e2080013301a5b08254247798001c1a31900026044b4c007208002f50cc640803a0801d9f0054fc801a1f69280064024ff00066043a940032081bab10000a0801c248b98002a085f6dd0000b4802c04d78c0060080008901d77c8004080570b002a0c80320ec65000300800a8100f35080d201ffe4003c08025f900ac24806a08001c9033840800e0800443160cf4801e0800d1308b298801c080815f003cf0803208002b3007274806408024bb08898c8252029160008602cb54012602961800e808043ed002d1881d608d34d500001c80183d027c002a669fb8005478c3e0001043ddc0001205f7cc0056,
  0x80357700068c8184080009d080047f026bed025a0801d95158e8880de08a74f10000d4804e2236f000644728d800380800493799858829402ddd0002a08c8c47000014801c242cc40018080017f080030100d4c5002a02b8000012080421f00314480024d430800540802cff00c070800a080094300f9b480180800e8f010014803c08010af0238a4808008000ad080011504991d0064073b540030226374005a01e588003c083f973000360805c0801597000e38803408000170a0e0080202b3940001c7f81380062080003b03e83c80581080e400240800cf1002d0c80e008002e341360c8010080061100c1ec80c8086464004608021e90226b0851c2f39e802100809d2d00070880146b07b0000c0801a21008498802a058db4002e0800257080029500dbd9007a0807e7100bf44801008000c5080031d0223d50048080038b028b54806c0a5804001e1d5a700086080d50d001fb48016024618002c431a400024,
  0x80029502121c808008000d3359404818008018550054f4811408007370039bc80d008016a925f11c801864b714008008077f90027c4800c6787dc001c1555a40066030a0800f002b518005abf88cc0024080163d0014348068031fe4040e0901a0007608019db0057848006080069d2a89b880140837a1d0000808042080070926319480d001d2d400244780d4001808c1bad0000848002080e753005aa0800c08697810001d8801c0805c4d0002d0807a1bca7c011a080011501e8088310080094900cac880560811545001a0c80420800bdd2629d88028080213502596880120ebfbc003887b90c000a0801091009720801208114610017f480261cfd90001e080183501d344801e08002f502e018809a0802f6f012aec80628fcec000642219e8002603d52c0004145ca4001a0808077000f508004552bb80006080018508ddec80c6080469d024b1080d8080060d814da0818e,
  0x14dfd0000a06fe94002a0807e6b006ee8801e25971c001a3185a8011819a5c8004a01bf4c01da236d20006a0800f4327d3ec80120800eb9029cb8800c080189d03d7d0805a1c9b9c0026100210041204baa40222080122b015978801808004a9298de880c60987cc0006080aceb002be0805008013910070c08024766328005a5cb2bc001c02e80c003e7e5ab000780801af30015208018096b965000010800c080187117897880126d9d8c00e808005575af12c808608de0800b20899ac00f002c82c00446d801c005e1a2050037419cee8030c08005270172d080640808a77000408803808020770028a88010595998003001b8e8000e027644003002e39c00720800a93003d788096028ebc00049f2ae400060800277042c7880321341dc005e08000350800419042eb90048093be80066,
  0x80078b03e9a880302af5f801380855d290000b881503ebf8801c20d47bc00280802e1901014c80183c3024002a080597b0077a08242496a0c02a60800125080024b01ecd10028ce4f00002a0805b010019ec8014080cbb900214480587a56d400a20271b0002a080121d0a095c808a0808be10001c88026080085f0051a4801c23690400380804be5007b14803a08000bf197340804802f310003208086c3000554803a08000591674d8801208be840008081b26b000c6480ae057a780048080157d0211b8854c48ab20001c08001c10800581009a99000ca0e8d0003c0ffe88004e04ea74001e080002b078c008048b5dd30011c1ead18020213698c003208000351207d080160800281722964803e04854800a205dc44003a0804297019290800c3d0e1800266229ac001037e0e40036022c8000300367e00044032be80054,
  0x8052150048c0800c0802029000a08801e08096c1006684805a052998000863dc48003a0800101058b2480020dbd700042267af400e20db648017608003a100d14480a2059498014e17610c001801b5ac00380823c570004e4800408228b9000d14800c08001eb007e54802a0a96f800140324a0004c0777d80054144ea0003e0a55cc010c33fb0400f20801cf30063c88090080204703a41883c408004632f61008188080793f011e708004080169303b298804808000e9029838801408141550023f080641413d800200801d5d002f68800a0800cb9002f4c802a080011b745ec0801a08085e1008b4c805e7ec3f0007e61e75c003208004cd0979f0815c9fa1f800be58e924001808b71c00080804e53006784801e08001c900ab40802a0801e6d0009dc80640805e7300059480269c1be800461fcc8c003c100002b17003480b40803fe9001c5c8002,
  0x802ff50017ec806608005e73370488036092531500001c812c08010af5460bc83526c3e40008a3a2e94001e0651900008080796700122080180815a43002b908024089178300011880707e00a800120801bbf0094d481f8080146f00237c8014083735100009480060803aa5011e40801608277690000e480660a67b800261b640400340801d1b0027cc80cc45f17400020bbd78001658a3c4001e15099000300808f15009ab0800e07813c01140800c7701b3dc808e17fdf00060080020b4e38d0807208001a519b69c802608f3e000ae08001c908002c5015b15003a092ea5b000030806e0ce16400d80801aad00410c830c0800377005c74837208024850252888016083a66100063c8006044a30002a0820a410007bc805a0800047034ff8810e47cafc00180800359008d3c80b472ed3c013a08249950007a080607674e00022080629501446c803e08830e10000a0804608001fd06714c802a,
  0x80387d022d6c801e080bf710056908018c63b60002208059750013bc803c081467b00032480386d190c01b4080762100efc4829608001a308002bd0274a1017408009f500215880120800a7504da2c800a080025118270080926603d400a60fb190002c0e3998000a080f1930001bc800208004433b97a08070080074b1857c0805a0a042dd00000c8042080442300355880f60804b0d005484811c098f19f00001c813817a73c000a13f1a0002c5ea6d800c408009ef082c80800c0e899800805acc38009a137334001833906c00600800abd0096e483ec0806ae100082c809a080988000874b5f8001208004450234d48034080963d0001a480a4080281301018c80726ca9700010080023b0317708072080010d068694800e285dd0002e024984000c08ba65900003c8054080e4d30001448030080dbad0050ac817009b6a4016c06b31c0006b9b590015c08005032516b88032,
  0x1fc680018080044f025ea88008a30c28005e10e39c00240800b99001554803e0804bbf0070e8800c08004690036a080720801d39000afc80960456b000640800a6135686880c00800d1300241881100a4ff800700800ed50145688026052034012409a67401161eef48012c080047f020dd0807e01be84019e07c41800f00809ebd00018880c008046790019b880040802e1f009c30802a0803eef00a26c80360802be701d6d0804e080166d02c0dc802011440400240946c4007608001df00edc0802a0822f8b0000b4813a08001f3636bf8808808193df00043881d0113c68000a039534002c01d624002e085bb5b00018080720801343008ea4807e08013eb028c20801e6291b4023aa8b0d000ba0803a6d012cb4803e3d970001a208005650a05b4800243689800168de964006e08155f50008f080060801a870354bc80120800757012280807c0800751028f38809e,
  0x8002a53410e8801416e4000084b0249800482f12f8006c0c7870004608009e30d764c80303032ac00307df3f400360815fe90013c880500292d8000a09473f100000c819204bc000240080112d037c80826a370b0c02be0a72b0003208003f12bd2fc80129af8680004080034708006c5009c61000c025b78000ea63b340042080159b03dac8807208c8bf3000044807e0804d95004eb880103bab28013a06f1b4000a049da00012a5555c0008080116f011f4480180d34e400182a43940004080007f09d3bc8050053bb40042b3aaa000605365a0002806cc3000c22a00c400a608220a50009c0848e0802d61007f94846006cf84003c0802a83002454805c9e1584001004578c000e08050770006f8800c0801511008420802e059c04002a4f2b70004208e244d000054801a080477102c6688040,
  0x8391dc001635d810000c085381f000108803c0805c75004fe0804480513800c6080091d039994802e060870003c17548801f4191d7001f210046c05b63f8c4000080800133581bd0800a01b6b4006608053f3007fb08036080032b080035b005f350020da2c6c00160810c4f0039188020080025700905880105c3a78004a209aec001c08008050747548062080023304d91880841eba800082080c4a5002acc80300829023000384800c099f6c0014030a6400160800c5f490a10804a081aad30001348088080038f00bf948216080076d127fe0802c38a6e800fa0837f070000cc81460800d3f2045c88168080044f07e9b8809c0807b3b007000823e0505ec000c97e38400085b384c0090211c940096085e57f0001f080fc0800185021b08800408007d37d93708038029a200024088d3c1000028802863e59800a8064d58001e080079f00b634802a,
  0x592dc00280800185092ed480420800035080003bc7d02900cc08004b1012f308018080c02900072080245459b8000c080d9790021c0801e0807b5f0006cc803608081bb00040881dc08000590f8a20810821aa5000c408000bf01a0b881b8081a6a100219880520811a3d00054c804e5e6938000c0800043080010d1ab5010066080052900839480143d0c6c006a08001af0cc0d88080199b5800a60800371063cfc800608001010ed4e080f808006c50029b08034066fa80002020c3c0052080007f057060806802c170001008003133f9630806808021e50018a080460b463c009c034464021201b208007e073564007c16943400740802e2d0010f4806404fb3c002c0800493030d34831086fdfc017476ccbc005c126cd400a8059a4c0028080078d11e0a4803e63ce60007e080510700b2f4809a0e163000b008a79000242e2658001001fc980026,
  0xca900011e335cdc0120080014b00c3e485f60b681800ac0cc240004e0800095080013d4befad000c080015d130f7480860808f5900248080220800d4f05031c8002080356f000a2880223e05ec008034e944004e080071fae012880761027bc00360816e71000c008030d1aba00020674d20004208069430005fc8018082e0bb0000ac805a0d47b8001001d68800200805cd10002a88028080094f08392880200254d8004c080586f000f30802c074398003c081cb8b001c60801009ac80006e0f61dc002a08098bf006130800a686dfc0002136468000c0801aad009220804c019b18000e78656c025202aa7802940800ffb259660808201f68c030802a68c00be080100303b19080060800af3301bb4802603f788002a3d732c0066086a2a90001d8803a081204008c08033830151948076080010f161be0801a080bafd0084a48018,
  0x2838000300802a9d00fc6080260804e790002e48016712638000228847c05a00f2504006c0fe7c4001008f4fc700002480063025e0000615dfec0054080348101347c800606e820000c0802531001848805a4559640032788950003065635000460e400c0036085bb4700019880060806f8300092480c63c10800098083b87f0000508030080170f019f908078260f00009a1ac1e4005606ca600016080001351a284c1c4041d740208d29f0c00620803347006ec8812a8ccc7c0050832d7400400d566c0014080199708e65480840de21403e40800167080028303f8cd005e064890008c144cf800101227a800300818f6b0012a88002083841f0000648076032e08000e602c44003408246cd0002f4802c0c8c9c0010545c9400300256a4000808002330098bc80a8080175d001c048096,
  0xa77de400220d80c0017a32fa0c0210081cc9d001cd48036375cc00008067db0000606ffbc002a01a270003028531000180802e37006940804c0802a6d01582880069457bc000e15148000420c323c006a01a748002008175850000e88024080755f0156a0803608b33b300004c8006080036d08004e1005a99000c08005cf00a870801e08028db00125c805e0e79a800360e9c04008c37956400ea080346305e1c08132080402100357481900800bfb23c7cc803e08005932123c0806c080c5d70008188048088308d000028800c08005ad0028408088235770006808026d502c02081d8080230b002e50801a080556300c4048004080010f0d7c34808a30dda0004808000c70216308122565a3c02a6080349100d94080280802b4b02ddb080200850783000110801008031f7000a5080080800b4793ab80801e95f64400160ade080018117dc800120807d0300852c80a2,
  0x48ad800400837c4b0006a88018080048b015d08801a0813d5100187c8064086a3c005c13478c0012c808600010080003b735480804e82782c0012080026b019140801405c558007008016ed005b9880e408051f50220b0800c0662e8003c081dfed0011a08024080073700c0d8801456a170002e2e824c014a0800043073800c1bc08004bd83a948856008001af030cb880102005f8003c447c3000e0651b900024763298006c08010c1000e90803c0800aed24c428800408074e1000b708002080485b000a4c80580800f173162248056080c6230001f08066080840500df0c80520ed90000380f0d100010a83c300038080003d0800053195a01005e087dd290000248056080352d0014c8801c0800047105060800c08000ef13c248805c12eb10002a08172750000ec8040080002f08004a313137d005415f08403a209f45003360800d01084444805681ea98004e0db0bc000c,
  0xa3d51802881858d800280802a25020028806008021590142c880780753a8000608002330c2a9c80140c28e4003c083b7bb00015480580802275000b4c802c080de77002ccc800c084079300025c807891e244003a441d680012080146b0152ac80a20800065061c208056334264001636e5980012022bfc00060807807004068802c28888000240ff5d8006a08000b5080020b0363e500b429186400362d2f7000d802076000440c3238003c388a200006085665700029c805a0895a0001e0870ff900019c80d808005bf002cec85ac42868400601b007c0034080025f2ab6c4808a0218a00014133a48005e1723a4006e0e49a0002e03873c00320805e390040a081740800425006dd8800cb723e0001c02f418000e6912dc00a83004ac000a080008b01fcf880062244b4000e035540000c,
  0x80229f0232e4805e08017e1005fd0800e02adac000c078eec001c05e20c00026c0200000a080348b000bf4801e0801e250881d0804808000350800083172f21000608031990063b4801a0930bd1000020801e0800de5001f9480b20800af108ba40800c2318b8004a08040f900097c8034094fd4004a6addb8001e42fd6c00242f5cc4014e03f438036c08024f706cde0817a083016100015c81da08000e9080013304597900500800067068af8803008006fd01b9b8801808002f903c058806a05dad4010e035ef800aa081324100080c802808033eb000ec4806c0806a7b004674805c0804d2f00f2bc80180800f070aec648018080aca9006f8c80040e724c000c02dd2c006e0b116530000088006084fb430000dc801808016f7061afc80900808d0b0007ac8048082b87d0001f4803408008bf01a1b4802008019a3000ebc801008028490a887c8134034394002401a56c0186081eb2f000ef880ee089c82100002482ba,
  0xa2ab78006008002931c95d8803801aeb8001c08025d90a3fb08002080061f2ba7bc801e0801343000bf0807c024a98003c0800dab0a0f808014180000b41c6a8801e09443c005208016a90360d880800800925009b1880b408011c5012fb0809a08006d30043d483fc08017630247448014061c0c040818c50c00121255d80016080179f01932c8026070510003408066e3001488801a0bbae4007008000e902b35c802005ca7c003616c68800ac080006d0800269062431004e08003cb120324802c080105100d1fc801c12bde4001208024d70015c08110080f227000320800408000bf05ce9880901d94d800603d1778002c033b20003c2b6868000a19cf5c00420800071080026b048631001a0305d40030043b740084080024b0a54c480c60caa18043c0804f490007b080a80659a00206084260700043481960802f09000e2881642ee4600052080015102c34c8008,
  0x652f8009e08002ef013bac8076080062b111de0804a080b14100147480c4080d7fb0004ec803009e508100000c802a2557b0010802acc0001a14d82c005408009a9a3f1fc80120800905002d40810608007550050ac82ca095b2003540f71e800c008030230108a880205fb5f800301f52c8000c29cbc000720d4af40016113370001ec08334000c0cb754002608003f50291d0801808008830fc6e0807e05c4f4000c080452b0004fc804c0c5afc003c22e09c00020306380066073bbc007e3f2bf000045f2b18001402dec00106080cad900552c80120816501000db0802008002d701f73080f62a628c0654080143b20533c8180154fac001059066400980806155001094801c08263b90000b4801e080025f799ed880260afc24000c0809d3d00eb64809a08001cd2968e0809c094ae8003608010390035f48012,
  0x37fed0003c0801529006d58800acded2c001208000c702616080a408f12800b227dc1403bc0286940046080010d08004a30165f1002408001017d00b880540800713005400800e088e77700001c8030095f9c000c0d1d04003a97939800960800fd3010d4c806208352850001d880cc08f1c4f00001080820800f53079e0c8116080385706a7c081902f0760027e080f79d0024dc8046080bf8d001998802a08001d3080025701f7ad00680800923025ab4804e0802cb70077a8801c080031300762080200801c1902ca20804c0801a35017928810a0801aab1dc02482880800d1f003d248012db0880005202b11c000c0800bfb0055a480180800359016f14801e10c428002ad55124001e08002ef021d688054080266f03d320802c0836380370080028108002a5037bd9000608053ef025014801a080a6df000a78804e0800f0b00340c800c9674a400760266b8001a08bfe8d00001c80040c4e2400180326dc002a,
  0x295c80068083b2c90006e8802408104b3000470800a0804d830073d4802c0801085009b4480460800241502a2880741f6870005e68affc000c080007103f0fc803e08002e7011420804c0800cbb532f38802c08002b30083b0801e4c5b0c003a080004f0800061034081008a080337300a37481c20837e310004f881fa43a8fc0172080008b03963080120800823001bcc804808081050001bc805001ec14001e080676f007780804e0800ec3118094803c08052eb015c94803a68e81800020806be100129480240b1524003c34ef44002a08072d7008a2082ca080ae59001b5c803c16ef7401140965259000014800c095795b00001c8028080279503d1dc80060800335687b88802a0987240002026120000a08019a30114fc802a05707801524db384002433086c00220816d2900013880300803daf000d98800208029a706d42c802408030550017ec804608000110800035117db100840806317000528801208001cf080027700fe7d004a,
  0x803cf100072c80860af138006608000b50425a4801c080006d08002f90db12d0032080468b007de08010087c3150000c0817a0800653007b2480a208007610061c8800e080009d080010f40b8e5002a0800923003c28801e080226300175c802a0800b57004b68804e0c763c006c04acfc0060081aa0700092c809a590d6001920800101080029500fb0502e20800c73006a98804229912400423b7bd0000808003731f3d60801008005bf775e008044034a4800302beb98000c3b6b0000300806f9b005960806664dc74003004a164001c05cab40024089d9c000e09b00800060802cef001eac80a886183c00c4029c7c01580801849001ccc80424b3640007092856001fe2471c4015e0800d8b0012e88052080078d0059dc8026458b48001c08010fd00c0008038808490001202f73400c0548f7400d8080134500247c801c08ea35b00002482e86607140066,
  0x80014b183c308006615bdc003e2e5298005408004430800821004a2100c40812599000d98803e0826aeb00023c8184c7e1740050083a6930001048004b76e4c00540800aab0386ac803641bc08007808b97110000188098080283f034c78806014354800ee080667d00071481c4080b3930021d481ea112380008623f74c01d208008bf1a7570801808007e100222080503fbc00001e0800cc702ab6c80280800419018e1c80380676c400340654fc001208006f1004d588050465c5800520418a400b008004d500658c80de3135f800960b354c0046085c76d0001e0800c08006d9013878803203985c005808003770062348044080072700293c805405d1940010190704001e7fa17800368496b4005607e9b000247496f800760810da50044c4854808149ef000b24810e97c55000a6082dff10001a480d2b97e40001e08001a503690c8018,
  0x9cd204000a2446e00020080c4f70081a0801c0801c1900fac8801e0bcd54001e1d001000c8063a60005a107804004e0419f0006446ba3800f008276610005e8800e055864003c081d84b000b1480b45db9cc003ad2aa2800360800cbb0c77dc8012080033d02f928802608044bf000cbc80340821e4500042c8078080028d24f56480a2080116f188c408206a42c540358080187f0020dc829008005110089ec8018080457d00065c8072080011967cf90c046082364100009c800c42513c00124ccde800388e9af80042084d86300013c8010073dac000e177b48010e08038c5016ab4806408035810005c48006080035b7938a880200854ee1000038803c0800095080023301bfb10006814acc001005c2d4005a0898b002d84d9f60014802b2f002a2022c8400360800b2309a2208024080685d011a88808a030d8400e2080009d08000c5018e410018,
  0x8001150488c880400812e3900010883aa0821119000184800c080107300730c80300f65d4002e08004450033f0800c08000470800049288b89002a080426100168c804805300400ec1dca04008a080274d0926c880640368a000060800653029dcc802408011a70038f48030080d46300195c802016e70c003c01ca0c001c7092540084080235304a40c8012024030004a05fbdc0084083cb0b0000bc80cc0800f531b3e3c81da1ea76802320800e5d1a154c812c08015b5003d8c80240800d85023c1c805008084f70079f480220807a9300d800800e08000830800329093705002a080031343d7d080660e408c0010019d64002a05a2d0002a085d637000084805a0815f3d002898806c0800065949ad0803c0521e8004e08a9f0f00006c803e080006b02d320802a080189d04234480dc08001f30c4efc809e08075e50004d8804008031210470e8803808006790693988084ae83600264a8df5802f408006110036b0801e,
  0x8011f50840d880380806647000248823e169044048c0805a950003e4800808af49b00008c8022080079d02bcb0800833aee00048326a500042080349100134c80586e4ffc0072065958003808001d308001f701b6b900360262cc01ba086d451000138808608051b9019e8c803695201000b2d7a30c000e081827b0003b0801c08007c923c3e8801e080022d01cbb4806c0800fb500648c800899481c000c02ddac00180800d1f001c0480460807577000c0081c202dc0c03e608045f5005330806a429cb4000201f3d8000c081d3db000d40802a01e0d4004e080091d0c1df0800c0789b8004c08004c1105ea080680801c8b001210803a080197900327c805a097ff8000886ef48003420925000140ec2d8000ad7b044007e1e0b580002145e4c0052080229d090c30816a080834d000e8c81080803899000784818608005bf038c6081000854e7d0002a08074,
  0x83e41f00011880fc08002c500d040817e5d068402d0080073702c4b480183bb4ac0252083df001020808bff00477c8002080421f056d98803032ecb800ae08018df00bccc8042894518006414154000500803dcf0406a0807608001b75591048014080e375000a0c801e080095900af90800608989d700002c80063fa9a8005a42269c002802d6cc00263b0f080004080019910f320803e233efc001802c55405b0394ca4002c080a0db00083c8028027384001a03bc9800045e851000680801d7100256080480807c93002570807808acd8d00002082c408007c318d2e880100bc83800186552d8004808006792552588054080e34d000150804208403a500054c80544b36cc011c04e43c00765204400078080006118fe70801408fba5f00002880340800a7f44874080380807ba1000290801838f3e0002808018b9036c3080200801da5001f108004,
  0x801543091518842002d8e80242a7fca402320800089252d80800208eb46b00001c8028028c740002c79768004208035bd00051480041e71f4003c08009e300c00c803806cebc00220850de90000308024080f0bb001338802cc22f3000182566a00018a38d7000520800c6d046e0c801408107e7000124803a08003b939ce108008080085d0047e0803c2756c80016c6129c005a03fb58056402970000f208016db0048f48042080010f08001d303c579001c0ed060008415f888003208001c9008df4809a080031d0978c082160800fd304e15c80e0080075159e4a4802a08afedf000080801e51a8bc0012145de0004208001cf08003a9013d1500187fd3ec00160800c07062040808a0802fed0137ac804208005a79a3398803e0e24b4001e746210008a080c7c10005bc801e08079d900ba2081142aeb48001208148310001ac800a212f400024080399100b2388020,
  0x7d4b0001e0968e3f000014803c5841ac000c0801567016f9c803a0807385002670800e02e394003ac7bcc00024080030507c1b880aa080015b7cddd4801e1a1de8001e4d705c001008012bf0180fc804206d128002c5a40f001f00667b0006808000fb08002a503658100100803ebd05cee08008080335f0023b0802a08aa340046080d523001590803c3cfca805fa075b3400f80f439c002a080038f1156c0800c470488002e080110b01ddfc80186e8a7c002a04e0d80062076b14000606e4f800dc053c40000c08069890137b880025a1d2c001e18791800420813e65000284804c0277d40062080871d000838800a08006a36fd37480b60625b8002e080c5fb0072248012033d98005c080010101b8f0801e080082905b874804002301c00140d0ec40030482c5c006a06bdd8008608182b10016348142,
  0x2f19c002c04003c0016081bda3000888803608002bd0055448038655b7c019608000ef0ecb8081401892000016080041b021a14803e0801159118b588022085f76b0000e482ea55e5c00118080006b995e5083260801915000c94801c08000ad154a7c802c01c1140016896748002408000a308001b70558c100140808eb10022d88016082e04b00069c8002080044506ccb88006275b64004e080183b0478c0801605184c005a080043f053520802008001a5017da0801e080142f002aac805807ae2c0008080c42d00013c808804920c00ba9043e0005008163c7000c8082500e95e001aac60bdc047a08783650000a8803808000f104ddc880a0082053300007880300801139228ac8802a08068e1004fec801404ffc400281dbe9c0026080013d9cc47080060809127001a84801e080391d00bc688042082e87f0002e4806422b564003e080049300572080240800b89815fa88042080074f002ac48042,
  0x6255c024c08077d500599481be0801ad5151c78803a08023e3002e4480620a03c0003627cdac0094d43acc012c08000c5080022d01c01500604e36b400027cf790002a080d17d00043c80100803b450012b48006082d341000330803608006530037bc8098080b9ad00277480de087d2ab000038804c0800c9d001f20800e25309c005a0800d1301b8b08094080921500e358811004d998005a08200270000bc8010258c84005c3f7c94001e080e2af005140806408013810080e8802a0801a890077f480b60800419036fe8800659e4bc00040806e8900063c82b808deb6300003c80860800923008948804c0800aab49dc7080ea67262401be107fc0004e16ff4c019e4ec6380030194d080028080448300859881744cf2f0008a080085fa65aa4801e080064dd45800800e08165650017548094081a8d900018c8014080236b000934801e0a3334d00000880660800a67003b84803c3ec6cc0004,
  0x2af7b80022080009dbe3e84800c028b0c007e0e4cf0008c08003f1d47c68818a2500d402f4080062f053afc827008007e16074c4800e02bf400016354c24001202fc7000d4085efdb000028806608006f1009884804201cf780066080013d08001c9029c5d00340801837120aa48002080199300f3408046080005308001d342393d006e0808cf30007e88078082f6dd0001d88004027120000e98bd1400420802a83000d4080be6013ec00980bf7d4003608024bb00077880a8147d88006a4baefc023002797400fc080259f000f1480e842096c01283dbd0401fe080d4830001d080fc080326b01461880040809c23005250801434ebc8005e055f44005a030f78003608048470004bc8056080a76f0076608046073fa40018080862100024c809810003c00120800ad987ae508010041490001808073c1001500808409020050000188036ace38400c0,
  0x8012b903e6e0802820c7300170080161506d8d0816608005cb0100ec8006650f2800740800833004330807004fc500014103688002e2b9d040020080026539a7248070026d0c00307b20dc00268d1cc00090080001f32f120803c0807187000638802a0800b8d005c2c802408009f500ae74801c080d82500101480d21f61d0010a0800aed01df2c8072080023300b8e8801008000fb080023b011719001a08000df14baa480344b8cf400f0080017f00e55c83b66d733003b8078540003c080606b00079880600814233001068805008000c108008cb019a79000a01bf6c0062080917b002650800c02eec8001626853c000208001070196a8805a08173d7000d1c802e3c1248003208020ed0cf224805e080509f026ad88006080028d040efc80080800e3b05ad7c80820800b5d02f0288014080597b01643080243d3c78001e0808af500386c800a0824c3d00013880b00801df9000cf881540800949007cb08044,
  0x38afc00547740b4000e0809efb003878801c080248504c5908030080fb3f002250824e080013700ee3c808408259ab00049c800a08000713bc1a880140293b0009abbb77400240598bc000869086c00060802b33000ef8803c080550d005480804e08005ad002e1c801c3e54f4003e0800119cb67d0800608006b9004c24804605f92800180979ba500001880300800757006978801e08000c1080013326ceed00840829a2b00072c8030080021d3286748032080098f3e7100802810d3d003f608052eb017d84810e08dcdf500004884a4080022d65b1a080320b8676d00000480060804c1b0325108024382bb8000408028d5012ae0801ad6870c00300bc4ad700000480700606b4000e08008410047f080600800de500b6f08018080055702d8e080540800be117a6588012080017b7d9b3c803a0800ef909372080a214efec005a2d205800120824d0d0009b48014080081505afa48034080b7402940bc28c0296,
  0x2a169800260284e40034084dd110002c48032080042d12857080041cd238005a0801f0f049ca4804218b970007422ad58061208018fd05abb481bc0800a930060448036080405d006f20800a0815605000204801408003ad005404801c1e62ac000c01a994002a08011f500dc80806e02a67c0022080c38500036080600843a0f00006080120803ec501571480840801c1301fc2c800e0a3eb17000008803c0800761004ea0807e082677900005c806a02607000720340140012080c29f0003188002159a7c00a60800abd013b7880b40af2300018080035b0797a080120800b230019ec880003b5c40046080038f9e83b0802a080180700a524800238d278000a08256c100036c802609be46d000008805808da5c7000078801808019330013c8801e0801ead0038c4801a0800a7501c22880780803ab7012ea880300801567002a68801e0801a2d03e794802a0801c2b04d968801c08000430a8bd0801e080669b001e0c8024,
  0xb4b1c001e0c777000020804e2b008f0c805e131670001a058dcc0004081ed810000e480c8080b0bf000164806a23cfd0001434feb80016080a3ff00342c801e080009d1ccfe08008080f3d7001e5080900804ec1000a1081a208005cb0bc70c806621c12000320804555004fe480580800259006e9480966785a0003c080f01d000b28800601f104002004dbfc003a080150b002c58800e05ab9c005a080074b001e388088080015d09112880180801a6900b268800642a9bc005c1b0ddc00a23eb690004c232608042e06a7a4026435a55c001e08004691666888082080215b107c6480080a6a0c0064080276d012edc803c080016f0b1bc4801a0803ae5002770802e081b13300198c8036080080f036f48807e08002f57d3e448026080006dca820080420c1564001c1df1e4007e051f7800f608052450005ac804208001df193cc880020806c7d0014ec8016,
  0x83490d0003d880bc86c740001e08013ff27652480b208054df01b4e080081ef3d0007c0809ef5003708800801fdd80012119fd40042081460001ec22f8400220802c0f01a0a0800217d73400a80d468c0040080038f003f548026083b8cd00014080be5966040062108d0000464184ac00c0d91ebc04d60acd980006d379fc005a0674680042109d0c0034256d1c00140800233007edc808e0a8af800502e5698003c085fcc5000040800605602c001e18b66800160802fc303f7d48026080134315dd80800a83e53c006e08078590153b0801608006f700267c800208000b308003fb0518e1000a09f941d00000c80600826d530001a480204d39cc00dc080340f071cc48098080c9cb005e3c82a62e055801f21d266c037e2424c8003a080013900cb94800c08000df080016f010efd001208091850001f8806c8270d00012,
  0x1c2dbc004e080037701b7508012087ed9d0000b48050080115f001144803c2b24c4002201c53000380806859003340801808000e301ef1080408b773000f61d81c4005008007eb006064808208021b3081f0080060790a40008080025181529c807c15daac004e08001b7382110804a059da400c408000f11b7efc835a08000c5262f808002080094f00213484380801a6b003df480220811ec900046880a801a2c80056b816b4007e53dc10002208006d300456c8002a11b980030538ad800165509ec012668ef50005009e030003c3ffad8003c0801d35031760801c0824ab10006a880203edef800220804207057c3c803e153998004e080240b0391dc80047493640012080015bd92060801e080006d1ef4ec8032100002f844b808004056028009625f44c004a0804d59002db8817808009595a9258826a055c8c012c138a8c0372,
  0x8011630031b8811e08046c9011ed4807e081eff10001e080780800d1365757080020f6614001001b024000e70eaf0008208002b306e274803e01d9b0003a1f24ec003e08005a702a88081bc0475a8006002ed080270081413d002df880824faa6c002a0800dff0d60b0802006fc1000100804eaf000cf080964b58a400d82d6ce40030080043f351a1480aa0ec92003221d828400aa09bb1d100000880c408026c9029400803609ea2d300000c8008081fe7f001034801c23be3c003c3d917c00180854a5700006c80b0041bcc000c08025b1001ccc801608013ff00270080060781a40050314fd4007c11be24011c05011c016c131cac00ec8e40e4002209bd3000020800097080014b037f3500121076780010159b28009808078a100197880a2085acf500007c8240026c24015408000a7320d2482300805e45000d648010,
  0x801acf123edc801e08888fd000078806c0801ad700255081d602c59401aa080321706f730803c04ba48000a0bf214004e0801ac90048188006b14dac003e083c8b70000a0801e025c9c00160801f67069dc880300854c970001688012080d28b0040d4802408000b308001fd01c38d001e0863cd3000030803813f880002277c6c40144080021d0bebe480ec13d76400406d40f4003e6401e0008401ed78003408000ad08000ef0822f10050080352d031e108112031bfc008642286000e449c11800ea0546f4024abfef5000687b18a001780800239a83090c1560928e5700002480b4411c24003829d9dc009a2863c8000c3afe600032080020b337244802e1000043736860804818d7d000503d5cb0001e09e11400427dfef0001608017c9008afc802a02f3700080315f1002620800fe9000ec4819a2da2f80030,
  0x5c862c004e083328001a1d9d9400b80800239032b8c80ae0800c410598c8800803653801fe7c5c0401cc0800d0f13f59c802a080009508000c71181a10006081b9dd0011c4804277511000440802a6d008198801231342c00369f0f080040080315d004ab880660802273003714806608262390007e0802a08004bd095f948060085029700003c806e08001b10324b0803a0800257069204800c84f33c001208000112442008098470630008e08004fd0147cc80d8038ed40014081a5e700019c802e03df8000327f65ec0010c46ddc003e059a80004c0800373027138805014378800540886f5300002081fe0df2ac00f60801d71094a68843e0804c5702156c805e404b80005c08001af060608800a0803401046dac80720e72d0003606c23400180615b400780292a40026082132b001298800c08020ef000b20801c329358017c083b51b0002308046,
  0x80020b08003b300ab1100a681f114001e0801147288a98801e0807f870163148002202b98000a080013905e7ac800202f1b000f0022250002208003fb6e205c809059ed94015226ced804620ebf0c006408002a106b22c801201e708003e0cd701700000480160711300018081d4050000c08066d3b7ec00201627dc0006212a98000a0801115002c94802001a89c005408002bd013444806001cf0c000aaa8f980018a95be8012809de68027a08008bf0022a48032080026914db00800a032cdc011c021bcc002202bef00002080a8c70054dc80c6080f2b30003a0804e080005302d49c8028,
]

theorem S0 : RSFrame.seg 52065273000000 52065273997580 0x410400000110500114000114100000414410014411145104041441511455451455555551555554555555511455455455455554555514411551554554554515555555555114455555551415555455555555555555055455551555555455555551555555555555555555555555515551555554455515511550155455515555555555555554555455555551555555555455555555555455451555555451555515555555554555454515555551555454555555555555555455555555555555555515515555555455555551451555555555555555554555555555555455455555555555555555455555551555555554551555555511555555554155555555511555555455455555555555555555554555555555555555555555455555555555555555555555555555555555555555555555555551555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065272991808 0x0 D0 7582 = true := by decide +kernel

theorem F : RSFrame.finOK 52065273000000 52065274000000 52065273997580 0x410400000110500114000114100000414410014411145104041441511455451455555551555554555555511455455455455554555514411551554554554515555555555114455555551415555455555555555555055455551555555455555551555555555555555555555555515551555554455515511550155455515555555555555554555455555551555555555455555555555455451555555451555515555555554555454515555551555454555555555555555455555555555555555515515555555455555551451555555555555555554555555555555455455555555555555555455555551555555554551555555511555555554155555555511555555455455555555555555555554555555555555555555555455555555555555555555555555555555555555555555555555551555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065273 * 1000000 ≤ n → n < 52065274 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065273000000 52065272991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065273 <= b) (hhi : b < 52065274) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065273 52065274 RSData.cov b hb hlo hhi
