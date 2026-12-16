-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_29_b52999747
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:48:02.057617+00:00
-- url     : https://prove2.me/submissions/a682d777-ae10-4439-875d-279271a6630a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999747. Every even n in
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
  0x8002b3337728806c080804b0017a0801a072fdc004e0801877002e10802a08005f3022ab4802803f90c0026080335b00e62080c4080033d016ed8800c080079db281808324d77078002c080015b319d2085be08005ab09f1ac80040804f81006c6c804e04ac400030086820000601af640036081ffc30000a8802c081ad590008908048085b10f000100801006c2a0004a08022f7000a4c80181ffbd40018cc0a9400482a9f74001e055de0004008002a105fa60800213973c001c080183704602c800c080594d01c9bc8002083bccb000688801c0800853005eb0800c0868b010000a8801a3c2eb400160390a8005008005819896a8800a086bd0d0000b4805a0267f0002c08153a7000e7880a0080013d37beb880560801db3005fb480342f9f3400020802cb7007480803009d5a0003a080042500d7dc803608002d708007bb005341006c07876800142a7f400088184f50155c,
  0x805a1f00035c80ee01f3800050082c9b900026080be080004f31409483f80827e9b00047c80100802db3003f0c802a0804417014700800205c98c006a080b76d000ac8800c08042550029d080660406a4015c08097eb002cac82240227cc0004086d0c1000024801847e23c00180801af3124644807405f3b4009c04d1bc00240815cf10000dc800408002dd006f3c8026083426d000220801e08208e50008ec80300801aab064f3c8022c384c000560806e330037b480400802e970006fc808a26040000840804609011808802c7750a0005222e444000e2d196000420800a21029be486a224e228001008000e5011a788024130dd0003008001f701209080742511b800040a0fe000500800139138340802e083a391000324801208002398dec40803e080637700a3cc804208004cd334b408040080448300f24080900804fbb0011a0805c08005e723354880d20800c6d00eca4800a66c510003c,
  0x81204011c1ffda4037608003cb004740804a08002339002b48022c5791800a207cca4006208823310000e0802803a650001408001f701850880102108e8001a08001a3021d5480400976fc30000248056360218003a56af9c002a08680e30001e080c60942c9900000c810a34f400001008000a308000df4f09210044069c6800100802f4d0059588008216db800421a657c005a5e387002f808001bb0774008006080553d0063e48008082248700022480a20807877001b2080a00803bd7003120811c0e1fe801ba08831070000b480b49d821c003c080f367000294805a32ece0000209c385f00001c80060a8170002a08d58b90000148022080728f0016c8805627e944006c080588d00abec80cc080035500874480a20820ad30000f8801c162c60001204e0fc00b4080092510110c805a30912000088c4670002a9de2fc008eb979600062,
  0x80422f00376c8172a39d100338081eb2f0000e080607e4f60001008000efba36008012080e1ad00036c80a40800e4b010a8c80302f716400160d8d98000c08ce6230000308038080016100d48080280800f17204270807808015b5255e40808c0801b7316ed8880340800dd30246c0802a310e54001205d588001e02f5d4003008eb84024207a3a80130080170901b58880b62fd22400400543fc003220ada8000c086ec1b0000a08090517e40003a088f8eb00006c8156080327b0020a081b808038d501fb50802408000833caf28802209a8b0d00000c807e22db98000c08043250003f0802649e544013e08047710078688024a8460000062b825c006c10171c0016040bf0001e080a1c300864c81ee4608c800780a0a121000008801006a9c8000c0a29f000c00998d00018080277707e600802c080116f001118804cc65a300156,
  0x802033000a08800c0800035080005306abc1001e0801021008ea4800e0802089022a7880461e4b6c007e080465d0004e08018080004908000b51e65d1001a7122740006080243d007fd08016080264b00204c8012031ce0015c0800b8da16628804808010fd0241f880a8080ba7f003ee8804a08013f30b933c8012080011b03f6b0805e0a71cc006cb828dc01fa25cac803b80807ed300f528825808000590a95d88008b0b1780072a325840028430fec00260800a7b723238807c2461e00036086a96f00002480020805df1006d108070023130003e6b338c002245b97000660809ab70006cc802608029a10413f8802a08075b900337c8028035d540072377af0000816e0a000100761400084080170f000f78803216c4fc00460800aab004c6880b4082aaed0001e080080f83b000a2026f5c00580791ac006e08011692c1400806008006a304bbc0807c0804133005868810a,
  0x2a6b540024080082944a55c8190080103d035bec80360800a9306262880127d43b4002a0824797000c00800e7fb4dc000449c0ec002a062b0800140803d970064608096b4190400121a9a1004d40806ef300060882a008523990002a88022080008304bc0c806e0800175016808804c080004f080006b0c3691000e0831a2f0001e48004051084001808056b1001e24804e0800061582780802c0b5958002259add4002ca4d0140078088b40500001c808802b9a40032050b8800463ab8dc000c08001a302e914802a080189d01b450806c080186701f1588080058018009a0800581013764801e084009f000318801e0830abd000324805a05c8f8015e0c70ccb00000481fc08000fb0738fc8110080dfab000e3c844a0801c33001090806608037a3001534801003a284008c0811fff00014c8022080089b0070688002080145922c664802408007510041b480361e38f0000a080467f02d81c8012,
  0x63d14004e0800c2501da60801202dffc009cafb03c001208006471124a0802419f098018c0f8c4000fe07cdec00820812ed70000c0801e082640500069c80c812f7f4001008000e5015f248006080018d0097688008078518004ca886a00072042f0c002a080d211002148800208043eb00040c801208008e90067c0802a287df4001e6d4e90004c080001f08004cd0e9fb900480801ca30009d8800c2a2fd0001e083a15700039c80a80800edb010b6c800209cf2000be0809faf006da4803c0806fbf0023c480d80800e7d0c03fc80206e925401a8080042706c77480620800841b97a18860654c29c001008019a3000a8c803203270800360800e5d0011fc802e080008968b7d080680478400058087e1f700009080140803a51002d8880827a76e4002602ef18001c08006d9002e20800c081428b000348807208007796f9624802408b70400303537240038,
  0x241b7c044e326d300012085fcbf0001ec801204729800541fc1a00050030dc0000408004ff393d68805640ddf400040805d31002784802008366c00ae02aef800040800d2104bae08054080d50d003df88014454db0004e02e16c01a80803d210060b480300804cf3021f3c80aa02e030002ab2c63400c40802d1f004614804e08003e5023e08802c08001b1104260807021dbc0018e08349a500022c820407dbb400427c8248001c04026000201db6a0004602f76c00aa38cb4001fe08003550106b4801c080b8f900ae54801440af8c0010080068301551c8032080005907df20802a081074008203f8b800b4081392d0005a081a4065478000e08013810028ac8058080f8ef000144800606c180003602e3a400565aa9b8000c08092a100217080042afb58000601f20c000c080428500077480b4,
  0x8000598a534080440800d8b35aa8880289de168003c08001d318a7d080027e3e840012080151f042538802a037a8c00ae01b57801801789b8001608039e50102fc808605e5e0004c0825a0f0000788002087afc0060029494002207a4c0001e08016e5023cdc8042d35780008608088f300c7ac8010c9107406b40b5d94007408004d50288ac80580801de1002a5480480800611014f6480a834127400248a3534000608003ad01b4e0802a080490d0058bc80560c33a0001e0801e89005ad480280800823084e3480680845d9700009480060826a3d000718808242a0d4006e0a4ad5f0000088054083576b000290800a08002d708d0848002a10218001c08000970e78a080200d05a000420863e40012040238000408004e1cab030801e080187f003fe4808002de74009645daf8005e080006b08001fd03e76d00420800fb323c50880a4071900008a,
  0x80016705ea10800c0800137080051101e229000c08020ff0b3b8080364b4b0c0054080e431000444800608028d5000c60803e9c0284001c080e8e100045c8092069068013c4ad7b0000e080038b02a5d480360830bb30002c8812c157630016e08084410007f48022bbcad0002409034802c608b605f00001c835a024818001002f598003e0f96dc0052080312d008ec8807808000530ead388096080587b008a24800c95226c0032d3a7b0000a06e55c001a08000ef079bf880340800101029700801e2bf44c0006080b0690004088042200000764f3748014124fac008a02831800a00d1568001e95094c001e0800859030e4081560efba4000e08009712ea998802a08044bd0008fc801c080046300860480902d849c005c96d45c001c08002f501695c8060083565f00006c85f4080028d0075cc80480f3c24004a082db2900065080361007bc00b2,
  0x23edcc001803b20c00dc49475400660800883015b4080bc217cb800640800c8915d200802606181400582de5d400020800097023f0081267d209c003c05186c002e0805e31002ee08200527ae0017a03eb34007608004a300ba008006548a5400b40800025142524835c08204490001ac80603af1740030060794004008011d10de2f4803002a3b4001e080249b05629880303bd9d8000c080009508000b39be561002a080013902df84801a080673f0085a88004ceccd000300815dfd000c3080660887a450000548006125988004209ac51300000c802401f194000e08004c10053508022a3095c005c0a2ae4003a08006f13dbf00800208006cd01421c8070080507101134c80800816b77000b2c84da082234f0000988240080365906d7f8801e086fdcd00002c800a0616f8005c08000530800059152b610030080032b017180807811c63000046a54f8006c,
  0x8741890000b4806808177b3000304805807f674010a436df0000c01d7680180258718004c18a380003c0800293009ee8801808027550328f8804e080059f002c6480300cd80c003608318f7000270808c5d7658000a0ac826b00000c80060236b800cc14d960001a0802a6d00116c80400374040038080d37b0003ac80640800959008ebc80480264fc028808001bb01647c81081ac61c001e080008b070db880440843163000440808a082fd9700080c80180801229001fc48046034d70000e08000fb1f454c802809327c009cc81e4c00720814ad900352880ce070d440010080021d01cee4812e08154f10002b0804208005cf008644818a02f47800380d0078041a0c58c75000004801003c32400145be82400cc05daf4000c084634002202599800d8080010d32c5f8800c083eb85000150806c076188004a083afbd0001348018,
  0x801433000b88800e0800b510094b480880804c0f0022a480262d86f0002a0c4274003c03559c005403ed3400ac080149f00bf0481f20839ea1000360823a1ee424001a1bae98008a0803f650034fc80ca08002699f0ed080ce01e3d40238036bac00e0042a24001c08026b30031ec803c080025f0800407027ccd000812a34c002a08073df000cd0805a9085e40016088f89d000030801433acb8003c0c89f0001208020770cd38480165e932000020800a575f8514804608000d32ac630804a2da5d4002208016cf05797882b20a08e40168081490f00233480ba08001010800871013c51000208004ff003f5c800a080da7d0008e8804e0bdd2c003e0a38e0004045ea600014ca88f800360802fe7000f7c80421498b8011458dae0008a0b73940106080010f11238080320800047046564823a3be7780126080045501937c804617e0500006,
  0x801b9110d620801018df80059a03d16400363704a0004a157edc00840801d23125d9480041eba84001e080006708002770c6001007808007f7001fb0804819a28000682f5090000a080167519ec3c8026080454900c1f0806a080002f290c7c800c080050b00acbc80a27567e0006e08708d90000f4800a080038b24be5080300b7b10005c0a8c98001c3033600032080224f04a45c80340800fe910769480080803b230015f4801e03f368004e355db4010e08000ef19cbb080e80774c0000c0802c59000768807808192130004c8804e080085d007d64803072a01400023806f800040940db9000030803c049608009602de34002602a340028c08050c9000f18826016df38011e0850773000144804896ca4400501c29c4001606465000080800de700e9c0801c080010d080049d014599000208323d700008c80343f8cf400082a853c0022,
  0x315640006b891480024040270004208080a50062d4801607ed800006080204700930c8054081f26700165c8012080020b00d1888008252a1800220a8784900000c802017cbe40012082896700007080d204bf44002808dcb4003206a208001c1a2f2000e60800eb9001234801c89d624003c08003ad08006ad008e2d000c080002508000df16c525000252c958004e080051b007814803a080149900235887021658340084100001775bcac80923042380022080013d04e57c80060ccd0800140805b3d001450800a0752c40020080143b00b78c801c902d9c00480800ffb086004805c0badcc000608019db00b450802a080092334ca5c80060804c93011fb080180801dd701dc208012939f2c003c19dad4000c043bc4000c2385bc000a03d44000300a2360011027e2c0000608010c1004dbc80d20800ae70064f080e478ad680114,
  0x8001a3076f0480520803e810109b0803602b11c00560845e9f0000b880220804ded008ae480d4080385700ba048016019ec0001e0bb32c006e0b6c08001c08000c7d4e590806282a68c000a083f75d0002b8804808035a100c468816a081d1e3000d9c8012080479902f710866a109ee4002608018d7032b90801c08004e1560718801408112ed003230800408014210081a880260543940028080004708000f10b9a3d400c80d924006c080052900ea2480680664e4002208084830003d8801e22b02400141e95bc00420398800046080006508000ef0d6495002602711800421238a400460806b230004688020080009d01911880b20840ec1000114804a081e8650001a08006030d8400160800035082848808cbbda50001e080109d00265c80460807ca30054d8804810ebe8016e0802f450005048296080082700db10849602ba0400440e5c1c000a0801633091638801a081e22300178c8018,
  0x79ae0000c0a7de800fc6d2010009c1580d800480800371004ce8802e08009a3007584807e0800dc72536b0804aa09bd4001e0e68a0001e08888c002e0800061122bc880240801a6b20f940813a02d6bc004e0800aab00685082dc0823029000bc882920a81d400b008002ab2df2b480540b9850700000480164b5520004225e50400661acaf0002a0801c13000f54803008019db0045cc804e08011d71e96008008081dd5b000110807008069830004b080360805bf1002a2480303e6274002608002a5080035b00651900160803c4f0101f4801a27191800360800b65006c44803cba0e0c00300801b6b00597480120801d3501471080be04f5cc001e080289f00aa588632080455500f07c806c026c6c00280815ae7000b9480385fe01c004209cbd8001c080001f079ec08026080283f01c08480c6037df8000c0806989006a908072080b501002344806a21a8180002,
  0x17c65c005208071c90005a08032080215b01133c800c075124000a075cf0001a034a3c0090049c7c00469781b0001208005993c7bfc802608010a517b6c080180824d3f001210806c08056d5009a888028080189d044a488084887ee000745fd6c805b0a170a8012c21b340000ec3dbdc00660800e71003b388058080035b1e67c8805a080c595000174804a080009d08006a30323e1004e08051790002e480220800035080007f0a5a8100c80897500006080092500878c801608001b1080041b021829003c080023b306fc080301e9f60008452a08800200ace871000008803c48f520001208004099ef194812c5ca9ec00a008030950907d4801a0802a6502743085e008017c90012f0803c08001d301cb488026471d3c00540810e1f000f44801208041cb006ee0802e093bc5900000c8024c1fa94000608000c1667bf080146ebe280004080398b001b0080320803ab7000a9c80460dd9100038,
  0x8000f11a32e0809e0800fe90052548144082e9a90003c484f20804b4900d9d8803c080021d0223408028080fa430003f0802008032c900e6f08028080005302bf20800209612400c694525000520fae3c000c080869900ac14804a080058f066a008028ba9e7000240815ed100013880800c76e8003402c400004e0511d4000808002f505af8c8040080134500e79c80420812785002670800c080676f023658800c08016ed0458a08060554e20005a08155b900012c806c0800751003324800e08025b102d1e880060e05540016912a8000200800e1d0ddbc08028083008f000150802a2fe26c0012080094302a85880960823a2b000594813e159690005a080013305a65480480bf154053a67f9f800e40800305010c50802c130dc8004e080008b08006d301b1fd001e160760000c080a6f1001f58801c080060d1284f0803e1a6cd400c60801357033ab880540829767000e20807c050d180032,
  0x28639c000a080391d001a40801408005ad053ea8800a0800b15015edc804a08071330179b08036362adc0018080045d00388c80462029f8001a1df83400360800191008f6880a201bff400180800a3111824c80601942b400300800d5502345c824a0801e710103808128b9d410005a061a2c000a080edf70044b88060081ce7f000ca88014b9668000820656940026080645d0018d0801008002a50596d0801a630d1c033c96a3b400fa0800f2500b0708096036a8c00ec08022bd012bfc802408030910074a48052072a800048566130001a0802cdb000f148034038f1c009e08130190000c8801c88bae0000e71b4540066080469d0491a8804cc5fee00050080c547000640803408001b70670c88048080010f4c5918803603f3fc0006604bf0001a08000e3080013d05e90d00520801e6d002028808c06dfa000ee08015170ae9fc80020d718000d0,
  0x27bd4000402e83c0056080136d3a46c88010080003d08000612ac8e900e00809e8f007ef88016465924009808059f500287c80120802e0700a898803474cf40001e025194001a34be500054081e0e90000988010080003b88ddd8801e2d156c002008002ab08003b300571d000c0802753054cdc800a0518a0002608000a30800101022a75005a08004b12b5f2080b277a3cc004842bf1c00ae18a890019e0800dab0021cc800c080003b20eaf4801e080042d1d5380800273825c00240dea4c004c177d440144093da1d0000248336082505b000348811aa8738c00500826f0f0000ec80480842259000134809c08000c70172dc801e08cd2310000508078ddbc600016080314507ce6c807e080394100ae18801a07d87c002453cb040012080346d00c0e8800c2f080000300801efd17cf60801808000950342d0802e081058300048c80de0801b3707f2d88264081b3430003f0808c08002e70081b88012,
  0x8043e102b3408018080166d29447080104607d0002c1065980046084844b000054800e31715000640803a1f001128802008006416efb188078082af01000118803a0316ec010802c85c03800803d8500c02c8004029154003e080152b01bc70802208005a71209cc801a080109100e5788046080010d03d95c805a61fa2800300803fd3037968803008008532711b880b6731a44021ad63c380228080017f080060d0094c9401a020f14002a080051b005780800cb9e7980006051ae4000a080483d000c78808c08042230004d080420801c8d03a414802e546a50000c08009fd0018788002080052f02014c8006080007f03dc48806608092990002cc80ca8dcac800f60a1f0400cc080c839004104803883c0d4000a022740003e6598e400123f44e000340800ef9151398804e159a8c006e0fb540001e0800cf7007d3c8096080307d00165880c00227d8034e,
  0x80658d003db48372080119b1b569881a4202d30012008037490010f080102409900012080159701c02c804e080269b001d10800e08e443100002c802809af2c004208007e11be220805a0ff8ac001e02be30000c08002dd048768800608075d10138cc801aa2d08800360802197008be48082080055702cb9881bc0812ac70003f0811a34b594004408028ed0867bc804c0805dd7012864806e01c780001045df20001272ce4c00920801421007ca8804207d084009404755c01a00802333045af482201336ec006c08000672dcc9c800e0334e80024122b90000c080b3e10012f880120800ed14dc59c806ca06ad4000a088847b00004880fc08003cb35e350805c7055d8038a080a4c00ea0edc70003a080001f08002dd2912c5003621e070002408000c708003a905cf59001206e6dc001e08008f552dbc880020390bc002a08004fd08006fd003e91007008026c30ae7b08038,
  0x8d1fe80264436ca003640802b9700a9c8801466b0b0005a0809c9d006034801e080043f0211c08054084445500023880a20800b150071a4804c071bec009608010a52bd130803c0800259009678806608008cb03012c8048056de4006208a5c800580805a77000438801e04e96c004419f4e4002a1aa95000ac0800f430017b8802a0704dc00260f2668003a3e9a54001e082dc19000bb88012940d34002a0581100198080a1c500102080cc0270a800bc3ef8f000c6080120d005bfc82f208052930077a0810a065f2401740653ec00c002caf4001073a40c0048312054000c081a4c1001974801e0800089032ee0800808002772dc670801e0800161051874801e0826e3d000208800c025340003401a088001a080a079004de4802208892af000060800808004270080b080e21a9f0400663aaac00026d394bc012c,
  0x2d654007a057820007e09cc6400d608001eb0edb288146c93f5c00540800eed018ebc80340806e770011ac82ee0800053137100806808000970462b0800408001fd4e6c788084c5d120000e0813f070000ec800a08002570800529014df1002a05427c00025212b8001222453400300c97c400240829c290000748112029da8012c08023d50ca830803e09df59300001480120f54d0000c118258001c08046f9015420803e080075511033c8190080013d00daac809008122ab00018c857808011590123d480121c3850000c08019fd0056f8801008001a30195788066080191503be1480264b3340003037b7a000be74f73c0084080051100495c805a08000e301e9d8800207fe74003c01c49c001e080015b4e439080a608182e10009b4805c0802033002cec801c8628e40014080dd69000484802e080b3f900b67080140a19e35000008801c080079d003210802a0803cd1001254804a,
  0x800175c42180803204438c049e033fe00174286e0800fc0800a57001f0080760800ac1006c2480606db2c40018080071f00465c804808001bb414864803874dbb40126593c4800060a0880d000014801c0807441008844802a0801c4f0030c0806201d534000c4e488c001c0800251023724805aa30668007202814c004808000c7080011904cc2d00360800a67010d5880140eb570002894fc20000c08011ef008688801207fcbc00140315a4001620ad5001080cf7800018080265300a590822a08009fd0095448352080087103d6c88104096ad3b00001080a808017c900c8008004086fbc90000a880a408014b713a4b080d27ae18400b8104ae40078080af6d003324802606c5200016080b68700066c801408066010054a4801c080cd6300279c80120800b1b176550801a62eebc00a60803121010b3080442d20680006081b2c50000ec80a6080015b89cb50801e,
  0x2b23c0008c080a4210002088066087c42900011c806048fb8c007e081dad1000ee0805e081001500017481260804c8d0014888014080040f4b2270803a08000ad08000c7130b3d000e86f320007c0851e800d208000df080029502bbfd000c080146f0077c4806802149c004209fc68000c657740000a0800083080009d27dbe500bc080010d080019104ee45001e0ae8f8005a0802bf30105a4805459290c043c0819f97002424819a055e70007008000e30737d0805c0800265017a388070655cc800564a3ef4008208000f1080015d011b9900780810345001d88801ea40ed400180800b9b00165c8056080011901acc0808e252d8c002408003c7054f0c80204de39c001808026cb0099f48004080083f007efc800605d9d800c208005cf24053c805e08031c7000738801a309d1c000613f92800240e6050003c05dd180046a7ab34000e080587300f43080240800049137e7880460800a9700210c804e,
  0x8000ad08005110507c100420800fb305b914801e48c600007a7ef29c00120801b7f067778800a0e3f9400782374a4005a08000b5080060701a8b1026003491000b459df38001006d1e8006208c8b3f00004c800608314510007d880480800139016058801e08008c30026d4801cc97314004896641400201e3964007005898c0164c41ecc019c081d075000204801408008510c684481ce316a60006a40365c013a156668001c08003050150608032082ae8f00016480520895c0500001880b40801f8502775080300800067b7f51080080802fb300c940806403a4580108080051b0faf9880424ac34c001208000bf05e2c0800e08056ff00040c8066082dc80006aff7e400843bc95c003c310e6400b4082332700029c803a071bb0008c03ccf8009a082cccb0002dc80e60800853bcc2288010080010d01a74882fa080094d00edb480de080188f012eb88024,
  0x4dd48006e080393d003704804608006d30111008170080085f13e260812490e8f802b20802b330339fc806e0297f80076289bcc00a820a42c006c044f04010e74bea8009605258400780811f39001fd4805408000d30205748044aac51c000c02c0bc00660f9f68005a0803aa5004ffc8060080e73d006fa4804e08363f7000638800c0800ddb1112508016080017503b79c800c153414000e145fd00088080003d1e1b60817008005ad08114082d608134d7001bac80480803b9f001edc801801bb5401a42d564400e204936800140801f390191e08034b6d558002405607000201ec5300004335448001e041dcc00120800b8d12d908808c7c56d000460804c2d00df44806c08002770800293014ab5003208005810539a8801c0800b6f50487082ea080727100d004818a0803653001fc880b43ee62000e00800c618c5520805a0802dc50026148016,
  0x815659000224807e08086990001b883ba08027b90024ac80601d806c003090533c0088a6b21c00742291ec006c6790dc00040b4f5400240801c81007c2c803201eb20002a1c384c0030083861b00013c803c3eec6c0004080151700399c80a202b878000608000350bd54c8008c125fc0022080015b024318806222fed4000a080006702b11080140804639032938801c38049000b45d28f800840801615170160841c020b8800e40ce4a0003408032b3009288802a080235901388480b4080cdf7000e048030080ace7002ff480240806c3500096c80740801247000e5481c2080b9510059c880e4baeda0008a0800301080033500e72d001c8ef524000e080ae23000c3880c01e6de80012083a4a7000274802808006fb9498e480800863c370001f4805e0f9be80036080406100150c80560800e4b0210108030bc585000280e028000060753540006,
  0x1ddbcc0012080101f00f32080b808017f30036308024082341d0000788066028c8c0030080057700fdd4800c0800161080020b02427d005008349a300013c80648c565c001e080016f016500800c08002f5080047f010669001401b7c000c4046668000c08025bd005e20805c4708180006082bed30008fc8040080029300627c800e033dc0001e1ce02c00280d434c01140815ee900042c827208002c58576688406080470f001914825217bc08001a08014b70709f48034027d7400021ab538003009f67b3000008801e03b2fc00600801db30513ac802208097d30002b8802408003df006870800207a0bc0034080f8d7002064801a080026b008b90802a0802f8302db2c800a080008b080017f1f18c90002084014000c16dd8c0054084dc3b0002d4800a0802bf30015f0805a080181d18ec4c8006571ef00024080193100e088825a03685400e208062dd000930803c040de8000e1b98540084,
  0x100002baefc788044604780000c5b42b800a8a82f7800b80667980026d7fc5406ca0800be166efb8803e39b2f4004608069bb0090c0803e33f14c000608003c703e91880220f5db400620804109004ed0803408210eb000fd8800808004d5ba12c8801c08007bb04b780806e0801b3700bf54804603d7e80066492e7c0002038318004e087d54002e05d33000202049500022080127900750c800802b42c000608013690060108006084d5610001848010080faab00030c80680800c410026cc801e08008dd0b38d8801c08002811823408020080098900a300801e082155d000484800601d49800480801e8900096880a036baa8003008001b708001bb03b539001e08403970001a480260804cf1005e008018b80c7000780801855046ee0801c080044fd78cc880260801981008ce4800a177c480020a0ff2800ea097982100002c82ca01d12001c8ae2f5002a6,
  0x8055f3000810800e0c87de3000004808e080016f4da0a880780800989013f388002080003d0800043059225001e08060ad001b98807e08003f517457480a60800edb29a6c0815c080025700775885d00800b2901a478800c081cdf300015080260802c57000f14806c08333df0001e4801608000355ebf008026b1af0400720801ff3002cf080760802149000d5c8026080002b08001f7069b9900ae01a78c00463ac83000140d13c80030080033daa97688064080046324b7608030765900001e123a44001a080018529953080040800fa709a75880020801181010784801842808c00183766040232080083f090240812c080024b3d91b884f80806253022488800203400c00f40a28040032080eef1003158804c02ea70009c080733d00fac880020812ea7000134801e080b4e3000148802e081ab4f000f54800e0800b6f23a8608030080279b04e5c0805847b110001a0800ce3001ebc801c08005f30034d4806008001070451448092d55e40001c,
  0xa9a2801560801003318d8c80aa29c728004808009430332c8806c3c0d7001d4084b5270001a88088080436900c9d8809c0800095021a20813a283e7c038e080005958f9b080c208206e100106c806008016cf016bdc80100ca29c00680801583000ddc8010778a1c0012326e38002a082577d0003fc802008003b300703480280805eaf002844800c080e323006b0480440993dc0006056df8002e0802e5b082a348030386d84014a0800455006c78802008000fb08001070f1d790042080004906188c80660800c25008998808a0c5fbc0052d2f630014a0942fe100000c82fa048e8803f6394e6c0036080004908001f31f1d910050164e30002e3e43fc001e3dbf4800320cbe0400180df1a400168fc1d8005002bb28004e080038b0305b4801608000ef03d23080380850c00078080044563d85080360801db700095c8078077bf4002408001f701048c805e,
  0x805f11021e9480203cac3c0006b4c638005253334c001808002cf005ed48006081517f00070880a408f81000ba0804fb700076c824c080364d006e4480dead3f1800f0a9a1c800cc0822933000850805e0e44a4008c1afd94016e166ba00082059b44002408003f1122c1c802a080026900d38080240813ed30000d8800620148c003c088edcb0000548036313ed800566a5524009008102130021a4816008001f3421fbc81340806dc100043c8040080244304d4b4801e1cb378000c08000c1021780803850249000522b902c00bc08115f1001aa480286374640200080e717000b5c802a0800305080060d00d731004c85d928015e55821402380abc3a900000c801806d9ec0038d1edd4000608018670412608006080179502fe5480480abfd40034080c41f0047ac800e0800295015ac0802808519a7000150800602a3e40014080052f0067dc8022,
  0xafe63c01680f120c00a2086ab770001b08050932450000619165400605f9cd4000608028210b45c880660800059073fc481020807907003ae880ea0809fe50083d48054083134001808001c908004b1014abd001054530400384e7f9400120834ab90000588016080078b0ff444805608003294b2b70803c02b31800c614d28402441c3344005a080909b006ed08072080037100c444805c081b65f001f6480d046a124000208017f512be108028080010108002c502fd6100ae080c9b5000804803608001512e8fa8801a0801529003314802a0800083080064903a1b1000a08f980b00003c800e0273a00064080c85700037884229b203c00965ebef800dc0812247000510811608006d39a05c4817e080222b07d388801e080189b0a5e1c80120803ca70005288026584e9400e208034af0132488042066a44003e080007108000d32ee179000c0bb3c0005a03af3c003c0614bc0058080007f01c7348030,
  0x800095021a60802a1cac8c003a0293e80006080311900b40c803008002b3b69154801e0800827004770806042b3700048080691700cc60815e436b4c003c08032750460b4803608000ad1069c0818408026290d4c2880144f0ff000580800fa326dae0811c033128016e08003b9563c2c8016087c96f000120800c0807b71011da880061e93e4002602fbd000340811c1d001ab88212080018517546c80ac024534006e123550008e314f7c00323314f0004c0452b8000c080431f0162c080a80803dc900087080180801acf020040800808051f702b91080be080023328effc800c08014450195fc809c71811c006c11e53c00660800025080011b0c33c1007ac4cc7c001c0800cf100855c8062082250500017080c408048e5000a68810207034401200800bb701caac803e080427d00b8e88066080121d0026ec8012080585b001048802a019fcc00588c816400800b2f840028,
  0x806c97000f188020084878029802c7d801a00917a800460800757026304801813d64c00e41093ec00300804bf1007314801e080029300fca880e62bedb4000c02c7bc00280803437011964805c08006cd002b7c802418633400be080017f09f0d880120800301030d5c80de0800aed06a6f8819a08a7b4001808353350000c4801e044d980018152ac8006081669800f4080047f006420800208004ff00431c802a97d618004628a4cc0008080035f2ae57c8054538594002e034a5800500809a7f00020882a008045410116f8829a098ffc002a070e400022da8bcc00a8080b87500444c80482d9084001a0a20f8002267b414003808013492268d4800a1b6de000300800c110018c08032080010f080087101405d01fe0801b6b039e20806a08298b70002f480545e79c4000c028e2400123fef2800421e131400c2,
  0x8065b900094882c60497bc00460d6da0001e4ac334001a080016f80f930803c08926e300002880b4077150001c08004250047888056709184003c0bafba9000004806008003f500391c8028080010d21afd4803c08565a300003c80269d8c20000c0803e0f05afc88018053948003c08001d308004a901b2e1002808004810c2610803002a2d00044cf7178011808030550090d8803208053b900404c811804ca7c00300801a4d016aac84620800eed00780080541a4cd800068df1bc00327b1b28003008003fd007c28801808d2625000068802408062d5001ff08072035d6400880800f250022bc80ae0808ba9002340815ed269f4013c08054b30002c4800e09ca10001601ea44000e0837c9f0003888052437f4c000e9012e8004c08023590008708072081ce65000b4c80aa28b818010299173c0042080386f054b908168080811d0014c0801e08024cd0e1e148046,
  0x2188c00069384a000220803551000e3480020800abd00c4b8801e31b0dc000408005b361ec3c807e1c0ae800d207a724008408a500100002480660800bcbaf0620801208025e100b9f480020807825000bf8800a9e199c0018080028d00c69c8032080008308000e902e5d1007c08022bd0b9088800c08044bf00f300800e1cd27c00462980f800c00802b3300115880e61036b400460800b6f13f380808009e18000460800295b255c480246f89c400063bcd60004a055144028804afbc047413ea24004206ca90001608120790005dc8026080006b0b8d98802e09f864700000c80240802f570148d4801e0c9b580026081c3030007348004080275f00363c8026080083f001bf8800c080008305d68080c40819c13000dc8801e83cb8c00360800ac103807080068fc9dc000c04f59c00b40800161033504804e027b58000208a153f000064807c46c0a4005a,
  0x911bc002a080397d0101f880044b1f20005402cfb8000e0589fc00f6086c5cb0000b08046080913d00048c8068025aa4015a080090539672082ae051a1c00a8286da4003a080319f004ec0805408a418f0000a88114080021d222db0800808122ad0006a080400cbb20001e699d2c001a0448f0002ed5b784003804912400b2080001d4e57c0823c08020ef006fb8805a080026b1b416c8012087670005408024fb06fef88106080208905168481860803dcf01afd080682482a001321d4904006add8e4800de083c5d10002dc80080947f9b000014801e0806ebf0137e08012080002b0b7a9c800a08013ff006d6880a25526fc0012230400000e26cbfc001e02dfb800880ce2c8004208178c90001748080057b9c02580805e13004b4c84f806bf9c004608551800500203f8000a2240c400902040b40014,
  0x2f78ac003cb1d3740036371580009c080068513b8b8803c1e8310001a080006708001a502be450022039e880006080016f080023900e48500361970a000423c14640078669e640030a0974c002c09074eb00002c8060083724300005c813c0801b8303261c802408074b10039e48162762090002c080e96900036880220846303000084802008c2bc100001c801008004ff0e43548072a92e10013e0800d1f00381c829c083a3570001cc803c080115900a7e4805812e91c00563ffb18001218e3bc0016080135d00bc8880260800d015609d4802a06107800285d5c58001e085578700005480aa08020b9048c08803a0801ac9007734818e08003b9205e6882440800ad90646e0800e073a44005e05fe08000cc587d0002008008f5002290800c02c6d800fa080016f00faec80aa0d7090011e056f7c014c0805fa10039a4802e14d5a0000e08000bf080038f01f9fd0024,
  0x6dab8005a080059f299cc48006080030161de38805408000670800107094c8100240804f2d0028c880620805c4b00308c800674b258002408001390128e08012080048101a9cc801e0443c00024080a691000158801008138ef0035e8800e2e99540622224bf801800800d87012528807aa1570c001c0bda8c000c0542f4003c08001b12d918c801e0800097028500805a080110b009114801208561950001388056080234500ade48024083c413000064801e08014d5019168807c080003508002330e58010044085e4d700008880060ab3a4004808000ad08000df0328fd00765d89d000180803e1d0041408012189b4c002c0803b45002374801001a5a40012082daf900030080920804133000ac48024b4dbec0072038e900268080085301a5e0802008004eb11d9a084c6080003b08002a1046c5d00a402b954005408227110000ac80061d4748007203364c00240805fe701342c802a080008b9052188072b8d4d40028,
  0xc61e540002041b88003608002e727db748022133e4800480c1b48004e0ad8ec0044080009d08000c1065d4d0108083300b00004c80463c6318001866d458000e08002090686fc8016080e311005940806e080c19700662c803a0801471013ef0806e07a9b400666d9828011408081a70028a080d608009fd2900ac8060080958f002f94818008030cb0151d4809602be480026080b07d0003a480063427f00018529e80001e0800cb30045dc803a08001fda061d0806803460000885afff0008408030ef044e6882f403360002ac08001990229088066080068301c3d480447bfe74003a1e9ba0000eb7b644005409b713900001c803c02354c00360470780024082baf3000110802a080204d002864802a571b580088080006d02b15880b03e2738002e080946d0003fc805c081f373000784808e080042701699880a408006550058a0805a08004fd014c1480e2,
  0xea05000b208000ef080015d083f7d0002080abdd00017880340814a47000a2080380802159010f90803008030a3050ad080880318c0000e080341903bee4801e080138700c5d8807c81a7d00080055af0004e080649f0050ec80b802123401c208003e50aa220808003d720000410b7980030083a28f00013880020800257748dd480ae0584d8008208035e700e2ec842837609c0034085a391000084800608016f7001590801408b89a30000288052080f499000714807808000a30c5d5480120800dab0013b0803008031030880b0802016819000ae023854006c0800407007f3c803a5c3898001806af98007e08156070005dc800201b638007e093c2c006008000c708002d705992d002e0816d2f000d20830201a6bc001808b4047000034800a080111507acb880121e61ec006c08020b902c04c803009b7cc00204ea37c017a99e4c8009a19f47c02ea0819d05001d808022,
  0x19ed98007e06638400420800595003d088074024e00004008002b308003fd00b881001e0805d1900078c803019c53c005a08003df8774d0801a1719ec00780ed604003425ff44003608053b9000378807e0568ec00bc08029a70012f4804c08184c90013448018232bb4003808d64c0004c1995c0002081f11d000280803c080044f2e3808800408015d7077a00807e077c7c006c0800a2101ce9c80cc6ea45c010408007cf01097c8444080017f08001df00eb6d001c092997d00000c8006081fc330000c08002080009506e7bc807c02c4240012080cb59003c60803808018df003e908004080871f002cb8800c066ed0001e08096cb000b4c805a02aba000421b4554000c03120c004e080076dac5648801e0800035084c9c802c08028c102a5ec80280801079000f6c803608044530003d880540802e5b003e7080c80804f070192a0808a3dd204006c080010f02e49c80c40c0c84027e,
  0x1469340026080157f0095d88048036238003c87f680023a16346c007008000351afdb48032081dc4b00059880f40553e00036080003d2b149c81284bbd5c00a60805d13003a688056080588d005b7c800a0888d8000c0800cbb0f2400806c05fa7800443b3ea000420817a59001634808808000a30b8d1c8084080fc2900606c805c62ff3c006408008c30bc15480d20ff2a001b801ea9002a60805e070008ec80300d8784000a080036d0800611004dd1009008016930012308056080102b1e0d84816608396050000d880d437aff000660801ec50e1d04804c080b165000a74805a0802903000978803c080003505a7e08024dbf828001a080b56700957480701dd30c000208009e300268080100802605002ee080481499d0006024c21000328e41a4003c0815f3d00021483ba08037df000a4081380808cab00175081f80809e3300476080220c0e340044080ee0f000e748016,
  0x801d5300410480ba080184d1339e081ca0834de90000f48174080005908000fb039a1d0084080fa99000b848172bd71e8001e8a7c14002402f0f4000208004270987108018070c00001cc1bf18004e0811bf10015cc806c0d13dc001e08001850125b88086106024038a080d9d3000c988060082efcf000368801e0803199000d1c802e1b44a0002a08052810010d4807a080025703a858812a497d54004808052c7001bcc8032071350006008242bd00055081744f2868001001d3e8000c2c27700008939ce001e40848d150000a8820a1c4c7c00060dd298004a050624005425566400425c1e68016c0209a0015e0be6585000004819c080fb2f00029480120733f8000c080551b00ba908008060e6000400805a8500c660802608044c9011c9c801226e4500040081b10000c70a628000e0800a1387131c8064080035b03f4ec8090,
  0x805cf90214e08056021c14000a0801d75001fe08044c44ea800a202fc740016096b8800080800a7500174880043f9a50000e13f7fc002a06aae000460800dd3280d34803e527788001e1b422c00780495f400120358b800047b3a800086080cb6300158c80de56ef78006607555c00240e757400404d71440062080008b3855e0803008000df0800115016a0100700801f9914226080f8080977f00205082ac0800c5f002428814a032314002e1f3fc8002057825801ba0816c61000e1c8026545b78011a3cefcc01ec0973f2f00001c80220800dd509cdc8805c01dce0000cd0fe68000c1b0970006a080155f0038f48018196b0c001e080181d0a0a108024022b7800540800e3b009180804208040a3004c2c801808004278822348056049de000520800301005fc4804e08095e30001e0811a583b0c000c,
  0x800175064de880141ff9f000120806db700142c8018020984006c080103901f39c803a08079b100333082e46dcc180040046068000801a9780046325a640014080b11f00b2ac80948b692c007a088834f00002880ac0a8e7000660a577b500000c800806fbfc00460811b210009788044030d400030080c905002d20817e722a540398b5651c000c0811953000364801e08f6e0002a08001f308002dd00a2ad000a13b5b8002c08361b5000620804c840f480012082451b000324806202e220003a095f7c000e080067f10b5908028081428100024080261d90fc0022108c3000241002e33000708806c0800151080016f010a1100566dd144005a7b3f70001c7d3c58001208009ad02952c805402340c013e080107948a7d0836c076e48019208714c50001a48216080035f004ea8801a08004450047a4803608024f503ee88804c08000b504e3908018,
  0x8ad180006c01fe3800288a8868009c4df16000120ad7e4001208006d9038ec88012085292500024c801ec1b918001a6b18ec00100809ff500029480180985e8d00000c801e0805671000c78802c08003351431e0802a0916483000014803a080201d0928088270080062f3efb38833c080001d100004f404ac101d4080457d001a2880140801b47000e30807201cfdc000a08021590013f8803e93a0c400360812037003410802a080243d001e14808a08059e3000e68802408000a30178a080424884ec0018515e0c002430c58c000a41feb0003202c27c004e0802c7701d930800a0803ca701d24480200801fff011a44801c082ca1300006c80540a051e700000c8102080037105a168803c140be0001e080005906bb5c804473816c00c42574240114082bd4700021c811c0dcd24013608004cd0042a880a40bf240003c0801fd304a43880280800407032e688092083d0b5000124802e,
  0xac2f4003001ac2c00161a08200044096928000c2c0fc00010080120d2f9d60805c3f69b8004c080067902af9080380801b371ec2e08018486cd0006022ed700060080003d081fb080ae02091400940c788400386596bc005a02f1b8009c080b5a3001a308010080068500357080300423f0003c01d3280078029f8800b6c8af64004e080014b08001510619a10174169c48014808001751ccab880020801d87003df4808aa199500052080c4bb00012c8200080247900234480a00800acf002f7c80260a672000405d3c60004a080483d0023cc8006b8cf0000280805b0f0003f08006080006d08004cd04511500320238c0001e91ea2400701267ec008009364b100001482aa080ff0d00237084520810007000b0c8022092a3b5000018802aa754dc00620e9ef00070081c79f0005d0800808001150800161011aa1001e037f540012,
  0x8048010158f481b0080034742e8448302080016108001b700b139013e08208d90005cc811e1be0d0001a3fc3c400180801b3b004184800c35b22c009a08180a90000c0803602cf7c00aed346e8000827f998001e0270c4002a080080f012518802808027e302d978808402910000320872a3900002c81200804021001d2c804e0838557000140805808007d3b8a7f08470080335b0042d0813602988c003c0407ac002c0830f13000274802208000898acb70800808009351f72a0807203155c00544602f4003c0803d970086bc80160806e770002d08014864b38005e08004a900897c802c7e2f740088081b9eb0000cc806008004250b11d480200849b2b0000c4800a0809c5f0076b0802408020b9005fe8800609d73400e6164a70003a026ba4004e0866a002a608013bb071814800e08032b7000bc8808e325f2c0306080022d1ac19081aa080064d11ac6c80900803dc900d7c48038,
  0xe10d400a6080001708000610f688902be0801bef025a048246080172700222080146edbc80012b56834004643afe8001e082254900041480b0080146f00160c800a443898002c080110502948080b208017950b14a480e682e0100034284988006203a5ac0090080b983004804802e0800e9b1086788008047fd8004c080016f09b4008056afb8240072482b30000608045c7011ef4807015783c0020d697a402b804791400cc080059904fba481d40438940016080081500892880180695880024080042700a290808a0802d6500a164802408007cd04a5a4801808015bb00d5e4801a1f9bb0001e0e287c00180f5d7c009c131d64000a080dc0d001308800c08015830088e0800c030258005c0542b0001808000e908001a300fb210028cdffb0007e072a5c005a0820d2b0016208042080085900819c80e408010910b8fbc802c020bc40118,
  0x2288dc003e12ab800148080a5430004b0813e08001cf080037700849d002c09f17c00660800a6720d35081e60801085343dd4808a080013702b0d0801e3f6adc007e0800551233608801c08008410d4a0080260802cff00148c8012080450004cceeba8000815a448001e512a74003a080541100f16880300800923068058801e0801ac90c4c2c800e06178000160a2bf40060080051708007270048e500bc080093513bfc480dc080009508004a904215d05162924580020af6058008808042e300cd38801808003e5008f28800c08067130002a0806e0803f790008bc804c080aa830095c480080273640064bcf13c006e08006654f2028804608000ad080047f057a2d001a0265d8004c080b4bf000960800cadf088005008003a108008bf005229009c03a0f0009c080023900c35880ae082899f000b3c800408000c74f88f4805002e7bc00160974e8006e6d65ac01180808ecf01239c804a0802c170a434880ba,
  0x3e4680346080017f4ebd548092b665a8000635f1ec001e08008271dc2c08004080b92f00643880ba022fec004e08000e5066fd88014081320b000100807808205570005b080601032d0000408e2255000018802a023154000c08001cf041124801e0802e19000a2080980c787000c4080020b4974d88072081ab8b00123c8038080014b0584bc801c08017d504ba2c80ec434fec014808003010c900c82c6080064d8e178880a60800a9f0021248006080052900981082d605aec400d40800449492eb4806a08001f7325ea8801808048190116b880240807ba1018a508006c9c654005a66ab30000e02a254002a080005908003a903df41006606185c004c0804b4300042c801a0525b8004e308d64001c080468b00f03c806e0809397005ed88012080fbc300569c800c0800e8f004a74800a0800a1f0ff528811c2e84f000b8080061f1a4c008054080166920b1e8818e080141b00526c805855d8ec0048,
  0x224e000100803929006180809808036230029f081202783f00016080018d080033d04812d009815733c00040a731c003601d1c0005a0801d63000894802aae3e2800420801a69001cd4801208008db0123f080480800083080013d046501002c020fd8000408014a10074a0801a08017cb02078c80240800c0700dda480a81ef0a4002e0803bad01bee8801202931c00025cf23000a0080050908007eb003c3100800830443000a1080c603b434021407725c04e201e818001c0677a000a2083835f000054801e08008dd004f20800c08000358334d8800ebdc3ac000a05b698006618798c0002180fb8000c0828ebb0000708028c229e000300800125080016701410100380de1f0019c081efcb0008e88048099eb8000201e274001208d1da90000208030080181d25a6c0800408003596782b8803c08039cd00c8408014035e480096218cec00600800be17c022c823a,
  0x80050b040830800e8c829400060823a5b000398802208001990610a4804e177048006c0fb1300020080006108000650b3891002435eda8000a2b5b7c006e3441e8002e08001fd00cb94809008004810300b4807e72afe00018080017f07581080181b0fc0002431fd28022242a5b400920a39d0015608004cd00b62c823a0837e2f000070801c0837480012080041b00d8848036080290501396880120deb3400502dc5440184084ceb3000084805a5a829800960802f110141e4800208075d900b108802a08012df30f0bc80480be5f6f000004800606e2a8003418c4e000740820fdb000728800408027c50035d08080102c5000540800c77027f98804e039e9c000a08004b1206f58806e0873cc70000a4800a08006c5041808801e080bf8d00186c8044903ea4001c0802405000c2482401431e4002c0801ad50013e4842015149c00245311640036,
  0x263188005a2c25740024080973700352480060eab3000400802f7d002c708018080020b0800853006f01005c0800223080040900684900780831f13000638806404c830003205c9b400760800b990018c08078a7e71000b408414d70001c8815c08001013e9c7082dc083c9350000a8800c0800e71001da0802c080015b015268801e0807aed0012a4801808015970eeed48006028b1000160800335005f64800e0aab780024080035f0bf90080ae0248a4003a080022301ccb0801a080006b0516a4802a2b0048005aa0021c00301e3e9c002e08007bb0763f880120802cad087b6480446c8c84008a080314b05aa8882fa01b4cc001c75789c00921a7dd800463dd6f4001432135c001002d3fc000c0228cc00a2082997b000558803c03df800032081fd2100007c8226080f193003870801a082daf300049c800408195130001bc806c02559c00f20274b801b4,
  0x80319901a21880663c0844003c14cb4c005a1ad6700078233140027408015410982f8823606d8c402320801ab9149088800208030bf001244801c080009d030e9480c20800eb10098d8812a050a54003c9e6e2c0078031fa40006082e0000a4212c480012850e440004b08cbc008c080072715ecec80300805c7d000b74806c080017f1d3abc8070080081506387c80800800043080006d05f1f50004080472f006c6c80240801cc9001194801203e47800020953a19000014803a0800b9300f750808601e6640028080060700ddc48002084af93000070807e080125f004114803c08143c300035c802808001bb080026902d5dd000c3b9244004257c870049e0807d7500d32c802a0805a0d021ae0815c080006b1371a880e61312e4001821ecbc0018b90494000c021f3400163f5aa8005c08001eb02c2c0801c02e27801b00802a2f01369880f608000ef086f4c8002,
  0x2a4088001c080005308001757cb001001203345c000663aad0008c0225e803b20c204c00a2080018501e8d08354080079f03b748823408004a9016500802a08000c57ee94c800e0801583004bb080040806109007f68805a0801e49000e3480065fecf800080841f89000278800601a47c00720805eb7001bb8801e08006ad009554801208008c300be28801e0802051000bcc805a01ad38003628ee1400400801fe7001884802008008e1c9118480c0043dcc004208275750000f8826e0f855c013808003df04b9fc806008003010903b4801a03e6f8006408002e30d4f4080801b1f40001e0805f950060bc800a0800c0b055650806208019b1000fdc8012080d73f0007488018080fc9700026880120806ebd009fec80280800de525272c80660801087001a88802a080d41500033c80380e329c002a10b2800016089538d000054804a05a940001e082a5e30000d480341616c400502f45a4002a,
  0x800035704ab4823a33327000542745a80020373f48000c08011470042b0806608180170001c48054080a07500ea1480c00a26d99000014804eb18b60008208cf1c0020080154135bed4804602d870006808005112e1000805a03d66400284c161c01260814a1300057080020804429032e24800c01cc0c004e08023c500692880b8046a88001808009890245e880480800b150036d88014080047f0068608018080038f0117508028080044990a620800e086f1390000ec800a95ead0006e0ccc4f500000480823d2870019a17dc1403e20c1ed800f8080300d032de881080854b17000038803a080047f06b13c801e0806fd3009c48800608001bb06b25c8042080055d14f5388068080fe8f002a98802a0804625001aa480e464251400100944c3500000c806882217c002a06fab8000a8398d4000e080050913d1c880420800679b5668480d208001eb0372d0800a10c8540002,
  0x809b35000c1c814a0800fa32bca50807608001f308e6bc802a4bc5d000087a4700002a08018490f521c800cceeff4001c0801d5300254480f20808d5f0009b883b4080c83f000b9080660c767fd000004805a081fce70003b082c408012c1082ca88018080045d026ed8802e08004c1099ad48008c47a640022157668007e0804243004914808c083e93300061480400317c4000c0233f400440802af1000cf48058080059308c94c8072079f200036080c15b00024c800e9b32e8003ac0402c00c608286b1000228802a0807d63000c6c801e46b79800120800fef38b824800208003b301a0e080280566d000180803a5b008ee0807408135f50005c88136080e177000f3c842c0e22b4001a301ac000060800c73001c84805e08145d9003258803c080d891000180801230f12c00020800de701241880242c6b9000187c6e2000240802ee7021098802208003b3b3631c80604958f401f8,
  0x8003f1212e4881300800f950234188008b0894800fa0800fd9006b94801e07b9a8008442a9b0003e08007cd001e7c817a080387100076080c41e60a8014c0800a6164d5c081740800089067888812c0e8280004808017a5016ff080103a1b50001e0801391000ce4800895b20400e20564c000a804c0b000620813a170002bc80e40936440022080e1250022e0803008315cb0003c0801e08037f300b874806e0801fbb0afd4880dc080017b062610800e4dfefc00400804cf1000bac8018409a1c002a0796b00024080023b805458804e088f9e100006c8048459cb404b80ca42400242c0e1c004008007db04a334804881c50400200800d0f004384804840787c001c02ca8400d8077a540006038970001808002d7055ce080c001b8a000120830c8b000054800e01aa20003c1a318800a802ebf80054264f500006,
  0x804c8d00057080a407d1c8004cb09b50008408000b504acb8803e0806341004f5480b20800067080031d0d64e9009e0803103005b0c8040080016f29f544805c2182dc00605e91ec001e080003508efa880040801b31032850807408007c3004088802208001070112d481d601c5080006085c99900024480ac0826ccf0008f481dc0804d6b03fc2c81ea08035770023b8801808015251780f880140801b6b004270805208003ad0044c480140803c710079dc80280806b59012504801804c4ac00cc0801d890022bc81040cd24c00d0080003508000670be3d50032080116f051b808070259ce0010a1c761400dc080049315135c80a49780dc00c02d112c012008005510038fc8010080346300bcc4802a08013271c8f188090231a380032195e5c009a080ea430031e0802c08009f501644880467b13a40048aca3f4015c0acdac002a0801145037b60807208004eb842eec8024080005307c8fc80b008007ed02911c804e,
  0xdc20c00145f42840088080470f000684805c02cac4001e08003f100c8f0808a080492b0007fc800c11ec0c000408001af0b5f44801a080002f08000c70c2c1900046b2e60007801f890001a080285d05f26c810c044de4004808000b50232bc807206ff300428081bda30009e080a201a23400be08001d301ed20822a0478dc005808005b30347f480020800151017578801e0814dc70005ec80040800d79001f14804a08000a708001df04a9810084038918000a16e6840012513cc000c80a4e10001009e190000c080160f0035e8803008008cb1b62e8804a0802f1100079c80060686d800485f3638003c0800a9f0e6d70809a0eb3bc0026cffa70033c080142f004b2880160801ec1001bb48042734208005a0801cf30076a480060900f0f000048803606f6240054082388d00071480d208001a50205b080601614f000e6032dec00f40769740006,
  0x8262fc001409838c00360800371005b00802e0d328400361a578800780802a65001f08818c200490020c0876409000088845c0f78a0001667c1ac0056022d48002e02f874001e0800593ddf07080080802f4500d0608028c47970000608002d72534ac803c08487e100048c80549ede9400080b032400540800773069a9c803a080c7a5006498800c049560008a5ed13c0006148800001a02bbdc002827812400c80b9345d000004809408140750004a4802a0881cb5000030802c080021d0b8b88801e08683a70001c4800402a3840032049db0004802f5a0018a2b1c9400e6080024b00ca00805e5310fc00608bdb74005408045410107dc800c0c7b6c006c0800a9f00435c809202aa88040613bd2c00b408002cf025e24800608018d917a588802608178030020fc805a207a48002808016bd0419e8801e,
  0x80417b00046080a808019ed000d9081a40f963803f6080038f1bf1f4801c081189d00012c800cb81664005c0419fc007e5e5178001e08001070334dc80280d479c00081c0d14002e3f61e0002408003a101a1a8801404d350009aa94ab4001e1b588000ae08011631fadb4803e057c38007808009eb01ffb8802208000df28c4c480ba10d100001e0800b99009e3480180b9ff400320382d0001c08000fb8aaa58800c12186001be8271ac00660800241080025902bec904c2080118d00161c81bc31e3c4003a2535d8001ebc2b8400500800e9b70546c80160800d3f20952080260803491002df48076080002f080015db643d9003208e92d3000014801203c4a0006a081eb6b001614806c01fcec005a0803d3301170080380801fb50013708016d5c99c000201d6200016080557901443c80180800ab501c77c8060075b4c00b0157cb40028,
  0x81e614018c2ffbb400c4080890b000bf4803ed57da8004c69207000961fe174004270dca00018082527d000630801a02351c004001ec54003808004b1228d4c802808019b11d35d4801412f244005e0805d7900a18880380ee7680186408d84007e0800419010ea08120984a6000100be38000420fe394002a0815e0b0002e8803c08002f90059d0800808000d3016b208004081070b002e3880062d882c001408014d502303c800a8344b0001e51e244000c7cbf24003e08042f103b20081e6040394031608000b301df88809808071d100518880d0080079f004a8880908c710800f808003a91a5868802a41713c00b408006bb01b104820208148130002e8801808001154b2ad8804e24e85c002a0801105456d38800608069470037448014068054003c108a64001608019150011d080120856beb000054803e0805d0b0043308078,
  0x81d2ff00080c808406201401c00800089944ae4847401ee4c001808002ef073b24801a085a9c7000028801608002bd007a7c8050083e5ed000214801c08002231483a480c20800b891e5c2080120801a1701b9ac80ba029368002e0800a490057fc803209ca580028080458f003e8880c8080b9d1003088806a5aa9ec000c0316d4007e0996000038082c1000ba080179f00394481e409f9da500000c80080801e8901396c80060874a2b0000f8804662175c005c08e6987000064830a0802c35001b608098082f4bf00005080f404699800080800a97002128800a080266f004ecc800c2d13a4000e09ba727000010802207db5c001208012d12669e8805a08012290d1934819e03de4800e00a7c480004080048b08004b1006211400808000e3031240800c47bdf8000a0831ee9000324810e0347b8000808009c7a1fe78803610b6c400580816a510000cc803e080059500c37080403f5e5002c6,
  0x8001a30977a08036037be4001a195ac0000a0801c4b0020ac800830797c00100800e2f00ba3c801a08002090828f880420802d07053d7c803408039cd00348c8096080088330a53080961049dc002042b41c000403192c0002080023308002ab007aa900526d1c340006595bd8029a0802ccb076f2c80ae081580f001f38801a080011b02ee3480220810c3300030080cc0b5a880354080036daa2ec08054084e2d10002b88014679e7000a0794b5000020da264001e8ad8b0010e0801ec109658c80365180f80072080038b08004a90078d5004808000e308003d703cd0d000a0c13e0003208141b90000dc80181ef6940004083d2490001ec80507cb8e400341e85d40086080210002e080004334c68c80200cda56900000480060cfed8003c114e9000220808c9900930c80620801c811344f880ae28a50c0030080069d0053b480521be0e8001a08064a3000fdc803c,
  0x78364004e0af1180030082fdd30005a880a6d5b46c05f40802a8b00122480180802b550012cc8008056a04001c0a2529300000c8006109d40000e0b1464004608001cd523ae8801a0bd6a40012080044502c840800a08004810033fc801408a794005804770c000e080017507c8b880300805fc50014d8801208036e300fd84802801ac3400c20800c73088fa0805408005770090c8803c418040001808001a330f3b080300679d0003a5b6c1400b60802195078af080186e222000540801837001cb8802e03732c00440804d59000784821a13272000e4080010f021198806808017230083a880240803d7903838080063ee0e40036028a1800ea340f040402080063d3905f0807c4817e8008c04df6000a20420dc0040080062f02e674802c08234710005bc800c0806b2700034c8010052404000e0803599083a50801c080014b61df58800c,
  0x8007c9004d2c801e066448000a08004b13865ec801a080000d302000800a08305030003fc80321d7928000c9596f0008e0804b6500587480a80800db70068f4802404593c0068080ba7d00b4d4800ac41688002a059454004a0958791000010800a080048b41c70c80740801297007ba4804208005152083708118080023906dec080302964600018022530004e0805315000564801408006f100597480d20249c8003c02d730000c080b31d003928803a08014a1130fec81400800e7557367c80a0080110500288c813e08b5fa3000048846408007274b01c0813830e390006402d88800720ded2c003e0810dd10003e88102483304003403924c005a036a3800de0801edd01c55480201a2774008a01c0d8001c0e6640004e0800049276414801e41bc3800020807fcd01606c801c080029500b2a480a2080ea85007008800812d9a80028056da8004a,
  0x5fd140046aee91000780802e7f0089a081b60800175080020b010b6d01c408025970a3b5c80303dd7f4003004ec44001808001196e6f3c801c4d40cc003e296798002422b980002208939e9000084805a0771a8001e03978c001a081f980046064a7c0006080235900a380804e04d28c001208000b30fb040808c08016af24ef788004028fe000c209ebb4003402c04c002a08045f701f6e084d0085702f00004081f813dd70001608002930868bc80540807ce5003b94809057624c004822e78c00121e28680032080618b00d9f4802a0b3ab0000408003f100829880060ce3c4000805b754005eccc57000b605d934000608000c1025c88803a3d81740002080039706cb60814808008e100c51080060800b2d00180c8026053e7800a60802089017e8c80480800139cd260c81768149f0002e08000830e42648608,
  0xdd4b400aa1a31c8005408001cd009530803c08002a50e6878804608108f500011480380800a390356ec8016080e1bf0030f080200254b0003c080029300a148800608098290044d4800c0800175080068300efcd006a08033c100144081e61800011612444818c08001e7080063d00b8ed0014080009d0bc1c4806408006fb041d84801201bf4800660819d270016bc81f208012bf180468819436c05000240248980006347684002e039e4000447cf328003c08b1d7500004080160800829001dc4800e0800cbb19ce98804e1ca86c001208005d104a858800403177000266589dc003a0800283009330803008003970ac290805aaca0f4032c08132670038cc80ae08022e50009c8807208010a33160c48028059ff4001802eb9c015c080f80500102c82a208000d308000f101f8e9001e080667d000c5c801c77bb240030080098513a93480440809f3b005f6c8070080c1370010a4806e4c9730001e0efca4000c,
  0x8000ad02c850803e08100330004dc80043c7bcc000c523cbc00728be4b00054a74b28002016cda8000408001010316208026b22f1c004c2009ac003c080ac3900188480382f4f1401f008005510079a48036080157f011f2880180713280050781d68070250e14400523909f00042092d66900003c803006806400324198d8000c080049312ba1080347a7e28000808021f1000e38808a04d2e4001e31073800060807cd50178dc802408070870006048018080545f02bf6c80400808f8300750c80240c735c000e4f5dc0002209bf12b00000c805a0c4c380002080ad810041d4802e9b51b8006e77584400b808014b709a1ac859682d9b00216084449d0000f4800408007db2a2d848014082841d00079c8016080022d009438803808022a30025a88022146f1c003c08001850304a4804280cc58008c0825e230006e0800a,
  0x8001f301a628807808019a3220db8812008011a100241881ee03108402860800e3b665ee082a60805f7b00746480661544880020081b811001258803408001a50728a0802cbe9648001e08068170010dc806608001cd00f280801205f5e40010080c12b00711c801e75b100009208004250759f4801c080134500dfbc8086080215b044d08804808d8080030149db8003ca40bd0004601a39400260800161080024101ec59001e0cf4cc005809c4bc0048080a22300021c8036691e90000e0b0d7c012c080e22b00029c803c08707c00700800d2d0a17fc800c080080f003bac80de45c510033e0ede24033a08001c11874a080142741d8000c0801279003fa08010080098f031980803c080035f080051100955900480800dd500124880d408002870c167080ac0800fd311a0788018038118003c77e290001e0850233000084807408005bf006b9c80a8081949900066480300804ab1007e2c8016,
  0x84a47d0000548222081f59b000348800c1bf45000320801f99180f14800602612000280800d1f010b9080483cd980001e080d2e9000834807208005fb0151e080080800a7f36b51080060801f0d00089c801049da6c00080bd85401500800175080018501c815016c3850ec00140e3494004e449ff8008e74d44401b80c355c00a2080df2b000658825e02803c0102d285d8008408059db0035c0801e09f8403000014807c177d2c00180802aeb02d5f480200800dcd00f424800408002cf08005810107dd00360800b290080b88060242208001e0ae87c0008080b657000344808e080007f15e700809601e36c000e02d4580022aba7c40048080043f0cc9e4806208eb53b000020806a08278db000084803c08000fb0335dc80480800de703cbf480360841dd30004088008080230b006ed8800a6f59c4001222be100030178ad0006004dd9000800e1fd000dc,
  0x8009a300ed088126080011b080041b04de4d01140548e401540801c99012714804414a5ec005a50d9100016080018d03d5cc804e117b88001e08005d500c09c80423f6888001896c52800243032d0001406c2a8004e08a8b090000c48028081fe49000c548006063a50002a0800aed06c0fc8018b801f4003c0cbff40018080303b0143dc800e0800ab52e523885ec080719500051080ce0801e8f05c164802e080111502cbc8801408678430000508018080009701c820808aa10b5400160815cb90004e0808a080013d0caf2c80260800053092e00c03c0803b89008cc8800408022210073808012080396b04155c8042080701f00ff4880a4069d10011e080444500a20c8002b4cad0000a0a7094004459af8c004008089c300051c803e0aa1af5000008802e080586f00452480324a166800460801a4d006e6480c00804f070003e4827e0800175316eb081ce080079d2f77ac80120800209534a308202,
  0x80091d07deb08180027570008c0800b030023d884180800e57070608810a08543c00fa08ffd210000608018080a247000510800265b4d400768076c00032217fc4001c0808eff003ffc80020800035097820801c046fc80008d014c80018097528000608104390039ec808e08010933c7f80808c080077301079880b40803d43006e00803a34c1f4000c0802db500191480660800509023e08809808006a1071068807e45c11c0292021978039e1a1d4c000a16441800442013800010089fbb1000060801e73c734000c03834c0008080510d00070c8016080015b45a650803e0d11d40070080205f008b2c809001ea440014080038b5ed6ec80521008d8008a6c95ac000c0832d67000474801205cfb8002a08000ad6453fc806e080050b00a61880a2863e94002854030c00780805ddd008664801a01a4b002160800305006064804e,
  0x5bf17c00125469a8001408035bd00a150803c49bdd8003408080e70014d08008479980006619fb4400401aa2dc006608028030027d880f2080065301432c80be1d73a8001408006f70036a0800a0934c09000024800c76aa24000601b8280012080722f001d1c80543535bc001e2b4e200044118bb8001601be4c004808000f10acb3c80e00814a350031e485a008105670002b480b404b634000c080092b005b548082080329f021b88802a08001df7ff794805cba80bc001cc6074400020838d000043362e8001a711f2c00180804f670104848010080408704e7bc801e0850633000138802608038e10059e480820803e41022cc8801e0805d410027fc800c088b5d900002480120800049080028728d101003008018d101f0e0800c08086210048788050080531d0090b880661171cc0006080aa5d00019080400800ae50021f080a8080d5490048c08074080160f02fba88214,
  0x8001510932508058080154935c88080960ab29400b005fb3400660800d2d0029188030080664d000278806441f100002c6629a800300800611003f98802a0845a9f0000f4803c727fdc006a0388c800ea0800c8301d8ec82ea08009070625008226080037300e3648042082913d000210812208065b9004174801c08013d500306c802608001670cff0880280800e2f62d5b880540800445006cf08090114e1000d4080062b005e88805801e5b80002082baab000154801e08021970014c8801e08003fd0058ac80820800b9b001ba8800808007551bc058800c02adf0004608f6f8500003c8062660a00003c0805617002f18804808004ff00426880169c1e2400a808b5e9d0000b4811c080792b006d6485d6dcf568000c16198000227be7fc0012054228006208645c000402388c003004344c006e081ad49001ab0818608ead40010087125b00005480c00807fcf000bf48054,
  0x6d0b0027049875000c6143f6400de080035f004a5882e4a048600006163ab400120a6c900054052a180006080065509c9c480160802acd00339080080800089020b40800646793c005408001b701813480820994380096083602b0000cc803208000c53f2b888084056b3000e8a3a9a000144109680028080f4550012a880260802ba5006874801e24cf2000180801df500521080300d43b00016080341307db44800802c0a40196080082100c168800c08010c90dcd708662c6515c0006474640004008004cf06b4c0801a4596c4003c080266f0044848004080010110553480e06fcfdc002e999510002608732fb00002c800a0802db30009f0801e08f424001e079a88009e080025f034864808e0c2f40004408026dd0b3df880120800f6b00be6c8010080cd1f00042c80540803a13002ed4802c081743700064c800a0afb600098,
  0x812247001ee8807803abe80016080017b080028300dfd5001808042b50361ec801a080289708220880360a71440072080564b00080880480da45800480534e8007e080018d0701ec815008003b306ddb4817a03ad78002e022fa4009008002bd08f61c804e08011811ce2108002080366b0044e4802807f374010a081e26b000aa882ee03b144014a08293c3000068800c080071f00f820803a0803b89000b1c806608cbe0003c1108c800aa03073c00160800d870034c880124d108400300d959c002a795bd0005a085406d00003c80c805b2d4001e119f90002808162d10012c08018022e900024c38a48001208056330077648018082293d00015c801a041ec0014208057af0021fc800c0803ae10088bc802408012730a8474807a0803847005168802a034894004e08000d31373d88036056e04003601bfa0000a08103bb00090c803c2745e400a2,
  0x2ffa0003008005cb00654080a2057e1c03a4080157f1a4bec810e03b188009c08001f7081920802a080060706fe0c80301c57dc004eadaef0002e08019b5005f4c803090e3ac003808005bf12853c8010080050b0040d48026045158002e87dfa4005a096c12f0000188018083fff50000d880140801b4104dc30804e0802f2700c6ac82ec567294003608019930169b080669d8d7400fe844a98000a0f636c000c080030109c234802004b0d4002a04f568002208003350d989c80ae13b6a8002404dac0002a0793ec00b6249580004c3313f800060562ec000e1510c00054bd8fc800a208003df080040900727d00360338c8020208002e301b6cc81aa080c6dd00207083ae1b204c00260800d8100a0b88036082934002e02442000480825f000a807794000241ce948004a0c3c2c001e,
  0x804723000b4482e608007f7b1fa20800e026b640042067c40000a0800883002844804405a25c003a0823bab000a5080120f8f4c005c0949e4007c080024b01fa9480181435bc008610fe2002560ecb440026bc41b800480800239963fe8803a0890c1700002480180800cc70707f4800808004fd0049fc801813183c0024080134900f2bc80e819fb24027601aaf001dc1f847800de0806d39001144800a08063c500115880800800b2d001a78800a080446500aa94800e17c6780046083b4b90001bc8030135a74001e080044f003570805a338754004e080e2c1000180805c0803c1103fd18801e0804c21000604800a0f56b800080801f8500fba88042025bdc00420800823130f6080661fef0400580800e6b50afb480300440f402e8080563900165c801a18cc800070080406d009f60804a08000a714389c802250b99800363a4d54001e,
  0x8000e316378081360800061059f4c80660801afb00b50880921000029d1945c81440800fad2a92e480123a2cf8008e237cfc00e40741e40018080fa9700036c80440807217002704800a08136850001f880bc2a11b000ae08002cf49c34c801002673c000c0ab512b00000c8002d80358000a03605400c630a5d8001a08a1940126080189b001d48829208010910c4f2c801208002f9026cd080fc080008308001011522c9002a080025f26220c809c08067270003b4801e0800955001e90804208031270106d480f87df68c02da33c5b80110083489d000638800607916c00040802a5f01284c80123011d00008080132d02d500804e112b94002208a7e000025e89bc00540803eb90242ec80ae0dba48003c08008f50e46208048020a7000f4049518002a082037700030c8072232b3000080800f0b04d0e080a0080051b00d26082883ae03000840805cbf0007c8806e,
  0x80f6610005d4808208001b100d500800e6ee64c00780800a2107d69c8066080057702636880d221b2f400280ff0b4002a080030500846080240b3298003607be040008405c7c00460a2990000c289c38001408088430062908024080013d00f2188010029958001e0800a992bbfe48068083e029000394805e08003a11e7860806c080215b009b28827e080235101648c81f601f860006e25759c00160800757018cd8803208058c10234f4804c080159703098482220807f15000588806c0800aa90093c08042687bdc0002080465d04a678805a03550c003c0802f7500ab2c80120802ed3001af8800c2d14f0000c0429f800ee1ee5740002024d78001c0800fa700ea6080a40d70080024082515d0001908184080b27b0004f880f00487f8001405218000100810f1b0025e083d40808ab3000478802e08016cf01773c80080813d2d00037c801e08098050001d08048,
  0x60c808003c080015b0b3bd08034080fef3000258800e05117c00580803a6701e95486ae080043f00f4e080442a3488006426f610000c657f7800205acc98003cd4adc0007233adfc01c80840e55000134806c03455c0010136fbc00060800eb7015708805a3a815c003c88469400260822061000bf080300800bfb0014f08078080a86d000500801e0543bc00040800edb02d024804e0800139011220807e0cf4d401a60a24180450080788b0011988088156fa800f84431e8000a05c73c00546de3fc00060801ec1002010800e0800c6d001b8c801008173e3000c9c801806ea9c00a8183684000208016f909d9d0802408286e1000148804868b8e8002a0800b030070fc80580800c95002454807a080348101af608088080003b05577080fc082b969000438801419c0d00028080006d6b4ea080c8080668900767084360800eb119713c80b0,
  0x6b81400a408621df0000a480d0080491f0059648486d40c88005c1cddd000100805c7700057080b408000431a2518800c08106eb0000f0801221066c001a093fedf000038802e3d953c003008009e33a94648038080187100b74480181583fc002a080015d091d4880fa080cbd5000a1480320965f0001684c2c400620265c000820800119d764b480f89b7f74005a0743c8003c391fa0002e081b8750001d4807808016d327701480bc4f9c94008208017ff0539b880322a9674002a0800665009320808a1b5374039a65a25800aa7f9afc00f005e21c001c08005a7004134809608000b508003ad043ec1000612d9a4005a080021d00db0080b404705801bc19b660000608dccc003238d370002a1974f400120b468550000088034c9a590005c0832def000818803a020454004463e894001097ca4c004a,
  0x806ca1003efc81300801369004eb4807802ab0400120800017080023b2e86f1004a4889bc036a6cfbe8000e1911340094639bc4003608e7580026080630500046c8066412ea00054080686b00a3a8802415b15000720805597016d0c83aeb4bef00082080de97002544805ccf329c00346f2e5c002413c02c006c050a840002080013700dd1880960802bf901304c80520fa1580078080359b003468804e0814321001b6c802007670c0046080113903cd8080208306c000405478c00020080332508c7808070026760012208159670002148148080b99900b70c829608009f700aa6080e408212e7000118804850ae4800520801e3d0015fc808a0801f85001dd080bc5afde801260800fa31b404c802802d8dc0024cc27fc00300307ec000c24a6bc00122d8da8003208032b7002554800608018130121a8801c08253db000510808a,
  0x3d7ec00b4080a5d3008324801e0a7c30036608211af0002b482be0957b8006c081e99b0000d08066080004908001e70f8b2500523864c0002408006d900f3a8800c080061f03ab6080e604417400160a06f8002608019a30044d48012080068500a1f8807085a688001219bfb4002008007db01b7c4809410716c006e0807dbd012d30807e085615900019480108240c40066027ac8000808aed550000c8800a080157f1bf51c8030035ae4001e2a3918002a080030115a7ac80447e5ffc00460e84a002de08061cd0211ac80e28542e0002408027730627a884be4dabe4001608001c901d970802c0803c1f0009e880063a1524000408005ad03237c809c080391d001734800801ed3c011a080107b039c38800a0805777000564800e0837c010001a88042054c040016080089b0281288026751b4c0012c50db8000608005e702893c8040080443b00d4f48014,
  0x80002f0c072080f0080007f080012502730100421b04140008030ed40042186838000a02e17c000608001b70464b8803009d6c800022df374016c0830e2d0002ac800601b18000187c3890000208b2f40028080160f00bff4803c08000d330744c8096080595d001068819a028334001c08003370465fc8104021d6c01d2080004908001bb0444c1025e08001a50d695c80367aecc8001808b81a10000a8804801abf8004a0803c97007234801208f6bfb000020803c08016690120f880e208016751431fc802c328834006c1f331c0082020df000020807603001f4c8082022de80012021f0c0002080017b00a300807e06092c003439365400c80801ec500085c80282e7ebc0012ab679800140901c5f0000108018231940001c080006508329880e008000e5048268802808007271a84b8803225b0dc004e0822705000098801c080057704ca408026,
  0xaa6cc0001802da70023e087db97000024811408357bf0000e4807808023ad12a5cc810403d6f4003008024cb00072480be08000531e2a188038066638007e080085f00778c8030080033b60f334802a08007db41295880121562bc00ee08002230171d880180800a63439458801a2b262c0072392d1000121a80cc00340800b8942726c80740805c470009ec812ad3828800683b3de800787b4c18003408542ad0000c0800e02aafc00040800fd1001ddc801e04faa0003c02eed8000c0800b9912477080260860037000134801c0802b3302edc480bc080139f0037c4809a229ce001ca01b65c00b40845b7500008c8360080fccd00052c82fe08079af01a83880180801087001bd880546a53900038080215b02e160801809a9900010080092f12597080140663080042080bb2700503c8048080035f033ca480280800095080085d01fd35006c0800b2301755c80b4dae2240012,
  0x81406f0002948008093ca7b00001c801e0ef7d000660810c690009ec8028080022d00b7fc813e01da7800380812e87001688837ead8f6402980800241046cd48164226984002e080050900ab4880a8c968e8005aa401cc001a0800dab037b8080460823035000114801e892cc80024142f50001e1c5c540026080d261000178800c0830b410000b08042080061f024cac802815f054000e080259f053ce080600d2be0005e3742bc001e08002e702755880060800d3d20628c8014080846100170c80b828d85c007e03a0980192082f40d0000848032812f00009c0baaa80130554a48004e080112d0609b48030080033d0069e480564438c000180800fd9047b90802e0343d40044080d1990001c480967d408000780b159000120801b4f1f2034801c042e4c000e0588f80012080169f015e8c800408009a30dbe948032044f380024,
  0xd0470000e080f769001f9c800a2d69600032236fbc001008030d10027e480066ed9f00054070308006e38faec005a0819cc3000298806a08007f705711480cc08001991340dc800e2393f0024c08003f1003cc880280801cc9000ac8802c6d4830002808000ad3dae80808c901d78025e0c1214000a2ffe68005408005c904467080a80800ce31aa4e0801e080074b1dff94804e0802be7009c18800202c15c007008013ff0250ec80720a7400000c33c4f8003c63afb00026080005303680c80640293940060339dec001e0801ca5084de08050089540001008002ab08aa2080181a3bb0006c0819a8007a02b5bc0042ae4a200076116cc40036b8ad480008080051714340880ca080014b159ef48044338ca4001e080074508426080042449080042ac75ec0012080003d0404d0800c080153d000ac8801e,
  0x5ae88020a0eefec0008080179b11bc64807812abc400d6085cf8022208e0bc0044034384005a05532800460462cc00900800f290098648020d5286400580801f910a3bb480241b8d5400240800c2f0035dc800829d2d4001e128c50001008020b100291080380800eb103914080fa08002d700612c801a080545f0021e8804808173d5000178806408002a5065ac0805019b320008a08001f3057e2c81240805efd004d04805c8d45a40030089dcc300005c800a095fb4d00001880840800eef0017108008080282100f7008012080108500472c80909ececc001c0808bff0012b480aa08001c900f6d081a20805471030804803c0801d3f00f56483c0032c94002a08007270155a0801a32a9140004264ffc001e0800ef900b058803208000e910b124803008052a500dafc800a0801951007e9082a8080ed41000a0080ea0555f4010e0819ab10001308018379ae00028,
  0x802225004010802206f7ec004e023d30005c0ab2680060080354100c0f8801e080362301e49c804601d010007808000c70800125050641005408003970f25c8823082bf280004024330005a1211ac011c08013af01157c800a0416d0007e08000e3011f0483d8762d7400c608014990018d88032080a5dd00080c8018080029300734c808a082c48b00035080f60806f110181cc80160b074800c00800cfb00460880022211bc0028080179f001044801a08012310036b080120801bc500368c804608008ad27ae008050082ba5d0000e0800612ffec0054080156b000bd4804c0a3524010a2b2a00001e08003050089448012080da59000c20800c1c932800360c4de4005a0800185083d9880d6154a04004a0804043025568810c0801fe10752108026095795b00002c8028080a69900051c805c08278770000dc801c08015bb00d7c4803e14093800044f3e00006208011151facbc821a,
  0x54e38000a0801565005d6c80c81962f4002e05a61800540813db30001b0800636269400120b2fe0002a80037c00440d0b2c016208513b900004080341dbb780072080f8dd000444801e02c5080038c076880036a51ba4001801a7bc002a08009c7004a78804c0802b130729c0803c08002ef00ddb8814a08001bb1242248110246cf4000c0809deb0044bc807814be740040402ef40428080032b04e7cc801c0800b1113aa24800c080052f084cb4806007db8c001e1567500006080040f02fb1480260fccf80016083f76700024c802c0800fa3237244806a080044f19d04080740800047049e5880363f5aec005a0dd2a8001812e45800540c692000484ec250038e0800089080015101ad0d00f80745dc001c08017e1028f1480ae0803ae1012630802c11411800066bbde400120800a3906b8d8806008029a7028b38800c,
  0x81d6400284273bc00320868909000128808808003fb0136f8819e085284000208000710363f8803c4301c0005e0806bdb0005ac804a047dd0002803f1e000e0094f89f0000208024020348017408000a3080014b1b2dd100343c17b80062081e8d50001f481ec66986c01029f1a78001c080425300e4308068526d6000161eab24004e0801d3502f5c8801e08008ad002244800607a550013a07978c0060036094001008016eb0014c48018084a32300024c800e08029f3009a708082080143339774c802a0804d83001f38803242c33400c408012530071ac8110080006d08000f104975502820803dbb0038d8802e08023e3001cd4800e0800923ced9d0800a33092400560853900022045cb4007e0810f19001ef080140804e5301dd5880e803a0f8046ab237bc0030827b0c016631fe18001406e3b000160ff92400540800607555aa48032,
  0x80157f002030801e12d2ac002a050380002a080195b0039c48082080223904fba880aa8243840042080bf870025308070080c4bb004590863e0800a6f57245c8034080a4b900195c8056550060002e080062b00cb94802408007c32f8e24800e080026b051560805a0800751037c8480060800481b811e0800a449ea4004a08012b332bd788058adfda80014261160007e0808f15000694806a1cc1d0003808348e9000460807298e5ac0028080046900db84802cbbcfb4002807b6fc003c08005950039cc80364cd8e0004e081d4400203ac3c4007e0800517029a88831c0800e27789ff081320873d4b00003c810e20a21000c008026b30065d0827c08003cb093a98804808000ef01c27880500846ac5000118801205126c000608008f902685880307c8518003c0800e7d0045e0800c0242c8004009ab63700001880b01a1338000a08489110002dc801e52d628000e,
  0x80023b0e52b080f00801931077ed0808808071f5001b00800e080214f001db4800c02065c003409e3c4007808002950145d480144aa64c003c0e1ae4002a0800aa900bc808006bc014c001608489af000108809e621a24002a0232d800700805c47001ed8801402333000400811a95000e70806633480c00aa080199300d07080a0080ee6700177081981a8c20003e08001d3bc384c801c080109d1edc748036080fdc90028808044080011502f0f88054074230008a08000a3074fbc803c036b0c001e099608002a5a0c140040080a12f0008dc83f61cf158020a1f248c004214e29000a408330a700036880240803299002da0801c08000892367a88014080380b002a40801e09d124002808004eb067adc805c0801a7b01c19c80160800a1fdc5930804408018d1015bf88162083765b0000748030080895700f16c800608002f5a1252880160800eb900111c802a0438480044,
  0x895f17000030801808000c5012900802499f8e8000208077c50010cc8064080009d0191f480620228c8000c08003590047908040080040900921080b0bbf21000b2080118300153c80960801d990062a080660d311c00c608030950082388092080d483001e9483f608abf800d81152f8018c081b991000190804008005cb039570807e080349100675c80180aa61c000807e944005a080019100980080060808909000fd480420519d0001c08024fb0f8fb8802001f418007880271800040800035046e00806602e284000cbdc804006c2101ec0084080089b006b6480420831a350000a8807e08002dd1512b480060ee6b00026144f3400041e4b54006c02a0e4007823418c003e0e59880058080037100d728803c0800e710e4cf0804a6e0eac001831565c0016057300007808001a3263c70803c08016f726eb48819e080008902163c8536,
  0x800e7500252c804a0803e7700eff8803c0802b9700c2c080ee080cb53000b04801408017ff04b5148084030c5c00103a9dc4000208001cd007b708028079a4000080801583011e30800c08001d3046078801c3413a00054080649f0023e8805c08000e5587600c022086b98d0000848176080099b130430805a0808eff0016cc846608018d9042c9082784d8820001608035bd08807480560a51c29000008801e080cd9700156480960423a0003408000670f34088020080098f00c0b88046080242900c92480300800b1501566c80360802ce1010ce08042adb86c001489356400349db4ec00080801fbb003304800a0803833016878801809421800441bd75000060864b4700013c803424f1bc011601a8d00100024b7001ac08014e300821880120802f6f0009c480180dd5dc02a40807255000ce4811a04a3b800420267e4003889f3fc0012080297500a990800c0d36b80004,
  0x6629d4005878527401c80800bc311ace48360080340f0006e48150081d765000c24823a080214f0067e080d81583d0000808001510e1520801e0662140024087386d00007c800602cdd0004830db40004208011270014848006080010108002b301765100120804bad024d64801c72575400146692840066d11b60001008008ef029c40801a087a83d000044803c0bf38810000048036031688000a8767740002054f1000d008000b52867d080061668b40024080040f08004250125ad000e0801d35161800800409a37eb000018800e08001cf087c048120040844009002edb40364080134f02a3cc819a103180001cb3f9e800500804bbf00039880d2081c40f000104801608143630000d88026080974300067c804e080007f034b1080fc08141f5000e3880580599580078060348001a080223103d13c800a0a4eb0006008167050004b080ae082e5b500018c802401b4a40030,
  0x13b3900056d0df7400220217200024339a380030711438018e4fe46c0076bbc1700096080040700b2bc81b801f51c002208008bf267390803e081d84b0009d48004080393d00ee148038240884002e080077900960080129604bc009c72d4c4004a043cf0002201d694005a40b4980080081568b000a288036080a5e3009884801e080132d002050830a080051100b574807a080138b214388800601bd3c00540800be90014cc809a055980012264b13402ac0801df50a19ec803a080ffa70002d0805c0862fef000088804e20000074c3aec80180800d2d009c748040160704009c025c8c0008080594d00d1e48028180edc00b47720d4001408013f300a8f4801c0804f09002454804408026d506e7d4804c310e9c000608000a33b24a0801e080025700e0c48048080b52d002f04808a362400002c2c7f88001e08020ed000b8c809c,
  0x467e90000a08013eb13d10c808c080b501000cbc8064022f74006e08001df09cd6080282b5ed0015208032a70108ac862e080032b0145508002161074002e080205107de50800e0c0e6c00960808ca70002d8802e03ce7c0036076fe0007e039c84005608009590020188018080015d164468806619e43400220d1bf8003c0801b911fa4c080140800d8d03713880041b0bd00006086d5c70000cc801a080f41300023080460800a670025bc803e0ffb7800ba1244bc007008030df06840c80ea0800151483f6080443324e80088080156b0019988002080404500dcdc8004080877700a764805408006f10051fc816a033b8000c601aa5c00460800053064ab8800631098c002c04f9e400a608003ad0b70a88032033b84017a09b120004e0800d134239ac831e05ff68001008008db30cc18806c0b5d70001e08000470b62bc80023e72300040,
  0x8005b33e2f88808208a7b7900003c80fe639938027019fe98020808001cd0184f88272080008308005c902a1e50058080882101236c800808003df004cf4801608048970188b880080800da30012e8808e0724a40006080029500c45080601a6130001e08003370c9f248008080f52900628c809668cee8003c080017b52e8e0803421e0e800240841c1d0002d0808c06c72800720e04740042052df00018200b40000408002ef080040f017359002a4bdb24010e080158302d258817406396005a81ce170001208016eb02a73c8042034b08001c080064900dbf0802008002770a30f08030080be270001d0803a08000591cb36c804e044100003608c197f000024802a08001250894c080380390d0001e284a7400121fcff0009008ff2f900001080580dbba000181445d00042347c040008029f4400964be450000c080a60d0043a8803a218d6c007a,
  0xd07390003c01d4c800040d91d000080801d4100adc08030080055d0045e0804808001f322a5108028080040785980080500815061001ea08028080065504ba50803c08001b75739d8802a0be95c00560832ab50000b881061031dc00e4353b74002408002c508003cb0168cd001a0ad9f800300800a85006b9880240800d1f005c6080060800df300e6148016081f5af0004c88008080af43000208801e0800829005ce4806613efb0003408009d9280428804e0800b3f001c8c80bc0801813006d4c804e03ae98012608877401980801c19151684800a080033b0045d8800c08037f70005108014080009d08001af21b69901a208003b91d68d48144080685900032481160800cfb521f3082400805eb7000470805204af4c000c080ecdd00033c80080e56b40058037efc003c3d176c00ae0888b5f0000608026080020b03abc4800a8fbec00044073b98005eb511cc00200ca59c30000048088080049317055c8032,
  0x8017ff004210805a08e0640006081234100011080fa08039eb01812c80a40b0bf401383a6fdc00b20339600030080279d08f700801e78594c003005469c009808070ed00035c800a0800a6300aaa080e67ec37c004e0d5838000459571000c608527990002948050806aec036005d29c00460839a4b00004880ae170b44000207c1c8005e0803b81016bcc804a07097800041000017080003d55638100203ee240002e0502bc0068034f3c001002e8240054087951700002480360815e210013208018c82830000808001994011e08004024dc8006c0800829002f408006083363100008480065b0e1800240b5860004a01fd0c00be0800bb9003e108018037f20000608031d50009fc801208036f7001dd080322ab63c001610000254f67a080c62860ec018ed3628800962ce96c0064a5c0e4067a,
  0x320d8c00880815623002904801e982a8800268b21fc001608298130000f08054080219506f0a8803002dc7800440800065041500801c080e9e7001a2880147164e00064080179b001818802c037a80038e0c2a8402a808148c30001348070080101f004c748026794d080012080004708000e31126dd000a7a96d0003090aa70005009c75db0000108006043234005a0216700024081b35300020880460803c1103bde4802a01d3280008086119b000028804008000ef06bbc8807e7cbf3c0188080062f0050a4804c08005e701a49c807e0aabc8002c0800de500d3c0801001dee00008080125f022a908012080071f2cceb4801e0313d000180806c9b00e080807c0800d2b003ee8802410002950090c0807208002590214d48110080055d09211c817a03a438038e0939de700000c800608003fb6ae12080722b36ec003c080beb5000d8c802a08000c505a2d0800201e0f4001e,
  0x80146b079878805a03fef400120319e00024080079d002b68801e080020b01e0cc802008007db0b9fb4801e08088f3005d20803c693818002808006fd02f5f8802a08000b30800139055be5009c0800095023acc801a073138002e08002e30baa2c8044080070900d0b480160cb4a80066080112d002eec822223176802de10396c02a63280700046080043f12dd4c8066169fc80012082069b00102c800e197348007601a7cc0074324b9c000403182400120800b990aa3e8805a2fd38400080800ed103b744802a0c9a400016081c43900096c8014027d34001c080008b01f20c80802e405c007e0ac1c8001e0800e9b00127c8012054db8001c1b0c600030051e4000380806791000a3084f0080017b0536d081e601f74c00245a9e3400140800e7d03dbbc80e4080061101126c8010082166b000d2c804408016e1000bb4800c1d9bdc012c,
  0x7986400760c08280014032000003c0e9b88001c0ad550002a01e744000e081e3550000e080e208001e705ab0483b408002517833fc800e0800bcb12a8f883caa4f1fc0002083b4af000200803008001a3020ea08082080050b02316c801208008057de998801e122064004a623ed8003c0800b7b00b830805e0bacb40038083a13b0001e4804208001510bb580801607514400420803f41018e1080240a7088000e080b56f004cdc801807d83c00ac7c58c400c20639a0001804d830003a084eac30001a480140b381c009a05bda000c2078184000608007b5007a5080f681313400a2081f8b90001a0808e080f42b0006e4829c080652f011f9c806608005bf06f580807e3657f401bc37381402948d3f1c0022080202900c060802408029a702227880063c738c002c0800f070194d48006080077937a66880820bba1c0036,
  0x81f9d30001e4805e08005a7586200801a0801543051b54800404c8e4001a020e700012084c01b0000f4803a3f7b180050056e28000cd8f1c0001208adcc003c0804a6b00044c8036388708007e029fa4001c093d6ab00000c805008000d31596d4800c390ddc0004678444001a32a9b0000a080769f00030c801e08010250111c08008080150b000ad0802208016390253bc803808003fd012adc80600800463012d848196086010015808009ad00bd2080dc080020b048b88803c69e4f00014103b880352081d31100008481160800f2500657881145b1110002a038d74001e081c3910002808036080587b0007fc800a08004d520cd008006080179504a40c800e084950b00006880120809343003dac805a03d60000640800067263958808a0d0fd4001e08000e31f56a8800ca9f350007e14fb8c0006080007108001752525e940065a7a1c005403324c0080,
  0x3d828001c0ec55000024c0ebc006a1ddfa800260ffcac01ce08007e10b0db0814e080fad9000264806008001b10f2db4802008001af03283c8052093135d00003080180800ac10017a080ea02f0c4009610c0e00014870e98005810f8d800d40800755005ce083b402e018000431c410000e121bf4004c4879140090080008301f8fc810e05fc40003839bb7001bc064798007e08085eb0003648006080007121e350805a0802d65018e0c81261bc5500010080224f002df0800e0809301000284801c080011908002c504fd650026080771b0041f0801608073810013d4803e080673f005468802ec8c72400120b1618003608efb9f0000248042080623b001b18806608041f90003fc806608042cb022aa080380803f6704991080420807ead001ccc801c08053ef002c6481b6042f1806f60800bcf0bd0e48066614df0007e080009d41114480022109b0002a,
  0xd0c5480014081b14b001e80802e0ac5cc0014080b9e700078480220800f2937081880080800b930022d8803c035ed000461d174400500629e4013608014710016f8817abe4c640110080013d78ab7c80784f471400280803cd1007fbc802057c78400580808aa300021c800c1498d400240802353000aa4800c67a55c0062239a08001e4f40e4001e0302e0005e08200e70002c480020c7460000425df58004abff654003003898c0012080d20d0023c080dc4c86a8024608017bf00a80c80f8080a94300082c803c036d9c00220800653073a1080080800083057940802803363000fe32e24c00060801d9f00b7e8803c08039b306c430800404edc800120909cc003c0800d4f6d76348038080058100c1b48054054c5c011e02377800ea04083c01e807f2ec00543aff7c008246f5480050,
  0x800949004870807608005d5036f2481e0080015d1f5b94809e080059513263880ae08238670000ec81920acca8900000881500810c810004d881260258ec002823b86c0018080b68700174c80660800b295e8f30807802ce2000120801981002214801a08003cb005588802202a48c002008052730260fc80400801f51003e34802408001a301575c801e0e75400138d80c9000f804e7a000300808b93000680805486bbf800160b8cbc003856b864003a3a2b58019e0810e7f0009fc809e0800a8b08e0d08022080da1d00015c809e0802ac50170f0801c216d08006808003b30323d88028083f6950001f88006058d7c028408000e518986c80cc080041b0037e480ba4babe800ae080290500fecc805e08915a30000c080120802149009aec8054080048b011c1c8042081854d001ef0801408023a701cd1880040808fab0071408012080567100cdd4812208062d7001318809601e97c03ccaac3bc0076,
  0x818e6f00144083aa14cce40082337a28003e03205c00540801c2d002d3480360800f53007bc8800a080035b005f7c801208000a3080027707b661000808001850657b0801eabcc74001e081fb6500059881000800b1102c74881f80821e83000828823a05b5fc000e2edd28001607c10400060800a93001c208002069f74001e83faa000240800251058b088010080003b06e4788012080273500090c802422017c00d428d0d4009a080010f0800853010231010a20239400161350f00056080017f08001c902f21d00b4080032b006ba4821c03892c016e085eb8018c1ab5d000d217d824008203a7280012080123105e1ac803607d74800120747fc00362b04e800068a98dc001e86ef2000080910300042657704001208015bb00f23880b47735c000a008005930f9c00807e08008c30f1b0c818c084ca210000fc800e0800c5f0014908090,
  0x8016f9038310821e08004c106937c800a08039230115e0844408005cf072ca880a80806d31007668801204293c00900800355b05674801a37b6d00028080004f08002dd0528010014063e98004824c358000633d4bc004608005c91bb4908068a4ef60003a10962c00862e68e0004e027df400963d1d98004e0800067042a7c807003c9fc0066080d5b5003090807e11c22c006266ac900048189200004605490c00d4817ebc01022cdf0801b609fd840336080986f0025d0810c01cb78002008000c508002bd04ba79004e4297b400165a8f70013e083216500024c803e08016930fc788804e06006400282265fc00240800649285c0c80300800665003d44801e15e8f8001205dffc003e080110b018c388078ad51c80028902f2800080800107013178801608000fb0800167162ffd007e080017f0c8b50803608049690003cc80a2,
  0x8029bf004a4080840800049068bc8801209569f100000c801a08339e900016080365d5d5c00780800821001f94801608003f501c548800c08000df0402c080080806781000410804008010850224d0802c0801e17000ad880dc0801aab0684608002080288100085c805a08057af0038688070081d34100010880aa085e84f00003480be0800137168f1885c49383d0015008017b9007c50801a056e64000a0800eb90cc588804e22b4a400560800d6913b800801c080afb700b6b8813408010c1000fa08028021390000208004bd011b6c8016080003d08002f90964e1000608022870044ac8036082daf30000a8804408007bbaee5a0804e08208cf000104800c0800355c2d14c800a084a16d0001f8801e12b514001a027478005a12524c000668b97800580228d801280800af101b338804808001f701fb0881d40d86b000365bb244002a08009f50cf4f08054080031d0082d880220f01ec001e0315a8000808000bf0255f88064,
  0x80a9b100280880200801df9004ad8802808018f5000ac880260802875004774818a171ac8000c080f5cf0033f0803008008a5014a30807e26589c010a08006fb0028c082ca08438710002d4800c080153706ff7c804006582c004e742338000608013690e7c9c805c66b584005a0800bcf027380807069972000080800c836088d0800a08072190025bc80140978ec0030080179b0d066c80460800805053268803c080134300b190807259c5ec002605b54000480809e870028908028080020b015d20811003d840001c08006856c44588006080267b0207cc801e62de4000423451a4004e0801b231783e080620ee82c004e08036d100b9c0800601cf4c0094080555b02e95c8012a139e8019a1f8a4c01e408150910010bc81340d569400a808029ed0ce4648214322b2401147473fc00200806ef90003d48012080065b004900801e50455c002808000e5080079f0146ad005a,
  0x30d5000c808000f1080014b01514100280809acf00165080140a9598001c90c4500012a8441c0002080042d063c68808208001df0148d4803c4f03bc003008192010000cc8006a76b80006e082a7b70000a48042172be000480801a890049f08006264cd4005e08013570037f8803c080007f3541b080380802395002020800a398c4c000c080006b0260ac80208684e40088080064100b034802c17c78c0166022ec0022808002bd08004a9013171014008004254fa69080dc0804cf1001bd8801411f59000100dab5000fc914178000810000b32abe48806608058ff003a34802a08000e503ff58822e78ebdc00f0080c86b0015f480041dee84000e08039a101139880160800d8d002274806e083d95d0000a0802808000ef023cd080120800e4b00de2480180800c2f34bce4805c0800313135afc8028080131937b45c804e036a98005a0805fa1001ac480f813784c002a731f6001b4,
  0x9a9838000602bfdc00220a78680072080224f06f7a4801e03cd38000208099af00445480361bdd3800fa05e5cc000208006f70238c080220695c40026080021d008b7080600800233432250800c08448c10001b880120809a1b00f77c804808c34f70000148016181458008c01b5e00028021bd0051c082395f00007881ec8e050000080800d3d02549080120305a400240c750bb0000048006082f893000208803a0a626c005075d6640060080a29b000784803a63c15000300944d0006e73a92400d2080688701c390801808168430000e08030080b95100274080120801a170c619c80220801c13005778803203dec4001008018d9011d3c80480806493008c1c80260ec608001e08014e700841c80585c184c002c1000025a05434803a08002ab00d5c080200f5900003c08007d304a248803a146acc02e40801fd30d550c850410e31c003a,
  0x3f93c000201e488002208052c90253a480248ed7e40050080035902cc54801608001af2caf30802a758004001a083537d0000c880120800fa10aa09c806608cc18b000028801e08001754edf04805808005172277e480c8385f3c0042255ab800180802a650467c8806a080444b045f6c8008020d1c005208006855f5b0086122eab7400e03e31c4001008001af2ad2fc804208511070001388012080cef500078c801208f7f0008c01db7800a808009a9001f88805408037d5005f20808a080139f2a18f4800c081fe59000214801e020db8002401cfd00042037a44005e0800b11003030807a0800be900256c801e0800b5d2b570080120762bc00540804c550021a4800a0802881023ee0801a32e30c00d8080022d010d6c80400803071000c3c802a08000c708002c508f6890048080f697001848824e021a9c010e08cd20500002082ce08027e302916c826a9c5bb0008408002bd058ea88008,
  0x800377043970809c0817693000208804e080624b00d924803608021dd022df0801c05d048006c272640001a0803edb001564801e50d9b0003a08044a500072c80240801f39000894806626d2e8000c0a0ad0000c1d0898002c097e40006a0449f4000627e8e0003008011830f1f80804267941c020c2fe68402e0080015b07d13c80ae0816e070005b8806807952800100806ceb014a18801808082d50089b8802ad1a75c00e4080014b85679480140803143049ae4809433507c00628e008800a008003013b7258802a080316d00b004802609feb4b000008800c028780001825399000060801ba710660c803a080259d0081908060a8f4b000500a679f7000010810e04ad2c01a21d991001020800ce5002ea4823c01e13c01ba0bf520009e0808d7100154c80d00802b3108c604805a3edc3000900ebc5000560801b550015f4801c,
  0x83c41c002208003fd0572408018080019942e610800e080141b002b1c80062b3dc80010080a8b5000978803606b04c0054024204001e0803a13002c28803e08108af000614802208006fd063f18800e026744001c337d04003008105e3003b0480ba08002a508004b100873100800800fa3008c90809c080116f028cd880100801c730bde2882660649fc038e025dd0002a08037df0029f4808686d230008a5bbd0400341ede9c005a0807063017dc080060800059028f14804e080a0330020e8803c04c320004813bc30001e08030d70012fc804a0d3ac00042080089b004e5c80224911d80024039b7000080284e000700800b1b0af8c0806e046fb4004e0800e5d001418800c080016f9b0050801604c38c00206119240024a9b01400160952a1f00003080247c7868001a01e254003c0857bdd000284835a0a9f78b000008817a021e440252,
  0x6556800200801b830032f880706b94d8005a08000c706894cc0240800017080013d0cc90d000e08004fd00a9c08108080215b00179080ca997f1400c2a0f0580708dd0b8800400800e216d17d88002213ff400040804ac50005f480120800a1faf7f88801a059284004015678c00120bce8000141a0018003c0800acf026de0801604926c004208145ed0012f0800601d73c00564a6b18001608027c1011d9c8008080195b003d048030183dac00466abff0003808003593901a0803048a180004608005170839c4806e25655800102c8c9800aa739ce400249627f401087152ac032e08006650cc0308014080032b00503883c003f5780096082fc9f0002548064165dbc003e08005a79a1cc8801e087b6a700019c804008884a10000fc802008008a566a2ec8040174fcc000e086fc00054080004921288880480801d7b02c6488042,
  0x80099b995be8804c080065515eb208002487d4400040800359004cec80a8080153700b3f480a2b6cf40001e0800f5b012f9c80182e592400362f7fa800e422bd20015c092e81b000018800e04a924008226d2280006083cead00009c80788a02ac00743bc3cc0030027ba40088023694000204d3f0001203f3bc00960cf520000604b4940018080955700276480b848d22400a808005f30159b481da031e3005960f7f0c007208000e501402080960d7abc00160da2c8004ab14a24002e0818a31000ca880540807ef700f3f0804e0800089079e54801208012cd006810801e084f397000294800e08001e723ebb88042235294000c45501400280808293012a8c803008020ed0b41a4800206a82800640401400008080011b2543b0800470f0380006080181d02a4a4801e080000d27e1608084081147f0001088030,
  0x937150005a080477103c94c8016091c500038080046904b940800a026cf40018080296f01e09c802408010c91612a4801a080064700e200804c080004f08002ab139459005c084f13f000130810208008413ccddc82c40801d390141bc80a60806c77019008806c0800359006f008030080078b018f6080125b0e6c0024082065d00096c804a0801feb003fe080460800e6b038a9c8038a4098c00e40802c770007f48084080263b0188d4802e1dda0800d40804ee901253082b02fed10001e0978240008082cca50004b4809a4a21700062080e75300094c801e08001f3007210800c08aeecb000038802a080011901666c8060129ae400160801607005268805a0821a0900006c805c090b84034e8e3190012c080015b0800359022089001c035400002c08008590021f8801608000bf01a454807e01d88000260803afd001f4c80400804c7f01c9d4801e080202902179880140800ffb000e50812007189002dc081a0a700033880f0,
  0x66ed90025e08014cb06164480ec082957f0000dc8058080a5c5007a34800e04a870000a0800581012c5480140812aaf0010ac8102305c5000a008002b308003d700861101ac08178af0001e880160805c6f0017ac800801f63c002a0557a8003008000df18dd9880b84b9d3800980800b290317c8801c08045c7040f5080620bfdec0270564484002e0800fe900573080a8080343700108080566f1c3c001c62ee0c01c208c055100001880260802629000f8c803608002870a66a08004054e2800180800527007d588042080974300555c80661efac800361149cc01980801c13000d74813204c2d8000e5ca85c001256736800a808008dd129a88802a08b5e49000064809a0801b2f000cc080960fcaec001a1d416000300800239007a00801e5ae44c026e080730300043881d6080079f006464802a1a98580006080193300c3c4802e08003010088808026040b440012,
  0x80013300fe34803008007b501647c8012080745d01c3b0801a097654000a08000c11cbe5880420801b65003e1c82d2083522b0001c0817e080027701de8c806c81672c005a0800df3007ae880060804a890025ec801408132a10002ec806a0e241000380813fdb000140803a08175e500039c802a90b20800fc0801c55050b8081be09ccc400240807a9f00ae14800a0800281008e38804406b5a0000608009fd01bee4800c080669b002ef480a205efb8001ed3f1fc031e0f9ec000f44e799800380802f29062db8808208007ed1bde9c8090080384102bbe480421bc24000900806c730002a08050a4b580003c5954c80076b44d34005c2186fc0088033414006cc51924004a197ea8001008007130a34b8804a01a32c002423aafc000a080083300f648803e19bff4001c0805cc300ce34805608037df01c7a880d0094cf7d00001880f225487c0112,
  0x80011b0aa424818e12c308006003efd8023e6a760400060800251006300802c0804c73016318804008000c51a87e8808a08666400a41fc51400dc08277c300060c800e081136b003a88805205256c0266080cee700339880460859e6700017480c208189d700029880220823e8100006c801e01c158003008000bf02131880120804fff017f94800e6df8e8003a0526d40050082892d000104800c0800c8900187c802a535d4801f81af45804480800347019cc8801a0800c91041c6c80040805aa90004d48024084040f00003c803008000c524957c802a0806d7f0067208072066cb4002c284d340090080bd8b0022fc80100806943000d14802a080cc2b0031b080082af74000ea19ff6c020a10523800063cb23400788d3344000a08008e16ed228802accb22c000c08000df0800241014a6d005008001a5016c6c803a0dbd98011608029f300454c80220f80880012,
  0x7cc24001205ddf0000692a3bc005209330000840800161164e3882b4080314b01459080960807e4100136c804608196f70002e88072080214903282c803e01ee380022107fc4000e08301c7000338800610a6d4001803da74002e13c38000140aa9d9f000008803c08003131dffe0822e08012bf0019e481323d352000164ea8cc000208035a1085210804c08021c1003468801a0800b510246c4802208001c105c8e08078292fb0001e084d55700006c80842498ac006202dbf800ca0804a0f006324804e080d78001e086232f000144816a08012d11d936882ac15af1000040e6178002a05cf940030081a55b0000cc800c09612c001808066970019d48042080006508000a31116d900080801bc5018aa8801837a9f80016080010dc70644801e08040db0053a08126080010108001a309bc05002a08052610115808002048a0c0034041afc003808000df10f7d480a0,
  0x15c4cc01440800f170047e481d80863adb00006c801e845898000e08003b9096b5c803408017f51586dc8050080036d00adfc810620494802d808007ed479d98815408304000208ed48000280527d0001a080438d01aadc8024066934003007585400340801ab91f9aac80060800049215520801208045af00060c80504c3ad400480800d55001e1480460801f0f006900803c22e4f8001808028df0015a8815e04ab9400904c027400d808008f5001bd48088178644007a0763a8001c08000b3040bf0802c05718800280453480018089819500001880060807d9f008c0480602142240090290cc40338241a0c01360cd110016208009a31fe6fc80140800a1300496c8052080004f060a208026045eec004e05b83800ae080611b00034c80300832ff90003f4801eaa1980003a080035b9d50e480a8255da4000608002c5255cf0806e,
  0x82c959000108800e080154315d1bc802e080041b007200801a330a0c008a08071ef00027880a608005a730cbdc80ce1fc870013003add0001e0b80d4001e1909c8003e08001331c21f480642888f4000e08003b300bb7880ba08014450584e480a01964dc0156080089b004ff8830003379801560800b891fc5b480440d316c000c0800f07009874800a080696b0021d8801a249754000608291d900006880180808c7b000ec8807008003731e47b8804816a0b80026082bfa900053c80ea08045f500038880240807fcf000af0800a050ab4001410aaa40072080083f011dd08072080dfc70017ec81cc0801e71000ffc82640803aeb001554807a080836f0035188012080013d0303a4806408004c100486c800c08007db49752c80bc97a4dc00160801aa7008c7080200bdc500030080a5d30032b0800608008bd007a74807e81a88800041063e001800800e3b21bd60800233880c0090,
  0xbd7488004214625c001406e1040034080963500078c806616ad48002c0804efb010cf0802401d068002e080096b4cd5ec81b2065f0800c434e36000482bb930032cb3c84802f416da5000580803173033f60801e0800305058a0480326ecfc000340800aa9035a48807202bc44002601d22800120805c4b0018ec8040103464001e0277f8002c080283100293080900da210004e01c21400a0474b7c00960800649026ef880e00898b8034608626770000fc80500b7b44003a06de48003673bd14001e08016db049ec080360807ead00546c802c04ea7c0010080011595bf2c800602ce50007e081180d00173480ae167dd80362022fc40016080023b0a8588807e08001eb18f624805401b00c003e06621800120b365400420800a850094408006080cfef0006bc800a05c8200054,
  0x80092f2793cc801e080909d0002d0805a0800859003a5c803009cad405a20829f570000c8826a08000c7012f048034080748901674c80440856aa70000ec8022084521b000210801408049b5001b988064080008b080056501f7a1000c08076730151388030080032b07d26880023a29dc0046022ab8003001ad48005c038500001c0801e4d03a608800206ddec0040106b9c002a08000130800151d7b771003e08016cf0026bc802a088177500002080821f1154008c08105f50002ec800a0800139033690803293f9440022080a421004de8811c1f2a900406081f6330004a482d208003a9008f608090080109d245e4080180807621003dd08052082089700072c80720805deb0096a8803808033f1005038800604946c0016080062b007860806617eac40074080038b00cd3c801887b3840010080326b001824805a080022d32db88c080081118003606b9b400340801f0103729c80121ef930007a080085f0fe99c800a,
  0x80038f00936c81ce07239000c808027730026808214080030500c5888080080103d012ed880460804e9b0013a48038821a4400240805453033f64801008025d9000dd4805a08001072ed4c0800e080033b02170480601b137c004008001af0296ac809c051144002008003d113495c80120800a490a6bf8801c080050900d7108006080121f069fe480c20800d85003380800406751800129796a40872c1fd30000603b92400280800665032acc803e07c8080004165ed0000608297d700030c804e03823800680800815001da88024080005308000d305a791001608069e50010a48044080094d404914800a140d18000c0231900020506390004c08006a100358880140800125012ef080360400ac004c308ed4002401cadc003207cfc000180826581000070807203544c006c085e2cb000064807021e1b4003c0800047095cac800c0802fed001014801a926b700082,
  0x803b03021e4881d2080230900921c805608014b1002dc881809c9ec800e458e050006008013ed10b65081c2080210d0baf1c8090080071f01d2fc80a810c82c0090646d54006a080289f074568802a081a6b300048c802a080006b40cd4080142879d8003c08004430c9be0804608008ad00897c803608001196a79b8806001d0b800ea01b30c00420804db1000390801213200c003e37e1900006062584002808000e3010af480fc08008bf11031c823c0804db3000e8c80ea06f5300022c83b14000c08005270dc65c8036080308508f5c8803e08020e70038cc80a218f908001022e438000c08016550042908014099db80096080028105233c8004b76aa400fe19d84801d8288d680086080052f4a32cc80f608000c77edf10801808001cd080023300b8a100280805345002310803cb895d80072051f9c001e08003cbbe6f3880200addb800040800cb3001e308042,
  0x27bed4009c02cb1400a80802a010172ec800e080386501af8080280408f00002080a6250027ac800408005e7a3599c807e08064ab004668801a02632c00340805c51003234804808005294f803c808a08001610490c8807a5eb19c002ea7d7f8000c08019b10a1880801a0f24d400046758640030180001d0d33ec808a0819f9d0004508002080384101d7048078080134f001324803a092b1c500001880cc820dd0004ea9293c001e0b6e68001808069890054788024080585b00ac8080785516d0003002541000f208007cf0102ac819c080279d03d44c83a40802921013fb4800408005fb00c504819e0803635017898810e08114b900041480321bdec80034080017b0145e080260b5abc0058092d9c00081e2e9400700800067080007f06e065002a08047cb01db20801a06c7fc0046080199700fae08020081497b002620800c0986680114a7e7e0000608054df0028548036,
  0x8003cb05391c80bc08022f70238248022080030503d8a8807e080006d055434803c2cf6c4007808068990030cc80060a4b38001a07aabc001e64e62800040800b93001aa080d204e6fc0234080096b0745ec83308b17cc012c08000c70a401c81d4080175d00bd3c80620800c2f3fef30801c041ec8001a152794001e063dd8001206e9d4005203f540001a08000c50a657c801e080006502ee5080180803c710060a0806c0801271002038801c0800b99605e50806e0816ceb0003ac803a080e54b0051c08014bef9a8004c33c000000808000b5080023310c2b10012abe5b4001e080cf37001310800c01a70800a222dc5c0004080179b23bfbc801a080bb27000568800670a5940142444a9800600915501000048805c77e25006662bbfbc000a76353000320270a4003c080082700b984803408002b3030b4c8002080159700285880460845d5b000174800c,
  0x80015b01295880f489d5700038387980005408007ed00f3588010080005308001af04a5390002080bc45008fa4804204a5f00052071ebc001212c7c8003e08016752bd0cc80583faa4c002008000490c466c80b20ab528000e080044910d7ac806066f0c4007e080683b021ec0803c080f67900180880361526d400060e1e50008aa5f1dc004e09c5e0004e0409040006087d3dd0000588006080b5ab008d7c800c080100f0032d480246244ac002a080045d0a38688066080018d02f4c4834e873050040273ac5c009a01d028000e02828c0006080028d008fb0800a081ead300027c802a67ddd800080d4c08000c08370970000a0802812cc30001834db20002c0800b51007ce880180800d2b318548801603c894001a054088000c08004eb004360801c6def4800360ba12c005a11afd8001e03a4040024,
  0x80023b080030503e92d0012080253d00503080161411bc001e0800b03938898800c01bff0001ec5cc1c001a0871c59000040804208033fd0747bc80a6081e92f0011d082600804c2100ba7080dc8de868049e2d52440020080357b00217480a2080010d0800347068e89000408001b71a68b08054080043f043398803e08065a100496c80048054040014067f9c005208004b14ec9d8808008003b3005af8808e080006d08000b502ecd5002a0800f9500997880022b6edc000a1883d00026080075500511c80280804cfd0382ec80780546fc007a08002a100c1d0803c080032920d41880600856d3b0001b880e43dac90002a080514903a78c8022066f7800441bff10001c08013490434b882249abc700010081f6070003f0801e06ea6c03de08006490a38a8816e08005578c238c80020803607003f2880160800943036ce480260642a0002e0496a40038194234006a0ef100000e43c2ac0006,
  0x8013f91186c88068b3e628002e0806c290196ec805608041bf047bd08048031d2001000800d1f1c3f2080ce08070c7000214805e080086949eb5881221edfcc004604000801dc0800e3b061b4080d00800199091560804e0800fd90039e4820007d554001208004cf004060804e0d20ec000a028c50002002bed000b46f6f08008208170bd00012c8140080337900b93c8040081343500197480ba0800b65002c108026253bdc0052080009708001a31852e1002c0801cb700090880220d3d1c000e08004c702b3d8808a0801ead001c0c80b20807381001bf080865625c4002e102e280038cfe49800ba080de5b0003d4809a081309f0035d0831416d12802e015bb380074081ec4f0005208054081e87d000e08801e0800923041cec80a20800a8b05ccd880403c05b80012085c57500023480121d0b50003e0801777001dfc800a08006070172e0800808112b10037f0801608135af0010d48008,
  0x123c24024608458e100016882a6043194000c0d70dc000e1a7a5800223010d4000e080008b080014b28ecc9001e3a6334001c08089fb003a5c80140800e7102bdcc8030ccbb0c002408002e70084ec801c372b940002083aef1000058805408032e900445080240e4d88000a368a240008080d04f0001ac813e47d35800160b433c002605fc300030a37bd000046aced8001a0800b5701082c8034080022d4eef94803637d220009e080074b011644809408010f302637c80b6023470001c0471a801b2080aa390048048144080cbff00263c82a002bf34001685c20000600f00c0000c11ce9800440806f8f00a8e0816e0807163000314806a08063b301c8908066080156b03894c80140800a212d3424806a0801d53124908801408001eb12170080600c154000100801eef000960802602629c000c0802467124684801c080b729009a8c807e,
  0xc517c00180805d5b0004fc80b208013ed3b9160803c08018b9206b38800c080014b07b27080980513e0009a0d89240366168060006e080089f014bdc80040800eb90112d4803c085d4a5000264800267948000220801c8d000f0c8050080035b007bec8282124be8016095bae800560c06c8b000004800408000fb08006df0105e50012080def5003c00804e08012bf22d40c80c20c42e0000c080009708003f503348900180803e0905a508801e0806ef3002e34801e08007c97f95208046080008b03d95c80182cd1440008080038b0208b4801608000e30b965880140802a65002000804e09740f1000014801c08009550036fc80d217a7f800e005edd8001c4f1af0000e080020b008a64804e0820e1b00035880126b821c0054080215f00136c8082853758028471a400008208034e100054c800e4556600088080011503b4f080186a8ea000620803b5f00067c80400806ee30148bc80440c702630000048088,
  0x800d7901233c803885423c00340812bd1003ffc802a080394d004a28801a08005ad24b5cc800ccc19c4009006c7ac003652aab0006010f21000307943f000c008002dd00b35080ee0800fb506ca2c802049f51403ac0809f8f0001bc802c053bcc005a05f530002472dc58000602182c00224c1b08000e58f1fc006408040bd00186c8090082085100020482a608000a728cf08802a0a1ee3f00000c80740399ac000c080022d00a0b4801e080425500075880ea03c0f4000a08027b9070c508024080112700e628805c0800827004bb0800a0523ec0020095d7ab00001c809c0801931000f14801805a2b4001e0416480072080074f1aae2c82e80800d3f005c84818408001fd007134804808001070d5cfc80200800449145bdc805e08009f502feb080240800d5538aa9883140800095023e00801c08374800500d98280070080006b10daa8803e080ea35000e6c80cc,
  0x805f2701185480043cc9e4000c080e369001e3c803c023424006c5dd104021608011c3011280800202fcb4003608e9f7d000010804004395002cc08001510128d883a8080755f00080880060805abb019d0c804005ac54002c080083301501c801808016970410d4804eb650a800463b4f0c00180293340030082e79f00062480260800dd3509e70803a08084e300485480a421b914004c080025f3500c4800e7894a000342299380032967a840058080040f20aaec8062080009708001a51342a100ee080510d0002f4818c080120d05dc54801e080332b05eb908042db20f40012080018500da2880660801139000d5c801e0800d3f01fe0080082087f000160800b8d051b948540080100f2bf46481680800805031c14800812476c00340801ee30044948030045294000610fd7000140801fb5003068800601b4dc0018021b3c002409fe9c001804f1fc0040,
  0x8166a30005b4805808084a90005948018080c81d00336c803c0802d4d0ab38480560800da30104d8800c1472b00054942328004c05f37000260807f190008e48090080038b00ef1482e0ccc63c018808000a3059a7480660806d0d001eb880100801fbb0ac0388036100007f03c984806e01a420003a0800757011cc4801e08003c70064508014080014b059b288012080bd7100769c805408035bd02f8c4804e080892d011da08018021830002801c6e0003808003d1012110800a08053f30004ec80440801bd9001424806601f38800b20800e5700d8848036027f180024080e83700021080cc0802b7b004a58832608059f300343483eed14210002609fbfc00060664a8000c0b1f80001c09cd98003e08153e300017c80580804505003b64801a08019150c57588010083cbfb000348807a45ac9c006404ebdc0104080c00500028c803c0800493082c0c805a0b5dc80052081c6df00024c808c,
  0x80006b08000956bcfb1000a08015d7010af480cc080521902ff6480860801549004838804008000ef080010701b169063808008bd0019e88010080267b001f68803208004cf6c0674800408001d314a1ec8090332fc40006039a500012080bafd0022a4809e080002f08001992a1751000c08090b90021f8804608052db018dd4803828c804003408000531bbe44804a080a9b1000940806401acb8000805411800580802dd3008b3880140800c2527e2f08018081f2af000160807c0801855000be8800c08177950002d08086080990d000184803070cf6c003c08039a702cc5c802e524370010a0808077000d7c80f407113c01827f429002ec08003d100cd3880420800dcd0259bc800602464800180800a9f0169988038080ffc70030c8804c0915f000960806983001914800201b8c0001016ede0000e26fdec00240288440072080015d08001f30b11d900dc06fc60024c08002770122288066080020b514cec80023692680006,
  0x9b6d0001a082bd0f00049c800a08104890001688108080023b9ff8b880da0801c1900094482e00826c9300050483381195340034080443f0066b480c208029110a68f8801e0800b9b00633480640800b1b00144c800c112b3c001e25d730004a2c479c005e080022d077d00800e042f4c001608008db0626b880540f83100002080065b00e074801e56473000120781b4005a08049e10011988016bf250c0054081522100183c80360801849001038802a08050930003fc8020080c06500020c80423682a000042f2f08002408001bb05f130800e0213ac04d402e0fc021c02ee9400ac087ce4700003c809e08289990002c0802e0794ac001801b7bc002a077a600014080008305d908801603090c00421d6f5800560e737c009608001f7007930800a080063d023f04809c0802581028cbc80660803d190033488002080009d08000ef02656d0006107db8003c,
  0xaf65c006c1d1f240044080011500f8d480540244ac000404953c007a0813caf000230802810cf20001e080492b001f2c802c4fbe54001015ccb4004e0860d2500003080200eb0f0006c01acc80066033acc039608005a70686c0801e0856cb900002c81325cdb60010e22c0ac001208019b50032e0800a059c340014082f86300038c80be1959a800500810d63004c78801c0c70b00008080355100a6c0801608003ad01caac805a0655e0004e10a46c00140391c4009a08000b3058f3880a20c46ec009008066290081e4826c03704c01301ee70c00668fb20003080800b890eebb0803c081cb23000208801c6abfc000f28aff5c000a0800eed1fe7f880081b52e8001e710d94001e08000ad0628c0805e280b84003e087a4af0000b88078082cc2f00006880045f72d000361284cc002a,
  0x476dcc00180885bb300006c802ab34408000c10000352b8690802442e508005a080103d1ea11c8042066ff0009e79aca4008208700a5000150801e080154300af44801e080067f006b2880140805117004030800a78318c00920c78b8002a11f40400be080014b074658805a0802b13000b0480362401c80008196c280664b6e8300086080383500b864803a059f10001e08000c1080028d01edd5001e08303dd00016880c6081081100057c8156050dc0004acf0e14007e03a1b00004080106905efc8807813e4980006080010d080017f029ff500024d5348000608009d9011dd4801608000bf08002f90e23b1008c0800ed106a1a88012080405d02ec54808408008e90114f480660806e81007a20802e079b24025a081ee170014508250304290005008004a3020230800619a54c002e080024b0099d8804e2e9a4c0074088847500002c803665d47800ac9a44600276,
  0x100003bad9198814e06a6ec0006025e9000801b74f0010608002ef0864fc85760802e970005e880144cf0f0002a080006d0c3fdc801608000e90370b0801a08a2cc500004480460809f61001170802403a968006008646eb0000788050242408005a13c414009001df44003a080279500bac0801402e358003a080c97900623480540800e090049448026545450002a92d9a4002e08001e7190c808026059dc4002e0804f67001a88804e2ab76c001a08023f9000788809a08009771718dc80f008afe1700005480a808001eba1b92c807a87a390006608001e700840480042b2f9c04ee08001155e6000808a083674000c0800e5700777481260b18461000008801008000e514845880140801843000dc0805a08008cb2a36f480720801697020098800a0801073017904806c082c5c0096c4a5b000664ce00c0056092d88003008000b30ab328808808005fb029b68801e,
  0x66ed84002608005f3007e688064080026b00d89080b4020f5800840800b7b8685c0800201ee5c000408023a70b073c802c0446b400520801675002b38821c0800c9524d980800608023450215ac805c919444002a0803c85018a78801008a31800b64e0e3c00a21ff268009a080028720bfec805406b70c00127c9ae8000808276b3000068802408076b70007c0818c08004fd00b79880f0080adf3001d38801604cfd40092080d5b5000808800408a89c5000090802a08047bf0052ec804474e324008e02fb080042167a2401d608207800660518cc02403906bc00280800f3101155c800e1a8e10000a05cbbc002a0408d800240804dfb017ca0803001a700004ad0cfcc001e3a08b0006a04a25c00860801ae3023a1080580800061080008924cde1002a080c28f00015c807a0800ab57346088036081c28f001dfc80b40c0e3110000048066,
  0x19a1540072048708001405966000eab2c36c00341e9f24001809d500300000c80120dd550005c088228003ab06f040006089a3b50000d88032080826f002bf48022287190000897c8e000280845bab0004b0805a11c39400c0080374f000534805a6d4298008008000a3059fd8802801f2480080489188004c08007bb352680807208000df28adb48110081f499000f1480dc2222ac006208075a700020082e0025ec000422e002c005a40aad8004808013af001308800608011d701833c80ae1cfe9000440801a4d01907880180802b33002c9880240d86d000189c7d20027a09eea4003c71e8e4003e080050b0db30880180803571000548803608000c50e058480f001c36c001601d1f0002c080083f25b35880580800fbb00a638800c08018d100db908108d630e00098b37c7000d208483c0304,
  0x4e1f403000800b8d032dac82460211c0000c2d38d8000a0a553bf00000c801a08002230406a08018080027724bbf080540b0498000408048ef01e60080384ba81000100803b1b0038d080120addfc0008080260b00643c8040234dd4006e0646a00190806340000602207400320e9cf0002a08b842300005c808e0800fad0062a0802402f7d8003c032fa00018244590015ca7bb78008c0820a01000220813e082686100008c84b005684c002a082959d000430802a083a6c1000094801813a5e4007c08000c5022944806c54b76c00120802d65002ce880327dbc3c0024080350902471c804c16cac40030080121f06636c801ea2a1b8005a0825da7000144802a759450004404b59800100811471000678801e038fdc009608001b1080048b014881007e08000290800551079f2d0012c9c420005408002e7113aa880840226b00042,
  0x1e2548002a01cc24001e0d17f8002408000c708000f14395e10034080079d17c0888026080b1070070e48070080cb35001e6c803203c68800348f2b00003002e320005a0aaa84002a3beed80032080a5530022fc80040809d3100269480ec0801b05009194808a1882c001b00288e00348076f30007202a14c006a2d685800b409ba3000385c8dc0002201fd340014080006d0454dc80100800c83397e84802a02ece0001e01b72c00a8a51914005a08002bd07a76080020805639013bc4802a038b28003a08003e501527c80260801fa500c968803a082344d00039c80b4083c8f300036c8054037c8c0056021dd800422c0c9c004c1a9ab4002a1f4f580044146c2000700800047728e80800c084fc2d00010880920801999007e7c80785f8a5c003a5abca0037208000a715fcfc80960824100002,
  0x49adc00149365bc008806312c004208034810230a0802a114e3400200801ead02618c805e0875aed000030800608004092e8b048026119cc800120801df9004d44800c08000c102abb480281072bc003e2cbb50000608051cb035674801689e008005c080704f00238080ee2121e4006208008a5007760827a08006bb00af5c81e00633fc010808032ed001b0c800e0800b2d0b7e00804c0813e8f0007c8802c207ef00058081ff2b0001e0803c080036d0a8d68800e22054400060800e4b5989408048916df000a8453b200004080867d000408804e0789cc00800573140046023af000c80800611037be0800a01c6740066039240000c08001f704bb58801e084780300009c8044b3a10400240878085000034802a086091700002881ea08000fb366564841c082305300007c806a335d18008c069830000a0807e400662c1870005c,
  0x20dec00100805c7700120c802c044c840072080526101d7708028080005908008bd028bc100ea08084ef006f6c84f80823bcd0001bc80780800b1100234c800608005c94c42808012080024b00a9a4805a080abf10006a8803208e43b500001c8042080d8370083c08024768f680048cf4f88003c08000470412f080061251a400182812e40048080011500ead480d80807a1b001f0480781fa5f4005402a32c016e080130d01ce8080360800a3d2183b48006080232f02a14880701fdd18001a57bc24002a080051702bca0803409cf7800200750c800405c5128004808005e71db938803c080112d32b770804808185cb000de08014038218006a02daa4027608071f50004f8828e096e80900000c81ec05628c000e0800fe91ec938801e08004c7a11ab4800602e7e000120801e01042a64801601b87000741aa38800300800f2511a83882d6080139d16f63c801802e37c0028,
  0x80010d01088480780823aad000e0480380a54fc00340800209030264809808003970e4e8c81866673180016080205f007a3480140a9d74000a0e34c0001e0800a853695dc801e080121f033a9880860800dcd05a844820802226c000e31fc100166080166f062ebc804a0800cfb10fa50803c080161b016df8801c532e00004808b40490000908036291024000c02aa44001208018ad007d88800c0af230004a0801a3f042a6c8010080292301692c808c080ae23000c1c801206904000100801d9500306080600ed8a00066080871d00791480fc3bb65c00140ad8e403fa080005308001850a7701000c0ec4a8001a0282bc003c0800e9505c0e4801e08000fb08001fd0a5a01028e0807ea700171480420528a0005e0800083096d4480d208012b91ab20080cc0800427a842488054117e4000142f2e38002e306594002008000c59ea7dc803a26f1a800480305e80086,
  0x333a0000d208001250a479480ea41eef8006624dffc000a0808eb1000b288044084b923000220801c15ed48003eafd5240028080202d00f8f480200812faf000184804008004490073d4802c081a11f0000d4814a080028d007e50816e059f84005a0804bad00c5e081600800cb906efa0805080368000280800f4d4afb5080500815faf000b908232022f5c00c6080949f005be081d40800ab5007cf8807e08003770e1f84806c11ad5c00660590280062080827b00064c8012045bf000120e17f4008208000e30229c880140838ef10003e0801012c600001e080009d08003e5048dd5001a080943f0007d0801c919698002c0804be300a10080840802e6f0098c8807829973800180800373655468805a4e2b84005208000974e22808276a7f0940066080283f006678803831cad8008e0802c9304ddb4806e9fe7a0012008004eb19d42081da691cdc002a8443580076,
  0x8131c0072195248000408ef567000030802c021ab800a008001cf7a52188006080093556808c80687cafd4006002458c01a8082c9f500069c8026080001f08001670ef4210004023778003804e81803420806d250002fc816e080010d08005ad018ad900760b586c00060c411000cc08144670015d8800ed81894004208d448002808089450005e8802c08007e1016b10802e0494ac0060050afc012c08ab3c100006c8006081181b0004b08054080778100f858802609907c001c0e5074002a3e4a50000204b224002e08007130b2890801e4d529c000e01c56800a80801ec5004928804c080025f0800301024b11017c0802c7700b78880a00803e2f000768828a021e7400ca17fbb000bc080095f014558800a080a1410009fc800e080063d1bf488806a08000d305ad44802aaa92e0006603117c006c080300d089b5c80260800a3d0459108004183f780074,
  0x8149d50005b481ae081942f001158815c033330023cc32fa800660802333120e548016080303b038c40801a24886c005847577c00cc0800b8996d89c805a0800fd317c01080740c7a08002408009350093e0802e08003a1021714803608c9b8003c938ca00008027d7000581db6e0000846e71000e2359e74031a080064d003b18804259a674007e0b05180066080003504fd1480460800c731a1f0080fc376d58001208248630000fc803e249e0800b4353f000010080018503eb2080500801475109dc080364f2484007208127790002f08088189720025e080097700cfe4804a08007eb51263080280402c000420f00b4000e1fa9200058085d62f000090804e080080567607481520874b9f000070800c0803c4f0003e8801e080467b0327bc8066090cd57000010805a080155f012094801262ff4800a808045af0025d8800c0801d87030c50805a,
]

theorem S0 : RSFrame.seg 52999747000000 52999747997414 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004101041010410541504450010550500015055150451044510410104500540410044014510401410010004411545551001010541444454400550541145451455155040410410450150451450551411554411414415040115550401015014044551015411444055051400411454140500504454055455550411405455455500545545410411551554510555515555555554454555555555555555515550555555451555555515555455554455555555455455551511455555455551555551555555451555555455455550555555554555555555555455555555555555555555555555555555555555554555555555555555555555555555555551555555551555555555555555555555555555555555555555555555555555455555555555555555555551551555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999746991808 0x0 D0 8036 = true := by decide +kernel

theorem F : RSFrame.finOK 52999747000000 52999748000000 52999747997414 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004101041010410541504450010550500015055150451044510410104500540410044014510401410010004411545551001010541444454400550541145451455155040410410450150451450551411554411414415040115550401015014044551015411444055051400411454140500504454055455550411405455455500545545410411551554510555515555555554454555555555555555515550555555451555555515555455554455555555455455551511455555455551555551555555451555555455455550555555554555555555555455555555555555555555555555555555555555554555555555555555555555555555555551555555551555555555555555555555555555555555555555555555555555455555555555555555555551551555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999747 * 1000000 ≤ n → n < 52999748 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999747000000 52999746991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999747 <= b) (hhi : b < 52999748) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999747 52999748 RSData.cov b hb hlo hhi
