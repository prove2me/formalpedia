-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999953
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:32:03.781418+00:00
-- url     : https://prove2.me/submissions/b716b629-c09f-4835-86ff-cc11253d7510

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999953. Every even n in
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
  0x82356100031c806a080098909cd088042080274d003a44802408837c700003c8012080692f0014588054084b9370002a0800253383c01e02c1e440058081fac500057c80480807efb000534801a0430a8000408004a903cde0804a0825039000a1c80161928a00020080042d004120800a13ef3c00b4082002900027c801208002a12f9400803057ca2000247b58c8007e08000712cb35c803c0800c73024054800e1718d8003a08001fd01bd74803814ba44036008088a5003a64824c0590ec029e08001999a9a70800c464aa8002401c7100014081b7ed0001d88024080022d00808080064a12bc00222ee510000e083907700005c803636a168000a08003c701e75c8002080260b0b0ff0809c5fcfa8000c080019102bdc0808853091000500a02eaf00001080340660a8000c08037d5023070803014a870002a05c064004e1d394000b43e0e6815f0,
  0x8352610004a480a8083e87500003c801e0806d31004d5880cc080116f023fd080240200580032081a0cb00008c804808228070002a480ac2ed6340044080a597000d54801c0821fa90000b48036080010102bd70802408314a5000438801e435774008611254000d6056ab403863ecd5800e808001cf0342788012080008b08003a102c9ad00c80826ab900006480f4080115f3443dc815e1d87e00100080000d62b1a080260269d4002e2abc580036080b963001bb4801411b474001817a7c4002e9785b8007a08054fd03163c803c1cea1c003a0800a7f0139388036067eb4003891b7dc000a150c7800600514f8017008028ed002948803a025a9400623a9ed001604eb1f00054341dd8002632afbc05b208081df003ea880ae08116bf0020cc80460800c07022f50805608010b10cdb2c800420b71c006c09dadc003808004694c60c48054,
  0x3b35a40080082eda70002d48078079f94002a089c20003014d80000ac080c07f00031880120800199080044501616500800803341009f74801208134bf000d6080285dad7000183bca6000021c888c05080801391019af48246080004f0402c0818008008c305cf4080380800f47012cb080100804d2900e970804e0800823002e5c80020812e050036b0800a08079cf000d5c80505887fc00129f3c68004008076c3001c688026081934004857314c003a01dda800144dabc0000a37cecc00b607b4c0004e080ed070031c480040802ab90007d4800e0800ad90025008018064b50002e12dcbc017408035170015cc800208005cf031118801c080017f31b4b080205dac7001987fa9e0042c0afd47f0000088240783ab8003c0693500010080042d033bd080480806ef3001020801432a968001e08032ed05600c801c468084000c335ab4003c,
  0x80020900b02c80120809ea1000470814a158bac000a03d78800240800815011280813e0834fc02cc93858400ba10000357c1f4880220942df300000c80360250c800c80818f3b0006c880820802195037bb483360800d85013ba8809c70c830005046361000040803055002dd8804a0809ba700076480420b4830000408012fd1f83188066080179f000a14805008185f9000cbc80760ea9f000240264180032026b64003001f6b4004646720800ce0800ae501231c80240319b400cc08097430077e4800c09e8540036082f9a5000a48802208009593ec07c82b40811651000244802a0b6a5c100000880301b1868003a10000ef3113048024039e4c00180451d400f003e58c041a5c06580060568a280038090a665000028801c0800eb9004770802c031ca8005206c4ec0032080434f00047080180803833027d0080060800b8d00fac48028,
  0x1aea8c007008907850000248024080043f2153dc8014c458bc00220af53001ca0c23440034080067f121af48048d4696400aa057b3001b60877ac018c08029bf0191bc80ac068574000e01e38800e2082b4390000b4803c084f94500003c8032095e4800160800dc706753c80121ecaf8002a01a6ac003808055630013fc8042080004f08000f1a30f0100d0080060739126081880abfb0030c0a09a5500000880040809397000330803202c644001001a21400060809f8f001860804e100033500a04480a2080007108000835256c10020046d80001602c094008a0800c1101c140800608001df0560348002080032903f430801604c23c003008009a90096b4807808548bf00003c80140800509011d648046080001f080014b0bb801000e2fc56400e2c78120001808001e766c030809c08003970248888098080317f0029388024081643f0010c0805e0d5f9c005ad69d70009e,
  0x801a1100175c8040cdb81c00300801a0500180c809c1010f4022a1508500198b1d3c001600805d4100fa80835c0a0418009606af1c0006063050001608003292421248008275dec003443a2ec0012027d38001e0800737031b6c802089982400940848ba5000054800c080008b08001cf03b755005a083825b000168805457dad00018080025f4252808002081e5b1000104801627345000301c2e1001527cb0a4005e0800529256bf0800c8b9788000e05e07c002203cd08000208007f70046f480060907b80028080045d01dcb8804e08392cf00042c802c47f4bc003402598c0300081e18500063c803c0800ae504c494800808025130038a4804008223a50001bc808abc244000a202c42402fc080025114d88c807c080089b0570cc80260800449010f4080229b3814001408002c504ae3c80720816b170004d080540801c730008f88012,
  0x2aaf000125c8dd40016080110b036660817c0800833533df882680802ec30190f8807e08000e3080018d01413d00260660b0001c07645800320f0e740076080017b024198802002e478002808003350800463004e4900864dedb4007809504400225a0fa8002a08018c10012fc801808000bf42ff3c80240aeccc00262acca0002a11be9400180807edf012fec803c161b7c007e0ec24800220408b401dc081456f0000dc80460807441005820820c0805cd1011cf8836008006a106dc5880d808c1f1f00008880300228b8002808007e101e04880c8080a3e1008308801c0800d5507206080360292bc00360800d13006918805490d6e000d808019931037d0801a0804c1500158c800408008e10b2fec80061394b80054080cc4100018080741abb28008a08ce7c00ba0806f530009d0808e0808dc500a80c800c0a746c004e0459c000300800053228a208002,
  0x80b9ad004018805433f160003008005db003980804e0cdd9c00367c9a380082b5aeec00326d5cb000b20800355009eac800c096d8c005a3eb26000080802b6f0048d08048088240002408360d1000428800a01cc44000e0800335007228802aa68f2c001208013ff179cf0806608041e7000434809a08aa845000030802c08045ef000718806637fa0c00ae2b853000fc0800043036bc8816c08072070102008522296ff40020080878f00193c800c1606b4002a0800125468010801e063bec0040081b5d700015c805c0800a7f036a9c800c1686bc000a06bb5000120253140084066474006c060a2c00c008016eb004dac80980801db7001cc4803c0801da70068b4804e5f97e800160803d1f067284801434e43400100813c69002c4c80a4099e140022940cf801260800c5b023bd480da08136e50002088280080002f0541c8805c,
  0x80032b08003b30063f900ea70da04002402de6c026849b54c021e31e5b00150a5bb7000100858f2100003080f651732c026a080794b000d50801a0808ad7013dec803a02cfb80008080090508bbc8806c0223400060080051720b400800608073e50097cc80160815cad000b28801eb7a62c00480800065080013d089e8d009208069e5000398803c0800167019fa081c00808687013da080187f365000bc0913e80016d9a4840038080ebd500069481ae14574001da080007f05bd7c8002100019903eb58803604907c002402ebdc007e0800e5901826880b4081c8a7000b90800a0fe844003e0e7b20004602760c0020662494001213fbd00052080170f022404801401cd44002e644538000e04f5bc001e081adeb00017080880801b3108c82080300800985004500846245969c003608025810061b0801a08083d50011bc8004082da7b0000848086,
  0x4c64400363744f00006b5548c001e035d18002a336054003808021e9001d84802a120bb002a601d8dc0066080a427001478800c08000b301c54080107d24a00042080a4b9000e64803c0951e9b000024806e08050e3000a48812a1e132c00ec082413100007480a205b92800ca080022d0764ac800801f5040012111850000408004fd005bc88030081196b0035e8805c081140100017080940807e35001c98800296a54c004608000ad07f458800c03ff600006b5cfd4007a08587990000e0818408000fb380928821c08000835568608122536aec0048080b983002efc81ba01fe48007e08001c9297c3c809e081192f0000e0800602f90c00ba069e600040080cf3b004620804203744c004408071f50031e48010080073701cfa480180803ee1003924803e0807a2d003958800c08005f31264d0804671379c00380806d2b015bb480700fcf6c000e,
  0x39f2b000c019ee50028808032f900442080640801e2f000ac8802c0e6d8001bc01fdc800360823e91000914811a09cf0a900000882fe1000089071fac803c08007f7004e0c8050080b915000514801c0800ae72e650c80600800ae518de0c8006080014b00e790804e57333c003208259cd000430807c0811f63000fa8800c234b40001e8f6334002c0800cb901b68c80460800ab569e22080060809e4700c444801401eea400280206c40036024870000c5d78480018286668022a02a914011a0e8760000408029f30025c8802408003a9011a308014484a180106051624000c02340c003608003e50118f8800e08061ff001294805208009592cc23880d80800eb9099d68800225028c002807a07c0302086e0a70000d082a008009231059b080960a39cc002802fd5400aa338c8000280806647003f908030080353306bcd080384ba3a00052,
  0x65a06004a40800af3062ef8803c7c3da0004a08002330940c480181c36840024422e0400c40808edb000a8c804a0803541008848803c2558c00018086030000c179eb8003c0bdb00000a4171d4000c0802fed000c8480140c2e6ed000004809c08212cf00050c8006080035b5e1828802401efa000183d0b10006c08016b500555880100800e21048b28801e08000613b4e04802003b9d40036082f47f000110816c08002411fa44880180808617000a08801a08200dd00167c81620803055015f50803417aac8001e35f76c072c0801cb70053ac807a0804b430004a0801008001df012300801e08011fb1f2bac803e1684d8002815bf58000c08003cbadbfe0803208780c700018480120813d2f00011880300805beb00212880228abcac00060472f8001408046010005808082080285d053d0c804a08005d5006c8880be08046cf000b3480066394e00014091ec80084,
  0xac08c008c0838dd70000f4803a0554b8003e57082c0036080332b01d9f080a2080074f008f84807c0802a2f00360c800ed0bf28002a0800c8302aa6c801208033c100fd00804c0803bc3001128801e0800f4f1660bc805a080118100e47880143af7b0007208024df01a8b4803c629be4000a080b8c70007e0800c17b038000210ee6c0030067804003c0347ec0058032cc401a60800fa1163c3081ae792d2c01940801ba7082f0c82224cb69800720862ac00363d743800caa81614000e080006d080009d1fe5f9007c080bbf70003f080c0081e5bf0000f0801408005951587b8805e08006df55ac04800823590c001608000f1057870801808170d50003608018080026b0463b080500efb30000a08213cb0012cc80b0410054002e0d37400026080263b00746c805a084234d000440803a0800a8b06183c8108504b7c01c271a588022e081341d00081c801e,
  0x809cbb00d094802e0cbfd0001808006a106a5008062080018d010d9c800c1368f400ca08000ad019770807e0807e7d0013ec800806cc740016080136d03d9c88014081ac4700019080523ffe3400660801b41019440806029c700008a0802e93004c8c800e02ed3000640e6b080006080143b000c3c80060929b0f000030800e0ddf74001e0803095001eb8808e185f4c01760801f85005db0839c1a98b8008e08261cd000a14800e13d1a000f408002c50e07d88042080006508001eb37002d0036038fe800b40806ca9003120824e083137500007c80240c0692d000004800408008c3155a9c804201acd0000e2d3d6c002e084bee1000108801e08000c76b3274800814a694001614cb80005610bc740016853818001e080062f0159fc802a12fe8800080816e050003688012240fa40040134b2c022e0800de500eb68841a0800ffd0014948032021af00016,
  0x8011a704da4880563f5f5c003c0718040012080028107ec5080224a3fdc0042080576d0025c8805a080199916c6a48132249d50024c08007d353e9f88210030a98027808013ed064a38802e19d154000e08f82cf000010804e08069df01ba9480ae080035900c488800a192b64001416e8b4002208009eb00ed48801e080018516a0648054080be21000ad4801a08004d516c0c080040802d1f01690880621287340048029ce4008408002cf00f7dc825e20d460003a038eec002408098050018fc80680808c89001e4480460818880128080251305a53880181e1d68002e0935fe500000c820669f76000280800d8b009db080120800db70965dc80260801445018160800a110154002a080b4e5004c68800c0520e00026080181d26251480acb06d5400060801565002d90803808004c7004340802e08006a3113dfc83921eb9c001020800419009cec81b008a735900001c80a8,
  0x3af08006e06d49c002808000e9080010f0bc16d00681db6fc003a0801c2b001428805a01e924003208025b100280080c6020e0c02760504580036125884000a100002b233058803c03b730004e082c63500012c802a08001a3074b20800c0803f37031668801e08035e7000534802408000a701890c803c08006a102925c821e083fbd50002b0820401fa98000a3112ec000c08a2d6d00003c804e0800c41044280803608001df037af480063ac4e80048080004703a9f8806227700c006608049df01e3e880160a6854001e080003d08000bf0f3d81001e08004e100cb1c80f006d58400480800449010efc80261e93880082080161511d084803208009f5091ae0800c2488b800100809e170013388048023b98006208526f300008c802803ff84001429acac00220800083060168809e080146f00962c80100cfccc00200809e3300085c80d00801835094b6c803e08001370310608004,
  0x800d13012040802409ed2070000088004081c93d000270801a08000ef7a080480460800ffd004ad080060809f2f00ef4c80541f0dac00e40e83d402c408002a105454c802c0822e3b000254813c71b8e4004a08032f300e1e88204379240034c080138100262880188f407800180733f8002a24e0c400560800be90d34c8808a1a05dc00360a13f8002e243294006e171af00036111fc40012080ec29004600801c08027370e8d88804a4756c4001c08008f58a483c803e08e48000e408001910800599010bf9024c08007bb035360801008009a3244e00803c034e48005456dae0003604eb64000611b4e800ae2242bc013e2307300188080015d05068081f2080094d97313c804088f134000e01ab0000880814ea30009f0804e18eff400620500f000ae083cef50000bc802ecc3eb8000c080008b0228c0807808002575259f08024,
  0x802dc700089081a25079e40080789cf4001e1a509001d80801931006600803c08000e307927880067ea9bc003e09bf000072a5ec24004008000c748b634800c0246e4001408033a30004c480a2089ae801963391ec0156080051b46adc0800804825000520862adf00003c8048080050b0191ac811a08000a70490c880140800f953ab460804e0803cb5028a74805a08039bb00bff082d60a6bf4002208046df002e2080260a756c000c080b8750009a4802401d464008408005510035fc800a95d28800a8080025100b71880fc080004703c4b080f00802519015810814002dcd000282a44a0002c08100a5005198801277ee14000a1d4f900020080eccf0050b0826201a8d400c24bf298023208000250be3d480fe01aeb8003a6b2974010a080a2f70023208018085870000618812c004038568c000208010c90733a08090,
  0x16f4bc001008015050021b4800e01d530013c080024b006468835c0801475006ec0804228e0c4001c080066500b7cc802403c63c002c7fc82c020808007b51da53481c2080f0bb0003908048080016108001a300dd41002602110c001e0803b7b0143a8805208000a7019f14804408062d700c50c802e08018d900dad08050132f50001c0818ba10004c880240801ab10428d0800e05cf0c008499ceb40012559a18007008b5bd7000018808c0802d430120d0806a2055e4006208024d9034888809613012c00340800dab010dc4827808024b5000964804e08b716300002880820c8c1c00a4080af5d00becc80064e5d40001e083c62f000064809a080048108005810053d100420841b3d00003c803608298f30002a0804a08066470013dc8070080244d0012fc836e208450008208004fd0036fc81042598dc004802a364000a080179b0010e0803e0808a79000824801e2212180016080027701e5c480e6,
  0x80181d17d91080a6128424000e6b7688015a08013670171e482d2080032b1b62f0800a084c2ad00003c80500f02bc00520800e1d05c5c881b8081520b000aa8807e080109d001d2c807e719d1000a00887d000380844e1f00014080040a16b800426333b4002008064f700ba1c802802bfa4004408000c503a5ac80960802ea3059dd0806408002835c24e88036080164500bbec804a01e03800600fa5f801480871f805787aa688001c08626db0000f0805a7829f40002778928003a08003a1080bec800208006b903878080e208007bb8bbb94801820ed04001e08002ab098910805a0802c2300597c803e0a022000900803c1f002200800c2e9ca8002201a19c0032dcc3c0001e0804db300b974804077ea64000c0800c5b02f3dc804a0801bef0021f8800a080025901de2c801405625400d80800d87008c1480667922e0008808000ad6231908032,
  0xef010012608003d104359c859a08008bf184650803c0800d8b00109880ea0590f4004e08014212686f8800810b5c800160819c5b0000b4809e601e1000040216a80026049afc005808017b912146481b09b148c0002045bf8000645a91c0048382e44000a46d2c800260801a4d0165f48024080f5b70009bc801e5081980018037b28000c0806ef900d840801204f51400180883dfd00004c80166f51c00014080564d000c9886c0080189b00134880580c43380066bc826c00060800acf3b4a5080480801127019c80800e0800151010b7c8030066164004608005db0121c8805608007790045dc802a08008f92bd798801608010af010f44807408002f90092b48024082278f00022c80640819699002424804404d7dc01aa0804e170172b8800a72129c002a153e7000ae08006f1003c54801a01a68000220805345000abc801e135f000008,
  0x372ad80118d170780008080013901f55880240802e07014ef0806a080066511481c80b49d9e0c011601cd98011808120df003af880f217260c005aad0f60002208008154060d48078080023303509480140800eb7657b44802208006f10d7d0080320800cc707e22c808a080113902a7d8801659a5ac0038080031300aed480b43f205c032e08012b9028ae8834e01a04c002408000430fbd84801e080f8ef000768801808019b100475880561a7b8c00460833cad0000608030080114700c3c08012080045d17dc0c801856f154003c0801cc9056ba4811c080ec4d0001e480360800a8109c910801e1bbbb400160802ed3000d08802c207b90012c051f38004244072c002808026f500063c800e080015108001c90a2fb90010285858001a644164003407dc04014c1a04ec003c0816da10021dc801e08013370226c0802408001c11c3b58805e0a5624004e470ee000a8,
  0x43cb000620b90540034c19b0c00180edd740044160fcc000aa46928002a2308bc000e08007f7005be88042081dbf300157480b208004c104faa0802a68186400fe0991e4500001081c6444264028a08038570094d0805808002871d9ac08020139b8001de08304510000b4820c088163b0000bc802408025010008d480640811fa50001a4801e08483c70001e0800208024f700202c805208001670a8cd8801e0280740024080481d021ffc801205ac900002262d8400b208001390fc348802a0800cb53db24c805a08000f1080040f060ae1000808741f5000070801808009a9c459208030080178d000a008028080061702be30801407c2680022c76e6c000619c78800780912a800c61c1634003e080023b03cdc0801608280f900024c806c1495740096038e50014a0800e7102d38480d40802beb0014fc800c080078b00269c80c62888b00016931adc01d6,
  0x80003d054b7c800608013df002670804e088c40d0000548054a89c84008418fb4c00b001ff5401622552800216052c0c003408008f901dc7c8002080059f27d4c881740801e6d078e00834cc93a680018130b18002a0a674c004437519c00a03c86f4001e08001cf0105608198080110b002fd08018421680007e080143b022d1c805c0811d3500217480dc03ad4c0062080061113fd308054080503500731880180b7e780004080039705d4b0800c08052c30104b8801e9c7554001822dd9c0054246354000208003a9003dc08040080102b0314408158d26530000607d47c000609f7cbd000008805a020f2400580725f407a0191e34002408221590002bc8018031d24002208015f7001188801e2be03c00b61ba850000c080060d00a2b880120d4f6c000a080118d03156080080fdf9000240800a570032d8804c,
  0x8b32f300001c816e027dd8000c3cfa00003a04d07c00c0b88fe400020807e43000a48800a0c534c0042080003d14c91080845f4b2800541691400062082ca7300028c80280800493d8876c80261893e000581737f0007808156230000c080026f3c2c005a11681800223308ac00380800bcb0358548028da3d9c0048080025f06f15c80060800ffd01663880240b2da0001811fd90003e08089ff000ba4800a08104090001e08096068b8c0012454830006e081180d00158c8106d97cb8002008037450080d88046093a2c002a153a6800bc2e96f00412082293d00006c8086087c20001607a88c000e0800b29158d8880047053300048080016f080017f00ac81015c100003b5659688078080094d1c86d8801a06b5cc004008055b10004d4801a080612d002890809608004ff004a8c802e0217c800026aa83c0034,
  0x801b370026f480442a82e4001e01a6a80028d2afc8004e08000e308002510bdc85001a24e008003008048470027e8801c858630006e08000fbd5d25c80047507bc008008035b7043f0480240200a4002802208c004a08014bd0f5ae080a8cadc30048c0880bf9000058805e0800aed002124801808035bd004e548006080004f2c7c0080180804db30261f080600804fdb0005108074080556300d858800a082a227000414801201bcf0001202d7bc001e829650006c08004bdcd6cc88366072714001429865400423d21c0000a07f6bc001e08007ed01f53080060807a050012848018083bf5300032480742f40040004579da4001e1ff6680044049f000012125b9c001e08012fd00ad208028104eb00018080006b08000fb02fbe1008008039ef002360802e0802507035484806602d34801700867dcb00003881260b2bd402040801b5900615482e8,
  0xae7c4002a08087c500fcf88028080a27d002aa8800c08005150141f08008081949900014080160800ae7003c0c801208030c700a5f0800e0800b9b2b298c80242e93fc0036081e2e30007a0801c080009503aed88024080009701c92080245cbb480030080021d08002a5037129008008011a700296881d8080d523004bd880200808e91000518800a0801f8501b354806c04eaa40008080cff70003348040034a4c005a633ca80032080045d023d04803a4aee000026080125304fa7480f4bee444001e080007f0dc890839208006491dc3bc8040097266900000c80260800871916ae080a0a16b20008a0686c4000c08010e700f30c804a4a0aa0008203ccfc0024082ffe300021c801e080a8a90019c880080800cb904c628823e08079a301731c809e1cdbd000460800b2d00369c800c080d50b0020f480200825d2f000404802e08001b1034710808615f73c006a080944f0002d0800e31a7c4003c0bf0840058,
  0x3508ec001895fae4000208012970616b8801c0a25a0000c080015d076a88801208005d500890480140879fdf0000bc806c080018508001d3012ebd0090102b5c019008009ef8bd16c81d604992800d0150588004e0800b8d0123cc8294acadb40086080510b0003b881c64b084c00b40805261002a24807a080015b0ec860803c080094d019118801e0258dc001213c16800180801cf31bd588804e78c7c4003a0888cab0000488020675778001203ace40006080d021000598806c0800407006bc080fa08002f500e28c8006082f6950000c0807a081f0e7000b2c80ca0d675800d4022ed00088159780005406d428001a1e92540028080c0b3000d5c802c0800209048eec801209a8e807bc0669a0004c0801ebb004d88804201cd94000608020c3017e088050020558000a118d34006228b140002e9f31740018080824f00fb4c8014,
  0xbb765b000004801e085b615000038809a22f44c00de080755f00412880a20ff9e4004e08019a302ce9881a408035e7012de08386419abc0012080031303ad90801c049ab8000e0808ed300da9c80460800737010f5080564be7ec0100081afdd00176480ec524c5c006c039704001848e384003008001370149ec805202a48000927c007c000a0c5988016208065a500b31c802608156610006b88052940f4400422edfd0000c0e7a680026080b82d000524802802b6440014080048b00657480540804601002834800c080528100070c801c6b09c4003c081e7ed0005ac827e551c98041855c608012e04847c002a09a1a8003c080092307ddb0803a100003d03d98c800e080575f000b2080e46e5358001e0856cbd0001e4807e535820004c0fbe98002c01a0b0006a02958c00962f77500060023af00012,
  0x800cbb3719e88008088e6ab000028800c0800c2f0c9620800a103be4000808009e300687480280801feb0fe5ec8072080025f00f22880ae08012bf03d53c8426081a8ff000960800ebba854000608002e7011a58802a5599cc006c855c6400b48143cc00220550200008080089b010eb0839a0801279000ffc8008099a24001c080082100fbf480e4080e45500039c802c080023b032c74809c080546b00b6ec80060e0f9000180802bcd000bc0801608006fd09b244800e0887bfb000038812a0801567000bc481e61bf31800480421080012080694900048c808c04e574001644a66000b4275f88024299bd0400be0800685026da8804208054fd017a6c81140803e8700666c822e1000065208d1080540802627075c1880260800101080035b05af15002a082d6b9000098800a08000a704ac948008080116f031ccc805208002810b47e080140887aa3000068801e0222ac0006080067905fe908006458cb40078,
  0x804c15005cf4800c92e35c001808003a903a08c80141558cc00240816e7300067c80ac080006108685c803cb6129401f202d1e0008008fb35900002080600261e000ee080004f08000bf0bbe9d0002080485902b5808018085d30002a0867ba3000154802a0804b3b0003c880240beae0000a1541c4001a1fa4f80042b2b7cc01800833aff00013c807e0d3108005e402984007424e1f4013614d9a803240858e2900024080860800175080019102dc8d00400375cc000628e1680018080055d910608800608548e100006c805c6fff0400b408003c73834ac808a08008710832b880f408006b903ec7080560275b4005e06eb380038080ecf50008f88034080032b007710804a03680c007c08000b5048b4c802c089dac900001c8418080820900092480860807c930002908006080187f01aa2c80280800b3f005c1c80a2080fd7b00117080bc08001d3080028d04b2a900ca120234001e,
  0x2f9c10000e0800773038b3c80280805b6702c85c80480214ec00088e231400480806d3900775c813c08475ff00030c8020724f5404ae01c7a0003603f9fc00320802777019790806a0671c4004e01f9200014080a463007b0880400810567000eb88132080047f4521b4803e08111fb000898803608011fb0f273480dc45464400cc080ec51000714801ea6fe60000e0255ec00060801565022658806a080101f003a74800e049bf8000c0516d00018080048b00364080ee06f9540030cadc1c003e0800c9d00c2f88048c2c0d80072843a0c00a205e1f000903ab8f000600819229000910818049f090001809584001060259a400da08001610123808052080269b0b6c4c80de080033d02b26082820801fff005e5c83c60cdb9000120243b4002a080f01f00016880200206f8004e8b883c00480231ac0010,
  0x601264004c02d1a4005406a104003c293eec00260814629001120817a9bf834009a77491801e8066cb80358080074500f7c8810a02dc2c00460801d99004db8803209e7a4002e0800a6700c91880080816987001f788022082af19000cb4814c03033400280800761021abc801208000ef080010107fa2900243e7870003e08004e12214c4801c12aadc000e0a8b20001608000a70dac9480240a5b7c00e00255dc0024088742100006480646cea6c002a205fc800f0080bc1d00019880740800509109240817e0801aad0008ac80fe02832802a408000c108003050bf4010008025810002a9fbf140066087e20300007080580811261000960807808008cb1e5af0802c08277c3000188803a080098f00d6a480380809fa300734c805208000ef080040901f951001474a7e802b60813391003a1480bc4c3a840120080128f045e5c8004043e3c003008001cd30bdb48006,
  0x814a1d0000c0801408027350078e880640802a01001e30800e090b240034098f9401a6d77a00030008006cd01040080542f83a8001c07d6a0001208014b10215348048081cc3100086480321905f800c00824a4b000c6880a608054df00173480320800773005de880ac08000e53c6780801a01d6a40052028ed8002015f86800b408244e7000700804c080044300907880240831600026acfc6c0012100003d080006d143e3100220818bdd0000e48044083b6cb00014c80e8b59fd4001a08001b70523a0805e0f4b0c01e6080cabb0038b880a2080166f004fa483b401bd8c01760808617000340801e081c9c900010c804e048998004c08dcffd00003080360800aab048f3c80420802e1f00936080ae04e3e4006e024f3800b2278d3c0062069800000c0801541003cc88076080086916c404800e093946b000020801e08002ef03ac6c80060802e9d0030f8804212bc8c0078,
  0x524d00006098094002a091e300008a11440000417df7800185af6d800c2080f779000194809c08001f7058ec48106597540002a0518040042080051101a3b8807e04e84c001401b89c00600d08f4004008584450002c48090080008903239481b20800655006c80802801e8d0002419b618000e08005cb00f3048066080062f003a0081e6080146b015004803c0287e40034057dbc00960800a213c8ad884d04868480094080b6870011a08050080890b0004c0802e1e4a6400386ab4e4000401bdec003e08000e906d8d0801c08004cd00f978801a01f1b4002808008cb1a5c14804e0800fe900112880060800101080059f026a3d0020080f521000e2480120f5918001010cf68012608458470002dc80cc08107e700237c80207b4804001812cbe400220b18d000141195d8001008ef9801a0b0e9280154,
  0x10000290f47a0800603e3f400540d2edc000c0800eef000f84801e274f38007e8bf1dc014009b81bf00001481d8050afc00268e5260001e0961e07000014803013729c00040809887004dc4800208011a102e708804608041ef04edd48074022a9c0022047d00003001ede000240800b8967492880240800b8d0026d08038925ea0000c32856800a02abad80026080115900b5f481bc1ffc9c05082e3d64001a08008dd039dc0800c0805585000848801c0804e3d01abb0802a0800683003d2c803c0858b6b00003c80020802ec100676081561120ac00460350580024a6c3e000c008010fd5239e0807e080035507f6a4800c1b0c240036d3b42000420820e0d00030c800c46ceb400080800d3f003fd48054080387d00f3f480460805e450006c0801a0800ae500341c804008036590011dc80f80214fc002a0452a8040e0802b27002bf4817e,
  0x1846f40172080007102e200800e02044400840802e1f006b8c8064080107903402c81bc080048102e68c80f20626d8039c0801273003f808024154618000cd07a200006080a1fb00407c802a0803b89010540802808004cd03f93080c6080c3070005048018087da4005a0801247018c00801a02eed4005e089879d000030800808002e701f900801808000e3484af0806a080061f01683c8072080020b00ad588030084ccaf000228802608e9040048081756d0000bc8024082ffbf0000a480c4333954001e026490001a72f5740030082fccb00007c80240800115010f0c801205d53000822380a4001a0801c4f129e7880360d49e4006c6073040046086caff000078812208005ab02623c80fc064024010002f22c00381d0f54012054603401ce080008908003050235c1019e216b44002866576c00240ebfa40024022efc005404b90c004e,
  0x6ef300048080052f30638084600800cb500294080080801b65006470802808041090115e0800211a29c00665958b0000c08006ad009db880100e82d80054081f2dd00063080a4080062f19fbc88006081919b00010c803a0806cc70007c880120802275100d4c803c080080f055d34803604ff20000601d13c001808090b90079bc80720800c2f00264080320c6ddc002e0800a9f026100800e0800529006f7480280803ea10015e480f6080014b08002c500dde90252276bac004ab9d8f0001e08014b705618c80e208086cf00081084920809dc300078c80f00800925c74874800215de98001601abec007e08000e5080013914a541004823ea10001e3e835c0008033c6400340801acf0acd64800e2fd560009608022b700098c801e036ce8005e08700cd0000fc8020080107b062b4c804e080174106ece0801e080012508002d70349dd000c080166f001f54802a080467f017618804e24d18c009414b43400c8,
  0x84c10f0000b880282764980002080041b007f7c8018d2cab4002e132a0800121287cc006c08006df0030fc80363a45e002d008016552d8d0082ea08016bd00251c804e0806a670099b0805208005db01101c800808009a304382c803408003473d8ccc8030aa2a64000c090609100003c801e08000711c23c080200806c55000980804e03c62c00400803bf50003cc808c0801edd0514f4803a9d9f380330080d8e9002598809204806400120a00f63000010800c068ff80114080015d028550829208002ef0800655005995001a478618000408056750016b0804a080162501876c80160805777007a10804208630af00012c804a12c238006409092f1000030803c0800cb300cb288014030cb000460809f89002b1480543b17d40020090c3d500001480482c39e40052080d2a7000228801290129c000c18e3ac0026ce97a0000c080a2890026d880cc1ade3000bed6ba7403f2,
  0x1480dc007608003290299a080365e8fb400a410e8cc009a085fddd00004880120800f0b001a04802006cb3c00340288e40024080043f25506c80200c9e9c002e1367b80060073bd800f608006850577ec8048086587500006c825a02c13801fe03f904016c3f5c1c00d208000e308004550129610032080079f0f1bf4806a0801ab9054a08805008070510158688240081a8a50000c8802808015c100f0788008050ee800ae0ffa04004608004d50060c0800c08009ef28aa1880ce2cc57c005e080496302433080300800061080016f03e31100480806ffd0095a0802c05e88800040856bf900018080140793b8001e0800d7917c8cc805206625805540800dc70010f0805e05df240038099292f00001c800608058df002578804c08092b9004b00803e08016b50021bc83de32d308000a080048113332c801e09a5e13000018803c08002ef20dc00805c041c380018080d4630013488018,
  0x82d365000b9883540801597003a9081780800241026ac0808c08fff2900002881600800de7008f88820014e23800762676e4006201e4d8000408645dd0001b0809c01d8f8006e08b18c002aafcb080016080cb1700081c805a3a6878003808014710011f880400b1a9800bac5ff1c00180804ecd002a24816408082df000adc801e236db0000a08004d52a92ac800277cb78001c04b000000208018d9005b84804e071660001e01aa04002204e06000a8080033b004950809205f0fc01da08016f91b3ba880d808002d7024878825ebf308401c6082889b000240805c0800e950016a880b20873225000024803c085486f000324802a4a8e1800360f4284000603462000080800fb3162e908016bfdd44005c8401c4007808007f7049abc809c08003e5007dbc8018084c66f0000a4808e2b5f1800e04be758001808521b3000058801e,
  0x32bf8001a080205f002864800413620c0074070a6c02560801475219e28802003342801020800ad94d46f48016080c27b006b58806c10eb700032080010d70daa4800a037638004a08001011b454c800c0800a9f09a61c802e100950002a0800371015bf4801e4b3d80001e08018d700957c802a218a3000120237840030080037700c15c805c08000df080014b046edd02105d8284043240bd90010808002b300dd608144087d78013e08024d70385f4801285e6680034083d4bf0000f0802a22ff8c000c09aa85900000c8038080050302704c803c08010b1002b3480220ad98800a836d578001428be80004808000e90282b0801008007d36850b0801208001bb01a334802408006f72f8fbc8006080395b005a78800c507b40000c080082704a2f88018080077901e1c8801e0801e890238a4802c0803a2700122c80644d924400480816a9f00117c80ba1eee980020,
  0x2fd3c000e1cf0d00088ab3420009808009fd001790804c080146f022ea8801e0dda6c00e00800ed5002d94808a0c8758003c0800e5909b0f08250080795700279080e602671c02e60faea8001808069e50049c8804a080033500569c800a08008e10edd8080125b39d4000e2a5840005e080c49100723c800c04860c001409750ab000014800c080346900158c801008011f5020c348032067988000a085438900006c82220f831000ba6c02dc008408023330374ac8032081250500013080060801e2f0073c480420f09a0007808000fb4f057081c601a54400320805e27000d0081800800fa710e20083cc352238002808008ad012dc8805608003b3026264801c080771b00c444801808004a335b41c8044084058900053c804608069470195f0800208105190001dc8096028c4001d4082f4eb0003e8802808007275dc8e8802a08f0c7f0000548030080373f000bf4802a37be40000c,
  0x80011908001670eff9d000a04164000860846dc90000bc809c0801073000eec8112023658002c0801f8507c5808066028e4c00d679b078009c08003d70c6cf0835c80d42800180bacc8001e04537c000408009fd00180c8036080029500a7e8805a0ce0640002080139d00b380802208033830067ec8024034b5401520812f8f00413080ee0800bb90098948134089405b00001c82442cea04001491e99400400804d8d00c4bc80200814ca70005d4801cbd42e4002a02f3d000120875c53000054801e0801acf0036f080240537d80024251220000e081b26b000a1c82e8026fa4025e0801459000c288006234af4001221fb18000a06ad94003c080cc8b00162c802a1bfd38004e0802e0d004fbc803c14ed3400d808002830071f480b608050ef0183f8800408008150035d0801408127df000158801c0800df3001fb0808408036bb064e48808c086b0f90000b081d2,
  0x80079f0069c88078081172f0001188028080033d01213880a8084278100019880661ba0440008c12404007208024a103327880823eef140074080191503bd7c820e08004c7205c808044667e08003a043fbc011a08007790355b0808a08002c501fe3c80180800679080083f003415000e08003e502fa1080706544b000840269e8004426e5800004080f1ed001bd88008080065300cea8808a080ce7b000244824c02fd94022808001eb02be44800c06bc14002e07b648001e081a91b001f8c80840802329005c94800e0804fb700155880060805a9d00035c8126039040001008000ad08000e9070da102000857ad90000e080de33afac004608000292544188008080218500b588802e080017b17417480840800a6f01269c801e1d44f800309df45800c808010f3118508809a08011ef0012b481c408059f501b5248006123ef000580810fa30005408018080031dccf81080320819cb500082c804c08027ef0e46848020,
  0x79eec005e3379c8000208975e30000d4801eb9bc28005a083b2df000484800409fbb2900000c801e02a6f0005408023270006d8805c2fbcd00280080455304785080420800b030ebdac800ec335b000e408086f50022288094080e3c90001e0806c08851a5000108804a161e24005a407200007e08192370001ac80820803a2700d800800c0800e87001ba880180800049055c38801ad93dd4001c080962f00c81c80f202f008035e14eb840152041e8802ac46f33000d253d8cc00c40bf5a400120310e00048087690002a037b6c001a08012730099c880220801da700417c80248aed240038080022308003a900d2c500180652f4009c08400cd0000ac801008009ad0077c48030080132706522c800e1271380052a4724c00860323d8004c080483d001b008036031e9c003c445f4401dc0802f810079dc81805b03fc0246,
  0x80006579602084e204a78c0030080095901bcec802201dc88004e080013708139c802008021410c241c80426ba5a8003a0800115080014b0873e50006087ae9d0000d88014030cd0009a0800469013be48020080460903828480340a7048700000c803209233b900001080e808000611514a080540800e1d07dd1880060802b6d026a9c804e0802dd30067508008c0d00000187005700162020804019c08036cd000474804408198f500022c81120802f83006ca880d4080d199000b80804c6759a80032080c11900a51481b00808b130001ac8192080259f009a0080c61d290c0016080006d08003fd046309001808007b50080588038080142100393880420800a1f0125fc803a04e990001e0806cb3000f0c80360805a130013f8801e02922c00840800b6f0029348104080e33b00014c806008190070011e480b80800755003f6c813a03e7c8006608040df024eb480b8081ebf500009c809c080f11500092480b60800a39017ca8803c08023bf0007c0825e,
  0x800bcf0017f4801e08009550026408060080055d08005cf00348100361294bc001a080550d00686080b80846a590001b080320e255c001c31e8640050080f653005f6c801216d5f000be080011508004e100f7bd000c0801931003edc80840800aa900432c808a4ed9e0000c0800dab0fbb68802c0854f4d0002b0800c08dfb8000c708ac00024298408011404ba1001b4c5e1580252080025700c08484400f4d540006133fd8002204971c00f60f7368005408020270ac7a0800807b7f0001808015f71b24e0804008003d72a38a0800e0803dc100bd94804c6a794c000e3464500046080b65f00096c800208001cd04bec0807c0800709003498800208146e900080c80180463640010080017f061224801e0800a1306ac98817608001370b93bc8004059184005c0800a9702605c804e08005db0053b0815a17678401ac080276d04582c801008006bb0116c4803e2015480034,
  0x82929900015c8030a093bc000e0d73600024080493d0014788016083596f000054803e08072ef0015b08004090003300004880320800277005c548028080023b1dd14480186a788c005a0800c2f0a2270801e0405cc002a17400000546178c801220826add00052c85f208032990004b08014082a8e700048880160803029000da480bab29128002a997a6402a8080011b08e10c801607d9e8001a4e5d440004418f8c0006d374f000483609c0000208011fb149b048016083c6fb00063080260801d2300d4a4801c0801faf001c5c80260800649080079f00254100180800841032e7080780807dfb00022080c0b988a0006ca613380082080143311fcdc8032080037103abe0806405e698003c0816f39000ae080080803edb03665080a8080011936784080a0081d351001b0080ec080496d001538828803740802bc1fc4a001100800347255c80806a08001850f78b480085645440010,
  0x20808003225fcdc00060653a8002a0800443006cac801c0807ba900840c807e1564800096080156503ce04869e01eb3800660ba554003c0803fad01d34480a208e59eb00001080160806a070141b480060800a81002e6880140b4f50004e9723c4001008031030008f480740804bd902d6a480780800269a5bc5c80a005f06400300907659000024800c49488c002c02f714002e080028302f0d0805a08023c507a97c802a080118300472880140816ed9000100800621f34c00060800e59001d48801c0801421000c908020061a90000608023f901b6d4801608009f717a10880b60809c0100073480780800737004184852e080002b080024b06f68103900d9d60001c085f6ad000078800c0800445080069d006ff1003c08000bf4a5938801a24cab400100585e4008a080044f007950801e0a1bec001eae3ee8000c5afba0001a0809f7300616c80280800335745be480bc08017c905d6a48004,
  0x802275001298802242c294008a0cc3f0006071c6d0000e080d99f001d2c806006d81401d80807759007b84804e3bde88000604d5a400120a96f8000c4d50e0003808000970282d080160800053067bcc83866f912801960892a0100003c81ec08029a1007efc8084080531d00c654804401a174002808001390149dc800804d15c0030aa65dc006a0801edd15d4d080540800dc92aadb880200801da50239d8804808111170005688070080021d080048101e37900080801b650e85c8800610771c0060144d64000419efcc001a08aa65f0000208040023520002008003371621a0810c17452800744428a0043e08000359ed284802a12b9b002143299b8002c104930001e0742f4001606bd78005a041f64005a0800d1369f3c0812608007cd4e4e9c802601bfe8001608062d7009b348030081c0190001148026080032b09803080ac,
  0x80213507de7480320801c2d0067e881c2976ae404d202c1c000062e6a9400c8158e8400480800425003b5c800a1230000030080022d070260808ac7a10c00a20802cb3000ac880020890b150000f4804601d388001a32776c000608078830029a88010aaed5800085dc4580016080915100e31c8090082808b00018c800808016af02f1c4801608345a10000c0813a214c34009c0800c0b01b50c808208054a900fb70800e080aee90001ac80c008005d5082c9480700800f1701f32c800608165e500229880564979540004028fbc00ce0acb0800c408001070800241010d1100f008000610b301081ac08011c5089608804208002f9033a8480886bbb9c001818615c003c1240ec001a08003b92af7d880e4080201d00074083d67e938400442bce2c00600800511019954806408085cd001ac48026094bc80058081df80018080eed50001f8800e02be14002a,
  0x80007f0cdf20802408007db895248806c0801a17000fc0843a0e026c00ee0811ca7002430803208005810a4bac80240763e4000a08001cf020790807a117a9c0016080016f0afdd08006081d12b0009fc801e080006d06c3d8803e08009ad001e64803698a920001008000d308005f30254410008080c43700317080700802f4b03def080180800d3d006f608068081182100017080d60ab00c0122080a8a9003c208196046b84021204b0100408823700010281e2e4001e0d51c0007008008a50cbca0802a06980400240aa0c4000208003cb0800611003d4100360803e63013d0c801008001a508007eb009205002a080038b08006c50056a1002608018eb029054801808098b9001de480180800a970a01ec8016080085100c0a8802c067330006a3fee2c004e040a40000e8e08f40028080c7c100020480068c32980036082c96f00006c803c09afbc013e080042d09e778802613249c00220801867007c9880c6,
  0x1bb04003c08000f1060c24804e10b5a0002603023c003c080079f06f70c8004694f140036433188003c028350002a0800ce500e6dc801e832b60000808075d90007f080360810a0f00025480940273e40026ca4290009a3bc0dc003c464e7400260548f8021a08005510c560480ae080091dba043882d008031c300178881ca08343bd00008c808a0802beb09e6208016048fe4005c0802239001b0480d013329c00123951d8006602d30c004421bc84000a080b2c7000150800608001a337ee04804a0800dbd158cb0801008011590147f0807808006df0065a0805008003b317f180801204204c00123c87c800640afb9000360802983008004806808003df0043848042080069d1a7530804c05b9c800aa080892d000a3c82e2115400000408012b3002dd8807e080312d008f4c8018379aac00500805a3b003b14808e08000e519e0308018,
  0x14a300000208078950164d480040804d9b00054c80907dc34c006001e32400608ddadc0012080035f00999080200521500198084ec1700004082fa0802e07001c9c83a2080007104bd78802208048e50045cc801e08496190003188020031948000a080f0d9005334803687d998003c0805045003090801a0812f3500035c812608056ff0008308004080096b0049088018084ae0d0000d881703c908800641000029809df080b408001af00c64880120800a1315950480140800c251df8348010247cbc00540753e40006080035b0081a8804a080b58d0001fc804c01a04c0044080346d003c7c80340ac89c00060a62c000c2620c2400420818b15001b08803ac2988c03a4080508302687c842c06068c00963b83180022080109d0192848048080af3300078c8014037204004c081def1001644807210000075f850080445955b80012080006b06188c80906686b400a0,
  0x32f26400120343b80142245e5c03020801d990025c081840908fa9000018800cc7d0a00054089af13000018802c391ae00012080068303b894800408004810087e4803208003d106aab0801c533688002601f7d4003c0802e5b024be48034a5294c002ab3a978002c040f000070080002f0ca260800202a71c007e0240a000963eabbc011a080080578d0c0803a03860401860829a910006c0801a2337ec001208042e3006a8880c608003a902ec0c80463e0c1005a216a7bc001229d268002808002f9b6b45880e62aa33c01267800002753eaac04c081b27d0017e88018093140500001880240690f000260f23fc000408253610000cc802608c76b5000050800a0801b59008a0c811667a650003c0c4268005e0800cb9067f8c801e08005a700ac20800c0803e650061688026032d7401aa08009ad01f4f880e8085930f000078800c,
  0x5e202c002a031ed00012202934000c02de2c001c115d640020034aa4002e08062ff0004e080360a16e2700000c8030855f8400320800581102110802a0803085000f448028080b17f00426c807e473d90000e191a4c0034087f75f0000e4804e02df9000060802add00bfac80380801b4f0614b48010080509302987480189fae3c00260810c1f0001a88082080061f4ff8848050080130d0053ec8016080006108000b503715900427465bc001809992bb00000c804208009ad0197d080de89df6c033c0d2dd4003c080033b0052bc811c08029e9004bbc8030355a2c013c0806ff50004bc817408039e5000474800e0963495000010803a08c4e400920ec768006620caec0070080147500375c80a803a9bc000e08000fb10396080580deb10004408012410071488036182e94001808092470078ac800634cf0000d80823251000190801e0800871da05348054,
  0x9123e000185606b0006605c6cc000a784e3000082e22c0003002cba0003c72b8e8000a08004c10039e4809e08001c133813880540800133374d7082080801697001620814008013370111a080ee0804483003174804a07a090000a08002950b4cb48072091f680200080032b08009350059d9034619527c005625a24000540802af10076d8802e080179b000ef4804208002a1009fd8802602bff400161f3740004a081c2010005248018080161b002a34800a0800425852c788024080050301bba080180800fd1001a70805612fd8400240802285000c44801608000c50800709016e31007a0806c8f00aaa48006083a837000050804808002ef2e6ac0801002f0a00060c802e0005a08013eb19650c806823ec4c001808005fb00275c801c787a9401160804be3003aa8800a0801ad70017c4802a13812000540800d6900337882e4040310020408004270ee1d8824cae10700246,
  0x8000c102bae880180804e1d000fd8801e0800a6f0077ac80300afeb400060801c4500ecd0802a080a23100c51c803e04c4e0012007de60062408056f300cf28807e137f8c010808021e906a76c801008019ab0aef3c803c0352a4001a08113890001008004022de8006e0f444400520803b9f055cf8800c09dfe0005608103390003dc805208001af04be10800c08000e909e14880840808e51000c90804e0801087016a7c80060badf8001a08006d3146174804e8a6968001c080d7570030c0803c08031f702659880d408011451c5ce08184080024b00f07881ce3f7344020a08808f7000108800e080de190017a4803606b3e0005a445db4000c08002c5469504828e08007db24a9e880825c89bc0096080526d0048d8802c02ae3000640f0a98000c080109d0010b0801aa2d474005808008f90e7714802408517c0008082fce900046c803002946400040817b7f00015c8086,
  0x8025970028a4801408010930028fc800c0807f61002c3c801c0432e40048080ebb7000cb4800655e76800440cc4a0002e080380b001bfc803802c45c001c080001f080015d1b492d00500594640018080024b00d39c801608011d7011d6080380828c9f000cd08004080013902b0c880420800da30382d48014080030501e2bc80120801433001c588054083938f0000b080be080246705e7dc813e08456c500007885c6302444007e08016cf0051d0800a367e9c00aa0801a3f026cf880c6080149900aeac808eb05aa0001208007b501b48c80083eb9e400361783000064047e6800560801837000ba4803a0988dbb00001880020800f4f00db74804e08000530873388034100006d040dd080aa086aa87000104804e080003d080006b17d921006665f2fc0004080443f00098480561e1d60000aaf1ff4000c080035f04728c80804b044c0016080051b3ed3d880060820c2100117c800c08001375e985480320800ce50017c080dc,
  0x801741017cdc80327776d000367be9d4004e0c048800840817671000b20806409f0fd5000018800608001151b33848048080013d00dd1c803e0800755002740801208001b70758bc801607eb10052e08008ad012f0c83720800b2d01317080122926ec002c0802a6d0007f480820ea39000320bb5db100000480102ab5d4002062f62c003c080f01700013c806c095c5fb00001480180802f75000f94801007461c006204df1800b808074e70013c8803208005c9008a0480060800e3b08ac38800c080006723ee70801c08001f30098e88042be8e4c005008026dd013e8c804e0ba4e800d208006fd008c54802a41f86000220801d6903d44c802a080058f04b9d8814c08017f300095080160805123000804806814b5d400420ec75002da2374ec04e80800e590e7d9c80180523c4005e04fc8000360215dc001e765b58000807ee78001208083350009f480f4,
  0x86677f0000708028830520001a08004b11c4774800a01ff68009e0801aad01a59c801801a05c001c0804ffd0016bc832a0806475017520812001b1e000841efd98000e421dd4006c081b3b30007fc80300477d400540803191031d14803005112400120800713008f98802a080178d048944804e083f76100020880d6100000b626f04c20c030a2401780803d7301c0bc801808002950197dc800e08003d7012a288066080236306cff4801e0817e4500112080061c40e4003c080138100229c80281b7fec00621b885800ca08019930a088481ce0b527800a2d86e34001434ee9c00069637a0003a389e44004a08030cb00171880e208009d906b574829008004a3009d0480f4080432504f1c481280801df907ed64807238670800484950e800f00803497054e4880fc7cdbd000281150e0000c081b635000dc8806c0800061261390804808058b5000a208006,
  0x80023909cb6c8052080010d5026e08056095ea2f00001c8280080074f60afbc803808006470031f4816c06b7cc0326080085306f0a0806aacb714004a3e7a7802e2134014003a0c8280000c197da800240805c7d002fa0803e08006b9004e5c80040800fb52ab25c801e07cb600030080006b06b40080300801d4b1c3c2080540804be5001ff8801a1d00ec003c08022310063c4804805626c013e08260f5000140814a0800577a6228c8016080060747328080380800b0303f950800a08008bd001fd480380801d230080148010080003b07b1ec80360805a2f00150080743c7cd801ae081439500396c8044030f8c0286080094f003a6880920802821000dfc800c0802a5500dbac803a133968002a0801073001e248042080082102c520827008006b905cf4080c60800bcb22923c805a30c780002a081a64b00093c815008002cf09d7dc80320e93c800226889d400380801cb507dc74801850babc002a,
  0x80003d0471cc814602f66800d20818a910001348034ca533c01f40ba91400a2068c80009636466400660800c83002728802e100006b04ecb480140800dfd00ac94805402282c0046182b50001204de8c002a080096b0d14d8803c08179db0028e08018084cf0007a15ca3400ac08021f1012a44801eb1efe80012080059f181e9c802a083988d0000908042080047f00fb34800c0800aab831d8c800ed8db08009008012cd0022a8801608001990fb4b4806606c12000780807807006330806608010fd00231c85ae0800acf002f9880460f8514001a020f18005808018b9000c78800c08000a31511408024080014b0333d88012081fc7b00014480c80817aeb001b04800437d9ac003874b834000c08009718f82ac80360800a6f265558804ca09fb0002a0801597003204803e089a621000020807808008bd001ed0800a076efc0038080156b09e714800401fe2400b0,
  0x83e68100035c80780255bc00ea037a4801720802e0d001794807e0800fd10dae08801e4c962c0186080089b0dc140800c1e6138015ca90bf001ac0803b89003bc88006021b8400060593800054081bec90012088040080006b08001a3040a59000e0caa1b100000480a608007b501d2b08038080269b03578080a8080b81900655082e20bb06c017a03d7180034080010f08001670d04d100a80804bbf0186c0802408001a5028db8800e02426c001608003970093308054080220f01be5880320803ba500097c8024a9c5a40436061d10006053f010004e082098f00008480806696940046080006d0e3d78800e08009fd8bf9c4801c085271b00024c80564c09b8001eb148140024080062303e69c802407a60c004ead3660001e0800c5f2b2364808e0801079052b4880b4080028d1771e08078750b7001440806d2701a0e883500a11b8002a01c9fc0028082483900009c8030,
  0x75078009c1e24f0019a52667c00062d497001bc080694f014248810c3535200038080038f0090d08022811ecc004201cb18005c08002410800337012071003401dc8800060801a89001f74800208001610121d8801c080076102cf40802a0820221001554801208000ad08001cf0179e9000e0ba254006c1b879400ca0803209003240816a0eb97c05b008030e5016f4480aa02b1d800280802b990057a8800837a278000c080009d0d78c080580800d3d0018f080180800c951e3ea0800203164c001c6ec934004e2c2f68000c02ceb000800853bbb0000508078080e92d00118080a808002e36e4cb08118080002f080003b123601000601fb0c000826b42c001e077a68001c0800c9d038c708008b12e600004cf69d80030044958005a080d7a10008ac804e08627290001c8800c1745d00084a79208021c0806e290003908114ab3258003e,
  0x1d84c0190080008325554c8114080f31900012c818e0802e5b01508880100800823002658803808008cb0eb3e8801e08002a50091b4804e0f3d300010080b82b000b70809c08003a105bd88805009fe48001c1322400056184d3c001c199224007e0800281009de080202d51e0000c0880de30000e8804883c9c800060983ec30000148118088f2a300012c80c808005d100aab4809a080121d0aa92881ca338ecc013c08002572733cc82b80803d970048b4802c06c29c006008002ef009494803a080003d080006d03d7d100240801d0900e928800e1960dc00be08011a100afb080d20800b5d00f17480145f4dac002a273550001201d8dc000c08c49cf00001c801008006fb008bec80660806703001ff8803e08001bb02ab74816e09989000520813adb00060c8002911cc80018080368b0044d8801608006833cef4c82d80835ebb0000448150080238f03490c8010088a2ed00003c805408037f10291848036,
  0x29f74005a080008b3ac72080e808001eb81a290802c08020ef01c4688054080433900095080600800b9b28d990800608020630208b4800a59e890004a0800e27005c148012080552700441880065cfc6c0024343b140030080a39f00a10c812008104450007e480481407c4002408004c7007564843cc95bec00920e3570007808000e397bd6082ee080091d0ceccc80c03d72b4004608001b72c3f58800c0800977a6d760806e080715f0010dc8012076ca0004e08014cb16a5ac8004080185517283c80260809ca3000550804008001cd026eb08008080aa15000260804e0800c2f0013c480762b39f8000c0800b990043808032c6131c005e08000df022f208036033954005a0800425870fc0800e196c4c00881dfa840084080004703708c829c0831ffd0006ec800a0b2140003c6ec2f800244d370000540800377bb3c38803e08022e5009c2c8028148d7c00500803b3902fecc8018,
  0x29af4002a511d0800ee59b884002c085b7e100013480a00f7be40018080edbb00026480a41d9d5c001e08098bf001c0080a829d8300036bb46cc002205220000cc08038d50010f8816e08000df08001a502765500060800377100c8081f210b3cc02060910f000220822b1300009c806e097dfe3000010801c0802a4f03c22882780803fcd03231880c4080085900d5c0800c01c788003e0800b5103340480060800d210065e0800c0936ea3000038808208001914b61ec814008000bf04f624800ca4e21c00065f3a20002202055c00080804b1303c934802408001c12f8b5c80220803d19025c80803208001d30c82648012080609d01f298802a0c79b6f00000480100800dd30010ec809608134ef0004f8809c1ad2a00252080ec6f004bfc837230658800cc5b80000072080148d014ff48006070fb0001a0a19b40070080052708007c3004c5d005612eef0000404eb28001a,
  0x800ac1047b8080300803a79008760807e081102d000e64805691fc5800041dd0f00030080064d00423080c60800469047f7c805c08076b701927c80460807e35000840801238d4d4001e0800b3f06f7208002080076100fa9481d8080142f000eac800608000e308003b303c9610314080ba410009e8841e5ac93c00200802485005d1480060804bb3000eb0803c087f9010000c8800a087c16f0000b4803c084e44f00003c80143b5dbc00284fc8240098080095500ffec803a15f810000c0801c2b001ea88012082076700173480442a90440042080019908002e301505900240800107c4f7c0803481ef58001e090f15100002480080803eef000f8c801e0801d5d0451f080a00800ffb07431080e60800b291db76c80ae0d6ce800468970b400123194e80062080112d024644805a30c1400022188ebc03c801a0bc02380800cbb002c4c80aa08007730e30a88016865adc0038086c6f700002c800a080bd8b001038803e,
  0x4457400320800af30026f88064080035f01e240806208002f508004d50083a5002a081307f000a1880580ea76800a408009431b45d080401f70d0011401c0c803261faaf4006613f910004808000adb23a60809a2c679c00600edd44025208048a1000a08800e068d64000c4f7c2400420808ac100cfd080a84a5ac0016807f390009a083985700009c8012025f080068080035f03f0f8802e08003b925f1ac81560800ae5aa37c0806e08010a50d03ac803c1a4fc400480f6e5c000a0805cdd001008801e0815d37000aa480180441b4000208070c30011f880480800bb9051a5880d29374cc03780800c9d0d3d9c80220800dc91d1ed08024080025f00c648804ea222ec00d2051ee8003e5e6e74000a0f5a7802c6080167500904c808a4a25280048080017b080023b0141690040075df8006215bfb4002a080151f00a07080720784cc0016,
  0x806065000b2c830c08000f10fb6e4804e0d131800044dc3a0007a08004fd0473cc8018082551300018483de091bf19000040800a02ab9400422072e80036be3b0c002a081c391000168801e085944002c04097c002e08010a5017ef880180219780036036dec001a0ab0661000008801c0805c390005108030080011b016170802a6c1a0400200800257060e548006080161303e5d080160804bf1001434806c080585b008cdc81ee113e3000360800251009bec8018080443b003e74804603a3380188bdfed8034c4b0540001a0231ec016e080b56900415081a2082b7f90009cc80480801f8500369c801e0800a138bf560803e14d98c00520817d2f000300800e0800e950015ec809a08620b9000030800213334c00107c27d40066080004f154a40800206bca4000608001cf026c50808e0800067025cbc810208004b10278d080500baef000ac152ad80096,
  0x15d9840046057d500020822e500070090aecf00003083aa080020b08003cb01141d003a080392f00fac8867a080125f0d42fc801037047c0006080127109f2b8805a63b154005001eeec0022216cf00014080501d000ba8801e08000590800241052bc5001e0800b5702423080044c2fd8006608045c7008fac80120800a9f46a8388002080204703c3d480404210ec0012060e100038a19840001046f4a0004a080366b00266c802208002e708002f5007e7900449b3d400058082c0930003f085f4080015b0479b880560801a050ff50c803c62bda40022027e4000020802d49001e94801e08006490225808114080405d00b5b8800a08007cd00288c80b408007450067d4803008004eb16aa548086b4fd3000060e015c000a032c10004205b5840036080e879006660800c08000a76994988020218cd8003a08001070181148032065590008208039b30059c4805c08032cf0021c4824c,
  0x807e7d00d7048066021480003007e1e00020683da000040800bb938ee4880a8080070900e238806c08001b14d625081b60802c69000f9c82a80802db301c984800c0c614c00cc03acfc006a08011ef002df080840800dab00a6388008080bc45001928801e0800fd30010cc80700810df500015c806c08001d3018c54803008b679d000024803601ce180008036628002a0801e4d01bb3c805a08023270362808028080009d080076d0185d1001a04b43400b40812eed00022c8034084a88100003c8026080116917ffe0800408b9153000018802606d09c03360414a000beabb61c00f80865c510001f4831eb0a868001e03e2b40078893354001604092000e40419280042080802300609c80bc05b03400101c7bec003808ac1f300001c8012037808000a08022bd0006e480206337f4000a080d76b0059408054388458000608004a90584f4801208146e90001088026,
  0x32583800101a851800060810751000294804807674c00080d936400c60800e1700bc80800c083ebab000118800404e720001e0801c81007a4c8042080010d020b208044045008000c080810d000500801208026c900185c8138053f84000a0803fad03f13880540de810004e08016b500156c804e3b90e800629dadbc0010094e58b000024835a0b1960044008003710051e0804e0801a2f018c44800c023ce40016158580001a559e640028080296f0109a4804a129b18004205ec94008259e1a0001408662cf000098803608006a1059e548030080148d0140b4802808098dd0053ac807212b778002c08021c703ce2080160800e6b04b474805a0800b5d028c8080a408021b502277880540905900046080093500621c817c080138b0154c480521a49d8008415f2a0000826345000300800eb700d0d08018080116f00fec08258081082f0005b080e2,
  0x6af4b4004608004a3054ba0804a0823bc100031480dc3e7444000808097b70005e4801c0807c7300a35c80200252d4002e02c370005636e7f40060028d84002a120b90002e08020ff00390c81da03a6e003840803f37000b88837208001cf008184803208003a904b7108012080155f00135480064ffc60000a0eda74003e0806b05000d70804805b1c000061be5940018080758b011cd480340800d8b03d70480aa0818af9002488804608004ff148b8480060800b1b001d10803e0801741001d8c80120800419022330803617a524007e37c6e8006408000530baea0803c1493580026083f9830000a4800c053d7c0004080398b0184bc8032c57c08016c08003e50c57c081e215c73c03fc0b839401b60c37b8000a06ae2400020800761008480804e0800e570bef2480541a5e5c00100805d190002f480ea0803f91010788801e08008f9017ae4801a,
  0x8fb58006a080288100306c800608012530047b8802c08001c100e8c080420bf02c005e061380000e08016f707821482341c666c00e40800fad01f34c8370080074f015c0c801e0451c8009808011a701b608810003529800de08000b53f843c800e02c530004c080833300025880c009cd68000c080022d0152a0804408031b10005a8800608168ef00066480364a3ba0001c06e5c80032096536d00001480704d994c0050082a235000094801618cbe80030080f7ff0005588038b09bd80006080c6dd001594803a0800d79001ae8806620bf2c00860be5d0013808001e700dc00833c1471b802ee02bb2c0006080017506d3a0807605f5d4004e0811cb3000168801e08001151d9a8480125570b8000e062dbc0034080ea110012e48012082dcf10007b08048080015108001a503e881000e1ccd3c0046080024124823880240802195002910807879fda0001a,
  0x807e410029f4803eafcd20003a08016ed029d9c8068038864011808015c50a8f9c81ca6790d8000a080033500f024806c080549d003c3c816232f71801be08002ab00977c825608043f1000cc08104080078b002bd880061d4dc4001004e00c0054038b8c0008083ddc00f6114de8002a08003730f26fc801e0801d39000a78803a080009d17eee4800c080191b000dd4801e08100b50000f08078080004f080021d05bc21004e09a1c40042080a729000480802c08036bb00ada8803607947401cc64593c0006019f080036a38ec4008402181c004a0824b6f00007082b808010910046608022039174002a080035914c32883020555dc01ce0826c1b00006880520802359003abc801408017f30072a4804c98b3a4001e1c28e8007208042530152c4802c08001eb01b9348046080741b000600800e02cd4c00282b1db4000808002775c88ac800408021c70010bc80c2,
  0x148898000c080871d003050807e080075705be64816608115090014b882463d33bc0026080c487002fb0801e08012b5009c3480040cda3400322eefb8001001c4b8001a0801127415274803c2c2e3400b407c7ec001816440400f01a1ab40046080edd70001f880600810c790007688008a46ff80012245d4c003a080028108002a10076b10132080161904ffd48312080775d001ba8803e080214100236c8052080010d02f02880509ed3980010100001d08000a7080959000207ada4000c069d0400281000209006f84803c080047f152454800e08006fd061dd8802a08021350973c4800c29a7f4005a0a6a47f00000880240809eb3004d00816e080bb4300022c81a404554400d008000170a9d3480b6077cb0003c08002dd0800871005069000a0828115000594802689ebe800120801069001784800a080038f09f9c0802601f9ac0018100001dcde3f4801c0cfe7c005c0b0774001c,
  0x80032939eea0808a080138102c03c8010026e140008038ee4006a0fb238000c0817c030004b0804808005b30080a080600c70e0002c070ce800c60533540660080078b0040cc806608001610826708076089485b0000848008080092b003b9c800a08006df00ee20800e06e714001e04589800220801c4b04d49c802a864ed000de0800c9106918c802a08090df004f2080361df9dc000c08032cb000744807208004bd337a288096080078dc97adc801205c298000c0802ba90100b080680801ecb002740800a0848fb90000fc802a0800139013e48805a0ed51c003686c628001e030d740054081a5af00027c802408000430cd5848038080036d006874803a0809e2300301880181a107800020c3874006006593c00461000011b8279880080803481003f588066083ae6d0000dc81360807d39016da082e83e499000d2080867d0002f480ec0a8e6c00523eac900104,
  0x800a8b005a94800404031400504d813c001614505000a80801eef148bc082a20f0f7400060800f67166e70800a080004f080007f3f3ead001e02c8e000960818239000bdc80c29cbbd0009c080275304b41882580812f4f0014688318081c439000b6880a008004eb008fe8801e17d0cc0020cc449c005857f3b400080b87b400185cda6c0016080007f3042008018080016704e03080360961d370000248008080082700f2bc800a0821c95000b40800c0801da7000c78805a32aaa40032d83e30001ccc86e800e666646c0184080139f0a0164821ebcdab80054080010f137d20802e08028c10021fc80088dc434002e8abb98008008009ef04eec880f008005f33e64c88064080068304b1b08206080011b08002d702777d000c0801e010081ac80460822705000900807a2e2f8c002235ce68012e836a1c00ca396fd8006009acf800540e0a900008,
  0x80141b00954c806e0800c2f10b508807c0800047080006d050491004e4e1b6c00560801b2f13acd8802e0800f470099248062152978001c0827c2b000e10800e02e04c01680800049061474814a080280d083e108004aeb838005408029030006c08006d7a774000208009f5006ef0801e0233d4003a08000e3155100801a037fe400280808df700374480c20800bb9003bf880fc08003b34baf00803c0800293026e58801c14b530005608034c900043c8082080016f365ca080ae06e7fc002a08008ef012b10803c0800071039be88036039c54002c080da0f0012dc807c08000e509f9cc8030080002908000e3089c4d004428a0d4014a894d4000fa08e193b00006c816408b131d00007481ea03531000c8057be0017208007559618fc80620472880058080067f0b11988018509bf8006008000e913ff388030471348002c1e3fa0001008004c70dfb00806e25220c0048080045501c7b48018,
  0x9e281c00460bdc7800503dae8801140801b73006d308028080062b0ca560801a3f532c000404b9b4000802b58c006c17d3c4003c43885c001e08431dd0000c880d6081b6a300087c8006a37cd00012920a6c003601f800001408005cb051b6880521c185c0710059414006a080002908001a57592410038034db000362159cc004608011ef0697c8802008005e7006f68801601b4ec0066080004f0ef0a0800609a07400620870b0009a08008dd02d6e4804e096f00000c0b48b8003e06f524000a7390680038189458004808c515b00006880a8080687100101880126e75cc009a12d9b0004e0800d0f001be4804a0805dc7001d8081e60800dff1ed96c803024ccd4052e0810673000c888196086e15300012c8066215d00000c080017f080033b014e99001e7e854400060801aab037aa0800c01b0180012,
  0x47d7ac002e06ead800b008016f9018748801c080e54b00036080780d75b0000c854cb8003807a5a800820800115548cc480fe0256280088080300d0754688048080afcf00b9b88042434eec01f8082332d00006c81520800fb500389080400802209086130801808000b3022800805009582ff0000208028080302304b51082180800167080027700a3a101320800d8702ce8480ee0819067000660802a0800ae745d8b4801e08001190b8fb0803e087130b00005c808a08000e503d180802a08046d3013744802a0260f8006c10df000060337240004c08d9441000018802c066770005204acf40174080230b02e0ec821c080164515c30c812008000d3014d0c8030487be40024080052937095c80260800bfb038408800adcd40c00320428e0000c33e968004e031bc403002072a402ac1838ec0010080087104617c804811e6d4002a08018d70292508024080009503c7f88062,
  0xb2e74005808016e5014fdc802c08182e1001bec80040801aff00d77c802421a35c0036176670006609720c0018080103f00156c829c0808413014f2484fe0800fb350500080126fb854000c09ccb6700001480160279d800080821d15000758804608055f3000564805a0800f25291918801208001eb32c7b48024a4df24005091bfac0036119fb0009a0810be500048c81400bfa333000004811a185078006c01cbd000102e8810002008008ad00ebf0804008026050e9df0805408005cb019f688048359e6801f20de23400060802ddf024c18802408011a50fc6c081e001a400001434e74801c60402fc018e0800d03041570809c0b6d8800062023ac001c080017b0192b48020080540d0003dc801c0d323c001a0800bf50206a88082438f6c006e08001cd020d688040080602f0003d88026063b14020a081737d0001788198080088300575880a2,
  0x801ef70679a8805404958000420870feb000154807c0803c97007a64806008776c900003c814408072a30197348036075ed00024037ff8006c080047f016b30804458554800120802e190165dc807e305398006408000350800097c04bc1006e1a48bc0010032ab4004e09fac8000e0f619c000a085044d0002288056080d14100192480e8080070900279c822a080075126c0f880c4080006108001075735a100680860e470001d0803c082f131000218801008002591e48a88002080050b09308c80280809da50009cc801a067df00066044534000a033db00012080ac370002f4807208a2b801a006a738008e08005ab1b588c8030264c84022a08019a31b5c98826a08093b5001e6481b62f40e800180d9478003c0c2530003433bf28000e0800b290029ec8040d950b400141377440066080052916a1b88094080003b104c7080600556b00036082b60d00086480c8,
  0x8005c9114f0081b677bee403c208165b500157080040801df9035538802a1151ac0086876cf8001e95fc6c001208004ff007798800a03191400420f3ab0021804ef8000427290d400d6962f100018083078500072080060802e370014f4803868dae4000a1ae9b000080f418000660802bf901a89c80c0294d4c0094080311908d66c800c083436300027c822408000610c8ce4808458094c0024c09634002e080d9b50021008134080036d00fd5880fc03806001900802ff9000d8080b41c3488002408001c10159f0801405a6b80034a2ccc000f6412794003e313508003028f37800ac0858ebf0001e0802a743e2c009c08030790004bc806e0312c800d62b503c030002376c000808005ad0127fc801607f3500020119f30007e080121f012d8481264e6fc801fe46901c0012,
  0x8685d500017c8534082c13b0001b480a201c498005809a1b03000018803008000a708002950217c9002a080011b89d3e4805a084a537000030804e080019108e74c801232a8d0000ec40d3c0070080188501803c8006080065572d5a880180802e7f007e78802c08015d70037c08022211aac00301b993c0048080232701251c800809c43c002808389770000b4803c080510d03a584805a08002091ee100803c08004a99a6ed8802c0808b91000290801e080089f006adc800a39ebe0001e08302bf0002ac8032080135d000f40800a0c0dec001e0800ce5038eb08018080010f1a1b40803810d5d0007e0c9374006c6f686c00040bae34001208006cd080430804806f6c000c0b5b9c0025408001f3080024b06d359001c0809a250068a080680800161060cb0804e4b2abc0054080a60300074c80465e134000420800f3102a4a480e608009ad6fc110804808001e74a23a0801c08006fd002aa8801e08150f70002948036,
  0x80073703c06880040236a00012bf4a14000c08014d506b06480b008012af011014804c080116900126c804208038ff0016f8800c081aec1000210802046e670006401fa58006c0f43500084080855100187880180800493b64b28802a08018d700576c80a2080115f0010208008153650002271be3c0024080102b270aec80c6224d78010a07f30c01f8a7a57400462be9a8003612eed4007816aafc00aa44fe880064d9ce9000b415a8a8024e08388fd00004c800a080254301276881c2a4a354004421aa0c000408212ab000f2480320802065000fe08126090014100002c8010080189d206a3c801e0800083030c488018081a4590003788038673618009c1cc96000640801f990009d88002080026b042dfc80520803edb007f50804229c91c0026080629501fba0802e080121d02d89480181c68cc021801feec00e4080ed1f00021480e4,
  0x8003f50088008054080033d03f808800c08059e300b8c0806407b588001246bf3c00020807be90001d0802208003130311f4800c0800595003e1c8086080373f0007b880220803bb90016ec8032884540000608025cf000964802469940c001608008ef4aa840804e080042511f97c810e0b830801349dc82004240806d93000be881f806229802244dd820001c0802fdd001c388006080082700347480680803b7b00807480160801073026520803602cf04003608054fd000828800e0801df90ccfdc802a08080410002788012080460300130c80660800277033e18801208003b3004c3c805a082bbdf0000b080060a68d4002808001d30170f48006056e680078be9b18007262edf4001a1fe7600010080092f01b6c080680804997006f5080601c6d30005206e79c00e605ccc002640801b4f016898815c23f6c002fa073edc018c08099fb00436c80a208058b50032908024,
  0x800101022740805a0800a9300972c8054082029f000f848012080585500084080c008002d7051840806e081f0a300061c8180693eec002e086619f0000a8806c080139300219080120803059029bbc802a080b807000f1880e40865b0047c080b393000ba8824a09a2d1700000c801808015650045548014080406d0006bc80067d4d0000422f77cc00184be104006494595400360913f800a40200b0001008001c963ce70800c082b07300025880320800fef2e6fe480220800fad01ecf08060080051b0c8550803202506c00345f6fdc00742aad44011e08a9c000501524a000040801fbb003dc880680808d41009758808e08011c3005094805042067c00642aaeb4001a080005308000b53d3511000c08046b100bd0886fa0805d130052ec80360800259007f3880ce111364002808007c3087414801e080009d2a91b080480d872000620801d23066acc8042080153d04b56880640801db70094508068,
  0x6a8d00012080269b00178480f408017f5001884803249640003d05e452005b8080003d0eee90801808001b10207c080180815073000b108032080dae7001574801e0801c2b000b508030413570001e08001372e1b348022082171b0001b08030080015d080021d09525100140eb768002a08001d308004d500a9e50022033b70001e07809c005a0803fd3003300801a042c8c001208811800120802b550028b4801e0800e870363f8803673f73c000636cb30003a0801bbf00237c803e0800347062f20801c030cd8003e0fd1ec00360fd6c0003616c87401a8080d8bf00062481ac4d777c004e0a04d7f000010801e0a7da403480840dc013208058a3002ba0814a08293ef0003c4803008000a70800167076e150076438f000014080007103a0e880520812c9500285c801a08007cf04e400804006df80001408020e7001ac88010080011b080019901af2900d20c28ec000c08000bf04f86c801e,
  0x8af7830000a880029f53a400b2080cd4900042080c80a24100028080094f05d30080561f72f4020e080ab0100022880f808002bd00ab888258080010106a2888228081ae27000878801e080089b05bf4c804016187400a2080025f080031d033e29006e080c97d005bf48082080021d080037300afc9002605e124002208967c70000d880380861a410000b88052080015d7dc6ac800c325914006208299170001188022b6181c000807f6dc001076cfa400420a6230005408009f52d6e588072080101f00843c802608000bf2c34b88004080036d0d5db0801208037f100c8f48300091955700003c8066080121d16d76081b80c1190001224b65c02ca981b6800b40421700018080031d0110e080101185c0001208002ab0065c4806c04851c00c60800647003a68800c0b63a00002080135d2ca47c802a0840121000038800408000f1080016120f341003e08017b900adfc80180813d4000a081834d0019808008,
  0x8115190003d0817408000a311a328847808006fd53f0288072080478300168c80140801f0f004a548022032508005c0c8c5000547954d800ba116f4401b6080010d0404d880961c246c002a796678000a08007c344dc6c8024080078d6ed78c80080b00d40004080079d1994c48042080135d28701080480801e71003480805a08000252201dc80849af8fc0024080022d509fac80183c315c00c601dc40003e3060f40322031e00039e0805b8700035c801c023a54000c0800fa11a520c80029484900010080040911a0f0800c08100610019c880de0406a4003c0801b4700885c801a161ef0001e020024006008072c700188c80b201fcb0000222f2c4004608021d7010e60805491a0e800d84d4a0800620801d3500b78c80060803e870009e880060b65fc001c020f7c0002080008b0688f080600806443000d708028041460000c,
  0x801ec5002ef8806e757124022c0800b65635a248242080503f0151a0805245216c002015a6ac011e08006d94e4e008162083e6230000fc80c60805d4100a050802008001fd080026900e031000694160c006601f1f8001e08001b108001cf0085ad001c089191b00002480784376f4000c02826c008c08038c900053c807608bef0300001880cc0d8480000808001d323e970802aae337400062172b0002403477800a6080069d8889fc826c09e8b1b0000148360083879b00005c8088092cddf00003c804e08000f18e87c8800c0812deb000960800808055b7001b10803c0a14e8008e08001c9097374804e043e60012808009ef003a30808a6b716c01020527d8000a0587dc00800e155c001008000c1080017f03201d00360802cb3006648803208013430299a4800a08375d1000060804a08011a50c485c8034080296f005f948024dccc740054080238f02412c80360806faf0003d8800c829dd00080,
  0x801faf001000807608001330120fc800808002e3016d0c8036080588d0114e88010082449300010882f408dbcc500003080567efbe4006c35ecdc00060f8900007808009850a15d080122bcccc003a875c58007808003df6f9528807a0801d9502dcf4810683a618024e1a80e4004608038d50458a080c2198484001e08004a9032ae0820208000ef080018501c3d5008a084bd2b000078800e03566c002ea46910003202cb3c0064080004f07aae4803c080e1290003fc806249aac80060080774100c35880b408001a329348081c8d385b00054029528006c0652f0005803da4000780800551023af0806606c24c006c1124ac008042dbf40004033684000608001754089d8801a0814ac10000bc80b80801381005afc80060804c79001698802606ad6c0088028af4002a0832e5500007881b8080082303c208804820670800340845361000150803c,
  0x18000118992ec806224fbf8019008000e30ce1a880c20802209001bc4802e61b048004401c000005e07dd2400a208000970800455026a0100600fce40008a08000c501a10c80429e01a80170026918008e03c2c4013401d7c4009408000a3027ccc802a08013d9086868806c067e30000c080ab0d0007688038cf46b80312088d839000044800608005abc1e50880220a8c05500000c800e01e6c800a0023688001802e1e8003223a934005808016f90075e4819403877c014e072c3000aa02590c0046abc150006608007bb77310c8168080031d9c813c811c06943c01fe01c8a0003a9d8c2400140800853074674801c080e1ad0005dc807a0df0d8000c080e2cd000e00805808063670245d0802402a6d801aa0693cc00420800007251430c02013703000422abd1c000a033348001808008590051a88014,
  0x4a6cc000601fac0000a08000e939ca2c800e0800e270022908028080c39d00a44080a81a757000cc08004cd00c0d8830001aef800020c7afc005a02d7a000280802e6f0156f08008080274d025ac0801e0800c89001b14805208197c9000660804207bf84001e0800251358fe0803c080266f0d38d8803202696c003a2da17000422ec6bc002c08596830001dc804208009d90171d0800a2b98cc000804c724002a080099b083cf88072622f7c01321a3a5001ae0800a8b175644800e080259d000e48801808002a500b8b8838a0353e4019e080184900870880a802f37800700801c99085068808008021b30684e8800408008299db900803208016a9000ea48040080671300138c801e08017a50052e0801808049df001050804e0800d85564564801406868c001e0808ab500b1d08052043e840066080022d00ffc080240ffbb80048150d6800aa2b9bbc0064,
  0x30e854002e086928008c0806ac900df90803408085090039a8803c0804e8b015bd0800e080085d00282480220800dcd081570807408031390011688238a3c248001e041e2c00088bdc74001c039324007e070ab8001a0807dbd0037b4807c080001f5c58e480140800833009f7c80ba080285b001db081f60a926c002408022030209ac80545bde44001e08000bf020ef8803c382e00029c379498014e080040f0ac5248078080049300389480060800cfb3ab1508044a68d780228080042d003ef880be08132af0013ec8008080024108002a105063d002808002e300ba2480c20910c7b000038800a086483b00009c802408001eb01499480142ee4dc00184b5fec000a080219700765080660801369073044800e1bbd98005a08055f30066a480460800a3d003018800208001bb03ec9c80820806791004b0080f0083edb30001e0806e08002a500b414807c08426bb0000cc82e2080059396fc48815208218c5000dac800c,
  0x8003c700724480360808785014f1880341088d000440715580078089a8800340492f003fc0802cb7006c48847c080a033004b40802e280fbc001a5e64b00058080028309d20080200824ddf000640805aa5346c000444e53c00140fd384009403f38400d237bb70000cca1f2800180803c5b000738800e0800685004b94800c080260506103c8028080089b0ce58c802c3823ac002a0800d21033dd88004761910002608014bd012ca4800c0c6f6c30000048006080124108746080580801ebb0372f0800c037758001805473800561402e4018a139ed801860e061c01ca2ebfe8009c0804d81007690804c1defc8005413cfb000240891d8f0000a8800e0418240060305e4c006a08033250008e88068080ac370064a8803608019ab00287c81b4080091dc575dc813425bcbc003a08004096179e880680800397047e188012,
  0x65b72800021f5b5c0010300c3c001e0d18f80068085295b0003888022080007f852d8c800c41841c0020587e1c003408057070027b4803639904800240800b1501d4f080c80800f0d004a20800a0802f410244ec8038b1565c009a080036d03c3a880240800b470041a0802a080f21b0000fc80200814287002d4c805e08008210385b0804804bf00000c08337a90000a880a8051d38002c03f2c0013c04a9e801980800ffd01690883682ad8e8003c4e38b0003612388c006007d17c0160080011508001c905288500f00f1a64004e0d0908004a909a6400ea080e33b000380806008016af0a9640802237122c00140fd2ac008e03c258002c08008e90149e0801c867a38006c0800de700b4f0803e2548f4002ad45900002e080f0a900030c80260800fd30059f88004080074b0026d080620809b270002e48046145500000e,
  0x303ce0017e1d8c8c00540817bc00480800f170a512c800c08000b308000c79af8b500440809c650010cc8072042d48000a0801c1305372480560588b8007211e894002208012b9392ac08038042d300010080071f0d11f0800c133de8009e08000890310c480d209af8801020e614c00661726180064da9ee00048080aac9000150800c080052902daf8808a39090c00f2383480015008009252be76081ae3aa28c0002080161901aa8080160800115080017f01a8d5006c0708240062080aa39000758800c488da0003408942ef0000d880420813991001dc4800e1537780094080559700873080062561f400240800133056eec8036100004747fd3081b80805dc1027ac083ea080078b0033a4805806816c007474d194002208005d500ff908054020ad800e607eee400f00e1ff4003c0861d6300004c801002535c0038080073702189c80ee,
  0x24e4c0014947fa400840801cb5074254803a0811eff0001f8816a1923d400f608001b700da48801228afa4000a10000492256908024080eb9d00049881f4194d40030608084ef00365c806050fcec009c080224f03aafc800a095bc80018080092f06b4788024080098f1d7450802a08019a900135c801e0815bfb0001208026cf801400220a39500060c42cf000cc080085d6f70c88072080c301000a44805a08088eb0029a0801e025014003e05ffc800900800257027f988046080a2890003cc80ea08083cb00cd98807e080045566e76c80da0202a803a00848781000078802a5347bc005a080e6c5001710801a115034000a0802f450129d88002080010d0394f4808a14b490002208060df000354806608000c5033a808050b6cf200150080947b001f40803601e0ec003a0806d61000660801e080511701c5b4801e089f7bb0000d8807808003010055f8803c08016b50cc7808050,
  0x80013908001670198d9007a1424a4003a9008a0003e0c943c0018080526d0008a481fe0b4628007c080285101ca40814008002c5006d40800401a688001a03f0bc0052090f60008a08001193042e4803608092e70115e081340803121000cf88022111b34001a080fa430005008004082268b0003d8807e02fd3c00c80804e3d03884c80dc0295a4017008042e3000a1c800408065570222fc802a075c180006039fe4006222f6b80036bd9f4c0010080e61b005034800601b09000440803c010007d880100802a2f00139880780803173025188802a08002cf2387dc8014c0ce0c06100802f8305315480420800557073458801a52a914000a08016691cdc10809e256f7c00a2145670007608022750156fc8006081e8b30001c88050d947680016080049300bff480020463a80010090d3ef00004880500805615017c6881ea8ea40c00480cee14000c,
  0x5fb5a8004215462c00182046fc00781565dc00060804717002e688086135f7c001c080280702c01c80240dd1b40086080b9630003e08132027014002e08004e12d3060803801f4f0013608820c01940810bbf00055c801e14c0e000720800745c3438481ae02a2a0027815a130005208f4c07000054809c080085d00e2d4804a033980002e68d7bc002408031c700faa4800608001eb5fb3b080080800b1501db408006083dec100025c801c08000df080016105865d00ce08031ed0049a081f697d48400f8088789f00001c8072032f20007e1d020c0052080102100348080020801951000a4c8052080085922234880420805a5b0038048020032864003407a7fc005608002dd00b900800cda8328005a0808df70001ac80462295a80048092cb3500001881a042cef80018d6c358003a0854e3b00009c81744d3ae403380f0cac000a,
  0x800185c30d40800c01dbe800600804b310011a880de5645fc000a08000bf08001250209290062080153700260c801205be7001002282d00024082e5fd0007f8803008002e7412ba880b44bf2a000ce04baf40024080078d3ab70480520800427045288803008007bb9eca7880504dc49801800801e0b034fd88492080014b016754800408002816f06b4800603696000180209d0001e4230b4000c0801b2f0095c4805c0801bf700cc14806048352c016c138a1400ce08000a302b810819c080f87b00232880300801e49002e088078c746b8005a03fe040002080001708003012eeb91001e08039dd024ff4802a04d5a0003a84b28c00840800c11006bdc8014127a6c007e0803ae101ed008042b01a3400a009d614013a2ca6b801800f6a88018408003b30bd24081e20a4e1c006008009e31b980c80100801591155de48008080c173005a2c80129970780040,
  0x603a54002e08000830800209040ce100c8122d700094080013d0726a880cc090389b000030801243056c00024f6088002a021a7c008208000d3010e90815c08563170000a88084080252700153080324bea140028080029503cb64808cbc7e54002208c4c001e6082bc9d000054802c2a3a1c003679e2f0002e09cb24700000c80500e4d1c000673074800c4080317f0005a0822a08328a900016c8132080130d1d1c08803008f768017401aae0005207ca940066080009d8fe5f0800647a75c004a4e1fd00100094e300002080475100064c81420666d80036080021d0333fc800e080010d1a4e00800a1cd9f400240272ac00360989f8b00001880200800c070a5d5880d80808f69001978800c080016708002c501001100be17fb2c038a0a43a0025208003e50a274480e4080e66f00012c800e0837c6d00005880043bfd90000211cccc0066,
  0x121ce000540800a3d079ff881a4084dbdf000030813a0800097080048101e37d00700826b6d000b0482005cb90c019c6040a4002c5281fc0016080006b080007f1a8ce1001409fbc80034080cde7000150800201b26c003c0853d0b000044802e08006fb61f1e88084048c9000505684f0001202572400780d3e64000408001b73e06f48050080125f00f12480e208013670132908020080c28900067080dc08006790a90c8815205ff14005a2ca4c002bc21748800e4cee80000185d321000321d7ba40034154674002c0b21a4002a787e6800a008047bf0017e880d48968f0001205c42c001c080285d00152482a20a8e5000762758bc005402cebc0092080026b0177c88034100003d3fab90806e0800d6909bd7c80240e3524027a0801541003948801a0801d63067e2c802208008f901a8e080320812fd70028cc806606d930005a,
  0x805f65004ec4802a264fd000480801a93010de0800c080fdc90007788036083e81f00032c802e08000bf08000fb022bc10050140f6000fa080015148087c80240802f4b0500dc805052844c00940800ddb001b248072084b7630002b8803808002ef0c5578804808183cd0014c8801e0800815007a44805899594c00e03da3cc01c80c3bbc00ca368aa8020c2139100030975a70019030795000440800fa3005168805808001617156c88054080012501029080e4080247f00eda880360800aed00c8f4800e08014710174e0800c08022e50012988018789b680078030e9800e2bf1d8c00320802ce108fd40812408001f308002c500a2d9016a1440ac004608326990000d88078838ea8002c0801efd07b6508006080069d0350e4807e08a9e2300002880d0080081500a24880a40808b0900e6608238080b573006f908050082d707000190804008001074536f080360809887004b0c80200803e2f00e614800a348c300078,
  0x800d8d2045f8801836baf800220801619003edc80380525c4000a08db86f000030801e3e9f34000e080093501113880d208004d501e4dc804c080085900587480380800f4f1a3c5c800a055008006019570800b49c04500212080c59f0009c48054036d7c02160803d0d0502288186023e6c0018080035f35bf1c807608000bf02fc1080444ae9e800ae0801bd701550c8058362cac02120801cb501ba58800c080261503f14080100eda20002ad4ced4002c924ea40004080076100afbc807a029428001c0801393073bc08036096d5bb0000248030080017501cc148018080026904e3b48014032cec003a8beac8001297dcf401ce082a9c500082880084c263800ac06d200015c080016f08003c700ade904ec0800049a223d0800e5088dc00120801835002e308048078b60017808052db028f508084255168001e0655d40002081d4710005088072,
  0x80049345f9a08088280000308000677ef59100a80802ba30042c080ce0864f402c424ac7c001c135b640602083941f00022080409194a00020070a2000360800aab00f4ac800a1f6aa0001e0800fd9002de480680807baf000f74800608011ef00a4a8808408000a3027880800440e978003ca5900000180714f0002401b708008a038dcc0012080de3b0022b080080805903015bc080040800bf509cf78805012aa080010080a2af00691880a211c13c008408005c900d3ec803008004cf0039e480623cae58006408051f5025740802a081242d001fa48050480f1c00160a8c6000780ae5d002d853728004a808009d904a6d080240db25800506f06b8005e080830b002acc8006032580000211db540064080217d0007448018080172300f5f4809c08000e908001a319d8a500c815159400300b5d3c0022ad9ef8004e080307100a08c804a,
  0x69a0c04a208003b300afe0800608054a90109148012080267b05ba70803e0810c69000dfc8034d68264009c557d9c004a0810957000100800c02d2c80010851628000c080025f08b950802a080035f006f0c80367b1530005608007cd8d2d348082049ec00042083957500030c802c05b69c00242e5dc4001208009d9029b288064081c8f5000d5081941cfb28001c081087d001590801edd895c003214c7100048083fd850000e0839408976a9000018841048972800160b3484001e0802c870a6b30803c0871c3900007880500802b6f07578880340322b0002a0c70d4004a08094b5000628804c08005d107011080720800b6503a824801a61a5b80030a8a0a80016c9ea0c00740805e570015a4800a08001cf08003f500cf31002c08195130015388006080045d469c548034020b8c0008080042714f01480905ee4f4000608019cf05d90880360800fd15fa25c801e,
  0x8000290800083b7f595000e081593b0026908054080098900203880480802db500099880600852d8d0002f880183153e800060802ff9001d74801208056ad0002c880280d74a8002c10fff000481cbb200568b4da10001a1a21b400580394bc00080800425028ba4800443e42c00240af2e4003c0e5ca400a8039f9c008c0801de10d84848052080032b00fd98803c080016f01fd10802008008e1b9a590803c08a4fa7000058801e5643dc001e0af7e0008284726c00ec0c8418300000482020801f4902a3c081ec0809df100145880801f23c8012a65fd9c000c08006070048b4812e0802bcd00f3a0810208431c000a08624970000a88132080a9df002994806e08036f70322d880540805aef027020801008000add6458080ba0805bf30012cc801e83a0f0000e08000d329410c80340204cc000e0817aef0007708030171eb0004c083d780098080017b016fa881f2,
  0x22fab80012335d240036081a8e1000ee880420800223006aa48026036b48002201a094003208093a70002608010080dd57001740802406bda8007408739bd000050801e08000d308001af012c150028080092301c05c82883392c40624080040900be8c801808cddf5000054803c81a6440026027f68000c041da00010754e0000261b134c002a08004a90051e08076080008908000f102ef45001e0806a9300e388803e08c62d100001480e8080260f0008648002085b5650001d8808808047dd0125e880260800cbb481acc800c3f1cf40004b8ba5c0014080059fc70b04801208021490345a08012080042d2b1eac801e0832a11000140801e0801253010f04807003296400140e13a4003401f92c0044604bd40028080ab4d00162c80de080003d070380810808018d9101370800e01bf2c000c080a0bd005dec805a08036e9001988805806e83800380800745c7d7e8802a08c97ff0000148004,
  0x800e27007d548012274f7000541b2e58000408001f794f56080ce0808e5100023c80303f13ac00100bcc1c00483bbe24000e04fb0800ba08001bba663b480e8080094d49d04c83ea08550000e4099fe3700001880020804261000d7c801e02e7a8002411cc9000220f55a40024080003511457c80120800d01147000802c1ee488001606240c00f066f2340026044fb0006a20ffac000c080eabb001cd4800c084881b0002c4800808016ed06890c807808016b5000ba48072081216d003bc8823a06d1a400f60817f510000c880940322e0002a080079f010be480e02223dc044a0802903004978803008005f310bb48803a082966f0000848024082fce1000504802c097a38f00001c80340806983000ce48032080061704a128803602ac2c005e0800949cd63508014080051b0296c880a20814e6700010480d60801a2f0206b88012caafc40012085d3f70000f08084,
  0x800313080062b007991005808483ad000060804a39066401ea06cbb80020086b26700008880460800bb90057fc80060801d5d001860801808017bf29a510801a0321a4001608010fd02bdd080020c070400304d4f8c0066083341300026080e2093d8c0126144bd005640802ce105f68880ce021a0c0036149540001008f160005002c380002801a130000eaaccb40012084e0970000708012699934000a080008308003f106934900200801ef7003dd8807e01f1cc00be0d4700001e04242c0038393fec00960d8c58015add816400a40a880c000a09ca98002c954a40017e1e3cb400360804445001cf8815e08002ef033fac80240800d2105a53c825c063c3c022408008e906175c806608001a3322a78801c05b650002a0800f6b28b4bc8018080074f0027b48096335460002a08040250099fc814a057be80002,
  0xa913b80038d3b248005408001df024320801e1826b40006522ed8000c124a80008e080d459001584800c8f29bc042c08387b300006c818c02b914000e0d1b40000608001c9080031301ec35007c12957c00e40800de701110c804408c51c00240812a3700313c8012080899b00070080ac0801a23003e288080081bab1000148802808017b90109f880aa08029a100988c804c0391a400b008002870348ac800a01ef18004a08001b10095a4809a0800be902f5b080380806c31003740800a583ca4009c08b65c00801d979400d008005f301b1d4802601cb28002808013c3037b788002080035b29e9248048080163908788c808a0800ad90703f080ea0800ef903229c8090052064038e0800125080015110878102fa08006fb980ae4800805a5d4002a0801f0f1575e8801e04b9c4000c08000df080055101624500281ac154003e59ec48000a202f8c003c08021950047c48056,
  0x949ca700002c806c100002b126934802208003771fe9308134083b0d5000448813c08a80a900003081bc01c8d804520800e3504070c803c01b82c001608000e908001670d40d1001486fc18005a0800287080052f00a0b500162770f8003e25e04c001e26cad0001008001c92d0ff080a44f9888000608009eb00184c801e080098900abe0803008129e30004c0801668685c000c3f8274000808003b90046dc8046787da0003608003a900ee4480ce1955780012080335f03787c809c08000bf05a5fc80ee8f4660008a081897d000b04809606bee0005c08b266700003880c00a3ca800f408005fb074340801a080b48b0013cc807c080c775000354851608000b30a5ac880145f6a40007201a9bc00043e114400181424dc005a080f0670001b080740800e71003bf8800c8ee130000a08009ef00279c801e0800359072ba080980b7ad000ca03123c0090080d8fb000f548162,
  0x16f848003c3448e0000208040f9001d0c802e4c68000018813570001204adcc00780802a4f00843c80140617b4000a080038f0b4d80805c08ae9f10000588054667360001e0808d370001b4806601ac98003a090fb400240800853002e5c80080800751688214800a038f2800de080009501896c8018088662700006c800608006df2633408054034c0800480800097041208804ec6b60400362e4100006608001df050c7c801a3f7a000022077ab4009608001f30800293011cd1028e0980ac000eacf778001c0804d050023a0806c0801a21002d18829004365800b40227c00204080020902b8b8803c080010d2948c0801e080b6ed000244802208019150200408072080f3c1001d34800c147954002a82f7100006080549d00b73c801ac91190008203f6cc007e1b4590004a4a251c00404ce6b400240825f9300009c8044,
  0x46e0a000281e85b0009807bc200060cb3c20011208000a305c0348018075984002c08042dd000c8c801604bfd80030092cd8d000018804e35f91c000c088e0c0776085ad8000c080028702ca708010080238f0152708012080321700081c803c0807e47001a1c80328e8110004808000710800151568101000c08002f5162838805a02c84c00342e46ac0036073620001a0813d470005d4801ecc7e100022080036d1ec63c807408007f706ebfc805808017ff007c8c801e0809631001f38803c08010af1369e08006627aec00b408018eb00174c807a080310900c3288066131f840046080055d131a60801249a0ac0054572ea40134081f3eb00010c808a0810d89003b38819e01de7c01aa143c780046080044502be6c801ebbcb000050a5122005f40834eb50001d8800608016cf00b39c80160879c0004886451000180253800054,
  0x16588400241038bc00be4c8f6000087f78100048ca954000d6274bb40144080473900770482040800ce3013fbc8032093be00030c8b34000d2080139f0564f480fa0800971729b58802477a2a0009c0800277159b588054080292300a98080b60cbb9c01ea0ce040018608085510002948026045dd80016080283f00675c80620800c610256b88028080529d008d48806e0810c1f002a74801867c3c4003c0802e97006a24800a080933b0039f0802008022a306f230803c083198000406dc5000b6080023b091dfc803026749400ae08079b70003c88330080061f04a0a8820a080166d165634802a206720002e8e15a400600801e3d00360c802c08049d300bf14805403cfbc00107f6644010e08008210380288092080d5490023d4806a01f3b0000824f100000a080010120b1ac800e036910001608035a1021d5c8056080063d003458800c,
  0x8001b70b31308044088508100005880100806553000dc8800c0712500068080f1550048e0806a08001c185ae4480b4080025900b70c803008001b1035f04812e0598a8012a08005d52689bc811c8d9ee403120800107020cf881a4082386d000f70801805d880000a080085f0183b480c80871dc0016027a500006cdec540086c69b1800100805707000ca8801e3711e40012080043f6dad1880c001ef7800300a61880020b587180046080085101386c806608012fd007b60806c01c7280014081ba0f000fa082e8080348b00049080b40800b65057e3880584589e80084027b1000080800e5d09b7e082a055702000ee08320030001d4804e0800265022a88800c20ff10000c0806aa3001b78803c0801c09000fc0801208070cf0004a4801e6d2060001208b843300003c80320804f63002378801ccd9da00006080003508edc48050080671f0004848030078c5c0138,
  0xcb780006402d3a8010407aa1001cc080060d40fb18805c0800bcb0588e080520801885000e048038396d24001e080c6a1000b50808e18b6f40044081949900106c80181de5bc0028158184006201a158003a083afb500005480c208005f300ef3080640800eb9530dd8803c080201d1344908006029c94000208014e30811a0809a03e25c007416108405d0081c5c700011c800608001eb17ba68806a199ac40044080b2ff0058948064080eb09005a0c802a08004bd03eee080b6203e1c00520800649038610800e2f177c0088080f9fd0000fc800608022b7025a588012083314b00051c800201d510005a0784c4001c14982c000c0800ddb0d767c803c0800053aba2fc8032080a6f1000230817e3b6cac003009c6e4006c048e64000c198804002a02d2100024541f68001e08150650017f48018094306300000c804e0c80a00018,
  0x80195b0ff4248066080ff71004238800608005db080071300377d002e82a4f0003c04e91800d80bb0f8002c01d03002680b54a0008c081fb0b000578802a080037300e4ec80520803325003f9080600865da30000f08072063b34001e08003e51191f0805a0800e75004a94804208030e5000ca8800e080510b012de480280801ee30a64c4801a1afe28002a4d56e40024080a3e1001f1c802806608400180801159005ae480020343a8001e08000ef017d14821c0800c610193cc80e20800ffd001a40808a08056d50003b480f2080079d0041c8803a032b4400c20801cb50c32b0805808004e10050a080120803b45004d64804a08059210004288124066960017008083cb000d40806c0800047147f58802a08013af02465c80460a120800240800067080052f02a241009008362d50000608168080067908e41080200800bfb00671080960410cc002e0802e570019c8808c08030b9087b908208080009708000b5070261012c080fc950007f88044,
  0x8018c10214bc80680800fb506742c8010108114003608002930800301009559002c08011ab001ba0818003ef6000600802e39004d20802808004430dee10808408067c10005288068050db8003c080326b03f7c080b8080069d0054f080de052134008a06468000ec01a5e802ee22292c0004080183701257c8024085a4bb00014480c2081148016e08029bf04b574807687ddd000b0080a625007610800a0801915002664803e0800c41001f40805e08010510098f480b497595400c2066538002208003cb1f113c80567d9b18000608029210055ac80060853909000190801608037490189548012080004912da4080360804aed001a948030080114700264c8008080028108004bd009665009ac29fd000a808002dd0f6960801a08000fb27dda48054083820f00005c80160937c800d2ae437402ae08009072c553880e85d37380044092180000408b00d7000048803245d8940004081f8ad0000fc80d4,
  0x801a2d005668802a43ecc4000a019e300056ba7ce4001e0805917006e0880d20800b9b0448b4830610d82802e208002cf0283ac810220d9d0001603017400c006bbec00080256ac00364cf9b8001861c9b80024083c94d0000b0801c1c7838003c08000e329064080c63a2dd40044135eb400a00800ab5004cbc801e333990004809e8e0000e0803d33000f2c800608138cd002828804067aaa800542a00900086084ee8700016c8034080481d0011ac803c4bdeb4001201f14000a8037230005c0802ed300201881c2080cff70004b486420cfa70007c0800b6500b028803e08098b900076c8016080655f00cf908084080032bb6047880065107d40026176b30003ca463d8002e082d08f0009cc8012028c9800c60a035c002a0801e1703c1088024c40650006e47d4cc002814c43c0048,
  0x8005b30bc480823a08b5d6b0000148046080015d080099b00ac8100c002340000480800b510210f0808c0803bff001a08809c01d7e000b802a6f001341501b8002a08059b301045c815001adec01920801253053350802e388c5c00240802033001974801e7c1670000e0232f400483d4bf4003415da0400b60805a7700199080a6080313900ca4480120800047b5b0608138100001739d7d080d245a434000e08a3b00040080018d32d21080320855fd900003480d804fe94005829cab400c608002a150cee0846808000c70461d0801408093dd00045880420ebc3c0022606720003218ad9c009a080024b017e98801e080438d0039cc80261ea780004e08007e10074148036080091d03048880063f830c0034083e69500012c809e3a84580016080041902a774801e0800a31002b20800e08002f508005e70057ad000431d85c005c080f01f000ab4805a080064d0446b0803c,
  0x8004bd9423fc8002aab0e80042639c04015601eb68012008068ff00daf882da080059f00291c801a0fd1f000760998e5f00000c80200837db900004c80100805e69013f748048081d0f300078c80200604cc0030082136b00052c836608070a5003a88802474f600009a16dde400443712840018080008b08000c701db05003a02cee0002a43b60c0072080a295002a188018080015d5ed4a8803008003c739109880c2cac0b4003a080aef5003d2080600800593926be080680813aad0000d0809c08005e70061e8811e0800347032ff484160807b4f000230803a045a44002a08001f709efe8826c08008f900c0d080dc387b88000cada3c0003c080145901b3488014451160001e0bbb64004c0802ea300759c801808003014c68848002085d22f000068804e08002cf043c7c800a080041b003b5880660801e4900ceac805a081de51000108800e056b040010080841300186c802c05438c002a,
  0x99bf800040808b0d000f308018080003d080025138d0c1006e0800e8f268d3c800608004e100e4f880d608002e31d91e4802001da94005408043bd00036480280800259018534802c0800293010204807e01d26001240800a9926b5d8800c03dec0003208638ed00013c806c080022d08005cf00a49d00340807f43000f24805a0804bdd0027488044080728f0015e08028081b6c70000f080622ceed400480800d2d758f14802808014451da63c800805131c0022080821f011028800208002092c07dc801007f29c006e080001f0c4658810c03ca8000724db37404e84eb5640168923af40214082db8900038481f204d250000e0807a930002a4801608ea13900001880320800445003ba48030080b44300083c803c0801115088ea4807008013bb00a164808c0801d210034ac8036080004f08003e5039459000a721ddc001404a794000452e09c00241f251c002a080007f032a7880022afb44000a0803d2d002cd08012,
  0x800e1705792480260801021060c708030061ab000100809031002070803808a02000b42284b8042619f09401a4080206302904480241a8724008808001cd11d60c80380f2bac004e33178000100884c31000060806c0801343001698804808000970800151054f190036229adc003c08001df09acd4800208000e9020b7080525791a400a808002a135e6d480120bb428021808013f31790188010089855b000078804408043f9023a208034070d2800b6074024013c1e90cc002a080037178ca80802c080c39d0002988010080109d02d07880260800fad2a3314802808065c50003cc803e279bb00034058a28007e137f1c003e08007db022c9083ae080017f024574808208140fb000150803008000c10add9080c8191cc0000a0db5c4008a0bf6e80042080001d2cd6cc8012040170005a1232c400740802fe7013684808208070ff00e0d080b67600ac0036,
  0x80166d007f3c82fa749cf8005208051cb0002dc802008a14ef0000ec8022024930004a08003e50076f480c40800853d2132c832608066b900131880060b656c0016080169f002f10801208000470afdac802601d140008e0817065000fb4800c04af34007e080521902a3308018080040f014b208030080011908005a701b30100720800071080008b853705000e080002f8d500080dc02e0c801d00b5df800120802c69001dec80520801e2b0152a080bc0801dc50098a8804e081007900086c8034080337f00666c8032080151f0d750080941cd538003609d2ded00000c80f2080019904c1c88030027b9802c4034c6001029d71bc013c08003d1042a1480120805c890009008060116c40002a0815f2300012c802a3abbe8015e080389905716c8024080107305804c80040236ac004808472c1000114801a08008e9002878802a25336400de1333a8004c08000c508000f103c1e10188080058f00d990803403325800c6,
  0x81799b00061c801e7157f8000608574ed0001948024080221b003a6c8022080036d0361b080020805e390003d480760e3d600036080014b037f4480807736fc0054112fe4025e01a770006c08022db001ef8802808000c7055638800608001cf5987ac801208005d5002808805a12282c00b0080d5f50052cc809c7ddf7c04140cd01d100000480c41df3040032901828000a133d7c0036080050301e1f8800c01e3c000320800859996e0c801c080092300351c8042080010108001330fe761004a7a3b1c000a087200d0000a8800c08008830bd42080020a64540064098d9c04260ce98800261708dc002a157898000a458004001841792400960c6858001ea4d7d400020800445549d18801807e448000408035e705b4408078080185500baf0800699957c0062080170f114700801002a36000a4b84c38010e083c17300020c81c8,
  0x807163014a84801208009890069f0804a080671900316c80ba20c6c8000a08004690054248032080028d056450801202ce0400180807e710007fc804c3f312c002a08026650bfc70806204e0dc02b608008236e400080840202080302ac25cc0184080163d135414820a08000d30747788014080867d0028308006080289f000d348046081f30300016880320a9664001eab7e080070080082900ece8801e02d2c4001e08000ef21f7208014080b4c1003e688064080ba7f000270800208006cd043c3c80a60805d5b019aa0806808005b30042d080240800b3faea2b880520800557007f5c800807126400d008019db1ac604824eaed9d801f62ba55c02d21c23b800820805a95002514807a084c5b50001108030031450001c0800241007008800c082daf90007e08074019ee8000a7652340084080019906b1fc8036b132100104080978701049880d608011ab000cfc802a055b180002,
  0xb44818003001bf7800320800713033eec808e0800ceb3e6058808a0800617128cf480420806011008af080b6080fe4d0001048046505c08012e0d99b407c208001e7457e9880700800061081df8802a0800c2500be748044080169306ca84800a0263b8000e08040310018dc8018080028700a5ac802e081ea000306076800020025dc0003c207ff8002e080033d54bab4802062ea14001049f25400180808e1f009f548012080003d0800551052e1900547c4eb0000859ef00001e12674c003a0bf6d000080804ccd0019c0803c7c15e8010e17bbd4002408003fd04601c801c0a16ac000c0800f29010fd48060080002506d7f480a808008e104569c80fe0281f8004c08021b5006c908056080dc750005bc804208000c704204080583ae0f000240800d0100280884e8080668900af288138276ab8000a080215b07e60c802a08000b301f320801e080329905799c80a8,
  0x2b90ec001e080474d0053d0801208008db02232c80fc080276d00b15480540800a85066444802c080c277005f5c803c08030b9002b1c802414483c005408011d702bc04803a080029302c538802071dcc80012082cd55000b2c800a08008a503da40804e080095503d32c802a08000650285f0802608009ef04057c80240800bb9008b3c803619709000b8080147100eee080260376f4004e0801e8f063568805213e53400f01218e4004807c88400bc1000097ad708c8412089d97900001882ae08007c902bc84805a080b119000328802a08009252c2694803a023f700006b8ff2c002608002ef00be18802aa4bfc4008a0802e2d001430801c080069d004a88804a080786d0007b480040800c8309dd048036080748901821080500800b231a89f0803c0800dd5014cc8800c080748d00664080400801ca30a83c080140263480024dc8b30004e0e7b5400483d619c00280800293014d24809202fd500004,
  0x1d55401361d25000020147440004608024fb000f3c801427b8fc00280a779c00022081a8001c080006b08778080440802231004598804c3f47a000440b16b8009c08038b70093a0801e0206bc000a08009430630308002092c0c0016080289f009de080480800a31001d70802413ce78000c08020c30007b0801e08240bf000b64800634c51800cc16563001224cc33c00c40802e3300978c820a0395d0026008009d93fc4f0811808000a714b98081c402dcf800720803a15005354801ec85ce8007608004810335dc800208006d902f048804c100018d2c0b5080aea1df540008a0df8c0012129940003c080b4770012988004080cd1f001bc0804e080009508000c704fa7d00120801145055c8080500802e79037960805a0800a6f002cec803408f91f700005480b60e3f38005a081fd690001c4800408091d9008b4480aaa5fc280766080043f05e89c8048,
  0x85d724004408001cd00c8148082080028700eda88018080444b000588807e43dba4003e312110008e1293fc00360800c1100f918800269da0c0058080253d0c6054805608010c950b8f8801e080b04b00067480e208001d300ac08800c0be6500006029664001a080015d53ba90800678ace401ae0829fff000078805a1d775c012c080098f3165b4805a080187f0152e88156050f9404ecaaf88c01680803277002b7481380a8b1c00264365f8000c020560000a035bd4004e05cc7000380c0640000c1b4d380030080e0f90009f880180801ce1000ab8803a0ba8c4000c0800dc76cb1fc8062080004f05ed088004230040005608001010a247c803608106430026688030573f58000625f69c00100e00ac007268c538008c02402000d8148b7000e48e4408026a540e8400ea08004eb07310082ca,
  0x800067117200810e075af402520800fd314bb4080720800a1f083efc803a08058c1023118803e086afed00003480dc053d9c000808024430006f4800a4bde30006e09182f500001481860800905032348800a08001f3013e8480120805a9d005bb0801e0800265028d94806008003050800449005a25001208003010174f08020569930003a0fbbec00e60d87f0022e080ff2b00085c830008000f108002e30107450034086d8af00003c806c406644000604f4580006080112d002f1c808408013bb0171e4807e08001c9009d688066080217303ac14806c5be54c00421363b0003808000c10138808082080831b0012fc800208009a900fef8800c080085900a160803a081a2a30021e4800c0f97bc009208013af01c570805e3556d4002410d40c009608000c508001cf01ba81004409e3980036080decd004a8484ec22846400c60802795000e3880464100dc0096080009505d390803008004cd041250801a082c3c001c,
  0x800089080018d01dbc900e4080019100a92080a4c1c62804c0080041902c1a8804844f1d800680803b5f0014a8805808030cb000648807a08076db00455c800a61f8c0007e080901700c42c80080806faf01225c806a08018fd001620808a1368b40026060680000410c2a8002c08049e70009208034080d8ad0003488018080023303aba880920802e6f009d1c8052080549d00c24080420abfb4000e0802f6f06a060801008000170c60008068302f90003008005fb006950803408006bb01ad48804e07254c019202e48801ec0802bfd002af08008051dc0003408005bf3d1f88803c179a60003208005f38c3c44802e080b747001860805a08005b300a9ec804a0801813072db88046027b94006e080c1790003b0803608000a7205a14802a08008ef001a90808208000c508000d3090e35017a0810df50011b880600428580008555698004e7b6de40012265708000c080085106c110803c08000e308001c10e774900cc,
  0x818d730016ec807a0769a8064008031b1000bb8804e7cb7ec003208075b5001e98809a056c94000807b7dc000c0806d3f0005a48012090a755000028800a08003d7542004802c080098f006e5c802e2b2ff0002608305c30001348034304b0c000e08008db8c8780804619d9c40032080422f0022708042080018511d064801cafe1a4030808001cd00d654813c10386c00680807d59015c8c858c0938db7000024801a08012b3013ab0800408021410161b88092030a0c000c3b7994001c080007f03b4848026080079f01932880040217e0003e05a544003c08033fd025bdc801c0805b0f02f1b4805a081816d002280803c100001341f29880620800ffb3d142c8190080048b806754807a01bb300006080090700397c80360803ebf002398800a0805345023f34800c0833fe9000144805408044590004d48032203f8000d80801e4900f170806001e55000ae3e102c009408002810140f48012,
  0x80067f0179d880940818e59000090814c2d1e58000a08052bb02541c8036943d580006080bfd50013bc800ead1070000c73cbe800f4080e537000c90808a754b3c00300800dd300198c80260865b6d0001f080a608112a90002ac800e03fa7800240bf4e0009a33003c003c095e3f900000c805c08005db8eef04802a08000b543fc48801e08004ff017d4c801c0800115012174803008676c10000248024080511700600c80ec0225ec04140800265242cfc81960db7e000860803091000f74800408060e900066c800e08039410042d0808808003370053a0801e540c2400c80ebe4400f4080170f08838c800204d978003a08a72c001e0800b2d00c5b8804416b890000421db48002608006f138008c8084080467b000cd4809a01e7200194025b0800240806647000f708052081410d0000b48012283a88001e84771c001e08046d503a3b0805004c1900082,
  0x8003010183d8810e612714000c0806d27000a14800e1d24980010085f4b3000078803209b71e7000014801606403800b008005bf0aca98834e0800d796e0ecc84ae08000530800067405fc1001a22a1340010081db6f000ccc80300801a8905009480980810a33001384804e091c40007037bd2000121a844c00260806c550007d080300844f170000d080160890cf500003c80780800371004254803c08433c000e0f3d60000ac4fdf400062e20c0004803a2900014314b28003c080017f08002b300f771004e10bea400540808b0900829c80220800a6700871880560820377000e2c83a801e0dc006c028d44000c041c6c006408013d500128480200bd6a81000004801635cb38000608011c3004b3c80120800035080009d0a111900a48f30f001b4218aa8007e02daa40012080019108003ad02614900a8046de8000e08002a100e0e4803cb7b41c02e2103ac00264,
  0x80d32b000140804e0803c4f0015c480180807aed004954808207881001861f7fdc05b42ba60c008e06c7e0006e08002ab0e984c8028080083f0179ac8018085e0c011c1bf91c002e08000831d9f10805a0802af1004a64811a08007bb007f0880080806ee3000ec8802a08016330052e48052080014b0747008008080e37d00037080362f83dc000608272fb000208807c08006c509648080384d19d000360800241350774802408002590e41c480461ceb7001c4047a8800a87afd2801980388a80052727cd400d208000b3080020b06978101c4080551b000d58801c0800029080006db598c100443531280006071b6c01d40804e2b00074c8168080035b005b9c800a080021dd6c320801a0803aeb00326c80107d187c001e08002ef013b30800e295d5400a0a47d2c005a3aa400003608039dd01770c80140651d4000c01e2a4001c08000b501cddc800603df50003c,
  0xa69f7500000c82720d8cb8005e0808131001b5482c003059c00460800acf0e6c108012080012511e02c803e01ee90014a048374003a0d77a800bc08015bb004af08036080260f00377c8006080632f007ac8802e023fac00a40804505004acc80d208001390175108024080b53f005e18805802bd88002001bd180010080016f018b2880665a4a94000272f728002808000352b2588c02c060260006a080045501b9e4804209f85800361000047460284806e08004d5034d808298088616500009084be0b9e3c002e01c488007208be13f00009c801a0298a000340803491022a888062080e3ff0004b4801e01db880004080240b023e50804e092874004408dd0400046d283400620801a2f053c0080041e9eb8004e08003e51b23648002086a0ab0001d88004465f90007e08b4640038080038b00689c804608014e704f3f88050080d727001d38803c,
  0x8026050050c08030080085f038ba0800c1e9f28000602b2dc002a020ba8000a39cf3c003008004eb07f9a480b4086d22b00003c800e080050301a6f0803601bc2c0214080025103710480aa52686801609b44c800020805bc900593c80b208000530800175152d6100480800edb07749080382bc0a000300801069007b80802e062a9c004a0828ced0006b0807e10ae9402080c840c0008080c07d00013480280802359001c4480800ffe7400120800755128b008046081c4bf000144814a080202d0008a0803804423000100801b3b0020d08098080203314cae0804808215f5000070828e080adf500891480e80e586c01980a8872100000c807a1fb580003aa334040042178cf80068454ee800041d9fd00014101578001c0800581025710803c08089db0146b8802678dd14000c0832a310003d4802a15fb2000300808587009ec0805408007d3055d68814e,
  0x8001d30095488006094f00b000014805a08004a3005398800c080504700617080281b7860000202aa4c0046080067f04149080c208008db1b936480180c80785000004817e080016700d9e08302080665b0006ac8364080044513d70c801e613b780026080276b0230b480127c0eb8006608001b708005c901a57d003608028df09143081480800029080003b945ae100aa0822ab7000274803a08387a30003488026ab445c002e0800b8d0018f0801a0802d710167ec80280800971012534811a237a380060084ba330000d8802408033f100063080440811d0d000248807e04a0cc00420800ed10025b8801e08b453f00001c801008515c50000b4806e06b99000542de008003a0803dc10013d4804e92ffb804c2087bacd00006c83060808f65000dc880122036f4000208004e100340080d008005b32ac060802c08080ab000f98801c1f2c90008c08131b30000e880280800be91111988008661c28004e0895dd1000034805a080bc830021c88024,
  0x8010a300138c8140082c67100005c801e0800359005ae0802a22ec1c008208004c706f91880780804e3d016c6880bc080a87d00aea083286f8010002c0800cbb0013e8800ad3fcbc005a08001f70080d080862ad754000a26ffd00096b8a0940042080080f02022082a2c9788c003c69646c00060fd838001209352c300001c80106ac37400a208004e100681080120800ed10f5a9c802c0800c5f00c0ac801008000c508000e5016ac5003208003f5006bf080101a19f000920800d21002e0480220800e6b0156d88032085681300025c806a080013d65cbb080180800bdd9c51608090080011b0a1700806e08004eb03868c81600407f4000e08001af080024b08b8c9009c080009708004430183d103fa0806c65001b84821c080176300ff24802a12d1d000b4080050b0063d880540804a6b032b80802c021e38002e020304002c08025ab00ad8c8006162ae8007807f1d8005a0977c9b00002c8010080028d0d4d3c800e,
  0x8018d7062d548134d54bec00160800167083fb880020c05ec009c091c640028080637f014e5c800e08004bd0925f0803046a4b0000a080b01b001eb48008080433900113c802a0803cf700269880400826f800680800b1b8dc4b88408674698000cbea260004e0800f311822fc803a0801273002b508014081c47d000098800606af3c0058066a8c00420af2180036080a0c9003edc80060800151077df080380800e7d0133408166b6c46c02c4044d54003e0808e750100f0802e080127100d8e4813808008db08e9a480180802b3100e6ac805605f4880004080af570015c0801a080341b001c0c80cc08018b30368cc82861aa5b801e208025d902cc6c804c3cb0ac000e0272500010c88290005008001e70f7ab08010079410000e080908b0001ac800c0969c400125f30f800105432e800321f337c0018081bf3d001ab4800608032d100d49880ee,
  0x804d05000e9c817a081cc1b0006108070080028d08003f500c03100de151f2c00d2bd555001b608010390457a4844c0801c1913d92c80040802afb0065948008080f5db0000ec801e08123df0008d880300807d530002a880ae040ff400180800277080030502f3ed00960f9ee000481ec3500034080467f0004988014136cc00012021494001e2c52e0001e0801b3112bca48022085b77d0000608068101dd0000609e43400400ad350f00000c80a2471e40007a03310c016608001bb16968081ce0a71d1d00000c804e08090df0125e88098041f1800280802b99012fd880140841ca10001a0800c28fe6800c608003ad06cd8480e80fb67c04d60257800016080004708000c1074a0d000e080089b10eb088018c68368001e28f43c0024080a8b5005984802208002cf02d6c080080b2bb000340802abb00b26880120800b894a829c80320b734000a00800fbb18f600822846c0b00102,
  0x800095080029303b36900420852c0f0000348070080011900ec0481a40d418405d008023c90a1f348006071b50007401e668008e0800cb3065c04800c08001251ff77c801e02cb0800121b07a40002aee7b00060080046300d0708036025f240072082505b0005e08142084589f00021c8002054d7800160818d9d000ffc800808003b9080058f006425004e080023b038e0080300801813014ce080185c65d0006402ac180062084759100024483cc81e81c0264334184015c0800f6b2e5c7c802a08d5f80094025ef0000608072ef00020480420806689000fc0803008c32830000608008080080f0322d0802209e754001208001c90df6688008080062f01cc28809a0800ffb0024248006080025f0092b8803058bf18001e2fbfec006008017f501346480240800a7f0369fc802008001af07112c80420c41f00040080003508000431700d100c6080006502565c8014c173d4002a0809ef90046e88012,
  0x80008b087b58804a18c40c012401e0cc00262b6c70003a0221dc009e081da3b000ac080900540a000c40f2988032408c9695000030802409b85930000188002abb0bc007c082605300009c800811273c000a080075100ac98805006c938001e0800d13048a84800614fc0000e80801a7d0f0a50807208a2677000054812829d1dc0472080be210027a8800e080efc300020c80280800c2f00690c8092080141b001598800408002ef02bf80803808001cf0800683007e71002a1c889c000c080366b00066480fa080023b9580b0803c0800269032fb88062149ccc003605f498001208004fd12f554804e08134bf0032788120080e1e50008a8809c109a90005e08001b700939c802a0cef40007a058abc00160800175b69a608030045cc0000c171288004e1890cc0008080089b00418c80783ee9dc0046080217d000f00800e087e5c0004080b60900132c804a,
  0x81a9530000a88014162a9000660265e40058c877bc0056080549d004b68801808064030058a880660805afb00091c807e08002a5011030806408002ef0138a8800c08040b70187b080b443a5c800de081032b0001148056199100012c11feb800d60803853014e448024080b8550007bc8026090843d000038801e080972500677c80180802fe700064480701fdbbc001e08181030007e08042207b640032080abb90097b8804836ff98019c08bb54d000030818219b734023406b1ec028608003df6e13d88036b1441c00068028c0004e08bdc8900009c8006c92da800182ff748002a08001c103c1a4800808008dd763c248028739b0c02cc0801949007ba480060800f95018470805422da38001206230c000a0318f0003801b14000280cde90003e4c50f4003a08028ed00138080600801169047940801e080187700129c80320801cf30083608004,
  0x80a349000ce4804a080051b2abaf8804210c78c01a419f5dc020a080443b0003f880300806a75001bf88078027e48000a2af06c00c20800e4b00322080766f78fc01ac0806ef900358480301a56540040026b440032559d180390351b18004c0800337037aa08012026e5c00181eb0ac00060504c000060800c4190627c801820aedc003603c0a8000c080300d000c00801e0802273003aa480080800a6158225c83a8079604016e080b8190095c8800a0a16340024bdf18c001e08000b301ca70802c08425e900018880100800a970ff618808a08001bb080045d01265500482f65d4001208937000900800e7d4cec908024080205f1381088014019f60002e08024d70054fc80145f9a04006c0802849009314808a64a6900004081e731000198845c081057f000690800c0806727002748805a0848d9f00008480500865fc30000c4800a08a108d000030803c,
  0xdfb9400288c1d44002a8e98d8008c080076d00569083040805f5d002358803058b948002a082be190001ec80f60428b8017408000596faa408002080bbc9001d44801639bb5000300806f4d00075080020f370400c40803d6f000654806801f034001c080025114deac8026080041934085080545a5ab8002e02f5bc002a0804a89000b8880800802b6d012b388036075d2400b8080077300243c836208001b7cee79880306725d8001610bd5c007e08001c1026610803c080004f072a3880b60800b6f017044845408006df5279ac808a081c7fb0003f080021f8b3c00045bef9c0006080002508003f106871900360405e4005633b08000304ba7600036907a14003c06c2d400960822c610002b0802a3d67fc0010079af40008080016fa9f51c801e08033a1065e90802808014e708fd008020080006d0292c080040801f670074e8802410e4b0005a,
  0x8057d102622480223e3328024810f19800660804f070003bc801c033bf4000c080858700126c80562035f0004e937b94004cb461ec000608364fd0004b0803c0801f91041d488018445c98002411d0000068056710004e0367240006047188002e08de4c004a034f88000a080152b0f6474803e0803cd1000ed8800c090ea0900001080240818b350026f880040800fb3002d60806c080004308000f106e119006202aa04002a08012b5023a50803c08749750001b88046080010108002b3013e0d00f00800a3d01c23c84b2420ff8002e086636b000144801a3ba248000a080006d02597480d2dab4a000ce6b4d9c01f8080a60d000f1c8078080269f0099c48018039a2401260800d8b38c2e88046080008902c07c80420801da50008b88006080122b0061a4800e081195f0005308018326b40004c08000e5010758805c08029a70093d0807c01bd68003008112130044888146,
  0x4303c4039a588cd8005609b00470000148012020768003408000890210c080b608106930008cc81b00800be906a97c800408001f3125cc4800603aaa00038080a27d002350800a0887c2500003c8084080035f21b094800808015d7000dfc807c09a73400300902940080080c54100053c80900219ec007e2693f000040801999006588801808005110057d8807a0800ad90017fc801e0d69480130087afe1000108803008053f500121880de842f34008011f5ac003a080074f06e7a880080811de50004b8802e418a640024080139f000d5c802008014d500e47c802a33c530002e0800bb902dce4844aa719c001fa,
]

theorem S0 : RSFrame.seg 52999953000000 52999953998042 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010415155000400451410550010450510411155554555055514514555414454514454514515155554155054411554505105554554554114514115451455410515454545505410450550555454515545555515515515554514510555554555154415515455551514555555515555555554515455551455555555514555545555555515554515555555554555555555555555555555555555515555555555555515555555555555455555551555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999952991808 0x0 D0 7630 = true := by decide +kernel

theorem F : RSFrame.finOK 52999953000000 52999954000000 52999953998042 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010415155000400451410550010450510411155554555055514514555414454514454514515155554155054411554505105554554554114514115451455410515454545505410450550555454515545555515515515554514510555554555154415515455551514555555515555555554515455551455555555514555545555555515554515555555554555555555555555555555555555515555555555555515555555555555455555551555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999953 * 1000000 ≤ n → n < 52999954 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999953000000 52999952991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999953 <= b) (hhi : b < 52999954) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999953 52999954 RSData.cov b hb hlo hhi
