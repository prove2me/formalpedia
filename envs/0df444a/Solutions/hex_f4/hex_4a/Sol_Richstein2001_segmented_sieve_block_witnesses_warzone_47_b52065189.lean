-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065189
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:37:26.769748+00:00
-- url     : https://prove2.me/submissions/fdd5d2b1-f9f6-4107-b35a-d37af3dc97f1

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065189. Every even n in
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
  0xc2d680018042898000a080bcab00105c80140883cc000c28b79c007604cd58000805b298001c03fc60004a08ad8e700001c802a080156700c0b8805e348c84003e408d0002be080b6b100043c820e0bfc88000c0bc9d0003ecbda0c008a08000e357bd40807211eb7c00640b0994007e497e38005c08e62bb000020822608097d30061a4802a08008f501bb40804a0bc3e2900000480a638cfa000ae08004bd006ef480480212dc000c08026dd00483c800899b70400301a4ee4004c080745d0085bc8012046b30004e073c44007208054eb005130801e3271a4000e36c5780010080041900388880540aa490000e080586f015b14803008062410243c4807608038b7000978805008001f3554708804c080015b019cb08050080094f02fb90800a2df42c002c0fd6dc00480825dcb00015480a203fb90160c,
  0x8012473399b0801c0800f7f030d38803c20f4600074d13408000a0809e530002ac800e143f6800a21461bc011a04b17001cc08165b30001f8804808a01800fe2908340010080ce0b002ed48006140280001414a2f800be08000df0338c4828a4819a800de38600c013208023290fe9c8809c08010e7002110807c39e2c8002a0228e40026080476f0049288066080000d2260dcc03c0831ab9000154800a0800175609780808a03548400240927c0100000c80120823f8d000600803002c6a0007a080181d000fd481a241c6e801760d82cc0334028df4027208a82dd00005080480800a134913208046080067900711c80020a6e10000608000df08001150156bd00b27c1e20005c2196980058080110508a97880362df6b40002127d18009a080085906ab3c80420809f430006308054022e18004a080018d08001c100f0bd00520800089080062b038cd1002c,
  0x80af7f00c3d0801c19747800200a5a29f000008804e08071ef0010ac81cc0802ab9001074811a3c7a700062080161b000b14800a080024b2e6c08801a080024100e3b48022080467f01fec080020877fef000074800aa0ddd8001808000e907f09880740c1b70006c08001e703195880ca17e64401f40800b23374b6c8090694a2c019c2723c4003c08006550594fc8048080d7b300042c810a08004491a2f88800a080163905991c803cd83d5c0078ae86f4005608098090032e080040537a8005628483c000679d06000580803edb0003f0803e08043570038a480d208019810fe8308166593484020a0803f59002490801803fa80001a051cd4000408bfefd0000248050080205f00ce5c82b00805a3b00101481aa08008290263d08084a49868000eb74324007216511800526fe58c0014b4ba04005a053e5800ca0802861001794801a06ef600048,
  0x8007cf06ab30800e080016100bfec8148080106940c65c8008c1cc94005a08010f30058c08022080d2b300071480500223dc00e475da5c001608091c1003558814603389c00fa7dcd7800d429074000b40c2ba8008a275bdc001c072bc40054080098f03fc6c801208013c30099c0803608dcb7100005480121c08300026081881b0003d4808e28e798004406cd40007c53c2c801800826017000198803208002dd012bfc8216022238004c08157c10020a0805c03333800de0599a40048080007f029954813e080a3e700092081960dd19c00180854a7f00018c80420800185009cc0800ec786a4000abf6370005a0800139080035502391d00060802209002af0803e080022303841483e2028ad000d2d0bdd4004208001eb0080e880081c836800520e57f4001408016af00bfa4823a021818002208006a3004824803009551c500000c8002,
  0x8046810003bc80c408006412d01bc815eafe2c800160800223051b1c80500800047080019104225d002208041bf000918815e08002d7ce0c8c80d8496eac009a01b6a8002c08018a702509080060803aeb0016f480d007802400927f79e000be27492c004208173c9000120801a081298300015480280811557000f3c80020800071080007f3207c900103d564800c046dfe800f00bb0f801d00f31a80030080084100bb48800c09f70000dc0abee801760810e070004dc82b6080007108000a32ca091001e08013190bb644801e9d22280014022750002808000b312d800807a0559b40022c8fb380068066c28003a080018d04430480720316e0009e0804297004e8c803c08041f30107cc80786e6ad4002abced1800403a4718002c080396b003e90803c02058800243920900126b7856402140e3afc008608005cf019bd0805e0805c4b002d248012,
  0x80002b08000b5099e1500a608003d16b15e88120d7ce98023676b88c00881536b4000c05fb44005a6c5cd0007a8c304400a00802ce301394481323a3f680162080029303414c81bc090783f000024800c08389930001a480200802c5700eb1c8030080085100206c803a08005990050d0805cad17b80012083d45300010c806602564800849c89800052082cce700033c802608000b5138130802808249fb000cc080320800dbd0e9fbc804e0800265ba61c080827d2d6403240801b6b000aec82c412db9c005608002410065c08006080490d00310c804e080169f0012888030039788001e0800175159cbc800a080047f1b73088008730b98004607f3a400321a271800be10a4e400920b15445000008812a08017b3006fb481b0080386f003eac802c0c66140040080062b00a05c8020582cec001e28bac000c6081374d0000ec80880804f2d00039c8036080032b00a308833e,
  0x807019003964802e08097eb0003f0801a0806cb30004fc804608001f719dc70801a25114c001e4ed54001a40800b03009cb880f40836985000270804416bc08001c080a7fb000ff080020ce62c009cd43854000a202f80003c1af8c800240800c5f195e40804202ea04015209836800360801079002b5480e40800b1b30ed148076080928d00079885f0021668007208030910036dc800c2f6b3400044db9a40006080dff10064f8802408026d5000b40802a080010f02ee9c8030083ccb9000654801e0801c73003930803c08021e900859880a2083bb990001d4802601d8a800460888aa10000b480126ba40800680ef7e800a875113801b0085d433000268800608b5f4002808005a708005cf00309d000e08053db002a20800a08007ed012e34803008042f10022ec8054174a8c005a38c9700012920c04001e0800409012bd0804e08008bf0170ac803208003b9008c508036,
  0x80413f038284801802664400301426b4000a0800305020e2080140b421800346aa7f0009e080040f7344a48028080313905475c8050080c575007064803a08001cf04ffb0803608005810077f48008145bbc002408065e30230fc801e080026504c250800c627c0800823c120c00a4080029358e19c843c08030670053c483c20bd3d0001808005150c722080463cd2240030080955d0001ec8038026194001e80a39800820819c8d0007148006080142f009558801a08015bb000a64800a08005c9032cd0804a04143400904267f400c402ea940036034818000208209dd0001f4801604ad18003c080095f6bfe208080080009505c4e0801c02407800020c99dc002208020470b42a08030023b80009c0815c8b00046881a00c360800b4257c2001fc95719801ca08003470083cc81b674d0b80034080089f001a408066175efc0014,
  0x22a88003c2b65600062080017f080051501f5bd00180800f5b000fa480ee0800b230889508002081230d00149c804823062400240800745002bfc80d00804aef01afac801405ba84005e080064704ec9080604c8b70000601d91c00080804c7f0316c48024080544101472c800608005510b690080420902361000014802a0575d8003c082d5a70000b0801c04e318000e080c6cd000184801c79df9400260800de7063808817a8315240016051d38003c18984000840812f7100013880740805a6701fcd080480800a8b0251c080400807e2b002dc080120e499c0002080020baa9c388072080015100fc74818a0801091000ea080ba13cfbc01380803c29000b7c8044033dfc005417402c000608061c90011008028043110009817b880000a9a30440026046ba0002a32107c032212367800fc0847677000390800e4845dc00e239ed300056,
  0x80cf6d0004ec804a08017b903abe0802493f96800580233580002080571f00cb0c81560803325001498802a0800b5700ac0480240802a55024cac80344d8c8c001e0e1d3800020803ea100121c8022081ab5500075080a4154fb8030a1c89b403020800aa90066d080280800025080014b5ee841002c08015410092c8804204cc0c001679eee8005a08009c701f53c80020800115021b808078445eb000b234f3bc000c01ef2400366496f800d40800011208a00814808010f300ebb0801a878a14003002210c0088a93974001415c7c40006080008b04898880880623b8000e04a7dc000a01c1b8001e08037df007434806008009fd00837c80d4ccfbec001608036d100175880e4097140005c083036700009880ee08000df121bfc80240fa05c003608002775e84c8803817c3d8000648b4a4003608001a5215ff081c602640c0396,
  0x22f808026a04c82c002e08002332a0108802c080954b000da080960803feb05225c8052080f241002c10802ca33dc8001208ba8950000348016090729d000048803c0808ac100dfb0804208a78c00360801a110d3140802c01e478007c05e7d0004204e054001814d29400380834e1f00005c801e0803eef0097f0801008013af069ed0803c71f56800ae081870d000f548020082f8f90001f48034025a6400d25c469000ec081147f0002d880485fa4880040034938004208010f1001af4800c080cb09000f8480b0080543b0002a48010080002b08000477aa895001a0837dfb000398804e0800f2900d99c802e3dfaa001580a66d6b000010811e1fa724033c08251ff0000848222022f98003e021fac0016040e9000020800c77001ebc8022861c48001408005270abb60804002d7e0003e0441f400b4627bfc0058080121d041d9c807e0807a27019ad081ce,
  0x802597000b7080862b356400660800b150014c8801ec2e91c0072259da800dc080047f065e20818e084f4e700007c804c023bbc000c080010104077c800e08fca800240800a850016d0803a28203c00ea0800049039d08802608018850042a4809008006d9004dcc80040a88940042080139103e1f080e00809d3d00025081a8100b60036205eb34001608006cd0442508002093248100001c807e026e9000c408003a9c2ef3880e40a572001f20800edb01ec6c80026a6a78000c0805a9500422080060911a3f0000148054046a7400b2080044f015dc8806008034c90480788048080fe800e435bd700054032ad800300801ac90b39e8800e08003c701b46c800408027b902fb8c803817f3e400423a1bf0003c01b8c800b82f55180152084cfed00005c8198039f9400e85597dc00386a18fc003c07bbd400480811c230001cc82b2,
  0xcfdc84010c080a37300b634820608006f72f9b308040041b5000680803037018ee080dc0ca218012e080137b05099c80ca436668007e0802c57001974803805641c04140a2bec003c08033a30160f480040ccbc4008c16768400160be3e000140a824490000088040391308000c08002930097e0807a06261400960804e79031b80801e0800b3f00169c808808039a702de04815675e4780276045e340246080013d018b10800c62fc88005a080532300501c8044019fc40024080008308000b502ca950010083273100006c806208025930424708048080025f1e0d00803a0a42ec030c0802ba30018548002080017b01ea70809c0800859042d88803408024b5009b70805c080139f000e088004238710006859b240003401af88008630688c0042291ae8009c08130cf0032f080c605e12c0036440488000c0869c610002008028080035507491080f0,
  0x3fcc2c00de0ac81002a4080003b08000bf03d51900126652d4002c056a4c0016082827d0002a080428efa9400ea0f262801f80d2918005c08004a319db60800c0807c07000358802e087f53d0000e4801a10587800040f6210002a0800bf500198c8050d126e4006488e12c002c01f83400ea08054eb00861880103cc528000808056d50005d880f008193db0000f880aca28ca000e0849aa0037608003df015534804e0c96d80026126ac4002a07a5e800580e9958001408005031c26e08012086553f0001c4809a095e3800f80808c0b0078c881560862dd7000044801c09269400d2080006d08000c10ec13100200801a1704e830802e04e6e40018080101f00e97c804408000c5034e04808e0805fd50008a0803c093cb05000018805c347b30006008000e3012070805809af80000c9b7cd800180805a2900418880060801e89004c2c802c,
  0x44d3500054080071300614880482b95b800240800425021430804e0800209190e1481d80b3e5c0288921aa40006080757700037880924c0bbc00541e25dc00b40d564400780af1d4009c08011d107321c80760803e11001800800606425400324664900040080024b396990800e083bee500014c800a1078200008021e30003a0848cef00006c800e29c440004e0467bc0004080986f00168c801408041cb005254803623a1a80106c3396c01020800cfb018708846e08155d700015c814a7de33801ca2c1dac005805a5c4005049f58c000c08277190008fc80a01c24ec002a257c28003008c2f8004408fbf000720cfc2c001008025cf011b14801a0801ad700128880040800151032e50806808003fd0db400803a080024b0332ac800208016e5043df8802a061f84006405ab340038080a4ff005a648318,
  0x3ffd2c00306696fc000c1b905400360800d551654508054080008308000a361c7e900c8080224f0084e8837c0800c254c4460803e1c9394005a224810004e0866659000064805401f7cc000a08001fd089b088018056e6800780803d030003a8800c08000830800137038d6100e407240800500508180112080009d9f288c802491b06c005a0802c59009048801e0833a010000cc800c0f605400e0084999f00034480ba08000e50a591080e408004fd024988805a080023901256c8034080144501557c808c03b45c020a0800313010480824445f9780078080e29d000378801208001a506d68c809616fc3800300803143000d68801a080189b09d34c8036080f10700546880460800f4d005ff480609e0e7400f80800191080030104d8e5004608002cf20f79080120801df5005d0c80f00800083080015b06a4dd037e08000e5058d1080243207a80002024664004e0800049096758801e0800bdd0039bc80040840aff00006c804a,
  0x82eff10000dc826a4fa26000240803f65000db88036567b8c005e0735300006080006108ce5c806606b14800540800e57001350808008019ed0013f08010089153d00003080183918600024080283d000eb8801e7d8b540036024c30001208002c508253c8012080010d0800259013d2900020251d400668d0148001c0807211014460801201a6f402160802f4b0016b0802006a37000400801c8d000930825a0386e401bc043694009c0d210400e408097cd0075ac8016082bd9300007880b608342130007b480ba0801ff304f4f8801008abefb0000188012326c7c00bc09b794003c0800a31001b1c8078c85244005e0802e0d099258803008001390812588008029338007008014331bc8e88110080159700206881261498f40052886d28001e0800b2d004e84800c0800827015b348012abcde00030bdcb4000068152ec00366d4718002a,
  0x1f26d8000c1ba0b00048080015144e320801a83f19400168eb60000ba0800101018ffc80020836b810000c8800a30026400781e0474004e05c928007208002d70800713009b7d000c0849081000054807e080685700069080960806727023514800235cec0002e88c8240048080157d008f3480500800185038054809a1000017080006b0bbb01015e593aa4022002175c002c08002651931bc8042148f180006080df7300022c800a0e59680090019e4803a4080030100a960816c080013313a3e88024080059301248080360801025003c9c8038021ee4001e080006145acb8807008003fd35f478804208043ed03b49c80840a5fb4004ac96bc8001e0800de50011848010080020908002cf00a5b5002003fd6c001608013490337e080323719bc00a05977a4001e08023f9045e4080060805ed900029480200cb194003c1e65ec04021bae88011408014b715da50816e,
  0x8055e700fd50803608073c10003e4805a081cce70006f0802a08002b3006c0c804e0801acf00120080662a1b240018091a221000024801402c8c4001c0800d69002244806e08366430002c8812008388803f00801025186d1880100826c330002b880362331cc00505f6a5c002e08061910008a0805010a7800022123a1400782287bc0092021f38002408376010006e080708e9800000866e3b0009a35dc2400600203dc000c0986040006042b28001e2ed8ec000601d190002c080947b000dd881c2080005309535482f408001c103f4b48010080125f00300c80125620c8003c2fd0900048080001d263b80804e0802bf900186c80904bf48c003008000650330548002175ea00028167910014c7b8ca80180174f68027c0803091027e80801e8aedac003a08134bf00165080ba0800c89002b4480180804a8700303c8012,
  0x1fee40020244d5c000a080001f08aa2080360e6454002c0b2c0c002aca05f800640800eb900258081d60737bc00489a7e7c00303904cc001608023a7002fb8806608413c30000e480184c194c00360881887000030807a11ac6400460868deb000210808c19f2b8007c56ea40002a322a1c0036081900007e0ab0cc0152091fd5b0000208040080005303b760801e043d1c00062180e8002408007ed818070801a08034d3002594802249294800180800443716a78802a080004f047784805438517c02ae1a423002ca06c2a4008a246fc800940d45800014080032b045268802a0805245000944804608009eb023448813202297400321fa21000780a0cc00022087672f000084809608012af000bd08056282c8c00702d065401220800c89001b80801e71ef9400521e74a00048,
  0x6be5bc00c416401c006608000830fdd4080302f1720006008000530ae4e080240800d8b007a58804e090b7c0002080432503cc58801e0800e5921841480c64143700502bd5c04004e0806a8d001f50800c0807219007008806c25d8e0000e0197a4002ed71df8000203cd3400ae08001c107bfb8801c08018a7004f50800207ebec00220800aed84a278800e5c543c00240801e3d00a004802a080041b2b6f10810c0ddb6800480800c910017e88008199958004808001fd9fa62880482ee9b801c806fde8003c087229b0000708004345d68000802dfc800280800e71005028804e1bcdec00b602be800016356f7c001a08021dd075e20829a0801aff004a2c8474080026900cf5c8010080065b002364801e0800cb307f5a8801e08015c51481c4800c080035f0b62148042080a2b30015f080240800355006d6880240800dbd00bf40808a0dc734003c,
  0x82478001208003cb827b0c805e08006d3088de884a60804273000674807608003f5080041b010981000687345c002008659c0028080c997001be4802c04fc6c001008001bb735c6c806e080063d003a70804808374e3000100816e080939700e14480e8028e9c0030080133701ae4481040404740006080010f01e5e0801c3800003660678805008070ed000598804e086b6400e81a844c007808016ed00b94c800c0909cc300002480320c43d000540374f8006a080489b00093c826a080030111d4e080440f7fa800120beb1c00181a632c002e080026598fbf8802c08097d900097080780817ba3000520812c0802135029eb884422d42e4000c3292d4002c053434002408008cb00ba1c802e03b7900090298170000e0311cc0034080011ba45d1c802a031ab8001a5ac1940066080cc1d0001b880180be948006008016d3004ee881420801655004aac81b8,
  0x801381106170805008002ab046550805e080094300206480260802f51006e68801c9396300018087b02b0000c08080180000d596840c010080244d0008a0802a0800cf722f77c804408144ad002e0c80847b6a4c001c080dc7b0006b4800608003010094c8807e080000b080018d3866ad000212092800b40a9cd0007602385c005a080f5990000f08228239b2000c80800e71522110803c171958003c437960000602513c00240800251236fe4806008091c90035848004105bf40254080038b03500c80d6082ad0006e080be070065bc8172080079f3df230806001f770002c080094f02add88132080029507fea4804848acf4000a08079cf003330807a8ca644005a4606a8005e2cd83401e20800a9705d4a880280800ed1006978802a08001fd016764804808005db016dac80ae080003b08000a7358ea900a4189d30000c08450cb000128800a0c9c6c00c891971400d00817a1d00045c806e,
  0x8023630efd6080140800557029bb880780809bb7000908806a0808f1500e5748054095c0c700000c808c08042c50007cc8006080a86d00a7a8802a0e06cc0012080c895001c70800c2ef16800944e5bb0001209c00b500000c803c08000290e820cc0d40801bd106735480b2063c7801fa0800133452ad4802e08018710045d88044080033700a1b08034080049306a428822408001398d50008252080351700922480ee080006d213180800e0831f4f0000ec806a97383000620800751bbb914800a05d0d8000209dae400a22f0fb000a80801241007b2080041703e800380385180012156f7400043ac73400c008002a501c3d48030080230b0098f4807a1e125801987e020800280802cb700f6788024a449600096340584002a08000a3310560803c04e138005469e64000060804897000b04808a3c13e0003e0430e403a008002e300f48c81d60800449080ca88034,
  0x8001eb021648801ec592bc00380806f8f009b74801835572c00becbba7000e408028bd043e18806e3ae01c00661a97a000160ac0ec00327c6850009a08001cf02b884803e0a5820005408001af00a0b8800608003730a526c8004542604006e0807fb50001d8801008011a7000e88809008007d3003108815203b17c058e03ad9800360bbc4d10000048064222f3c007a1668e000180804e9b002f50804693cb9400240801d39144f9c805a055de8000c080017f080038b02a091002408004690051a8814008129d90008388064aab80000060d9164001875251400c801fc04001e082746d000308803c01c880000a160f2c001e0800d138491508018080014b00c900806208001b10409ac81180808e15001a7c804e0801a21000b7086c2080010d418abc8016080dd5f00384080140800f4d008b88800408025311046d08008080025918bd80802a0816c990006ec8046,
  0x88ab7100003c8062080106900b2d880a008182ed0001c8801ea95e1c010a0801dd70085a88010080017b019ed880b6393ea40196bc1a2001140810e070004c8830008010fd0061688366020d84015cae8364001201a2b0000e080076114fecc8030062714001213ff90001008265c7000b70800e0800c5f004f3c802a080006103b420801201b614002408004c100958c801c08007cd0097d480740805e390011d4802a080004f08000530871410004049068004408277250001d0807e08055a9006d1c802402771c004c08030bf00df5c822408087dd00148481060800305080082900690101da0652ec00560803f370087a0801c08241730001f880140829ef1000a4080240800a63026a68803a0c3bac00020801273059a80801e02f21c00aea9cb8800ae080055700a02481563d29e001a80806a690003f080de03d284004e08026d50cd9f8806808264910009b88048089ca61000038800627a6b40052,
  0x8001cf009cec80180800529004edc8060081c73300037480a60805e45007698804808001f3019008803034f698006804091800120803445001474801c080a2d700083480020be958001010b798004208002cf013764806008035dd00ec7c803e019af8006c08032a7017ed087aa080da3f0003ec8174091c3ff000034800408248110002f48036080033b08004ff00c061000c08039a7000468806c299fd00062080350900382c80be0800139095b50801208032b300171c8002080021d191f18800c08027ef002650801e080062381d96c80340800f4704f40480420370c80036080b7ef001bcc803cd79cdc000608003a1016ff8806c08001df03e640801e080005908000679051fd002c0800c2f01853c800a08004a908004cd005ec9000c08000b51d9d0080120801093024fb4803e10136000423618d40012080060d0987688004080029512c7b0800608a37a700009c801808012fd00dbb480120805e8500159080780807a57000d20801e07c3bc002a08058bd0063f08012,
  0x81124f00031880060811f2d00048c80263d807000107fbf9000200d4b70005403b25800540808a0001806e8d000100470100060127110001405730800760804b0b0007a480da8132d80040080348b0355c880748a2e6002e21f736c027c09a86400120838105000040805a0e885c00580805b1901c2b4800c0af38c003ec268b802100808e8d007a38810008213f10003d8801402690000640896941000018800c0801d3f02706080200802d710005208042080127d002bc4809c02d97c006acdd9d000900801fe100099080247ed7b800200800ec31ad488803c420e30002808e850100006080620411040004086762d0000248030040dc4004e02122800a20804d65000ad486560861f9d0001d881da084b83f00007c806a0805999000720807e9a20cc00020836a9f000760804c030dc8006801c198002a,
  0x802275005e9480b20800065041ee0807e0361bc005a060870002a01f6bc00020803c1101b758842c0800dfd009b008034080050b00c708801a020d7400887e954c0012100006d51b1f0801a0800095080026b05fbdd001808054550048ec8064081089d00039c8044058e1c0022081743700178880063fb5ec004a0520b8003a0804bcb017ea48048080101f00404480562bfa98001cdc23900066081aee70007bc82100597e40054080059905af548012080006d0614b88018086fb270001c8800808006b9550568803c086bc0009608cee0700001c805a0800d130d1e6080060802627001264802e02b21800380800a1f05d1d88036097118d00001c801001de5c00c82380fc000a080a5a90001688050080125300278880ee080097166c3cc8086080011b020bf0831e29be2c0154080259f0132548018080112d00ed54809e0806e3b000880802a0800ae7001654804c55f0140366085ec150000788030,
  0x436c000360800dab1325248036316b380010080014b0800551027619007808ebfd9000048802408010c903921080120807f3d00888c8006080006b08000c18558a101980800b030420f0808c238fa8001609732c004e024210000c28d89800802844b800ac08024d700432080300814ad90021008132153d5c03a808012cd000d4480620800805002c08801608009d903f7bc807e08051df011ee0800c080132700a788803e080356f019ebc807e020d500030080013901ef1080480805a0100b0e080942ac31800380813b89000e48801008021b306ce588014080c41f000500803c17f22801060510b401b008001a30df2e4809c0922e0700003c801202b140000208008db11bd2c800c08004b107fd54805a080017f3970f080128dbef40078080063d06ff04800c01c51c00600804d6b003664821c080463d01f2ec80180b8c4c000c0815719000ae4806a080193100bc7080b4080102522a8088084131ac0003e,
  0x9b4e1000c212595c014e081eaf700093080480804bad00fcc0805008000ad078f2080786c1390004c080028113dd78801e080007108000ef071ebd00540809b8d0012b4800e0802d3b0006c880a608010a5003c54801431a29c001008451c000e0805f95000418800a08003f1018a5c803c52f014000608002a101d5b0805a04752c00de0812ac7000660801a080fe0900040c809004e824004e08032e901f130834808009eb0c292084a42a7d6800183450e8007e02cfbc00169ea0c0000208142e1002f84803a282558001808000ad02caa880060805b97001dc4803c083e66500029480120800061080009d0cb5b10018080148d364a4080120800f4d0a7a6c80200c3bb4004210000831999188070080049d0065b8802c080179b1f6ae080b20819b6b000894801208021130c5508808009dee80016100000bcdb234803c11781c00660470e8005a416f94002a6edba0004e1c70040062,
  0x5de3800ae08038b700e804801e1381f000460800c310e1d8c802a08451fd0000908018080dcbd007c2080480800f31044d90803e15f49c000a0ecdc00038047e100040080001d080003b9a97d100e6320ccc0070080004f08001679632f5015c6ece8c000836a6dc005808010c1008db4807e05ff7000380b7ac0002a0c4b14041808003770a6a048048ca47cc014a08e82d10000188134080061f03b6f0801c7d12880006057ce40042096ac8004420d92000041c9098001e080064700404480320800cfb017ca88024081e27d00047080d80b2e40002e080010d0e9afc801447eb2c00120809b630019a880a209f419d00001480ea0d1200006008004430805c0804e080321500338c81ea03ecd0003e0367f400520800191045b10807808000df013440842e5d6b54005a0800c07036c10804208a38bf000034804613aca0003c0a2c78009c,
  0x80329903bee4808a1656e000d201c09400baa8f838033002de180040256758000e3c640c004c0bbc440024072d2c00725815c80066080552b03168c809808176890020a4801008012af2b3fd480240805003015b7c8042080059f013ce081a602917c003a75756000de081133b0006b4803c89ef140038080187d00176c801608013d50bbad0802a08001a30800281012835002618f2900112a6dafc00742a7dbc00164235e8003e084afc0022080251302dd3880061d82b4007e080005360e1908050080146b03dbd0807c51dc98004e20f994011401a4fc000601c8a80008080001f1eea28801c080004730b4c0800202d91400782c759c00dcb33fac019a03eaa0011e0daf4c01d608078850012b88276080842300e7d4800408006791171748042b6f700002008241570008c0806c08002ab9efaf880f0,
  0x801733001794801408cf07d000044801e08010bb01ce40800c080136d02d4d881c608005cb08008e1002b750170080add100136c81780800ae52037b4800c04c11c0032066490005408000df241348806c03b270001c080040f0b5248801802a7980008bcb048003401f29000600b8bf000a808003b900ebe080140aa7081000008802e06bd9c009e9955a0009608000fb627b4481980800047114ff4800a080067900f870803008001070924908002d2904c00460800b8901e3c080b4080477100232881342552500136d8cccc00246a0ac400600804bbb0005dc81a608587cb0000708088080015107b7208056080f0c500011c810804779401a8080026905424c803e09f117100000880360802831005084808ea55af0003c08005f30064c880a2080624b00027c800618ebf800680800755008758804e20000056da1acc0222ee288001ec83f1c001e4427a00050083ae6d0004008186,
  0x8009e326e5ec801e1e4af0006c08195a30000b88012080092b001c0c803008025d9000944802808c7fe5000024805a074c100054019d880020210e48010e080023b0cb074803008035bd00994c806a080016701be58800eac6c9c001c02b9bc005008033f10033a4801808000a708002ef031865001e1b494800940800067080011903795100aa02c8240150339c2c03e40cea3400a604d5080018085f91b000048801e080ffa700093c8014061f7c0022561690000e080038bb20c84802aa8a2400022080151700149481f4043cb400400808ee7001224814c0804e8b022afc80c60869cf70000b0802808003a900a260801204b0b40018596d540044080184d010ba4800a088253d00003080200800551004f30800405b0f800360801d7b0008f4802a258f4800120810dcb000fcc82d20829e270000e081489d971001a402515800bc08007bb00c67080220800a1354f1748054,
  0x5160fc000e064b5000601fde30001c14ffb800060800d0f00678c804208011d701087880140807277002ea0804008000b51c15e08014055498006a08000a72b27a4804208029ab00cc6080140808fb3002198808e08a51f10000cc81be964b200460148e60025a028a1400123049e80042047df40042080009508006550259410048080044faa22708010090af9b000030802408000c501a028800608067ab0033cc800c080121f00414c801223fa00004e0846f8d00015c802a08006f700843080b4116e080078241698003e34c5dc002e08099490031e0801e019d64001a08008ad01f330803c08002bd0abf08800a080005319166480144a12840006080006508000ad11f991001e0806193000604801208060df005590810608017c903609c80b469cc9c0282021df800c608005d500e31c802c0207dc003c62797c00303d3e44008205cd1802820365940014,
  0x846ae7000398801e08008e100646482d40f5e8c004a73f0100034502c3800d4080035508206080422b355c00409b912400121362a80014154a50001230274c0028080014b04c5fc80ae47a8400026083997300006480120b01b000103cb1f001460802e3300139c803c0801a03012f5c801c63378c000e080b8f700045880060487e40036080f69b0008e0808e0800551418fbc8030095570d00000c807a10ee5004b00800be90043f0800a3a24d400360802b4b0030308072291f0c00060801f7b001da08036315c8400143e1d8400125813f803000801e25154fe8800c08025190baa9080160800c77013854801e0800443016db8801a0478f40034080037305a7bc8026019700001008005f303d3e08024bcd978005a080003d0c90cc807813fac4000c3fa68c00120802ff500106880c87279780028d7a8e80036,
  0x800577006dc0804e09b0d400280800d3f054c8480080800a57bd89a480041a328c006e0800f07002420809c080686b008ae8801e05e3e402a089e77400f6089d40008e3c1f2c00726e8440001e16827c0182080008308000e5063b0100180197900028080e37500018081b208093c700376c80880800fa3005f7c808a0344e8003810f7c8006a080e07b0001ec80060801079012e58808a03090c009613ccf8002001b5f800221b186c0036080a34900e508806608007bb03000c80180800b996c4464801e0800c2f02f7c0802c0812f4f00242880060cef0c0010080011b013a4c801e0801afb02aa8080841142b8029a0816843000ad48002065a40001601b93c00920801c2b067e70824a08002930180e480260802807016e10802a0869f3d00002c801e199180002208016cf010d94800c09233f700003c801e0800cbb04594880da0840b110000a4803c36373c002a,
  0x80694300049080942ef3980024a013a0007a0385f40054080d369000af480be7ce25804041600c000640396d8006c13d760003c01d628008008027d10062c880be080045d21539481aa08016db001788801a10f8c400720801fe70050c08054b8bef80028080023301d2c8802a08019c7002cc480b67703c80016080143b16e684800e08000f108001a30b0ec1004608008e10233dc803808064a30002ec800608007570d01d8801808007613e1008809c4703b0009a08018eb0ce2448096097c50078608000c1080026b023e75000c024dbc0044078c44002a08032ad03a850802a4c9afc003a60df6800300800151485f58800e04b23c00240802db3029c5c804e08085e100146880480806a8d0121d8802a11278400060800a390016488024160370000a0bf2a4007808225b90002ac8006021480004e08011a70060fc800208149ef000fa0808410c558000c,
  0x5571c005c0800fa3001894801c129fe4001408d0a77000014802a0819b3d000b5080b294ce2400126ac75800180802605005f88803e08354a700016480640b8f5c003008001f700746480e608063c500f5f881a408010fd00680081b4044208004a0dc95401aa2b3b10026808088a5000660802436eef800080801e13044d8880463d2eac0002024d880012080782b00e76480404690a40008056554002a080047f024d3080ac1857a800e4081d7f7000150803008000970800251186871006c035ad801c20582fc00504a7cc4008e9358c8010408004c7101ad0806408051c10007f880320801ec50144ec8016080489b00dd2881380f1db801d60800581004124804c0807e2b00099c80b60b69a8004c08007cd04134081a602641c00660800b0325c138809602dc8c009c5cb67c0022084b1e7000180803008000c11e9f6080080802a0100c6b08060,
  0x12eb3800a8083e77d0000d880260588f4005e2c6df0001e9f30b4006e5676f8003c080166d024f80800a080015d6b814c8042059178000c080022d07377080301c665000c608166e100018c801e0ea13800980800c9101722880c60807a9f001c1c84621f871800ee077acc000c08012d102880c80620803aa90005b0805a0800b5d0166548006080264b00a2108028080ca9f000de08030080022301b0008012caaf1c009812428c00840811f05001424825c867d440002080058108f138802208118bb00015c80425f9a60005427c7f8001e296e740024167934015660e148000808001b7015298802a080c46f00361c8012080024102c2408082080069d003f8480e013787c032a080142f365708819e1a560c00d6243fc0001208005cf315b6480200804eb3001f84801c0d5444007a0800851005890810008002f50e87d0801402eeb80016,
  0xb5518000c60800fd919df94801e08009350ce44883bc0662c0037e14018c005e22d0b8000c0812dd500033080260e8a74003c08006a12f819c8030081780d0004c4800a0806421000438801407de10003a08000ef011ab480b0967aa40204080b9a70008fc801e32534800120800a7f0017b48046089d18002408fd000024082ba4500007880082c7868002e058bfc00060801d7b13d94080188219100006080060d1560e4803c0800679075864800c1033d4000c082848700006c801e208920001e08d26f50000848032082265b000080801208141af00349c80580800a850916a4805c08055ed001ad480d2380a5002b0080005904899080e405bde8023008176d50003388336076e9400ea024f28000a0977821000024802408031a9039864802c080235900136c80280802a73005c3480540801a3f0066b48002080944b0002a8804808001c10ec858804c96ae300024,
  0x80422f000718801c080002f04d16080088557f00012081d25d000ac4804008001af052f8c803208012710054b8800a3b670c004e08003710118c88050053408003c080006b03d180803c0800c830070a880540ce020001808002ef0ff3b080400800b8d00201080085b45a0005a2aeb6c000c083727f0005d4800c080080f001cc480d20716f8000a08002a501e39c805456676c0068051d94000c0800ab504ddac80360800199ab122880be21648c0138080303b06dfec80e01b7f940040080077324abb480feafd0e0008403534802521a024c018049b73401f20800dbd0f1f90807006a9b00060285c90006601dcf4003e0805777000358801203297400160802519004758801ea85664002a9ef5f8002c080013335b390809a0802f51005844805a08004e108872880240800d21259200802c01cbb8001e627acc003035d61c0046,
  0x800f0d134a00800604f4f4001e080172719a5688018099468001208415c002a081f69d0000908024080280d0008b88024020e8000540812e1b000c48804a026e4c01560b3115d00000880100803703078f78805408991490000308018080103d002220801866f8700030abda100080032b700006080049301fe7c802e0a7238001208000e903f4d4800631c188004a0800dab0071a480345ea22c005c08026ad00308c8016a493580036080060701242c800608001b70a22a08018083d93f0000908006595b6c001e2ea6b800060801ca50eac5480080804a8f00d9f480be08002b308673080d808015cd000ae0802408019b1002aa8802608a68c003c03be040004182574008408010f1019194800608009430018d88002093cbc002408027b9003be480520803a7900ff788120032e98019e025f7404c20801f010325c8813808005150173288002084e27100031c801e,
  0x19bfcc007a080dde7000ad0801ec4f4e400580802975002ea480360805b250006d8804e286ecc004805edf40006727a40000c01fd2800b00a84b8000a0800137116c7c808c0800329006ba480240803e4100a18c803a04e1e000561c496c0424080220900140480c208b028b0000888250339828001228c80c0074080743900025c80fc0800175010d248040080006d0707f480383f36bc01ae080022d019a28800c080092500bbe0800c08001af19003880120493bc001ec44148006e0803217001da4800c5870440036959768000408169ff000a8080665a1bb40054024114000208007edd8812880280806cf50028c8804838737800620800bdd02d6f4804e080266f00933880048e2540004e09ebec023001d11401260b7d7803d2080576d00ae2c80ba0805179021da0801e080013371c5848088080044f01fecc802c89b48c005e,
  0x80009503a0a0806a0392640032050f480106a2501c0018d6b2dc00ae0802d0709b3d0803c08001eb1217e8800e080003d08000fb04ed0d0256b52cf002fc0416c8001c084456f000120804e02547c000886a54400480832f3b00008c82d008005f3a34abc810e045e98005a799eec004e7dfdb80084080004f072830800408000b38f30e8801408047710008e08004096a98003608fc7c000608000c708001610287a1007e0d19040006628338001e086a9930001a480625d032800a608051f7035724804e080029314a510801205231400ea06b0b8000e080010f080014b0499850492080074f027a2881cc04b120001e063b0400a40804bf70243ac808e080016f095280805401b4c8003608004ff007644800808001dfb88544800a0800199015888803e050254002e052830004a0808a350058b4807608011d71144508026c4f4840064028e6c000c,
  0x800049080013d03f675036a4cec4800448a1d20000c08006fd015a2880186988a8002a84cf74001c08096d1000324807eda64300024081ee35000618806879c0b8001c08038e3013f80801e080007f2b211480420808951013140801808009d91da9f0803e080084100679c80063ff818006c1ada70002808001c103c060809c0802327040848851204690c0012080007f08000e503aca1007008113e3000a808096080e0d50001448050080a27d0028c4804c042ccc00200aebb4018602e9f0001e080085111957c801603ade80110082a33100090880c6080227500ca84811404db7c00540869ec0066d61c60001008023511158008012db4e0c002a0802011000708800ea5a984000402d57c002a0800f291853d080c6080417700893480a20800043043bc080200802ce30b0c00802a0801d71002f5c805e0804d51006210801808015f703f6c0800608025ab0067bc802a08001a300f5a08020,
  0x80033b0105fc800c08010b1003ad4802a083778700036080206bb1e0000408006cd455568805408019cf012330805c068be80072080421f01accc80665c5fa800a83e6d08016e0800905011674804008013ed00609c817408021e90d596c84fa329980000409efb8002408009f50029d08030499dd00002080003d05258c801c7b66fc0008080093554a81c800a025710001e08561f100003c803e080305b096cb881d40825ca3000410802208004a30d0dac80380cfae4007209249801ea0801a690034ec8024080049dd34e748002080cff7000268803c066aa00046228c54000809446c0004080035b007e9c803c399f6c001203ea6000480eacf0006255496c00060265400042086b081000134804202c948000a0810523000564824808063d9000c3483dc080089f31575c8026032c3000129d13240004020f4c003c019bb400f8,
  0x80032904908080260217dc005a08004456f748080ae274b44006a080089f06ced0802008006230be330841a0830e510005848576089ad0005a04946c0018085354900004c809a0803ebd001cf8802a04c464007a0801a2f06edb0804c01b138000e1e16cc001008005e76210cc802a01b198003ca36fb00002080079d2e8fac802808004bd004cec802a025428004208043e1000bf4803e06d2880046080160f00615c8062155e7800220803167003054800687f6180020055e68001008000f11648f88002024874003a084c57d000090813a08002f90239b48010042eac006608005519ae570801e7693140098080fa0700031c801c5fb3ec01bc0808bf7006804824008000e5080010f0b48ad019a08025cf005960815c087908006444c76000fc08058c70214f880b4b82cc0003e080033508004cd00ac35001ec2b44800e208b546b0000548038080430f000d3c8004,
  0xf7f380050078c88002206731400fc080013700f6cc821205a8980492059b64001c0800d8d025854800e199e80003008009a303e4e0801608001bb08006f10091ed001202e59000967a8b5400e0376fc400040801597001944804a0800071142a78802a391d840022082207b00009080660818c9d001f2c802c170744001e08029ab000c70807c0ed2b8002c95780000340d384800600802c23003318802a0802c350144e4800208022a30c8980800a09540f300000c803c080244d08c7fc81a408010793af95c814036b11c01480418a4026408201fd0002f4800e0bbac8034c01d3a0000608004250483848050467c8c005208000df0a2f30801e08019fd01db1480500803ae1008e6c80122d7570005a0801d230053248064118c5c002a080002f113a00802606388400240804f3f002fb4801c02dd74000801d07400221295a00030,
  0x344b5c00320800191013988803a15fc3c0002080658f0025a08010b83800001e080480b01b9cc8036080006107fb18817008047fb002138804c0800443057960800c080007108a9a8803ca28cd0002c0802cef0033f8804008d073b000018806608009eb22bdd4801e08410ef0000f081343c45c8002e08001c94c93a4801808004cf0989dc801e08000f1083dc08006080271700c6e4801208001a3008730804208131e30000e4801e080020913b990808c0800d69254318839c080b947009d00816e08229670000c4837c08004d500a104800e01a0b0001c085fba50001c8802406345000380e0720001e08802d90000ac808806714c002a080004f0dc38080240e96280024080299b026370801e10794c000e12a5380022031104002015491c00a608005ad01dbc8801801a80800da08258d90003c4808e0335580044080220f0041c080c42c854800240800655002af0802c0842f9d0000388010,
  0x9edd400240a843c000a3b308800747983a0003c080206505a54880fa06f0fc00c228f250015408141d30001f881bc08034bb02d9f080200841897000070806c08000df037d68801007bdc8005c08c27890000a080280d1d30042222d0d4007208005c962da88800673cf0c00660811f2d000cd0804e0801a6b00cf8c8034c8e4ac009806488c0070781efc001e080e6cb0005408012020e74000208000c701b6b880a80298a8004610038c00e608105e9001010808e0e6bbc02a6080496d00a00880740ecaa0000a8fa3e40006083aaf300018080320800805054a1c800a082b6db0009a8802608d94c00a2080b213006398805e0809d97001bb4800e0800283024760800a02b65c003e020110001e9689fc0522147af0017411aff8001e082a16f0006048046130560002001e52000100800bc3006a808042,
  0x89c30c003a08006552b3878803e9c27c400287349940092031628005e080062b047cf4803c0c2afc006c08013270e3a548230083d0eb0001ac80c408018431aaf248480067ee4008a01ba500020080055701699080b40b1328006c080048b01c6f0804c08012cd0014b88068081b0590004788006477ab40010070f4400300300b4003c041d9c001873bb4c0080084776d00017c8030861554004c04d8bc005044b0f40090867634004c080fadf00051c8026082143700045880601caca803100800a670068b88150bad54802ee08ebd4100002480360812c49002130810e0803c8500bf648156b2c27800140801efd11c200801e04f084002208001676271808020087753700014080a81d9cb00028080036d00d4a0802c080236b0055b8801c2fffd0000e6f86cc003c3243d4001807b43c0036025060001e,
  0x12abc00014088c855000098807e28468c000a08006a1087708808c65a13000c608001af084b148072080077300c100838e080121d01c56c823c071bac00c408007c90111fc80c80a21d23000014800c11b5c400280800a13b4d4dc801406eb840028147cb4002a08004d501b7e0805a1a1bc40072080008b0337f880ae1e9624006c0800e8f00e754805401e894002c084b2a10002a4800c4d605c00540451ac000a023b80002c08046a9000358802834ea080038082a18500069880d8124468008a0af8a4036a025dd00008080000d2d7e40844a3fcdc4005403cc8c00240974a0700001c8036081a7f1000670801623eaac009e080127915fe488034080c72d001b0080a4080866300e108803408004c102de108012080ce1500018c80021868480016487d7c0006080152b0ffc90800c080187f11f5f880720807825005034808a3b87a00002,
  0x8005f300ea9c802a0808f650002a0800605d30c003e0800eef06dad8811808000499c2d18800cb33370005a08006830c012c80320e5d38003a0809a4b00c774800e0897c80004965ee0001a0802b33008ef48054080142f003a4c8004021d8c005a0d4ad8006c080033b01f1d080780801c55001a4080f83ef3b0015a270d5c000ea1e60000400801d53025680802a4742c4005004358c002208000e30800119032239006e080136903ca7c817e0800b5109f1508626081cf5d00007c802409143ad00001480160831b79000390800208000250800047a73865000a01c3980006084f0eb00012c806c021b340020081ffc100010480180569fc000408002a5011fdc802a081c8fd0008e880aa0f73b400ca08000e308000f15e9b010138080018d080063d01443100060800b99001d4c808415513c000208c2a590000388006080003b080008b81c4dd003095456c004801fd24003487cb7c001208001190213908018,
  0x8369910000a8800c080723b0005a0802003cb60001278a12c00040f0684003004341c006c080654b000b04801e02f940000c085f5130000d88060a2c8280014c1c7c0000c080089f13d878801c02d5d00042080080f1bd4f4802c074a1400480804be500143c800c080715f01694c801608003a900954080620820b91000434804ca288ec00b60809c23002008839a0802d1d014cac81c434d61400dc241fec0090080046301b02480960801e490101288068080013d021d88800a08024dd00726c801206b490009832a080004822b3b0001e1c89c4001808023b1005d4c80106c76d4002c029c44005e08001c9080025700ce110048080378d013a40804a080345500b764805e08019fd002910801a04a1bc0004080103d02c8ec80320801b55002b10805816eea0008c080431f0011f8845608069e3002ddc8174b8e76c011a08b786f00004080582ad170004e,
  0xcf78680574943e6000740804ffd0008d8801e081805500023c805e08001157e6900813808000f125b1b0801e080010d08005ad01638d00861871c8001c0805a29007770803ea8d1cc0030080013d08001750219c500945c3604005c21de7c00424a87f0002a15539c001e0751c0016c0bb938004e080041b0f7d04803c0471240050080011b0800493023ffd002ea1b308011008008e9003688829402f5300324080563300083880ea0801f0f00bbfc8028080d0ab002a84802a184110003e090fd3900002c801e0808293003f888010056e9800381e7088001c08011e7001e308006028e84000c08001073e4504802608000c5439c608064363fd8002c08134350002c0808e0809e3300534c801208040b1000c00803c080b0b100073880300801d21007c3880264bf4b4000a0805da9000288806665769c0138083f63b0001d4832643ce40024050204003841428580040,
  0x367800042bedbbc000e92f06000901849c0000a01a3640066080161b2d8ee0804a072944000c1d76bc001c1339440020080019108004d501000500220801cc9000af880aebb6b540024082746f0008648030080269b01c74c801a19084000521ac4e400121a4768000c080023b00e6a08018080102b003510802cdc23e80052080075107f04481e0080092fd566b4808a07842001dc08004090066288154080966500120082f6189fec004603ba480026099bec003a08001b72548f8802c0c4550002408000e30c3e7880540693800010080006d02b5608098082df25000af0800a0806b3900074480801137c40006080f0a3000dd0801c19d208002a083a27f00036c80067583e8006c02c820001a3caafc00600802c930593bc802a3e43c800d01f1508009808011a1055ef8805808003b909067880a2087a0b900002480e6,
  0x801279006d38800801f448000a2d72840078080207d01202480501b1db401680801a23222ed482d0080023900891480ac0238d400ae0626a0000601a7fc001408048a102d4248064080e66f001eb4801408005cf045b3c804643e450007208002f90328bc80e404a8d4001208008dd0547e0c0aa15ded4001e2f2150006408001eb0b8f3881e2080038f0518cc802e0800af106cd98801e05cd54000233bb4800940800071080016108784100020bfe3c006c40ab24002208340ed0008a0800808058df000370803c04ec28001c100000b79a76080ba1af7cc004208104ad0001688020081ddd3000088800a0804919043584804e0800acf08cc5880a412509000d2cdea6c01aa080016100b158807ca9e6c000062d279c000c082550b0002f480a808001991741d4806e08801c7000050851c080521b00e278801e080076d02f0248004082678300057c805abc40c00060,
  0x1f29c002c08009d900cb5480360814a4f000338801208001f3030f5c802a09d9f0000a0814e87002484800c0800595a468bc801808051350002dc807a080017f080058f01310100a808331db0001f081ce8efbac01bc080699702140c806acfc49800120e7b04000e04f118010e1ce2bc01d403505c000a3d6350002a46b864004202f1180014404b9000520801cf3009e34803202e0b80016080050b01218c809c08022db0006fc80b4080883d007f5c801a0822acf0006e8804008011d13b41988090081f4bd00088880200808bd9000b48828003de48004414fcc0003c105038001003f7080068020228000a070f8c00d2080b413001e608006080035f06467480b0080385f020c14812c08a18401c242356800a0082e273000378805008006f1002438800a30d74c007442d4d4000a0994f8004e02271c00200e4584000a,
  0xc5aca30000048024122f3c00a2080018503bde0801c027df8007808003b3221b6880c8082e95b0004d884781e9708017c0804ccd00c700808208002230bb1c4800808822b900001c803adb2fb8002c8c18e000760802f4d001ee4800608014b7009dc8802a080dff1000b04800c0800cf721cf9c806ea32e2000f00801297019d00812c23b6b8002e086ed3d0000e4805608008bf5c4520802808001850a6a108050068cb00058080009705d600801201dd6c00020b6fd8007e3badf4001608057d1001d10802a03f954002a14a4680072324e7c000c080042d0119f4807a0805381000a88802e08001df0257dc80840801bbf003c3c81160804cfd00c9e8802e081112b004cd48210512b2c02420803901042568838850911800320f875c00360a4bf15000008802408004930292608030080024b01fd00808e10e7d4002408007ed00c684801e0349e0000208098a70029b480e8,
  0x3360c00320967c0000a94aa3c0056080531d00058080042561280018081040900526880500e2f88000c167bd0000a080028103d23c80125d80880002080457f00266c802208e0b3900003080360800dfd00156c80080a22fc10000148030082afa90000a4800a08004a3003ea0801e080013905a41480d88446a40212080c9d9003a9080c608010c109280c810601a7d800089e13b8002a0803029004684800a080013d0d7100807e267a8c003208204bf00046080f008008f9cd3340800408001b100be98800e0803e23000b24800a0227880086080fdeb000a24801008035d504e30c8098058444046e08004450058308058059be000260800e7100c0bc810c084918100011480c27458680084243e900046080f5b700027c8026039f9800162eb384001a082097b0001b8801c08003292a7a408024080023b01e138804eb276dc000608049d3001c50804822f740004a,
  0x26ed8800b008457cf000368801e0877def00016c806c022fb4003c08026dd00190c802a08003d1a5c38880723665e4005e0801cf90088c8803c0800277037680801a080fd5100119c802a08001992544c8800a0800517035f34802a23e2f002ea1fc61c023a0249b803ea0800841005974804e77f55800220818c650002c4802a080038b08d9c0800e40940c0016022e48000c0803af3056ee0803e1a456c002e080149f0c7b788014080026b08004c700d2a10004548958007e08822c70000b4808608688810000d0800a578f7c0012d03c68003e0803659024134801e831be000c402cbc8002a25ecb40042080030109798080560861b9500004c800a0805989007ec080ae0800a1f002bbc802a08001c9010ef0803e08058bd0019f48034080676f017ff4823a02887800a8080048b0052c884e83bd47800480800fa7002878801e0801b550060f48066133100002804b9f00006,
  0x805cc3001ad0802c0b61f8003427957000540810525000468800e08d04db00004c801e04ee900028080005905ee00800e108d0c002401e61c0018029adc0070080071f003f54808a0804b0701b8888014080184d013bd0808808002a508acc0803608000e30800223064e850024080006107da8480980801df500a76c813008072cb000a2c8416a8b0b000220800ae7a4343c80620801c091a4bd8800a0803ebd04bcfc809e080046307b598819008037070005288174026c70006c080080535cb68803008001bb0dd238801404fcd0001e0801169001b0480540804e9500104c801e04ebf0001008006df00ec7080240bb638000e081ea4500013c804008037df023f94809208016af131458802408011ef01898080b40801565006278801e181bc400541b773c00285cef4403d408018df000cac81ae080031d696ba08228c37e9000a4064378001c09c03000480ec2800044028fe80010,
  0x8008db5fe4ac806208001cf20a130822208038ff012dc48186080e17f000d40800608002ab45e23c803408003f502264480b408127850003cc803008003cb053ebc801e0800139017ef88062080624b0086cc80a003c57c00200c9fa400660806c2b000478804c08003fb497a60832a0800d010682bc83020801607256cb8800407674000480812227000570801a080ba2b001784800a082a5ed00061880a408086d7000760807c07d65800cc025e30001a04c1cc0022080033507e0d8810e22904400a2148a88006e0faa8400060806415003430800c2c1fe8008a08472b500008c8066132ff800b40239f000a8149ce00016081ef0d00045c80020815ba50005308046083dfcd0001d480083e5e1c0046080037700c6a8804e08001c900ea9c8188080575f0062548508dbd9a4002a2078b800de1beebc000e080052f098060804008001cd016fe0805a0a78bc01640827eef0003a4806a,
  0x31bf4800540250200084054fd8003608131e7000fe4801e623490019a05d7c4020e01a9a0028808007b504d5b080e009c0d0029e0800bf504a364803e0834f8002808003cb1047488012080265300339c80080800ffd004c04800c080b4c70090bc800c080298f005aa4802e1dedb8003c08001bb041af080020d8fc40052057e280026098a04002e080078b01878080600810111000cc08054080694701d4d880aa07ff84007008003055d09e4813a10000a7230450807e0f56cc00c0083c01d00068c80160800053080032906250900800804613018328839008264d70002c88126081bfd10000f4800c082c7f5000ab480520800017080026b26862100842f1dc80024081197500483080540800f0d122ad8811c403bb0001614330400a2040e00005a0804faf0379d480060a8240009208d8d2d00003480220f63a8007a08008a5a4ca04814e08008f5301578804e08008150234fc806c,
  0x8006bb007860805003a00000420800c5b04499c803608601f90000708310993ab000c8080037708005d10066a101ce08000a3041c9c800608009d90a98f88066083c373000134802e080084100dd10803ebbcd440064080042510287c803c1278fc00181eedcc00aa08d110001c08000ad015b28802608d874004608016af2358c0806c08251270007688098080250100278880ee081b6c70001bc800c080163900210c800c08010af000d74801a0b1b30d000008806a08030d7000bac81be0d284806480800115037b9880180803dc10035188028080074b28699880300806a870007f8804e0b2adc008408004ff006cfc804e033dc8003204f5ac004803820c003c0802f4b0006f480040b82e400121d7f60001a068444000413eec4001a9f27d000160801fb500524480da08052eb0004708006086f1400220808803009cc08018080ac15000150803008002a51cad9080440801387001c588010,
  0x800971122a148018019de400180bc03c004c08034190036548006080023308002e700fbb90036088adc000e0800089080011b1908e100960833edd0000948004080551b0009cc80080806b95000bcc80160800d8500d410805a0800cfb0039cc802604c310000c1bb55800780874053000068801c08001df033db082522b685400801d2e2c0142085a5ef0000d880e4056880000809b05000de0804bbf03fd9c81900800f9502568c820a06708000c8080074b00cbf080060818ca10000dc8012037ac0003668e3b40024081715f000274800a08000ef080010f02d649000c0800df300f9608002080044900c3c480fa080016f3a7328801e0800dab002d24804209149bb0000188282080043f003e1c80b6156db80166080e0270035ac80620830f7d0003888016080008308ae9480440800923018d34808208023e3000bd080140b598800280807a5f016e488024080134324d6b08056b105e40012080042502dce0808e0c6da40012,
  0x1222440020178a5c008208001af0428a0801a510f14004608022e1133920806e0827d6d000764802a0800251031010803601d89c000a08002ef4ec2708042080058136c2ac8032080e6e300011880346612600056031964002886235c0020133094002206d2600030080091d0108c080bc08016691972d8802a080055122681c808a0800b9b5e56a080040800af100553883da0800d55026f8480841166cc0492035af8007613a664002c020a04000405a5940086080099b25bfe0802a082c293000304801e080009d0301f08004100037304dd18800609fff0d00000c80380806a75010964801202f33800340f9d80004408008dd00eab8800c080e25b0006e080720805815005df4802808000891d172c8024080011908001b71c2f3d004e0851c310000a8807e080037101f85481e6071700046858ca70027c0804c8d0002e88054080003d04ec30805616933c001c0b0fac0080,
  0x4ca4c0006080191b000eb8804808000ef031038800c1e657000660827a2700006c8024080446502b05c80180818553000dbc8140211a3c001c080005303c984801a9b0de00048031ab0001608008e900294c8074080179b002edc807003e1840026304e500384ce513803ae0802d61089bac80040801bd903f03c80a8080fcb50004a48024172344000ca7529c0012080013d0f54f0807e0809725005a5480060aefd80014028960005e0b3ea40014046f4c00040804d05018fb48078080015b01641c805a2372700110045010000c01b7e8000c034700003692838400e23a5ab0006e08016ed10424c803a077b80006e5926b40006020fc8002a485e0400161176a800029f3c5c00361bad68001608910c001e08016c30030c082fa0ef94c04f2080a30900a968801e08000950201248084,
  0x33b60005a080ab890001ac806a01f6f800320803653000cbc807808005d102ca74814edbcc1803440ac4e0005a08058c1004ccc8004319a94006010f6bc000e021668003c08003b3006250807206ade4007097395c0008080353b008164801e0801bd106b980806003cec000180802db3006830800414c98800b608070ff000e5480ee08014e30135c0801e2fe7c400980800115099ecc800a02d6c0004208011391f1f94806848571c002e080095f2a3e108086610eec00ba08080c90002308198080051b00482081060800a810087b48036219228004a3520e4000408010210085a4804e021b10005c0800bf501a3088058080004708001b70bdd09005c08001c10ffad0800604de6400a20d00c000d006d860026616532c0142afd6d0019a08002ef01f1d48006081650000408000df08001f301e649004a27832c00723b7fd00046,
  0x2877380058084584d0001f880060800097035bd48008090841300001c805208007db008b68800808208e70000f8802408021e50012d0804608358a50005948006372a6800080800107025e98804208036e303286c80160801b250156a8800c080154309090080fc08011450d2d08806002fc8802ac086da1b000030817a0292ec00de08002b3006b408050357e20004611ef8c004a01d7800082087cbc7000054802c0816637000584806a216630005c0d9e68014e08015651ffee480da08049630020788016080125f30222c8014211a6c001e08328d50006f880cc081199b0020e08066080152b0146a480760887d99000048804808032e900c918805008003970553e880180800a3d1db7d8805833a5780026110774006c0804679010ec4805211ab70008a03d9ec046e0801aad0f8b2080f008079b1018840800c080024b2c2218801857f7c8002c01cd20007e08016d900437c80060800301d0af78803c,
  0x2fa580082080135702079c80720220200024080860900fca8803608b49400a811b224001408079f70010ac80b2080001f080005307aa31005a31421400a80800c3100219c810a080314b06cf08813c0800935003480840e0819b3d00060c80500b48e4001608b7ebd000078800808014990104f880963cca6400780fa55c00360801feb07ea00809c081f5b5000b0880427d0a74001802ee1c0048343334003a396ab00092123d3c006008054b300fe9c803a082d2800180db138002028c2e80004534240008c08003b973889880160800065080067902916d005c02c92c003c05c84c0078709b7c00b26cbcb800840e6f7000a808020b90299a080683869f001f0080038b41a4b081020c0024008c0801997001a44817e08006492c7f188032080159b04720c82e817e04c006a080006508002f9033091004a080383500151c803c080038b004a548006,
  0x80489b024a808024080d195001548809c08000650762008096080033b0d839c8090047c1c000e38d7e80054089ed5f000070803008001f700e29080fa080004f02dc6c8096b30f10002c0803f0d00068880040801b7f1e2c7080060815035000354801e8b64e8003008007370736f881ca0807e2f0076fc80dc02925c004e033780003c7e91c8000635de340008081af6500010c80480802afb01fc9480ae12be00002a0858aa50000648300af9abc040803e6d4000c5bdc6c000a0920b8100003080960c3f24001208011e7007da0800e01ee5c00b2080657d0004208042923f0400ec11e8dc004e0a3a371000008803a0202ec002a08001df11c22080060801cf3010854801e37afb800480800ce5032e388026080a57700022c80640cc9b4000e01e178001e082121500091c803411ff04001e083398b0000a8801808005991c96f8801e0800b6f01f1dc8002,
  0x6316d8001008035ef00094880140832987000290801008002cf07e63080300800251039630802c26d628002e0822d4100027c80020800133011828801e05dc14001c08007550045e4802c4c5b8c00280a733400844b8d2400ec1d059c00782999ec00040bf73c036c08002f505d53483785fca9c000e0890725000020800a08002e36450e4801e080033d024ab0801208015671030ec8008081d8cf0000bc80a208322f10001b88078080006d31995880c0080d187000308802a0338e400300800e2127a2dc803c0805a3b003784804209141800289c46f80072080103900372c804814fcf401b214f750000a08004eb0094a4806e047560003608205b100142481aa081e04d0002208016515f7c002a06c4e0001208002950428c4802c02089c0024265afc001c1865ac001e15ff78022a12a2f401f2cc29f00034082204b0003788024,
  0xb1aa0000a04e6cc00609b4c9c00f208022210140c8801623aedc000c76e99c00080804ffd00070c80600e38940048080107b0a4f74801c08007130063fc801e080a0db000570808410c2780012080aec500096c81e0080022dba5c1c816808007d30030b4821801d4a401e6080298f00084880907b5558000408001bb73f530802a080115f002ae48018080c6410010ec80ec098bb69000014802808003470383c4801e021c78001e080004345ee44803c0212640158537ebc003a0806f65009930802a08017092832848008050af4000a032bf8003c08005fb0088808002089481100004480183f4cb40036054260001e085664001c0201fc001e08000a31d3fd0808a0a4a7f900000c805ca72d44003c080099b002d8c81ea080044902aa08843a064d2c015c060914011a08b0a850000388192080010108005fb014b3d003a0803037061320800608069b301f794806e,
  0x80033501a26c804208000b3015518806408000bf08001610596a100620df024000408004a904a9c480602653bc001849caac00060802273022a58801a08008c3014af4803a080017b080026b021211006053c0d0002c10df0800dc082637b0002a08048080139d371f1082d8080230300f9e0800c080281f08de68802e11ec5c000c080009508000c72e79dd0056791f780042080008b01a5dc805407e32c006406e364002a0802803008ca0801210ebac000ca0698c00322911c0004e088be0d000034802e08dc2e500001880562465bc01b00812c6b000fec82ec0db7a40008147de400045d006c005673a72000422499bc010078e13c031405e5340040084ca2900005480300801a9308d75c80140a8a8400160800107080010d3558c1000612147c0066090588004408019b5002ae080b857a0b0006c07e6a80002021ed4003c06a8bc001e,
  0x18269c001608004a9018480801208009a301b3fc808a08003e5ceffb8805408002650334e0809e2f3d7400a067fa04000c0814c5f00018c80420f7d28003208001010ccb3c802808059f500b5a480720299700014cb4598019e8bf17400361bb26000060801bc5005da4800a080024108006f100bd0100480800427003570801e08008691a53ec80fe0801e6d004898813c0434400018080284903d4d080180800469003ba080ae036d7401a608000b3038b28803c0ab4400046080526d00f45c81340801bd100229481c008dff2b00003c80a40800419014dec81ea080928d000e7080060800133080026901820500f2080264b006340803008073ab008de0800c5b33d80010a45938005c3b5150004808006b900ade08172080143b000bdc802a34bee80030082bf0d000198809c07e870001a0812c71001fc4805e087ff1f00006080360419940134057db4008403cd7c006c081147f00044c8360,
  0x1800007080007159b41100b6088648b0001348058080004f08001a30e4a5d00022b81f0005a0802285001d848142080033708005f30075490108080017b08003fd00fa3903ea2e70ac0044b163ac0048219724001c08107b70013148014a2a474018a08032cb000e28828818a128002628e35c00240802443015574803c088715d0000bc8010135aec000e08025cd002810804e08064c7000c4c800a08ce200042049dc4000208000f1356d5880a01461a8002a32fc040042080553d001080800e080446f00dab480b4088608900001c802a03e158013605d7bc0134080115f0078c48012080041900b1d0801c08021a1002da8800603891c000e080020b080023b08987100fc30d2e800ac08000bf2cee0080561da9f4001608000890371b8802a081490f00345c80b008004eb00308c830c0800acf003ab4803602b730009608d434006a88c35001d6080ae9b00370c80161e7b48003608018d71a5c2c8080,
  0x78d680030070d28001440ac90001602595c000829b724005808024d90016ec803c080032902a66c800c08001cf01296c801408366d30000648040759d8c00266bbdc000cab0e554000e1ba910000a0800eb10012cc800e080017f09b720801c080141b05cd7880fe080024100eef4815a259158002a080040f52dafc801e4ca448001a080035b277f64811a0809073000c80800a0801613001a7c84621ffc0802100800af1004e48802008019ed000968800c08001d343f1508028080138103bd6081220809a4b00fa4c800406c294003e0c0238008a09c8fe300001c8082094e00000c024888006c0808f4500e6d0810a2113ac004e1000095aacf20800c081460f001138802408030a9031600804e1275f40024097b5c00304a1b8400780801f7b0c61cc801e0800565173ad08024043258000a0800cf7002c04802401a64c002c080474b0038e48052,
  0x47e54006408000fb257ab4800c0800fd352f0bc80e0129e5c00cc1da5e4003c06dc6c004808c2345000064801c062a24001a155918002e08027ef00cd148036052140004e0c8e1400420800d85043aa080020802ba502a74c804608001a508005170086110036080320900051c802408090e900eb14801408000d30528dc800419cb24007808395330004448012490338015202821c00464079280068a30eb806f008006b901d6c8801c0c720000020820b6f0011bc8016049b30004e080044900b2d480481d997c007e08c3881000018800ece7784001c01d0c4002008171c00604ea09400240800a7502194c802e0803b23009e70808008e08e5000010803603138400520800cb916ffe080120800f67001aac800608002cf01461080f0ae26100060085c80300027080861588f4001808012c1000f3481869b2fe80228348ba80580,
  0x11442c0066080230301bfa8804e18599404f8111b4c017440b84c0062080042d023b4080180802c9f004f3080040835bed000048800212e38c0012080d9570032e080d608453f70000fc8020085e58500005c8010023244005a080012508007f700e2e100020806c73018c4480480448ac004e080082300319080060fb7040010080158f00129c80080fe74c0066119b1801260801e8912ba8c80be0801e4f03ac2080a4080481300054880d8504ba803ee08007c38701ec80c61e72c0000602aa14006e60291800664b67fc00220297d800ae23db04002c046ebc003409381c100000c80962ef200001a08009f50021d480160a5ea0000227c7b4000608000e9147a308030075230004802cce00016080c46100059480304f0e84004a08002ddb5598082520fcd6c03ca08005a7007248815e3140ec00a21e3188008a,
  0x8006b9028cbc8030080003d08000f109620500b008129c700022c805e08000ef010e90804a08000b30268dc802402332c003422697400021e9668001c0852f0000809a38c700002081c608215cb00011480925949500016080040901046480080802ac5008b84804263ef50000a080556300cf54803608bd70006615525c00140800c9d02b1748022084e5470000488056038a2c00d608001cf00a92081640958a804563d313c013e080dbad001610812608003f10eebf4804e080115f07532880461ddabc004eb653e0002408000b508000e3695f59006e02b39c004c0e121c005408008290039fc8030b020ec001e08068d70019e08056acd534000408001cf03495c8024080078d17e16480540801fa5000c9c80500813feb00016c811a0831445000628807c08041b700c390803608005091fb5c48128080504700923c8064080119b43ade4801a0781480028380868005608007cf753794801c,
  0x8001b703e7cc800608a9f000140387280022080092fd2159c80060801aad006828801408037a301dcf0806a0806fb500300c802c058fc4003c086b95d00014c803a080463900f3a880386b0ba800340800053080009d132cc100200823789000f80802a0800e8700ff1c8022089ba07000018802068ed68000a04554c004e0839be70002888042080118d04d40c800e134738003c027fe000fa08058a9002f3481e008215ad0010d4808453297402060945c8018a35e2b4006e2607b800100801acf002028806601f28400440c3162d0000048016080a12900016880620ccdf5d0000048018a8f4cc004e1675d8003c5fca80003a0800a7f00773480b008011d1037f04800ab69ad8005608001b7010cac800422047c00320801b050c4580806c080025108003a1023789002e492aa401b2080017f331768844421062000100800c6d1020c080480807a15000bd080a8080130d000d20805a,
  0x850ca5000174833c0813fed002604808008086630031c4808a02b858004608003c759d7a4805a0802209002cb8800e080a939003f2c80480b98dc00781ab214015a0886bed000078827e080098f00c13c8048163c94005803a08c0024080769f009b1c803880492c0028376374001e081116d00151880260801093009eec841e7ce21000bc01a5b8001c080036d99300080f00c4f20002a030cb4000824991c000608001fd79453080107f95900012080141b008d0c80680c8b49500000480420336e80018080d76b00366880100bd138005408091330040e080425c2884001e075ba0007204d5a4000808531df00006480640800c8901a25c808a08006d3004c50806e16b13400700800167015234803e081e83f001348806008380d700050880a64021d400723b3e9803ec0229900160055290032601974400226a5e400072,
  0x435f801020803eef0184cc811e089408500001880420808f2d00021c803e5eddb8000a021e6400440801d3f13318480581d1bac0038080836900550480d008790d5000054809e080049308f840815c080b9a7003b1880180881b27000098801008057890022c880b6613e4c001804105c0046089a3ab00009080780800ce3002460806008f160000e0801f0f0009dc8058d956e400ec06394c003608016db00a6f08058037aa00050080033d03ea80819808003df0074308136ca3cec00240800871059c34804247c95800f87bc26800f4538ec002780801843011db0809a080015102d0e4800c08f191b00003c803c080004326567481b0080078b39eafc809e080016f0fe4708016034824006208072ef000500802a0800e95002c3c80664ae7e000a60804bad001554806608074a7010038802620b304005eae51c000500800b89930d6080420af514013e05c2a000a6,
  0xa1e3800384837a800040474c00008083acab000130802e080d65d004314812e25037800a0080026b2ab7788026096ed9d00002c8048081b4d90002bc80c60800727002f50800c1a68780106080062f009ec480c8080565f01918480960808771004070801c08004c1067458802c1c9520002e20b854001894d88c002c0c2aac005408002b313264c807008013492a90b481860807b5500040880fe63a294015a080222101c2a8803c08000bf01e840802c22bad800340800ae73c0f00800e02dcac005ad78e7000a601db1402c0080dbc700020c804c08000bf0876cc80e408006070c8c3481760801e4f0128f8800608064a3000314802a087901f0000c880160556740080080058101976c800a0802b3d044ef8802c0809275004660800627617c00940713dc010a0de428013cbf18a0022e080185526c2a480060363d8000608008f900981c802c08d3ff100002c807e,
  0x800dfd35e80c801808006cd004adc801a082d4610009a0803008007db2325408028080127d0d82d08014080138b001738805808229210009d8805a08002a500837c80a85f8b3c02905e2f44002812459c00440977d0300001c808e0ffd8002ae0afb0400121262000022080382100d404801208016b5009858802a082588500014481740800277027fe480aa0802231001078809408001f302fa6080d8080014b0250b080e6643cac000c36fed4006471262c003e08059b1001cd8801c0800869053bb08080080107b255d90802408018a700350880180800c5b02f638800cb719c0000a08193f10000b481a608b96000300803b9f00f280806401f248014008011e700386880dc08048a10106808374081bb2d0005f8801c0800209164ee0800823ed30009a0e544c002c83a38c0006115d080018100000db817b8806408032b3008940804204959c0072081d9f50001f88140aae4d80010,
  0x84a00f00012c800e08010c904384080120800dab003d24806c03b114001208005d10134e0811a0804963007544801c080baa10001bc80240800c117d7ce4800e04b530004c0cab78004a9c44cc00be68ab58002a08001017dc544808c7450cc00360859f3f000110803c08160a90003288036721e6400ea08008bd0043b8820a3a5d6402ac26777c009c083aeb9000284800a0800139037c2080061185b4004e05e9c8003e084d9a10000dc8012080cff1000838802e0800779288fcc8006080015b4ff830800c2ae118003008005cf004e48802a08245dd0001bc804e05a708005a080007f279084800e0800595052258805804cf380026019fb4035e0805e270039c08014030788007008009fd054e28811c21f58000541e1528013865e8c8001016d4d800200802ab9000c68807e080bb3d0076f48034080c3cb00263480360ad748005414b7d00006,
  0x864f840012080021d76846880029e186c002a0800ce316079080108d89d0000e08182470001c4800c0806a91005354806c080a18700019c800c08120e90002b4804e078850004e050bcc001e0a0708013603456c029c080013d02b8ec80f6044848000671cd5c003a080a459001c38803e08015c508cbcc804608000170800083318301004e08000258204ac80020827e9b0006e0801cda3418007a081b4fd0001cc800c0802507002144801c3e088c0002080015d22e920801e1131940010080262705003480c20803bb700070080ba0800c731432cc80420a44b800b2b7a70400240b95a4003e0800445012ca0803c0801d091673a8803c08048ef000cd082e60808d7900384c80060d078800480806011001338801ea1bc740014474ba4003c080016108001df02cc2d005e08007f71c0590822e0800f07043f7481741c91f4017016c9dc01a20809fc100d5488066080017b00bed48030,
  0x80ba7d009d60801e08030d101a944805a080047f2e24908022081c8e900009c80b00af714000a04ced80012082dbe100093c8032274bd0003a971e2c02dc904b6c01ce08005bf011c588018080051b025ae8800eb707f4001201a15800c011463802380c9978033e080277f00319c8064bd8724004419d45c00060805c77015d30804e0800c6186876c800a0801f670303c0801a080204d00487c80100830a0d00039c802c020c0c00103550740072087a06b0000908020080062f26ea30805e08032ad00cb7c801a080024b006c2080f00800551755800805e08024dd04f9148144080d93900327c815608050030002d08050280190002208005570cfcfc801208003f10364f880ce091e4400040807d4d007b9c801208000d3014640803202a134001208039bb0028588034087c30008013a590007e08381c00466a5a9803840808911002c40804a08001af0436f48070,
  0xbe9ec00542d147c00f802017c00100802ed30326c4802a080006d0800191021e5900320850eb70000dc800a0e79f0009e8edb34002e7fc90800180e617801ee080b93b0044bc81380865af10001dc8204097f7c012008001c1014cec807c031f8c00e608122750002f080c60801a89014384804e080015d010078805ea1978400021404f800a00800c5b004ba8806c0802b55002130800604332c000c080002f0a0f8c801e0803c5b004dd0804808005570c9240801a0803e81001cdc80041c764c0002862300001c693708006e72e2e40058080006d080021d2fdbf5004425ccfc00a60802c23092c28817008000ad06563882aa19005c003808007ed003f3480580801f49007d1c81b008000ef080038f0725c5020608015412a093880cc0cd390004c08005db41fd18800210868c001616c968006608044ab002604801e2f91c00018080ae49001a1080360807f3d00510c8002,
  0x80038b00e378800a027f6c005601af18009619f3fc010c082872300006c80180800bdd04803c8012080b70d0071708026080594d004d248066073d4800120c96b110000048004083c7910002dc8092080061109e25880660800dc70a841cc3781d50940246080492b005aa080160802a8b002664800c080045d005c4c80080bf16400de080095972e5308024233b8800284222c800200315e8003a1299cc0066a9993800ec272b60005a07f9240090080015b7930fc80340805c4b00036c8032080011508001bb10d681000ab8f8b40014080bf870038e48004080078b012dec802402256c001801ce5400ae0803ec500ffa880381ccbf8011208531b900005480749baf3400060804f6d001660802e75669c009608065930025f880a2260d84027ea5a61803400800b510030d8823c0889785000020800a3390e40060031d1c0002340088003a,
  0x52fe84004a391cd000700801bf70671d080140802681014ff8801801dc980018066d58022e08027c505ad848246080122b018be0801e05510c00580809f95002b5c80540cd8e4015e0806ddb000c7082d009bbd0001e0809b59000d4c805e08037f7007188800c08173d70001e0800c080139f003b58802408004c15ceb00802a080177705166c804e0800ad90f063080726adebc0012081e313000168801803697800800240e80046997b24006e799c10008e3d7f4c002c0800aab02129c802a0800295081268804e080099b042e5c803c08001d3074f44800a08002cf08004ff00c481003860703000ee080a3fd00497480d8080f80b000204816a0815c23002b70861c34af28003008033410776e8802608001af018a4c803a8978e80032384724001e08003370222e88040080b2010018a88012084544900003c803251851000b208628cd0000548054082ef7f0000fc80201df744001e,
  0x1aecc032e082f16d000060803608014b704ded4803204a7b0000ac2475c002a0800709003eb880060800fd9127adc805a02de88000240dd7c000a080060d02b7d0805c05388800400db3d80018080019101d6888014022300003408012290237d8804e3e6a9c001eb66f4000141e6f0802da0802429003c2481e808002a11b2024801601c99800da1bfea4005a086d800016080031d00ed548008080049d009e0c80220804be903c900801833d5f000360869da90000fc80980b1f2c002809de15900000c81b60800617018fa882be08018df0d05cc800e17c12000340806427001158805a08002ab16bda4800e084fc7b0003c8801e1b895c00120807cf70091d8805808010af00589883c801ac7800520810181000b7c802604ff28005e4af82c0096080029336d890804808006850ea5a0802c0801d7d00c448803cbdef900016b0322c0030,
  0x4cd3d000c60801b9d1a90c480024b316001120804783000aa48062080136903a88880100801c2704fb1880480e3508005003ae580414080160700164083be08711400480855c6f000054801e0805c4700031880360800af3036f0c800e209870002808001b70e93a080080800d813683f08016019b240038080038f05750c80663b22e8006c0800ed1036fd0802a08313ed00008c805a22f08800660b044c002e080063d022f20802c08004450ba4d880160800ef902049c8024081654300012c80aa080085101018080760801d9900260480600a269c00380801669006af48022080564b011820804a0800e6b00250c80b4157e4c000cd1a86c0018080d45900488c801e08002f50e41a0804608002bdac3fbc80182d82a400540f26f40006080062b02cc108018085800003c08001df080020b009bb9005cc5617002400800db70077b08148060e40014c57f508003c02693001da,
  0x802cad0007e0813a08058c7003bb4814a08015832fffd8804606e64c000608000c709bac0800e1fd3cc03d20805c4d000a00821c0801ac900782880e4080010f08001b7037c010010072720004e080107b01fca480020800b0308f2c0801c1ce5e8003c05df900006219894005a0902e2700003080323e15e4003408da2c00b408427fd00021c800e08016ed000f80802204f2fc00200800551037d0c80a03314f400080801c8d045d7c808808000290bb1dc803c080017f0c4dac80180800655009a4480900800b5d0fb13c802a0821385000a80803c743b98004402f38002f41a0ed8002e13296c0044096c6400600532f403fc080c17300086c802e080a1c30049e0801408044fb009a58800a32d50400240801fe1073f8c804a057cb8006a10a9dc00ae080545f01840880066df59c00500803d1b000884803464dea4002647c548003a080cef5007fa4802a,
  0x800d8d1e54c080020803611023f8c801808004930dec2c810e080098500439080420803ab700049c801608003b900a740801a3fb41c001620472000980801183009f5080c6140a8c004808009ad00c4c4800a080b40d00900080a8080364d001590803042f1b0017408003f101c9f8800201b7f4004c0808dcb0028a4802cc49de400a608002d708005170074e90084080004f08e6208008dbb8d00022080006508001df04e6b5004e080146b100b308050080d6d9007850803c08000b503da688334080004903fcf0812c085de4d00007880aa08007c30e61a4801608021590043988038080047f041f0880546aa240001c0800a3d002418802a08000e517153480560801b830bbb288004080095f100c80804214b944006e0802fc30069e080820993a0b00002480140803bff0033c480660ed8c8002a15be34002e0382c8007a03201400360805bd5000958804c12d6800080c1508000400800049080025f0a020100ce080149902a0348082,
  0xb11e1400cc080591b004804801e2f92d003d00cb0100018100008b0de000801a04291c00309af1bc004e34dff0003a01a634002c26e36c003c5c0a14007e291830007c0495a8006608004490035c48122080214f081fb881da1579f400841701c400160800f670e9760800c02083800240801e491854c080fc08010a5001db8800c080097735ec50801403155800220336cc00720802d4d0055e0800610ad6c000206757000ca17679c0026080011b0ab4f080186efa4000780801ddb084fb0805408089d100095881f808001bb029d0880dc0352800020cbd440006a034a94001205a7680018080011b02d1f8802403d7d00078080758b0002a08006080b0b10001d4806214e19000d818000111422e0c39402ea5800a8080021d08002510795a9000808002230ab33880be0802c570005dc803c08172bb0017348012,
  0x86212b00009080b0b06690005e080013d3368ac806e0816a6b0017d8800a0be2cc00022160a000f0080277f0c3040803009b92000340800355299b088578b9b3b80058080086900f288801261e324003c080038f006aa4802c1aa19c006001d27c004608026d500c82880aa0bbe7c0090ac379c002e0fd548003c055b90003608001e700be5c800e08006b9b83e5880a2080058100409c808ab204f0007808000e9080011b019301000c43f828000a08001c1262cbc803612979800180717d8001408009fd001b5080c0080023900f7d081a211847c018808017410227cc804608000c78be390802a08016bd06351c80bc08000b30756ac80fa08010fd02d0f08366155f0401262fe78800180d4718000217e5bc000a0800a6f0982b0800e0739dc0096067838001c0800e5d373cb080200802cdb000770805e02f0c400140802345000c048024,
  0x80005308001a50732c101dc0f3dd8003c11563000421b50e4000c08003058feec4801c4559ac0054046c140104c6989c000a0802c590007c88024112830001808f400001a08000b30a1be4805e7c5810006c068c5802ea0802fab012dc4812c548564001608104cb000d20800e9139c40010080044900d41c807808006bb0273e480b60806113025168807e08020b1000a0c8046085345f00024080180800e09032c10805c0800bb71139c8850a0859a6100029c800a0905b2f00003080620801d5d009fdc806408000bf025434801a080079f002750800c08003ad00b158805e110cdc007e0800edb0010e08020025460001048b7c0003c339a98010e100002b44192480de160e90014c041cd8012a3003cc003202102000ca080248500093c80b608009f70254208126085f3d50001b4800608274150001d8801034ed38001208b1f7300006c80a206fcc00048,
  0x80227f01f8208108080275502fc90800c0a2148000a0804a41000a14804808016f9017db4857808049d30407ec801208001f706af4080161972d4004e080009508004d5045b2900a4080f2bf000850801008001991596908002080a3a900cbbc80f008002cf0487cc8238080013d027aec803e244f400034080f8c90006d8801a080045d06d8bc800a112dd000180800065b1252080060806a69000924801e0800709c6a81880aa031dbc002a4361900028083da410002a08026080010105f4ec802a074f800034080035f00c7f8819a08002a5031afc81e60801f7b0395f8837c08c8ed90000608044080036d1bc218800a022704003c0804a7d02bfd48002080102b001958801c08002bd008d9080440806b5901e338800c080024b016210805a08181f1001a54802208032d1008e98804e0f3c9c00060c80d000780205e000c22f8abc029e0802209056ca0806c05836800182a268800960ff864000e080094d007cd08028,
  0x8000ad4a81d08024080095902695880ae05978400423867d801702da2680022080bd8f000bdc80600801a170010bc805008000c7121ebc80660800dd301cc788096107b4c0096082058b000a00805205b3bc012e080013300ef0081ea2b14b4002404b4ec00ea06ef10004e0bca54002a0d73a0004208065a5000dd4803647d87000720869d1500006c802a080071f00aed881c4037d5000240e2cb8004c7feb70004e08002575d13a4805c0803857001534800608ed289000050800c5b9558007808140e90000b880b20800083058c8c803c04c284003c080017ba6917c80aa083680013e087036f00004c82200805e2100035480124f1be00018081d567001170806c105dc8000630e1240054068c1c001a099152d000010802240d25c00a20a6a28000e083c089000554802a8e1db80030042bc80052080012546e63c804a,
  0x405d800442fb9f00070080050b0199b0806c0802ecd0030d8802408002230df5f0801808010913765c080724fe7d4003008013d902ecd4804e080624b024ba0802a0800bcb00828c802c218494007c3a467c003e080011b0125c0803a08089390004bc80602acbf4005448963c002a08012fd001ef080080803aeb028300800c0801d9f032708801603c08400301d0a24005a16db68006c1b12900048835a40002004d600005a080f5fb0000f4827c0800aed0032bc85ce08239ef00013880064df4cc0032422e5800180804c6703f038802e01cb9c00500593e4001e13fe2000b8138a50002608145490007c48012080205106a9008034035478003e11c46400ae01bf40002a080003d08000bf13121d0058080032b2257ec80420b71c80024038c70003021e1f0001408009ef0018f88016245cac000e08041b70094a08028,
  0x800a851be5dc80880802e07011ae481524aa458027602dfa4007c080815f01155c81d6080095fb750c881929bea5400e268529000d40806b930094b8804e080060703fdf4800c03412c008e0806c5f00028880320248bc0012071330004801c42000360237d4003403ff8400360800eb9040da080300804e350035408006033b7c000c08004a3a638e480721604280012080234501092c8084036d5c011626a5e0015adc074c006601e1e001b2083e4c012c0806b0f003a3c80ea0887b002521962a400480573d4002e08006d900f3c080300800655599b208036080eac500231c8096080eec1000588802a080f8050009fc8090204bc400064001880096043cbc001a1000011716768803c08001bb03d8b0802234e114004a4025c80090080064700bac8826a080191b00733c82ee08002cf02ab9880180d54280010,
  0x4c11400e208000b36cf8e8800c0800a7f454020808c080c065000208801603a7ac00620240b8001e080090759711c800c080059501b1c4803a0800259bada1080540d49580060080bd8b0007f8800e0803599003b5480600800cf75b967c800401c1dc000e0837b8004c03795000ec1777a8025850e808046e08000d308002830533e5020408077f3001cfc800a03a110001291845c002c08332ef0001e48024080a099003cbc8010080528100adf48006ad5020007851dbf0003003a0500068549dc0001c080003d11d0788008080238f000a18805e17bfd4000c08011a70fecc4800608015372c896880720809715000da4804a17e6a0001008001df009480807e080cfcd000bf48002082c4bf00038080581c2e1000cc081c1b7000138801208015170368c480080804205002594807808002e314583480a84c6d7400b808062d50009b480060849ded000108802a0802777000f3c802c,
  0x65bec040e0800a9f02cd308002027c74000608004b10283a080280da970000608122c9002a9c806c0803bff016f748014086c5e9000124806419040400020800d210011c88072030e8c001808021d700e7c4802a1b80b0009c080138b1a2778805273935c001a0800355033e808054081aadf0005488048082d0fb0003b8801e100a3c0036080071329e6a084080502d0002208009f5004af48176091a70900002080fa0808cc500426c8014081120d00013c8016080018d013c68803c0819c8d000d20806608126ad000dec806e08121c100068880825058e4006c08008ef030e1c803608000590392d0808034c3f00124086dc370000a880c82400c8006426703000149f7f78001c05ee30012834c8a0006404414800420800c6107932c80860800a1f040388800c0284b0003608ecfe100005c80e401fcdc03a0080017b0ebc44806c0bb9ec00ea0a73d000aa,
  0x81b5bd000648800608008413e4b948062080a9eb000788801608048590024548012c81828002008019db0294288022084f24002c081a56900016c8192081c45f00098880120379fc003406b7240030085263100009c80180801229039dbc80fc08010853b23d481f204818000bc0801b2f00165880040800a1f00d50080180801d3500bc10802a0832c4b00021c812c10764c0086082fb49000a1881d27d2a1c00b60802c17003a7881de02691c0026080035b2b180080064c0eac00760eda6801ac79ddd0001201b824000a0800ed1004188801a0810b95002fd4805e11c478003c08007eb034110800e37bb84004c29e23c001e08007c9188be08056094d6c009c08b340d0000648016cb9eb00074084a7eb0000388004080007f0463e08030081e8b30003c08360101700027208008719089a48028b0070c0068080a17d0011fc8018080095f009b9c800a03d8780036,
  0x173dd0000403b89800a21a31b400ea08067790003f086ae083d82b00006c808635f978000a0802cb3008b148032080b4c700b750802a04789c001209d39b900000880180809bb1007118800a08015910b469c8032125470001e12db34002e08eb8b300004880a40801f4900fad080a2059684002e0804c55005af0805422dec8000811e3e8003a080249b00e75480020800d810023c08012043f94000a0815a5b0008e8800e0801b250623b4804e080458f000490804208694630000bc804202d788001008023f3007d2880682dbc68005808097c300535882420828169000064808a080026904a9b08052174864000e15f110000608010930109dc80a209220000c00800f7f07b38082ee08006f7033c748222098c60003a03cb4c0074084ad1f0002ec8010080092b0040ec805a080378d001590800c080021d202008803208001df24ecec801c08caa6300003c801e080010d4644c08054,
  0x80034700a9a4804202c79000780800097161e808080128780000a918b7c000c48006c000c12e034001e367800001a035704007005b02c002a6dd47800060e91e4000e468910000c0864d15000218802808001df05cbc8804ab74a0c007808058270003ec802208000433c9e4080a20823be7000d14800e0802c3903482087aa0803565051a7c80223f88c8000808dbb6300003880286ffac8001e08001a5232824801e07eb10001e29418c000208070cf0009d0806a0801b9d0232bc810208b260d00001880360a5e64001e44dff0001a080017f08002ef046c3d00180804f7500985c801c08024d700120c800208003a1009670802408010f1004d18800a0803b1b0004d4806608075a10039a8805a08001b7b1b0ac8002080226700d730802408002cf1c0b0880e2027654000604ed6801ee03c43c000612c4100028033ae0005a0803703015504800e,
  0xd3118003a08005ad002a6c803013b5c40068080240b00133c80ba082a6ef000850801808000b502e0a0803413b2b800420800067049c8c800808002415f4814804808342e9000514800c6f36c4000608065a50060108070080bf8d000c3080080801bc500094080640804c2d008b6880660816069000e4c80ead8bb38032a080020b078f84840218000114b4380804408037a30005d880100831b6b0005e8800e08a38fb00001c804208016f700cab8805e080384705f2ec805c0d3cfc000408000c1080010d09687d01020800f250a771880480800161013458802405d660005c0805df100432880120b5cac000a2cfd30000cbf91a80008082acf50001b880a807f108003408021b30d9350803208004fd00c274803c2df08c04081687240384d7e6cc00286b61cc003084ad6400540802f51000b34800e08009056c510880400a2348004e0512ac001401ec1c004e08092a1000e68806a,
  0x802eeb0005dc8044233a2c004c08017d5002484809c080079f0b87f4806e0800067080019103b309000a057684010e1f6d280048080328d01a7d881f408000df07df208058b017b0012608001a302a48c8018127a940014080dfc30001ac80540800c6d00898480160eb8d800d20801b3b01aa3c800ecf3088010e087bddf000094811a1023b80094080116904a7c08006043b3c028a080ac45000260809c08012c113be388030080050901b6f8802e082155900045c80720916599000018803610875c0008080047f00eeac80180833e401cc0bd954026c03b35c00580802fcf0129b4800808017e1000dac80220800eb1006fd8800e0802d43004cfc802e2575500012080006b29343c806208004bd00336880280800fad0080e8805c0801697001b408028083b665000210801e1798bc02ba01c34002d408001e708c508801a0801b4100a294802a1b0bb000464cd1240030080266501ebf4803e,
  0x808c390136a080ea285c7c0154080037702b404801a295130001608003b30057248006cb8788002010cd6800480ca1a8000a0902a8b00005480060819d2100196880380808bbb0006e880ea07036c00b8cd773c0344083fb400fc082d2ed00008c803a0800259ad2560804208024cd07e9cc80aa084ba130000388042031eac0004079ac400140800a6711d4dc800408000c1051bf4805408002770b9d54802abfcd30004e198f3c00800199c400040809e51000aec802402f2ec002c080043f030574803004aad400462a6f60006e0810e4d000b9c806a0803cf1003e10802408046c9000c4880ae08d018f00008480b608002a500d2a081bc0801345005518803a2132940042d447b001d0080011506683081021d9c1402ca02ef48001813c9a8001008006170094c8806e14e1cc001c08005a7007584801e0800a9f575ce880082f1ea80046,
  0x6f3eb400580800e7d00a7f4800801c4bc00120801e17000d90802e05b7dc0044857bdc000c080e72f0023fc8076080743f00262886900803e2f00d2188174080016101abe0803c0800101a77618801a080139300125c803c08003ad22b5b4800a44a408000e08975cd00002c806008001b1009e0c802808003d700a0148002080038f08003d10080d90042081f6eb0011fc8034080121f167e5c80088eca8c002a08178210007a880360804a8100a2ac80361e3910006a1abbcc001e08015bb0daa008024313b48001e08008294e807c803c080099b31ab8c807a12aff000ba62fd1c00e8080166900cd1480120921dd700001881263fde0c007a01a048011e2ac54c00e40413f401fa05729002680805c75012660803c08010a30123188008022aa80016080026b080048101e295000e04ea300240023a50000a0801f67000d5c8018080269b00132c800810cb4400120e1b18003c,
  0x1310d0006808150a70008e0807208024f502a994866408008510030cc806e081cc81001aa880182caae80010080031d011ad8800c0802149009ab0801208011c500ebd48060131c0400a40804c550015bc80ea08024850132508046bd731401882035340018081201700061c80520800115044e80803c080067f4e5598804408011ab000e808028137f7000020800bfb001a2c801c37a88c000c083b9410001a48096080002f056a908014081d0ff001c48809408278b9000060801e045444001a0800c0b004eb080127e76ac000c203efc0076085c929000138809608015b510646483120800a85b9218881da0801ba700656480d2080001f08af60c0562b96e4001e24cec8001e0800f0d00216480180887c0b0000bc803c04c184015405a7a402960801fb50f7d80800a5efb6c0006080582d0005a08078080142f12a890803e080021d0072a480160800a6f3d75c8800e028024002e08b350006e,
  0x60ab000f608732e50000b480140825817000104801608080f500da10800609a226b00000c8042080065b006060805408002f904f42882d601eabc022208032290062e881a62d092c000c025c6c003a08003b91f0170805c0800a7b002168801805fe7800660802b5508ce24801608000a708001f302fd31001a02938400040801e890105b480441ef3ac001e08002410491b0800478eb080030080051501f398806e080732b015a3c8042085533f00009881b00399b8003a0459cc015012a2fc006e08008334b6b488010081d369000708828a081466500044c805211b8600042032f04000e0804357000d4080ba909b8400ca080057740c158803608002f9089574806e055750003a080032b05202c801e0800107038940801a067d1400d61526a0007a6fe6840030376454004ed2fb9001800db4f000240801b25000e38800a473c7c0066bddfc8000c,
  0x8301250005c4827c0800a3941724c8086081b9910012b0805a0e66bc004043e984003c08000710265148020c815a40012024be0003c085095300026880340802f0b003fc080fe0802e9700095c802e0800607afb1f8803c0800971027150801408a008100002880160806b87000da4803e0800665004960803c08002f500981880580800329085608803208149ef00021480760861e9d0001688030897b88007211e83c030208025d9004de080d8080083f00365084322c1eb4001c2af42c001e080157f0354a88014080db6b002e90801808377c300020080221344fc000208009492d02a88072221504000a080031d01f14080600800161047400805a0626c4000c0800d8503e33480300807dfb0035ac805c08003c775a4bc80345de124003008008f926579480ce0807d750023688024080057700d3708004080018514ff88805a080127900462c80ce078ab8002432d4d0005e0307a400c2082893f0004d08010,
  0x28824000060809c23000c6c8008082461d00019c80100802485000b4c80320815b690017e0804c08009f70134e8802c1c8b9000420265ac00040800acf066aec800e080014b3b7f58809c08003fd080043f00b4d1007c08001c1008298806e09ea2c00060808d010069b08072087b17500004c80ea080261500807880107a53380098080edbb000668803c083a351000410805e027aa400260c0a180016080850d009bc480180206dc0096b8b4e0002008009ef00f6e0800c0801ca31cf0d8802a0800de51d82a4800608001a3063f888012546a04002a080164f0019f0803c08063ef003368800c0800065227f20801610c0bc0044080015d44d01c80340800b1500fa5c806208018e500e8c080340800e7100bb38804a25507c007212baa0001c0801b731ccb18801853ce9800140526f0004008496bd000450800208013ed01237c808e7570500032039c2c000a080120d00445883d408006851e2d70826e,
  0x80227f0d4308801670f3a4003808000ef71c30c80b40804f670094ac801c082b58300009c801a0802051001cd88012088afc0012080015103d810803a0b2374002a08005f3059f8880020813d5700036480d0027984020031a144003404a3ac007449d73400300800515292c1c80ca06dce00216746eec02ac080003d057474802c01c2ec0034080614b000d8c806e080826f00038080180a015000040800161080021d00b5c9000c082295100129080d80800f2900438080140800b15036da8805a08199190006a4804011313c005002913400d808010bb004024805233c8d0003e150044009405da740038061d9c00160800029080002fd30b31000809a6969000020803c081534d0001588052080285d002274800e08079b700aa68803008010b107eda8809608f5dc01662cf3d0006c080b07d0015488194199e1000461162ec006e08392b100008885800800b571280b88054,
  0x62658000c4997d0006008007f70103b08002081f10900011c81c00800ce3004bb480447b2f44003c0800e750015c4808409075404440800f17005d7c8028080299b00924c80020804de10005d88028146e6800800966c8002408001a500d7b080c4059748013a0800aa9a296a4808209c2d0003808003e501abc0802e08f3f400360f85f80008080041901514880760806cc700f1a4814a1cd748002608007d32276d48028040a94004808004d50757748054201864013244ba1000200831f37000830803010ef50008408023c90007288028080042519f338805008018550046e8803a74c19c000802239c005e080029500f4f88060080f977004e188164253430038a08003f504b604838e080028d02ca60800c08013ff001ae880026d4f8c001801e5d40046938b0800060800959069e7c804235068800180cecb8004a080222b00334c8036,
  0xa10c001300809a13009d2080020c20f5b00000480969479900198080147117e700802e08060d90040bc8032760240002e90b5ec00600800943009ccc808adbcc300084520ff800f808005950427a8849807e9f8001c08021d704bf3080120818dcf0003fc80321c941800d60822c8500011480420c57d80018031a580018114be800360801c190104f480025c3e7800288e6878001a0822c43000104800a0802ac5002fd0805a080f8350006548096575670005001af90001c0da388000205a9ec000c0a3114000a08004930066d880200802fc3000e6883b4065b00015408039dd01621880d40800241006b508010080119b00be5080aa080574700062c80180809da90007ac8010080946d002904803e0800427402d30801c5fc50801027727dc009c08011fb004f14801e080052f00f5408036022a3400ae07ab08005c2c9740001c,
  0x379a6c005808042e3000444802a20ceb000440803d7500c268801012a398000e08007b500bbcc801c0800035080003d58ebad001404289c00284fd10c001e080023b0800359017341005c0800f6b035f688006081763b0009ac800a0572b8002a03fe94006c0202bc013872cedc00f0026e4400f002ec5c00e4093febf000024804a080290024a433fa40162091ce01000018819806f888006c06e010009c080169f000a08802608104ed00010c80120800347026db8809622b24400482151640006771760000624767c001208013f3001d30803c0806b27001b68804c0800a7501026080020800b8900966480660f63d00178025c2001d00be7c0003408000ad04c008805001bef8003008046a901f2c880420800b15010d54801608043c700ddb8800e0807d5901365480060802b3d000a00800c0cd5b8003a0f04ec007203f3f00068,
  0x80154304eb5880a89ed88801bc0802e7f009720804e0808a0b0001d480020800d8b006d008022129b1c00143aeafc005a0801c33018320802408003a900de3880180916d8003610000351b6c3483225f6898026a0800241010dac80020806971002de08022088e3a300009c81dc23734400a80802ae30034fc8016d5a0680012080007f08002950222b5007e3b45880050031928000c080006d75715080de3762a4001044610c001a08004e116f880801e1537c4006a35499000360801a0501fc8c802608027ef0006888120080015b010568812c080013d1c2aa0801c08010250437b885900800239d16048801c0801777000a50806e0217640046080026b0551b8803014f8f8007e658f14004a08087b30014188016031fec002a0800edb001ea8803e0882c4000425f37400a4080189b0bf36c804c08018eb0146ac80540800c6d003b9480380c818a70000048018025f4c000c,
  0x80787900e5fc801805b6f40084080d973001874808e080014b00ae0083ae0800fbb03e25c80380821c610000dc801c352494002404b204002606af480030036b7801480806bef00c2288158080a40f0001e881020800a7b21e29c81fe0909c9f00002881024ac1c4000408389770000fc800608005ad6eead0800c0801a11000f7880020bbb14000c080224f02f1c4802201fea8003c0eb44000360802c2303e64c80146c4eec0046a22760001e0800d2b1e3f5480509844540024080f5cf00281c8336083eaaf00005080161538c4008a0803edb0080708068080220903f80080780cf73000640613f8001229ba6400606887ac002c0801583000d6c801c08007b5026fac808a080013d056640805660235c003a08024df00b6a08078314910002a080214903ca44803c13c53c003043d19c001216d0a0001808004d5018b708008b1c0e000dc,
  0x5e1a3c001e08000a70d2690800c08001b7044c58801a07ce4400060694e8006004959800120806b410006ec801e0801951004bf880821476cc00f6194778017c08231710002f080a00800223076e9080540b1df80014080023301c6c0802a0800493865b8c80d00804c61008f048032080260b01739880ac09f8d0000e080013901a0d4807e0800935005cf880f008001150ac46881bc490ea002200800a930035a080140a5db8001608080150169a4801e02c3d0001e08050ed0004ec801e08001a505d22880b60aa6b4007837df6c000a08000e308d078800604beac002a080871d001f68803611d60c01bc214ee40066035b38007a5a91ac007808f2bc700001c800c0bb912b0000048006039a3000483be1c00042085734f0000ec8016236a90010206f384006628f140005a09054c00324228180046066b3400a4,
  0x3b117c000a08395cf000078805a2f90f400b60809e2d009e7880480801d23123e18802208004fdc63924804a59e190001c660648000e080351700079c806c02bb5c00ca0800377033c90815089dc30051608001e7019be480bc08009053895dc802a080139f002e588064341670001208012790021fc807a6537880042080185500567480160800b6f0125e8804a080c8e700055c800602f4b80004584f4000120800313004a7c80020d4ed8005e080046900e99480020801aa70021e8803a2abd6c001e080913d0031c8805c08033b901a590816216300c01360800a4900f9c0801408004bd0392f8805402221000187d23c0005808002e30354308008077080003401d53801b0c8bbd802284c048803126068dc00140989533000014802208044db00436880262e5fac003a086e980020087e1090000b8803409d470003208264c0010,
  0x3fe50000a08009e30340748080619d9c000a30b358006e0802fcf02c7f480180806bbf0005fc801c083d35500009c8006080302901c1e8807831c5a8005a08003d7177c9c80480806dc3003cb4803008003fb006eac80a48bc664000a080daf50003788132080014b071b1481b20a714004545cb45800081071f800069dbb8400040805ffb006a148054539e5c01320809ba10001f8800c0800be103b1f080980808bd90012e0807814d8b0004208039e501f5448006c05ae000120815205001b8c804cc423240002cb67e000a8080011b1c4c30809a08007612023d4808a54bf2801f8080429d01d418808a0f1314007433005c000a08003df08005e700910904e8cfdfb8002402035000226e1bdc00a812cfcc00f008001cf0f5fc4814a182e98001463a90000120802e79015874800c142ccc002a080006b08000e30265d1003c02e3580006,
  0x8002d748ae18806e080050304c0cc805e08057ef006f00802408004cd0081d880480c3b5800441e0be000c00801c27058360800a0800e2f2c04e4807408030e501586c80460800161080035f01c429004a0ea32c001c08014e701638c807a080035902ff98801c080775d005be0805008043af053c00808408058b50003888274080006b08001190854d1013a82f13c019011c6c4006001caac00ae080cac9000a20819e999e34006605d04800260808483000f1c80166a8ba000c0080043f49992080c650472c0044082112b00090480480835f5d000244806408001cd08208c806e080135701c778801603e9dc003e0452b0004208008a52937f4801e086b25d000050826a080276b006b5480ae080041b009c8080480a3a50010c0804c73002d4881520808eff00044c827a080157f004140808c08003350489f8800408015cd046860801e1a29a4000c353d9c001420434c009a082c5ff00009080324082e4004e,
  0x8390050000708028080019113e9608152d048dc00660800c25002410804608002a50671348002080510d00a4e0802e0800cc70317048026019fa8002204d31c007e08022ed0008b8809808001e7010f18811a0804eaf00064c803a0234600014a1862800161b983400483f476400240801cf30033cc800802005c0052093e400186c536f404580800bcb055bbc80300801b7300c38c8136097f68015cc786000024138f780038268e28001297393c004008394c00060205680072080165500e274800608009f50fa4b8800221ce240030080115f1c1adc8004080074f001f148032253d0800dc0a78e0000808052c9011e908034080413f00103880380d9f280144092a393000010801e143a940156080822500116884cea8c3a400ee3b9a9000080800dd5514640809a0800abd0d9d94803208b148001c08192e5000630806c,
  0x91a5c012a47dba000080821300006089073900004c8082080005308004cf02c4010026080026b00a52c804c047064005408009a904bad480560803be3002258802e7fb8dc0014081bcc006a080007108000970c7291003e18dd4400240b773400a60801ea1007fe081be0802441006bbc8118080008308001eb293d6d025a032c0002741aa108001401dfb000222ad5fc003c08001012bc67480500846f3d0002fc8022031410003687c354000672cd98006e134dec002a3a2d48000a08769450001a480120801b9d000db080144a261800960801337004acc803c2cd0dc0034073884004408007cd001ce4805a06d00000a04ebf40025e086e371000084806008004075ada34803208005570568608036080445900700c80227df0100054611da8013413966003420801b371485a481020af328003a49a91c00720800d79045fc08008,
  0x6963000a8305520009008044230438c08006083b9ad00021c80200802ce10011fc80a21c211000a815b920019c0816ef1000828815e6f3854001208008bd04c828803ccdb79000340810dc5001038803c0800b1511ab10800608064c10008ac80a82098bc00360804705013ba880c80f429800940b5ef0003001a910001405b9580004080044900f42080ec0218080190080050b0032b882b408011e7003e8080e408083dd00fb7880100ef4780006080383300d8cc803eb60b9000160807187006384804a0810159000d9080340800abd008fe880200803e1d015ff880060c1b440054080463d00c0148034080120d00126c80a40810b7900013c80a008035dd011acc80020d7f00000c08122c90014f8811e025bcc01800803eff00153c83660800125beed208014080545500213880120803ea1028d848048092852d00002c8154086267700027c81e01ea2cc000208318d70006f88012,
  0x80009d181ce0807e080025f10ebf480e635c668012a100c7406320802ce301cae0810c080189b0591488044084f945000280805208016ed048dbc8024080269b00dd94802cd4f1f4001e080008308000ef01d501001c0800c5f1cda18806c9f057000660800277007b0c802c042c2c0018080028708004250057f50070080003b046014800e457a60001e3e52dc00300800a97008c44804e08002a50254188028039af8005c080cf9b002ce08052041c7c00080801aa70478fc8064080014b0399b4801208019971179c0807aae986c000c01a774004608069e500127880060588cc00440e230c0036080016f04c858802a0803bc301483c8256083d59700040883a219b7ec00802c824c006c01b794008802328c00501a0f14002819f7ac002607b7c000480801a3f047cf0800a08012c107a51480c20a62123000008801e0800e3500a4cc808403a37c003409681c001e,
  0x4a045c0424b4a80c055208009490455708084080390100a248801204e2040008bc06ec00042cf3ac001e080230b0046b08032039d1c00180800869011eb48006366790001c0852a8000c08098c9000360806c0b9268001a021104009c08cc9fd00007c803c0e627c00580b51ac000c08036110154bc80380805fcf0020e4801e0800581066ad080540f44d80006ad32ac000417c61c001854a20c00360801039002598803808073ab003128802a565b44001e08001d302802881c608021f100f33c827e08dcee500001082e60805cf9019164812008007eb0036cc80c0080042500bdb4802c0801bf700358c80ae0cd13000480800e09001a808088c981f0005409de89d0000188042080098f19e9fc8002080019995eb4080640800dbd00448880381316c8009c08b990001cda7f4800140802c09049eb08076080008302c22c806225ab400010,
  0x68ffac001e080007f0799f8802a08006cd002ea4803c0833cc70003fc8050cf45f400120820a55000538805416b6800190080128f0046e08026088dee900006480d20800503054d30801c0805b2b002bc880060807b4f00027c801e0809bb10055b0801a025abc00040801d7500888c8060080241900db24802ad2cba000020800e751fc54c8004081138900180c802408008cb00845480b008025f9020954851608017bf185a40835a0800a3900ee0c800a080399b00115880080802d89005f48802a0ed97c0018080038f01b22c801c92e65c00480832b6700069c801e082a52d000060808c081497d00132880280800095623c58803015c258000608099fb0002dc802008016b5004dbc801c080130d028cec802aa431c00096080430f00693c800804d36c005a080c4990014b0800a0800a9701d94c801e080013908002e706708100140800e4b01dcc8803c0264a000040800ed5088f3880b4067d1000842ddd88002c4f54d0002a,
  0x80040f69064880aa08218ed000644802883a33c002408017d51f0b6c802c97d7dc005a0805d4f0031c080be08004c702b68c822a19d230012c083864100054882f29a1b8c00980883c4b00002c80040800d55378204800641e8f00036023304002c0803f67003cbc801e15a250005a0800aab7f8f74800a08004690a9c9880480b749800240359d0000e021724002216c8f0025408010510035f8803a08005f3018abc8030d8140400140b395c008a0800dd50080388180080030108003f10161f900fa08000471791e4801a059ad000040e8638004e0800a3d002454800e0803ad5000590816e08023ad0c880c803021484400220817c15000db08002629ca4019e08001cf11bf30802e085afc500006c80560803f0d003d1880703cf0a801825dd8d400ca0800ab5002c108266080ab190014ec80d204d320006a70cbb400181749b40014080d9570049b48040,
  0x89855b00008080180800b5d02cd50800608005b30333d4800608003ad35fc7880408dd69800300800bdd002898803815b368000c0803c970005f0807c13d9580018bd0528008c3960b0004258679c006c37793c000c05c35c00360f7930000608028d90022cc80607a669c000c08be9400820806c770123a8821234e4cc006a08019490012f080180406e00050080a6930008008078080d2f1003830808e33795c00120800c8902c07080d408361070000f88018081bded001768803c857f80000649f18c001e09e818b000008831208020ef14b07c817e4731d80006080074f03cfe480180801871006ec480e608006070418d0801018b2500060080efdb000270803c61e0d80036186bc40002b5f748000442f3c000060801bd105229c800c080ebb7000ffc805a1747c8012e0800b29010a9c8042083c98006608005fb06ddb48142,
  0x81012d0000ec801205f788005ad49e4c0006024598000408001511a46008020067c4000228ac3b4005c0827e4000c5ad8d4011408281570007c4804207fa00005e611fc4015e614d58006602a044005e080015b08001af09690104c2080458f00516c805a137c88030e2c044c0010080187702d56480081b93ac002e080124700d1a080242686f8002c08001b7080045d00c381005402e6480016082f0690001a480180875cd1000024805015172c0006afbd1000120801867000be4804608009430c696080c0095a60000e0815dd90002ec801014a12c005a058c50002009cdd000a26d222400cc32f44400ac08009c700369c81c20800133080035b00e179033c0809cd9001740804208004c104d8ec80f0674694003808055e70008d4800a0800aed0065b8801e080038b148ee482a005f52c00e4080033b7512b4803e2f8688000c,
  0x462f7400400862a01000144801e08030c7000e28803e03766c002408047170078648012100002b08000711463510136cffb7c025478446c03000818167001204807808024df01519c800c08adff50000ac8004083e33f000084803c02f07c002008c1a4003a08000b5080031301d1c10078605070004a0800a3dac5e5c80e42154bc013e570fc8000608292b7000124801c0802159007a34806650f298002403eb200044039da8003c064c600022080058102baf4800c0824c3700087c805a63da700008080092f00248080460643a40074081acfb00040c80820800fb3001188805cc2141000a0083c51b0000f08050085b85f00023080700800083080009d3b1bd102820a278c01b612ae60027808270370000b0804613377c0006080585d0029b880ae03444c00360765f00074080e1fd000458801e06b75c009003df340082a3af88009019fd58003e,
  0x8006f70132788012080120d02d98480b0080125f04a314802801ef54020c0800dcd01e464823a0822061000178802e091fbc010e659e500092d295fc00720921c80070080148d1d50388054a6f9800006021ffc00180420fc000e08007c935d20880783f8ea803cc0e0ce0000a08002ef014c1c8002063928004603060c001a03df58000418d74000240809ea100157880140277d000246bacb800580fcc78005a98f244005c08031c700119c80821956480054082d9eb0000c0801a06e9b4007c0800a2137bdd4802a08004c7004ec0802a084261f00005481dc08cb83d00001c81bc0803fbf00095c80062bebb0002e080e56700020480301b2cdc000c04b45c00385e2af40070082557900053480c60800eef001680801e34121401620800ddb3eda8081c80b51d0002a08032d1001bfc803eafc5200036,
  0x5669dc002603bb28001c03baf0002008004ff2336b08096080e9e700139c802a08e0827000010806608003f5004dfc81aa08023dd0061d0821c0800269d007c88034080493d000810818c08007dbbd28088092331fdc003027736c008403991c006a086a439000078800c080e70d0001208078080020b010710802a0866d990001d4808008489b500034c801c080006508003770c392501ac8f0e24017808035ef00b9f4800e0807187010600800c10eed8001215acb4001e0802a01007318804608047b10003b4805c36f16400d6080356500670882ea08000b51f2afc815c08219b500097c807c026b2c001e054ca8001212672c0036035178022474e400008a03118c001603b340005a0f3ec40014080224b00190480120800be9080840801c03b1a8005a0809b1d00216c801408014e3009874801006179400180801645001074800617ab70007e03f4bc0036,
  0x592e24020c982814002a08001c1047db0867cd9be58001e080145917e92c80b6059390001e0800c0b8b40cc801608004c7004a58803026aa680008af84a8001608007090a137c80320801d3504d0c880160801a17000b1c800608000df080015b01c2f1008616aa8c00120801d99004f00802e01b6b400601f63ec0008c493b400347d0f1c00081d61dc00124d2a38003a03381c000eaa180801140b1880007218a744004608053db005a9080124183a4005a841ae80014080403105cad0805408072ef0009c880640801d5d01c1a08078120bd00102080002b08002652f214d030e0800c9d00211081181321e000800399a00010112d4000247252c800440835f0001c0800f170019c880449bb01000dc0802d9d00226880ce08026d50006bc807808134050000bc804208007d3009bc880dc01fef000c60800185014c7c8018,
  0x3334ac028e0820c7d0000b88004080c39d000300802a14114400260802b270051a08036080006b080036d044b55000a080614b0067e080080800737008ed0804008b8771000030804403a7f800660950b40042060608003a05613c0036080083f14ccb880066bccac002a08003710056b8810e1bcd440108027d2c00080c20c770000048078af3ab401fe0808a4f000b50802e0800b8911bf2c80180f764400120803aeb008520802a3f792c01320801115018138855a08001fd038104802a0804ce70281e0801e01bdb4001e08083290101a8800c0808105006190800c0805ca7000418802408051f5003c5080220800fb300e5448030080275f0143f4800209cd749000008806a080052f124224800e080210d00279880220ec8a4000e0800d8107ed78800a08010a3000eac804e05e3f800860834bd700041c80783ac1d4004c1ab04400080800815001d3c804ca4f874005a3a3a28001e,
  0x80c17300122080160806a870002dc802011d074000a08010c903c720803c26de5800544017c000ae0263340026087fcdf00002881740802987002090801608018ad000a2c81a40aa07c003621d8f0005406bb68001a08b71400101e801c002411126400540800e593f3c2480320800577010300800a0802ccb0055d480126eca780044080003b04eac0807c0802335013de880f0145d58016408005930130608400080051b080460804e080114511cff48006080009501810880062dcdec0014080014b0132bc8018080201b00311c8082080546b00051080180cc960005031474000100827e4100072080660329c400540801915000fe4801a080002f080009d3c8099002249b8640018056ebc002a08001253264f080540803d850051a88012099d74005a8adad0000c0c47b800680ea1d8002a080229d0424dc80343d724400b0080015b0282148444,
  0x1a0b1c0016084858007e75467401a00802795003d6480be16f050002444365800080805d6700060880542f9d50002e08005ad40d13c800227f47000305b8af0002419bb980010080005308001a3267d99008a0b4aec001a0800f3125b8c0801c0800d13008ad880060259bc007208000e52bd9e880380fd74800400802c5900e77883e0080157d002858854a0854c4000c027c5400da08004c104b41880100c8ef8000e1d8d24001e08005812fdbb0800a4e3bf400360800f7f3f585080140814a970005a8800c08268c100007080060805617002684807077fb5c005a954a50000c192a98002c01d140004c08002590e3e98801e13211400082d1f34004cac0ac4007a08009550055f0800a66b91c00b403717c01040ade6c04620800dd3002c1881140800151180be08034083074f000258802c4025200060,
  0x800d210308c8807e08013450014e4800c0800779090844800c0800313038894801004f134003603f2d0001208001cf2278ec8018b8017c00180732fc001408025f700088c802e163c68009608383f300008481b60550b0040e02f01c0002097b6e7000010804c0800107015fd8801a03af54001c0899c400260842c41000140814e083dac30000848092314c00020208a3da5000084803008003ad03a9d480440815677002a94802a5f02c0002e080010d039da4801e08176b30006a8801a0806a3700bbcc8018b9d9740006080360500365880041c869000380508400180080f49900094080242f4668001c6933c0001a16ee240034080a6cf00d3a4805a20cb50058420fd0800640cb2200026a88a7c001e0830e27000758807608145130003b4801e5ed61000564fa914003a080599f004410802408001510680288042080010101080c8038,
  0x8b4cef00001c8058c342540030080127d00252c82000804bad000cbc80760800049080021d2767b100920800cbb002114807e08001d385039081f81323e00210025b8000d0080006b08000a30aabe101bc86e938004408a460001e09f784000a3332d00008080095f003e8080160fb99400569f552800280924de300001880020323840130080ad45000aec80500805f950018bc8022080002f19ef308036077dfc0024080179b00860480020d1038005805bcf8003608000f1080058f02df5500ec080022d9d011481da08010790011b0826a080c4d30047548414086b37b000034800408004eb00e8748038092e7c000a08002090796c8806008004e1002e6880360807901000b64800e080f067003260804007b7e0003c245118001e0803c3501722c800c031c5c0036080085100577880380802ba9001bb88010080062f0593588066080074b3793a4801408005270034dc804e08012df059fd8805401b560006c,
  0x62b0c005a03167000280803fdd000720800e56627c000a08009857faa90800c2fdac8001e0800e1d2a0c24802a1d2e1800741c7f200036080009708000a3027d9d005208181b1001650801e0f105c001a08009ad053f20800419c098013208080e1013f74811647d848008431d44000581d42100002080a56d0067fc80542a489400a608010a500598881ce0806ae10002ac807e07db80002c0800fad001a38801204207c00b219062000d40d9dc8007254f3f4004249ceb00004131f58009e2a28540016082c20000611295c01560851bb9000108823c08000c7080038f017ad100820805363000594808c083f0c00c6080ddcb0008a8803cc8b1900262088a5690000548002080061f02279880363fae74001004bd44001e04f8c00068080026504b1708010077c7000ba1db35c00362786100062,
  0x80f223001fd8801c0800059080013d04a1f100620802659003844800a08002411b652880b41746f000240c3678004e9076d4000c0800907002c34804a08037df000b608036293d7c001208013810028f08198080ca8d00016080600800175125260801c103e18001aa540640018350efc01e67e13b800b40800d816449b08534080048103162880f408111d3000180805408d9ba100001880027f5134003a6538e0000e02abe40012080040f0037a080221431e400240383c4002a307740001252838400180800c072664b480361b3a80005c080e2f30023788052092693100000c807408d867300001c802208008ef09b4488060083268d0002b88086080154100a46c801e20543000ac03aa88013408001cd00a6d081c808017950089e081c8080013708002bd0107f1002e080549d00128485340ef304000808377270001cc802a0808ec7001238807008002830711a8801204f2840020,
  0x8027c1004b3c800273346800d0080457d0162d8801202deac00f0080041b2d51b481a6080013d1899088046467724002c0a636c01e4080044f003d5c80661fe00000080800407028b1080280800065634fe0802c08090730001a880a808001010131c8800c0b98a0001e61febc001c08001cd00fce48002044a5800063288dc009a080219503ca688138080312d00337881ca08670c30001e4805a2242d000b463356800a80800fa3079b0880dc08001e7543300815e0409ac004008136070000fc8006080010713d6e88050b60828001c080085f026a6080ba121b0c00ea0801073001de880ec0f2b40001c08010c10571388044580700001c027198004808000ad08004fd01b469002c076760007e0921ab900001480360809c8044282b834008650efe8005490dcc0000cc712b8001c08227a5000090809c0811593000a388246080037700fb048002,
  0x8004818f5a94801839fa5c00c808016cf003184800c080bd71003a24800a08000c5159a3880620ddce4002e16f15805b81a4a68004408002bd944080800a4a04fc0012406ff800029395a4007208030d1003560801e0f7cdc00400803cd1016f5c8002080689f0065e080120573ac0016080004f296fd0806c29872800147a1790007008001b14c7f70809e0810489000c048028080166f03167480a40800449011614804e403d00003a26b89c005a0c79380074080011b030f1080960803a27002504809c13cacc00280800727004a4c80320800265062138800a0804be90005dc803208001c1012f20800a0800b29006054801408000a708000fb42629d00a222d86000fc770d68007808002a505c458805a08018c70023cc805496cd9400ea475178006c0800755241030823e9e9d84011c0836fc10001c4800a495f18007e080373f018c8480060802b97031920805a,
  0x9e2be7000018800e08017cb0081bc8006080413b029390807e080011901642c800418203400080215a4003c61a26c00280616bc0032080065b004310805a08182b7000314800a0802e0100715880621338140036035b580022080ba65000174801a2a62e0001c100002b555c788002080158f0060bc809c5d981400182b7a1c004c30daf4002a0803f790039f080080819b250008c080640801ad505b518829687a864021c08008593067348106080064700289881d009ce04f00000880781aece8002205f544004408060230010548048080e07100082c8030080011b89bfac819c08099cd0002ac8006054e88000c3472e00030053100002a08006ad3388bc8032080b20100b6a8800c080335f013df080a601beac0074080799300036481626b1b6800240f6eb0005810001cd080c4080500800059098560806a0d37dc00f6ab25e000900800b7b2499c0801e,
  0xbb3d880074069410008e080a5cb00015c802a080038f72cc60803603c36c00061960c80186763c8c00e40266dc045e6ddeb801900800e2f1b2cb8800e080783d00ee3c8064080dc61000864800e08004d5007bb880240805d5b00c4f080040800b03494928800e084b72700034c802a8df038003c08017e10fcc4080ae081792d0002a480227744e00014080151f00111880b208011a1001f2c811a7909e000c801ee9000160847cd7000054809e0aaeb8000c0804b25017b30806462d3a8000805b6e8001008001d30b5938805621a31c00545942d4000c0805eaf02b08480a008000253d24bc8044920434007c03f36c002a0801a350e6e68803c08000bf0245a0800808518db00007080840d4b58000a9673440078080008b01e98480900a0c2c012202b3a0028608079f70001d481d008026cb00775481c60a3e18013208006fd00be448006,
  0x34dc5000580809c9d0023a08084080015108002bd0266b900140800abd026d1080460802f29000624809606f408006008031d50019f880140801a23014150801608003a100e13c802c38a4fc0010080002b63b9c480022076e80160d64da8000e020bf4000c3015ec00dc051324001208022e102ed58803602784c000c080019108001df0bf8a50072080be210018f080200804c0f007a308370d4b4d0037408f6697000058806c08008f5001f10815c08086b3000668801c080071302c160802405ae5800bc08001010136608010688c80005a0844641000084802a06c228003eb7cd2400520237780068023308005e56ff1c004e100000b60d830803208015c1001324800c085df9100010c80642da77c00122ad488000c08d5677000030801a080253103c73480d60800bcb002c70801e080310300a68c800621b7d80020080006d08006bb0312b900c00805f2702a1d880e408165130005008004,
  0x174ed00168085d5ff00006080a808015c12642d0805a22131c0030081c0e100012c808c0424b4003408063eb003d5c806ecc99e00012080159104d60c804e379ca0001608002a114445c800e2bc958005a2be1c400300800da3011494804208003fb0416c0802a022844003c26193400041d6034004208006d90f106880b406900001a608005f314e414800a0804c210028e080f608006cd00345c816203b070015e33f3d4004816bd6c0036b7168801bc1a6fc00192a11a0c00b2375ee8000c27a020001208002573e5d9480620801ef703bd08805417e4b000106f58b00032080363700044c80040259740054332a6c000608050ef01eb10804e08003ad0073d48230080026b05677c80300812adf00053c80d2709e5000581f992002d008009adc4d40081be08009256e582c80fa0807c070034b08056022484002a,
  0x801f750007e480a0084853900003c802c08005110212cc834e6319d8003c080120d021700809a0d980c00061caac0008c08003770e1fc8800c08033ad00085080a60ab33c00920a92200040080260b0006608024080427301edf8800e0811881002a348028080587b0004d4803208016690018e8801008005c9016998800e2f9fec007002d6cc003e080078b00a5b080a808603410000a08166080035b0141e4823a081273900192084be30827c00b2080006da95d8080480287700014080194501f1c880240801855000b808022080083300a38c8078033e9400620c807800a80807303000cb88010080298306d548803608007c90c0f3c802c048244004e998e7800308cbb38002a01b9f40016209c28008a08004d5bb290c8014080045d467a948046082367d0002d080f802d560005403fc08008e080163d045e04806208014e3001b68811808c16f300001883540816a410005408168,
  0x881fc002802ebfc006608ad0d7000078802c033d90002403716800460d3824006818b3b400104a52cc0012080095f00b508805c02dd70001c08038c9000fd88038030ba80006080f60d003214805808452030000548006042ba000500800c9505378083c4231f4802e80800557158c8880fc7ec870000e134824002a08000b3017d40803a081be1100068480020800ce5120958802208001515f6cc4800e0802af1008738806612ed64013e6208a0012c05f6f8004808001f300d868804e080015d02117c800a08000ad27aff8800217843c00480800a493b4bd4800a0800377009ea080500802beb015740806c08008834842e88034080023300df80808a08001e7272e14804806e394006208001b78599b8808408091f10056f081721d736c003e1a2370032808000d307ffe08024265ba800060863ff5000024801e080085909c1b0806e087ebc0024,
  0xcce0803c00808927000908800c080571f01cab08022035874002008008cb004aec806608053e9004700803419bd68002608026c90c54648402447c2800340a0aa00030080122913c380802402761800121592040038,
]

theorem S0 : RSFrame.seg 52065189000000 52065189998072 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400410410500111551514114555514554414454514515555554555554510555554514555554555514515515514555555515555511515514554555510515504555555550515514454555510554554555555515511554515555555554454415515514505555515155511554555554554511555514514514554545555550555554555554515555515555514455154514555555515545554555555414515554555114555555510505514515555554555555555555514555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065188991808 0x0 D0 7658 = true := by decide +kernel

theorem F : RSFrame.finOK 52065189000000 52065190000000 52065189998072 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400410410500111551514114555514554414454514515555554555554510555554514555554555514515515514555555515555511515514554555510515504555555550515514454555510554554555555515511554515555555554454415515514505555515155511554555554554511555514514514554545555550555554555554515555515555514455154514555555515545554555555414515554555114555555510505514515555554555555555555514555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065189 * 1000000 ≤ n → n < 52065190 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065189000000 52065188991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065189 <= b) (hhi : b < 52065190) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065189 52065190 RSData.cov b hb hlo hhi
