-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065063
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:19:03.637587+00:00
-- url     : https://prove2.me/submissions/34ebdae1-9438-40d9-9a32-f30f27cd86c2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065063. Every even n in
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
  0x3ef44000c0800f0700e06c803408134ef000ad480140301cc0022c7c758017c251b7000060314bc001c0801d53000fe4806c021cb400029e69f0008e1bb6ac002408001eb00ac4480800801253002f848010080b61b00069c801e024c9000e00800d811d26908006080503f004c4c802e0810fb5001518801e1dc34c0030c1ef0c002a08030fb0018d880d208082610016bc814c14da4c01e608017f503083085520c0c740018bad32400420b50180052088f43b000024801408000df0bf134800a3f1278001e08003d1005cdc80260800053030d90800a08006790033548026227b1000360814aef0000c4802e0800e2f1daf788018080856d011988801a0a87ac004c0803ec50004bc801e082735b000210800e08036e302017c8052164c70002a081f3810002ac803e08100ab00116080040800ddb024228803c411d20001a08000a308001070321dd002808008ef003d5c9632,
  0x54200007c08880e1000048804808002832fd0d88074038ef000be07f65c00080802275000a7c803c08021e900a22c800c6983cc00309abf040016080058187fac88066080033b329064804208052db001ed8802c0868fc3000040800c080a135000d5880181999a800f4080002b08001250ff63100f20800ed502508480d008001b72d3e6482040473ac0086335de8003a08000d324408c802a03915000060820bbd00087c846208016cf0767a0804408004c10695d880400800dd525426880d20298bc0002080655f00a5d0801808108a7000400802a0802fa5002594803411a2dc0032080a0ab0033a08070080049313da00801e081fe400180c80f4000e365008003c080a213008b008048d84210004203163c001e0804453000eb0800a0810d6300030c802c08000f101846480720809c2b006560855604f89c006c0800ae74348d4800827ccd4002209b23800e00801df5060418802a,
  0x800fd1000ebc8060b99f9c0102080037101208080c0414b000034081979b0002288030253a28002668a6a4006608001f7166ca080f40830c9700076880120801bf7001fd480120800071028d7080480841b7b00042080c808008dd002db08064081b803001e18803e08698230000ec807808043f10020a480d00206f403f20a8e39d00000880a60863cc500026480d85ba2ec000e0800ac100d000800c08027d10574b8809008004a3004238800a080006708001b702bbe500600800833007bfc80f20669500048080035f0a4780804008017e100ed00800c04b25800200812d61000968811408021d7000880802208003059e71bc806206d0d8005e08044ab00773480240800199198da4813424034405ac4a1a3c001c080281f000b1c800c0d1e5c00541efe6400120838a470002e88078080125f013758801a08534b300025c8046274d5800660800f951b20c480300800f290e0bd4809809923c001e8bd7b000a8,
  0x8001eb08002a104c3f9001e5d449400560266c0003a08006fd1b609c80060801b3b002340801a0225bc000a92bab80012080080f005fac8366080a6030079988062080221b003e4480b803d22400a40806fb500082c818c024c8c00a0235d7c000808041ef0166dc80e40f0bcc002a08745bb0000b8800a080008b08001370252e5006e0800d03005f08803008219f10012e8803606ef5c00cc792fa4006408041ab002c04801e020910001808000f11f14008006214ac40002080402502f5d0801c5a352800920804a0301ffac81540b64b401140800d55048abc806609be6801aa080033b0071f4837e0223c8003e09f20c00540426f4000408266a500024c8014080069d031e648060080ba2b00038c800c080079f00448480a25fbcd80048075bd8001c3e3f7000140804969000328800c09d5f39000010807c080006d0a6f988138084610500007880320bfaf40090,
  0x1f368800180a7087d000008801608010bb0010ec8018080877f006744819201afb8017a080010d01b0b4825a027560001630b604007804be640048080048b0787a4802c083119300007c80245117cc003c080a5fb004e4c803a080170f103248803808007b5002368801001ec18018c0801aa7078b408144870738002c0800e1d0472608072a8f514000c080184301f9348012080028701c040807608023330634d480c82a1714006c080103d003b5c849e1152b0002a075bec001e0800fb50bd9e0800a080078b015ccc80660800a130fb340801a0801115505514811aa73f68000c229f40001008039fb0005a08036080560b01b0fc80c60832a6700004880f802e478000a0828c790005dc806c295974007a080089f250828801c0803277010b60801e0d73dc00060411d80018022db8005408001f708006a10102010062c931dc011808085a3003ad480de080108711ea108114,
  0x801b9d01a51081a25d05ac006e0800859163870809408000ef08001d3019b49000c086a52f0000f0805a08004a92eb42c800e0806a75006fa080461c87a40018ada47400240800b2d0d4ba4804408034d30064048064080195b00429c803c6dd66400262465a800d608002c507d9ac835c04d1c4018c034e04003c089accd00006480341b072c009e08625030000508172039d8c002008001cf03982c801e125290000a95882400560ea6b000a00864bfb00009080ba080979300168c815e8295e000060805c770009ec801202a0b00028038ca0000c0800a9908f2c88036080159702b014803008015b500186c80e6081966f001250802e080035f00ac8c80360801d09004cc880b6875f5c004c08001e7080026908190d02580bb92c02b408027c5000994806a08dd61b000048805a23b94400140869331000074802456a82c001808008330296248046099b63b000018803e080075723e5748012,
  0x38793000022b32ec00249cbee4010608004070d49b881860b142c002688870000220b382c000802092c0052072138009c08000e91e8d308240b2e33000905947b0004a08387830004fc80420800aed02412880540803c290088708030365e7000de080927d0006ec8042080028dcc6bf0802a559e5c0004080156713f0d48030080065b0272ac8050080632f00f38c803c080229f00295c801c081a3b10007bc817c081048d00051480d20660580352025d6400801e0aac0066ca1f98005809253800061db374001a080df690014c8803408002e30082e080c80809a9d008ab080ca083e50f0005ac800e05d3a00016080026b05bc5c8002088a50002e081050500095480060374e8003c1bb5b000b485be88007273e78c00aa0e7f10004612f474010a081c19b0001f080540800bb700cbd88168099b680144,
  0x4cadc002008c62ed000014801805dd6402d6088ccb10000288030083a4ed000148804225133c001208069bb0147a0809403f7c8003601adcc001e080277f03a8f0801e084d440062849070001229999c0064080010d084ef4808aa5b910023a20e01400140834eb50007ac80a6052458019e082f0290005f480b4080002f0800053411895002451e22c00081db7d400100800137080047f011695000208007cf06e34880480802309000bd8856208229eb0005dc8008083235300011c801e08049e50075c880220207b40002080003b08000c10d5fe1001008382bd00078080089ea5b000422622d4004219dbd8000a104334000e077db800ae082634b0000ec802a08015bb00edf883fc081b34f00127080340800419003738803c08032d1055ef0803808003350b3cc0802e094a8ff00000c804e047d18004802c8380060021d6800e6082634d00010480540e83fc006a,
  0x4b98c40014080605f009df480280801feb0236c4807a08002a50443a88162080bc4500287c821c25811c01ce08009eb00898081c60800a21001974807408014753832048082083a6a90002588012af812c005408004931519ec803c080189d0b94e480300425f400080815daf002564800a080015b0174c080180ee710005c0dda08016c138780005a93f38400660800017080007f396c01001408428db000488800a62f8a4002c081fd2d00025480540eb8dc00c0040c5400dc67c71c00bcb498fc00460346c80158029ea80336080b6e300078482b6072300002a08021f50056f4801201a958000c080028d498810808008028bd0273b0803608336430000d48016080e1290052388014080dea70008908010080357b0004b08026ca6114009c0793e4005eda8b90002a039774000c01e684004208007bb0e8aa0814c080165500101881120855540090,
  0x4ae6a400602a216c00360800ce503d8c0808008014b133a7c080820f1dc400f2346f18017e10a304010a08395e3000398803c04b55001d4027db8019e0801f390007fc80ac08006830c6b1c80f60800ed10143e880a81ba908005c0906a00016128eec003809e29c0052080023302706080140800c111d3008802202534400864201e80018023f1800580825bfb00052880020e447c002e0802c8108ef98803e0800c73002f448016037b00048e78452c00100200f400e406c54c0212343c480232080275300555c80680aa61400040803a27000bac800c080282101230c8054d83cfc000e080263f0032c080480809b1d000350802e12233400145bfcac00780b827c000a03d428005442ed000008080015b335170802a064714001808c3cef00002c80060376a00040080071301c92080ae,
  0x803335009238808aa3405c004c053c34004208006a300259880a808000e5012588801213ba140008080047f03c56c803c0820557000214801801e1840084080ede500022c801c02f2a4005c080040704204c806a080082900f0f084460801bc500cbbc820e081eab500034880149a786000041ec228002c94a540000408002a500ae4880026f05bc003a575f400026af5104005e08a1131000018803c04d4c001ca08089ef01238c81b6bdb140000c08020fb06893880060274e40084080332b00b554803a082c6ab0007e0800e2eba04000a08f17f300003080086528e000400d092000ba02709c00980805461001a5c81b002be7400e20809809003e5881ee1ff3cc009477e0ec0104151844001608001eb659b20806808a14530000b0802e545eec0012032c70006e0814ccf0000ec80300807d4d0007e4801c051c6c0018,
  0x801b2301204481b0080c3e300062c86180c425c0054080013d09410c801208000830800097759b0100760802b9700ed6c80620800be9005210800408faa8002a080021d0074ac80181df1cc0024080015d553a04801abb8de80046080006d0800095092785002c01cccc00101b3654000e07b9e8000a08001010435fc804e080175d04d77880380ffae80034081c42d0010e0802601c1cc0004094577d00000c8042080027701417880240800dcd0db18080082280b000100803ea10008d0801e0fa29c001e08071ef0010c88054080029317feb0803012b5b0003c085b9d300025880d411a590000a01a6f4003832a614000aba1368001401c730002a080135d01336c859e081147f001aa0809c080166d0112f8808a0bebfc00e6358ad800dc04d07000bc083a3d30001b8803675b90c00d067323c00127c3a580026c9851c001e080a09d0057e08024,
  0x80074f00e150800a212c94000e0805e070220008046080127900af5c80140800c910646ac8028075c6c00a40800dcd125b6c8022038f100026c929bc00400405840006174cd8006e080566b0052e481c0080079f001e5480723778f803900800a390fdc38800e051b5c000c08083650002e480227323c00014080177702bc88802e3b42dc004408028750077b4801e0ce9f800b8084c90d0003a88002238f1c001e8c8b6800c40800359326f408068080fbc30003d08004ca12680048080204d007c38800287676c00126673d00004080008308001a51d4ee9001a1f0694002804c91400800c23b8d000004801e05de9800061fe86c00040846b43000264804a081f2dd0001c0806008008c31a2180803608008e90c30ac802a08001c103bfc08078021490004208000b5154ce480042d57b40060080008b08003050e83150066080d5c1006b8881dc08006a3003d0080d2,
  0x372f60008a080a0ab005e7480180802bf300312c8012082a4790002288024080051b002e50807a0808f1d0017fc80460801e8f12921080200287b0001601a48400063e91a80008063748007c0e3b50006008009490028b0800608001b108001f704b5ad00620801bf7010b2080240800c2500210885f4080ada5000a30811e4a9e8c000608000df01324880144442c0000a0fe76c007e080202700b3108048a5fae0003e04c82c009a08076b50008d081dc080098f23f9c88030083c4c30003c8801c0c17a00020136f60001e2d06140010080082103c23480200804639000f8c803013613c003403267c001e143340002c0800c890013a8800a08072ef00023480ba0bf9a0000c08004ff01183880ba08029470046748038080a53b0001c483c4065cf4011a0801c3d040e48810202640c03741c1a8c005811e464000e082803d0000d0804e08004b104bc748012,
  0x800a390018e4802a07e4b00096c2a624014008065530005cc80723f9e000024030998005e01e4bc0006066ff0006008002f50800371024451003c0530e8001408000b5080011b11e631019c0805fbd001368800208c650b00001c838a672dc001121ce5f40008570754002e08000d3045e1080180803551003180807e9a77e40092117760001808001eb080022303ea51002259b77c00240801aab002cf4801808000ef08002a10121a50066080045d012be8809c081071500357080620844b0900007c821c08018f5001ae480346a40dc0012038088000608012c10db99c801e08000e317baa080ec08000f1010018c03c080096b009a10803c080077309c47880b808cbadd00001883200802dc7002c68810e035474024c025eac00527d4ff0001808155890004208006080128f00186c801a02c7e0003c281ba8002808001a5afb1f88044080af2b0030508052080e807002c4c800c047ed4005a,
  0x322d4001a0800b1b001b988292080b46b000f0c827e080554f002eb88030080080f004598801e08009eb647714800a0812be9003fa880140800c77014110809a03290400120fa0c8000880ac38000602b5640024032ce4002808001a508002090cafbd005c080010f094aa48114c59ec40096080582700cd8880dc03888001f808001eb0939f08048080006d0b910080420e40fc0012026ec8002c08002cf01d0008096087d79100014c806002c3a4011208032f901e210804402339802500802359000a38809208078dd00103c812406cc3c013a0800a9f005008803c13ffd0003618baec00782a833c007008043a5004fec80122fff7000b0751c10005a31693c001e0810975000ac083b41a7b4800060b56f4003408001fd08003d702b05d0002080eef100026080160821bcf00009c808a082948500012080e408021730151f880de082b8710003cc80b610d2700166,
  0x1dbec80030162448014a191374000a08025190020d0802a0802eb703d41c800c3805bc00241000017208f14c0303381fc00241d6a0c009e8bade800ee080011b0bfff480480817701002a0c80329ba8780016080064d07476c80a40801f7502432c804808e3791000064804008041cb018654807e0800dab0040388050080043f004df883520abedc00981cae4c011a080341b02950084200800223247ac080161029cc007e0c21a8001e08039af0014ac806e577e80006408a588002c0bfde0000c08118fd0003b8802e0805111000ce4801e04461000184e948000080a2521b00001080163bea6400503b0e2400360a0c831000008804c0d06200042057e0400aa0afca8002808000590800493037fc9003606ca440036109da0008410c9f8021e0ba1b4004c421c2c001a08001fd007910812a3c447c0060,
  0x827587000680802e0800061118b6c8018c778a4001a08424070002c0804c20a1f8001e08006a100597c801e1348500050080008b080063d01bfb101c64c5174002a08004cf025e90827608095e30040748008080b9cb00052c802ab937a0002a08001150ab97c84fc08036f700eb2c810a05788000280800d81001470809e08004cf053104802808090730073ec8014080011b01aee48010080133737e4ec805a79d3b80020080042501c868807808001850ac05880340d9650000c01e0d80042080003d07bf848044081829300155c80601132b4001208004eb007498800a050c6400c829cd94006008155c30028fc8022306ea0006208012df06325480a2032c9802d00807aed002cf883b82e9518000e7b77740192d00c280018081f9db000568800a08222cd0013a4803208931eb0000e08010080002908000471944c100540809bb1007758801a0fee0c000a08001bb0b5d10804a86d5fc0012,
  0x80b573003054808408024af000bc48006080028144ab888044080045d0961008018449f90001208011a72ed63c807608033350249c080a2399b94002a08be78026c0b735000300f54b0003c24c3b8003c42d600004608003770ca56c8030223c44004208028df03e1f08026080b141004fdc82ce0800ae7030c78845e46ea54001024eb440026053a80000c01dd880022184f740038080992900a75c80242ae39c000a39ad280072080016f303894803601edc8009605b58400360c65100014080a32b0004a8804e08005e71b59cc8046080178d004ce080a408008e91d2ef8812c0805567002c8081149095480016089d06f00008480660b1060006e024cec012c0818a4f000274809408040f700c99c83d24880a0002c17213800a80801aad2048a8805228992c004a08022db006580807c0804451000af88080141e780084,
  0x803c43000fc080380522b0001e18a81c0532080023306261080a408012790015e8801e080d991000b0c803a08005d100c948802a080022d125004808c9730fc00103fee2c002c02954c00ee9435d800142b8d9000480800c5b02894080183f77b0009a08000650a274480020ac3e7f000008803cd585a0005808008cb008a90805c080023b0196a8806c1fe3a000f608069170002b4807212b410005a0bf4bc001605313000360805e8b000bac802a031830002608065f300778c814203a3e0003c01ab08006e03398c01300824a25000b4c8012359868003cd641f0005c0800e8700f148812a16b384006e080be93000d1881900800b8d00ed1884160cd3f8100000480280803c11006a14803e08006bb077470802a0893d3f00005c802a08005fb002b58803c0831c51000070802e08005ad05e1dc800c03c24c006c869cdc005a0800b57013290802a,
  0x8000536ea8e8802a08000b3016b24825416a7140132080035b011d5880e40826779000310833607ed34002e0800e710037c8800c08000713b76f08030552030001e0ce43c0012080429d0010b0808421d06800265e9c4c03c008011ab001594800c528974000a080009705415080364ecdbc00865ce708002808b6f59000048800c0817671001d108012082dfd100009c803803ff9400221f67e8003c0801a210110408036080076d32ce8c803e08078530001e880dc08006df01f9e08044085c31100018880825bc71c02e208000890220b0809687e1b4002608001c90105e880182b8778001008003b9069918805c080a7d100145080e40801e49024a888016760b24006803d6ac00d0d1a66c00146c430c0376557868000e080199703944c801e0800b6f0860008070051660003847e910001c0801003001398801e0800bc361986c80200800bcf009b3c805e,
  0x80a3e70054708058102de0001e02b50c006220aaa0003c080136709d1088042080ba6100106c803008002a50e70dc801608021c1023418805401adf000241b934800365e856400c82a881c00400807dbd006ef480325405f802800801a6b05c3e8800208626bd00019c803608000ef0492f880066ef3cc003c08006170060ac80060a1b58000408001bb139f80809008008710127208090080028384024080c80800e7d050110800a08e200100005481640808ac7000d54819e089444b00003880de08acebb00002c802e01ab80001206b574005497da5400e408006b901127480fe08012c10d919082c4080093509d9a881426a958400e0080024102516c8018080051b0c5f5c8046080232902deb8801e1ceaa40044bdf8bc0028cbc6f4003e08009a90026d88030195de80004303cf0001e52f86c000e0816dc50006f8802804b1c8004208027b9025d4c8006,
  0x80eac700043c800a08009ef93beb08044117a8800b81b19c800440694d0002a093f1cf00001c806c080048b0195ec802466130c001820defc005a673c18011803ead8002008018c1002408807608166db001104804201db68005a130b84041c080fbc500328c80d632cac003506715a0003a0801b410038048020083ee4b000494803c08002f977c80c8012046cd00040080028708004930168910006080457f011904800808052e50154c48028080325900060c8068082b1a500011c802a0b1740004008021410686408042081733300159c805a08009890e6bc8801e080263502928c803008033eb0004d4800c0421d4001a1cd86000520800823a08dec80c84e608c00760802303069780802664e58c00ea01a7a003a0080032900b22083ec371d08007245205c00240352cc00225b828800180440b8004408013690a1fe080400803eef0238e08008,
  0x6d9e0004e01cf7400380800e6b0031f4800a033e40005ca08778001c08005513cb010801a14999c00c408010c115f2ac8086080637f0002c8807c0804d8d0212108240080166900a8f0809608040b703a5cc801a08004cd05c03080840800107032588804645239402e2080e2fd001f68826402b9b0001e08013070016a4801a051b600060089f5c3000020800408034af000dc8803806b10800900800151103028800a5b8e4c007e0800c95003678803806f7e8003c01f6d00048080b92f0019c08060150880009c12ebd80006080446f004d6c804020f9dc000e738320000a082b9810000cc801e0a2750010a3abfdc009a0965f83000018800e3cd38400ca48241802180800089219a5881f6cfe1fc01741bf93c00a4934bc4009a08003a108ae88813406d150000a091f14001e080061f14dde0800208004eb8a1f94803c,
  0xc6b844017a080006d14c658802c054f50003a0310ec0002170b18000a42d76400260a24b8004e144c1c00420804ccd01095880a05e08780008080351701cdc880060800eed001f948042080282100413880123ac2ec000c080c9af000344806a08242b30007088008081451f000a1880180800ceb309d88801693753c008008354050006bc8064081d5c006e059848004818000078f6e1880060be21c004e0cfec000041822f80044080006102f7b0803c097ad3d00002880340806aa3000c90800204ba9c002208607850001c880680800277024938812a065ff403ce13ad9801540800823005d6082dea5ee04007208498a3000200805808004c102ab70800c3877380092090d069000044800c10cb74001608023c9002310808a082395900012c80120800fad010728802c0805e730014c08012a3bd1c002a0e0c9800280a8a68000c,
  0x80253d012404801c08123d30008ac800c34194c00422cc7f0001e142bcc002cbc6264011432ff2c008e48d848001432483000543234b8000a08ee1ad000054812620ddc8001e0803307025a7c80b6087ccb100014080ac1271e800140849ea70000408016080074f0836ac8018409074000c080013d0cf6fc8050080568f0007e4800a032d48000e0213c400220844d2500031880860a608402580384a402b808002c50be04c82e84ed454018c08003df0b78fc80660fbab800ca080008906cef4800c198dd4003007557c002a11c058004e726eac00020808d0d0007788004080026519b6f08024080103912244880060800083080019104c89d00120964080014080425304bc70800a06090c0014591fc40034cd2954002c080fb7d0032d4801208039b30017f0802a0bc884004c131a3c02340800ce353c6c48600,
  0x26acc00080815eef00017c801608001f702380880380245d8002216c584001a0801471187c0080600800a3d016340800608023bf0caf9480400243cc0044080d87300136c801e080044315d190811a03759401980815d490000ec84440824e510008b4801c060e1c00260823c6f001180801e101a1c008aa21090001e0805d550004cc8034279354000e15dc70003c4c80680028714ee800063e0a6c002608003132852b080a60801f75001a94800657f2880018ca63f800f8081576d0019a880160fa554003c08028bb0190ec806206037000760d82ac004a390f5000360800377063b0c8046070a8800060803dcf049f2c800608014d50023a08018182f7000086fd16000240805c05000ea880ac0800e17008700806c080000b17bd8881fa05839c006a0807ded001c20808467fb1802c60341a402f408556df0001b48090,
  0x1c6d0006a0a05fc001e080051b3564608092082258900024480820802cdb00c378805a08006833238a480120314a0003e08005ad0ded64801e744208001c08004632342108036c7da24001a30e590001e08ebc910000448046080771d0004f8803c23b890017c0804be30048c88462101e7c02700800241d0d23c809c01e884013e08005fb06be00803605cb7c002e1d52d8000e08003f1914f6c8058080042706f054805408002510246b480180807a110087848018080004f080022303324d003c09a674000c0806ffd00e904800e181568002e080007f08003fd030c250018080077308008e900255d00320828f63000068803403e76000a80924f07000030800e01d77400f0057554001608003b91e2bf8803008007eb0563e881020362f403a208000ad7f5e408486052974002a0801021054f60803e082529b000224804208013d50f2c20802208008a500cfcc801a879ce8001608003771eda34800c,
  0xb4be4014408042730029fc825212adc002569319440002080112d009cb08016080092500255c800602f14800c6080a98b002fc480a4085fe210000c4802e08004e111ec3881f40800dcd0eb7c081f608008db001e3c806e080008308008ef01d2b9001c0801c2b006b4080180f8730001208001b100cf6c802a08004a90069d8806608046a9047ebc8026081079500010080061caf140040080007102afcc800808038d500466480160373080056064a540142265cc8001201a19c003e0804a8f02505880e40802b7b04d7e08138205b7000c60968b4000c0800c5b0463348016470b2000240809ea10009a8800e85a0bc022e080019100e42080163c57b4005a8610c001ac08d9cbd00002882460810259000a94800c04948c000a0800fb300723080d24156d400ea08121b100193880060800e2164d2bc80740800f0d28d14c800a0800b1b00bc70801808001eb016200805408011631108388014,
  0x2cc54008208007454e7398803c08000b50800133026d91002a094144300000c805a0802795000a0881500802fc30078a881b0080043f600f1881c204a664000e273bf800240be78000cc0800067080061f060cf90036081b5150001c48024082e625000a4c801c0801a93000bdc80ce0803091013c60805208059ed0060cc80800800a9733df0c809a0802e0701747881a6c72e5c00fa08044a5001c08803c089defd0000908074082f21b0000c8801e0800269014b0480840819f6d000854800a080047f0107d0805008072110052f080ac08231470001f8800e0959e40006080ba29001850801c5176c8018e0d41ac0298083d529000354810a063a88004e08148310005e4804003b07c000c086b25500002480083965ec00580834e4d00012c802c083408d0000f4807e059c9000b2049d9400d4020b84000c39c9f4001c080c8f9002904801e449b98003c08025f909fd80801808087b300213080244e7848000e,
  0x80092b00b8a0808e08111a3001e3c802a080170900231080260802f8300152c815409c324003c0915aa100003c83b43566c4005c02920c0094080107b00552c800c02b85400320cd3c000184ed8d0005e082926f00017480507e867400525b0ef00138080002b08002f92a1ce1001e080023384b0dc80260815dff0020f880a083ddf8005408017770051f080622faf8c00840803ec900061c803c080006d08b094800408044db00129c80560802f0b004dc8801808176ad00017880540800a3105d6a08078479450001008003370551d08038080386f00a4e080a66b0f94032093bc14026a08002f5052e80802e0810f3f00399c8044083f0710000bc80427cc358000c13b50000040805ced01684880260b55ec004c080028713d7fc802a0805e450003c0802c0800a1f3240c880c4081708f0005a0803e1894240006212a68001031516800620800aab006d34811e08025cd0d0e1881a6,
  0x4ccec01041174cc01d208003d7015a2082ae123e2400468947c800729db02400a2272130003c080138b383358800245781400480807663002f2480c408144730004ec803e02e94000300808fe100212080580800f2510d31080660800c4101638c810e08000b526e1e8801e0801a3504653c80800270a4002a8de8e800582f84b8002a8792f4004804211400740800a671cc7ec8006080076d032890803c081787900072880581f0368001241cf9402c6af4ee8003008000b50f3928806a0800e950043148170082080100036480121befe002920d286400328aee88002208001af060744803e080041900a0e88004080007f08003c70521d100b6080829300071c80d008265790001d4803226b5a001e60a843c0060060c340028086b53100003c800c08016bd00c1a48030085781d00029480626cfb080064080135d099a80801808032c9016e308038,
  0x2048c01306b89440176520e1000de035b84012608005bf1b612880480812ec5000398803a1afb5c007447a58402704a29f401ea08000251770d8800e1bd10c00100805d4f009a8c80028e0fa80028080076d002aa88126059994001edabef00018a6bf60002a051b1c005a080003b08006170979c90014080e629000370801c02f988004208002e70182c4804e04e378002008002bd010a98806a0842e0900003c80aa08008bd0036b0800408111b3000318806c080003d05cc7081700802e390101308120351f5001aaa7770c021608004c7807df0821c08149b700153880343d0ef0001402cfd80028080001f5bc908801e08064a30193d4802c0801615004db48024023d34003a080153d138d3880069c2ae400960802405091830803ca3cff8004e212cdc009e07918001204f3cc00004080079f019008804e080002f3a38248048,
  0x2a91c400120800139018538801208010a502131480880802a1300bd848074382d5400226f3708002404af10013a059edc01200810843001a1480580800595004b3c802a4848a8006617a8dc004a08006f104b08880d89cc268014801b58800a2080082300ae6c827c080159105f1cc800e03014000402b17c0002c0d7fa8008e089c0b500005480d80826eaf00029480969eb6500032084807f00049c803a080580d0010f880aa08078790005cc80f0095b84001e085eb71000068809a419cdc006e01adc800a2080055d003e2c8042060310003001a4d0017402b77800781b6cc800deac7c0c0258088d96b00002c80e21216080014080c9050004408028080018501b750804206f6840024080326f0188948026126fe8002e097a74300000c80f6080005908000e3059d3100480800043080009dcc6601002a10644c008a08527ff0001f8803e,
  0x8005990134d08026028f1c00760800df3002c88800c03bd0001740802f57007398837820bd28040ed26c84002c198e240040ad89d4002c0801a21001fe4800c15a384000a0800e090626d08008080006d08004250229a1003a18e1240008080052907499c8004390a14000c08048b90007a4806c096cc8700000c8044b06ecc009a08002c54523e880080820b5d000f68800c5893c0005e080098f001a64802008001e702a9a4802a0800053080059302e731010e026f9c00a208000fb080048b013fd1012c082366f0007488342080ed590009bc81f8080028103136481ae082f815000378800205e93c009c1c613c000408000ef01b1a480600552e4001218dec000060d989c001e03e0e8008ab62bcc002a08032590016b0802401beb80018dbf168007808009c784715881280802c3900c9b880362b0dec0046081e72d0001208080034360006a032f7c0068,
  0x2e4f0400a80802d1d005754801408008050505e48024b2abe4001e74ddd800e86b42e8022808002090800527014d1901ce02882403f220dd5800360802b3100a7fc804096732c0096c53df0006008001250800167063031002c560c3800240555d0005e04002c00240ed8ac001808000c103fe4c8006090c7c50000308002080b2c700170c801e0a3070003008008dd0024708016091d34006e08393790001b88018041c680088be48f8013e1a880c031808003df00675c803014b4f4006ea3fc60005a68164c00060800a1300296080a608002f9c6d464808076c0940078080230b0090ac82b204750000668e7ac40048023da4007806e684000c024f9400360800649005270801617e7c4000e080092b0049588040029c88003e02623c001608045490054c0800c0234a8003c6fc87000f0,
  0x21bf8000a1016f400180831edd0001d480121412700044038ca8001008009ef050c28800601af04002046543c0016080062fce0fd0804207e05400840361d4002ab362500042639534008c0802b2708224482c4080b647005b4c80781a7cbc003656bb10002808001df3ea960802a08000b502a98480548d7a1c00365155c8008408b110008008008c3017bd0820a6344740402080043f05d958800c080078b008800801601ddcc00ba0749a00002081135900221c806a082dca70002b88042080425b017814803208017f3008620803a0801391077b5c800c8dbd9c00180387b4005008000c708004d5021ac5001608834bb000168802c08f065b0000408028084bf3b000030807e08003ad00585c801804d70c00421476c0006c0803f3d036468807e0800c0b00195c8038080fd9f0006f4801c64dba40038080030102b4d48024080715d0028b48004,
  0x8a614002208006fd003648801416cc10000408011fb0046f8802a0809535000954802c3e1d4c0040080ac6100726c802a0802ddf000558801a1dc9b4003a1f5d80001a24d4cc00543ee114000a4673d0001a08107650001ac803a084c1fb0000d8818208e9ac041201eb4000184a9b50003c08359110000d880740800c110a78f080be974d0c0366080002508fef880362c1e7c000802032c002abb57780058080060704e46880020809c2b0039ac80b2033300001a080b21500023c8006c55ac000465b443c001e08004c706a0f8806e43fa9c0078063f940058081dfa50001448026041f500040025e30004a020f7400100800071024204801214ede8001a08006552dee2482ac530e4c01320802359004468807255f45c02c40802afb00c47c821c0c44b4005acfdff00130082142d000270802c,
  0x80019101c38c8012080002f08000c107f9e100500800305623680819003d4a0012039d7a0002c03d4f8001609559e700000c80560800c77017c50804e080a91b00041c8024080223100388c807c080099b0c798c80020800067040f1080ea048c44001208218690002d8805a0806571003ea4802a062c300004080201b00112880484fe8b80044547030030c05ad780090080a27d000f38804c0803e110119a080427df88c0180095bbc000e824980000a024ef4003808024cd013294802e080033b96d1a080ae0252fc003e040ee80018057568003a084c6cd0000fc805a1f1130007a95e7e40012162ec8002a02494c005a0801f85002f50819805c7a0001e11850400520801e0b0285c0800608045a30006cc8086080da7700519880640802ce10013e08024019848042e080074f009fc481a4cb8a5402386432cc002a01a310004a,
  0x80051b013ccc8030255d6c0018080006d044b54805208001af015c00812c080016f080019110afe9000e080b5bb00b984807008005510161ac836e0803a670005b0818a08016af22c10480600382bc002a2d62e8003e0804997007244800c080a33100074c80102b6524001408024f50132a4805a0811167001d38803680560400ba9896a800c0020858003a080543700030c8102080001d08000fb2c6041020c0468c8004606f15c013808008210027e48134086081d00012480240804f75002c148082080356f007d8881b24080f4016e04d708004615fd5c00540805c0f0053c4805c5a41240010067494000251bee8003a08020630fa88480360801247004c3880420d634400f813b314007801f6ac018603ff6803a61fd604003e08012531a2c70800a1f232400380800c5f6f511c801c0800067080032903acbd0048244c44006c0809faf004c4480361ce780001e,
  0x8006fd031a108044080015b0800269014db9033008060bf004a1881da336e74007e080049d0da99880b47b047000100800a57992af080180802d4d0033c080e602d2b40058080009d1011e4803c587a9c00480214d400360800b5d0077d0812623712c00380d660c00f00800755128d1c8066080003b0ca5f8808e1467b4002608011fb03c2808082bac8f4001e080002f0a35c0810408053f30095d880540800419004e5080047a5128000e080229d00782c8016239040005608008710d5a84800a080052f004380810e080017b0384b4805a033db0001254eba4005c0800e1d006004827618fcb8014208001cf1ec1bc80ec467a040042032698001046d7780066200dcc00064f28700006080163900138c804e0807087006438803c0800ffb0da7308110083b7610000b0802808009d911868080600a71c0013807c5f0008405fa48004442e84000c6,
  0xbbfb30000c080004708000950ee1890002082fa5b000094801c080015d01827c809803584c0102080023300d3b8805a4c6d1402920800dbd02e4d0801a0802b3300821c805a080eaad00528880f69fe354026404ccf40034b122ec00080803bf50017b4804209efa8004c02d540005a09cc3ff00000c8036070e60002a040434003c08000c1043b8480542478e4001821009c00660819fbb000a50802a0800e57244a1c810208020c500bbf8817c08307d50004608028080023905cdf08020080a3e50069d08010080410901dcd080420810ec50000fc801e5eb6f0004a08011c500c284818c02e8dc00040801421031a648006080085f001f5081169876f401c20800359166100800a0800dc702fbec80260806f170092e080580800241047eb0802a0803d73000744806e080003d080035b226b41000a03f354004e08035bf001230800c0804ce1003d68805c084bc550002c08010160ce0000e080a243000374803a,
  0x8006bb0049388080c8640800240800cf72c54b0802a08020111683ac80a008308b1000a14800c03e61c006e02c648000c0801bc500233081802a6fb000d808001a323b3a0802e23d174009608774a9000078801e58b63c0002051da8003a076c1400121c15800230c14660017220013c010e879ea001ec08363f500007880780801655052e18805c288da00034080ade700c1388056080008908006bb024465000c082bd7b00014c81001c38b4003e080614b0146688028083e813000078804a08091c100032c800a0800277014400804209054c0068143bcc007260b8880138080b8bd0002088036087324100005c800a0807af900169880ba17118c033c32c15400d812bc4c00300863a49000114805606fd70006a080011538207480082a374c00600806901001fe4801603eb2001740802d0700067880e6cca1bc000658c0600028,
  0x800067064df0811e10ce3c00660834f870000788170080063d0429f880460d9d040020bb204c001e08009070a6b80803632148401720801f9d0165f080b008000ef9e4ad0800a08024bb072bdc801e080181d00618080720230ac00262e43900372aae65400a00805ebb002dfc808c0806a7b00e08480301165f4001201c430000a08008690e2a04801208007550022088048080015d00b8388096080124700af8c801e080a12900546080481568700224093e18002827ba78002a080383300408c804408005150068ec800c0c5164003a0fb4f0002019f81000dc0d77180012083240d0003fc802a0618600012083c3850000b480cc028194009c080024b7323b48014228134002a080047f0310d08016080586d0003248074082eaa50009ec805e0800a6f00b8e0846a080030108003c701a3cd00dca3bc0c00923adf90000c080072701efb8806a0d5a2c0006,
  0x440fdc003c06a8e4001a0804a7d01da2880a602a3b4005408261110007d485e208537c70001e08054080024b06b598800808051cb00105880160401ac002c0800a93009e448082080678500b16080502291c00060080074b473300801e0815e450007c48042053840008404b838005818a3f8008477c2800062080073708009350023b5000c080f9cd000b3c812c48197c0066080112d0ee88080a8080c42d000bf0800a060e4c00380800fbb0b2b8c811819cb9c00320800c770530388138080017b327f0880fa080078d02fc4c805c08007db7f74ec80f67f267000ca08004d500e31c817003623c005e2e3020006e080038b007bc4807654cb58004808007f7461ef8826a0800067080035502466d0018082fa7d00084c8026080c59f00077880120802c77000cbc803aac6aa000325aa8dc00ba081187f0001a8823a080d757002444809401dc1c002014d43c001c0a5056b00000c8122,
  0xa3cac800527a00040452080332b00bd20826211928c0056096e9000421fcad4003c0800a6735758c8004080b119004b9c803891ba7c0040190d4c001239b7d8002a1ecd5c000e02714800166dcd4c0014d34a14001601b3a80042080465d0009e4806002fb74001a14cb7000120809917003b848066082c5fd00014080ee5f982c00aa403ed0002a08005e7145fb4803a0800095022bd8802a08001a32eb9cc81ec080cfb30022bc800225af9803940800dff015450829c080330701ee68807808001eb1403c8800408000290582c080323500a40012080cd9f000b18804601b594002008229cd0000ac8094790dc4007208001010125a080080804135006bf0803c4fdbb8003c08040310026e080640806155000b58801408009430038f08030080061141f5f0806408023330577388084080236b001bc080083755f001ea1ea4c4006c,
  0xc3f678015208005db11abfc80285fc364001e03d428004808026f500301880067790f400560ec8d001480558600074032a38003411c790002008006b93a229080e4cccab8002208453d900033c800e0800f3100f218800c08003f5284dd080303a0450006a080077903b874804e080003d08000a74405810020080063d00a34080040a7448006e080637d008bb480100800b9b002b14803629ff7000a40802fd107c6d8804817db6801f8bd0bd802620b39c4013a08179050002f0837208002a101747480100800ab5022074802a080076d044928801e080006d02073c8042185e0800024a6794006c0846ee5000134802a0802a6b060dd880041800011591180c042810024001e080260b00c6c0802a1cff14002608001bb08003730348a1001e080163d032e4c801c08037010012b4806802c794003436a55400080802ea300090480ca5267100038080179b01c660803c,
  0x807fcd000b54801c08b7239000024804208068b1004668803808000b308003e502172903ac0800493618690806c08006b9015c78800c08005bf0d4940808c3385d8002a07fcf400241e8c0c00060814107001d8080460801d6300fe1c80080800b9901727c802e08008ef024168803e056464001201da5800c408000c70acf20803208016b507e364810e08008e104a3e083940800f29000f78802008011a700398880820801e4f01fca4802408248d100018c8024085fecf00006c80260824703000b7880129d231c001c4ceaec004a054028026a080247f06f6bc80fc080281b017e348064081370f000594803e1829f801202cc098001c12d0e0005408019b102e398803681d59c001408455bd0001ac801604ee5800025a681400a8092414003496b9ac001e1815c0000c0807781016668810a080030100edbc80220804dc900099080c6025e840048060dd400ec0aa44c039a,
  0x802531001e50801c65adc800420800191080022300ccb5003608000ef01234880e60896f3d000074802808002d702298c818608001c1029a0080240806713003a388116080746b001c4c8034082fc6b000054801a08002690842b08076080259f063e64809c0800ce532fea480182027dc02be080658d017160801422e818001e04ca54001e2b8b80000a085bd4500012c803e08002ab19823080880802c9f04c7a0806608000bf080025f0138e5011608006fd00233881e60811b670002fc810e0b0c000096084ac5300004c829201b390001208000ef03bc7c808a02c868000e080028702a7cc801e4512e000280800f59205830801a3d90ac001807114400d00801445001e3c80f0080454101703480f80954c9300002c80720802513067378804c10d580000601a604009008a0de700006c803c37386c02fc04af8c000a04eab00056158a04000c0801c1302515c808408091db0047e4807008003d1061c448038,
  0x910dc0001e0802c230c2d1c800a16e450003c0800c83121128802c080983b00512080be1aa4bc003c054bf4007808000f10800455028a1d00360800dcd00c570802a0807f3d010fa4813e08005c900cf0081381257f000a20805053002004806e077570009c0ae75df000008803608040b10013fc807002fa24000e3e3bd000480eeac0005205a98403960803fd3004fb080540801af319cb18805065c2a8000608044c9018d1c801c02a2340056af22c800600d149801da076ed402864610b800020815a57001ebc8010080094f55f4dc807ed249c8005608026dd00c1fc801e080457f000cd08054081721b000cb880240800a3104aec0806665fe840084337acc000a6753a8000e0804de100d63c805208007e1048dc8801e08006fd012174806e2cab00000c805d78006c0804b3b00893080f008000710f8b10801c74aa9800840801f4b0c0f308050,
  0x168da000240802831008ab880420800bc3001694800a0804bcb0012c0821c082c01700007882c40800029323400800208a1b0f00006480123deab80004080033d109830802008004930046708010074310004e0804c790013bc8002080030100c670801608006cd0165b48050080011b080013d00efbd001e0b293cf000008804c02feb000320211cc002208008dd0446288020080001fcfaef8800a8b2ffc00120800c6d0ac830802a020034004a084a10100005881321972ac012008021c11251f4813818ebf4008a087c5af00010080600cdc40058853b0700022068acc00420802a55035c58808a080a4ef008274801a080125f00a060802455ad08001c2008e0008a080303b01791c80180c9f3c00120801319005688800808001df080022d0572d9001ca3a4900018080049d048b4080840800dd3001188804a090c6400d60814129001788808c081531d0003a080ba08003c70061b481140800bf567967c8042,
  0x53084040008a951d000024805a08000fb00ffa880bc080f9b900016080420800089043264802a08043570035988028080177b0205f88014070b700036310ea400a64667e800620800d2d0070548054097d46100001c802a22b728000a08001071a0a0c808005914c002a0816d290000b0801c087a8cf00004880bc2c7a40003097fc60001609414c00500800295009ac480700800517110fac818c080562300060c830e08008a5040100814e02c1cc012208005bf009b2080720800b57015e6c807052b1ec009e747e2000421e89540012036188002e60602400e603a9f0006408047890040f880060817df10000cc800816a48c005808004ff9222b4800c08016b50e942480b00800e170018ac800a0812811002cd0807a026bc400c603c4f000164fc5cc0012080001f9f5820802a1d6c9400202b37e4009608002690584e0839a08003a900897c8266,
  0x8031a900160480a8059e3402560806943000db084b2080010f08003f101ecbd0004080280d05151c80560360880028080115904c2488098021658008888f6380032739b4400180e12140070080092b6abb048008039754000a08004c77bbe50803e01ecc4002e080011961c308800c08000a70800137164821006017bc200002087449d00008c80a00807faf00a80c805a08527ed000168800885ba18003408220610011d08026078c5c01da0b89f000d2080341b00e7dc81ba03e9880018080085d05b818811a2c903400c608004bd013ea884f8080049d184458800205e034000a08005097be5e08002080087104258480120803419001fa88030085158d0000c880360800449ca8bb4801001e474001e206d900044080de590022a8800408024bb001c80818c019d58000c080065b009c90808c081aad3000208806c0801a2f000ee080183afa5000660805e2d005f448046047bc80146,
  0x80cd1f0010d8801e1f3144001e081e5bf000940810c08008e901cdb881b863594800e8238b18013e091cbc006c081311500035480d4081898500166c8054080a2290006ac80ea03125000ac03c7f80002db2e6c001230c730006608004cd06f32c800a0a5cf00026080033501be54801c0800dfd00611480cc0a1ae4013808003e54ccaf48056049318019e080415901d15c8004064194001e080199702ee4881be138ff402d003754400f60800f7f00253080361b82340022abc960002408b378900004880ae62025c00560800edb608e90804e178c6c000c25488400040821ecf00009c802a080541302f1c080964de20c000c08001bb05dc5480260804c01011b70801c72f16800180800fe90131b880e4259680010e23148c0020532364000a12b910003c0795d8002a080026b0bb6bc80543a39bc0068,
  0x284ebc00320800f250866c08006260234009408000b5080017b151d35001e080026b159390804e080067f19e45c8014080080f00625c801c08008153088bc8002067b1000281800005080005338f4010012080085f008454803e524c200046080008b066c24803608100070004088032082b70900038c804e63197801188e2f18003c085e90d0000c0807801b2d0003c081607f002028807a628d2c049014e974000c07178402ae080c2bd000230801205cbcc006a151c68000608005a700d94480183fd44c006c31898400120801307000d20803e08490bd000464800a0800ae51a78d08002965bc4001e538570000410951800320806c3500acdc807212f280002a9d0844004c74bb84005a0801b3b0286e0803008000430649808078080baa3001530800e2a5434000a08004b1015d20802013cfa00046080610900062481f83346440084080166f061cec80f2,
  0x39b4840038060f7c00044c9b84001401e0ac001e081574500029080a6080050900abcc801808093dd000b3480420a2b70006e10a28403d2776830015608026530008fc801c0800c95036aa4801e01e9f0008c080cf0b000358814e080041b0072fc800208009f707d94880280d1ce8000604b744000207376800c401c950000e0804fa50031b4802e02b7e8001a9ed55c001c8773ec00e48920ec001e911568004e0a8c24002008168ef000154802a461b88001602a924000608031ff03606080960801f7b00675c805a0809f950016808066065afc00480801597094adc805608002ef15c278807008089fb012018836e2abcb402ca4f4dc8000603f19c0072078a58001c08001cf0dce008078080007f0357908012088de1d0000b4806608149b1000ae0801206a3ec001e0800d810aa640800c0802aeb008f288042,
  0x39dc40028080058102d1bc800e08f990000c0804c79000b988028080028d16edc880320813fff00280c8030080064d0028ac8102080382106e1e081065b1e1400060800095041f88802a080030119206c804a975e60007802eb70004e02e59400060800977002018805408005db01682080300804a2300140080540800b23002a988010113a78003c0803173000b4080de54453c00aa0801d870ddd50802408009fd0a89b8800620929c00180803bff005cec800c035e94001e037a7800040804a89001050800e360ebc00280800b3f019c74800e02b618000a0801625005a54803c40c08c006003c174001a9c377803a0080a80b0068588230b5e128001e081794b0003dc810e08a8f000ac0802e3300a968809208009c70124e4801608016c3001cc88006080040f0050948096080f821000330803ca41af8006e0801da700182c81ce08001010800223099201008a08007090acd848010,
  0xbb72e900000481e409445b3000024810a0fad8000ac54922800480800517029868800205e384001c082ecb50000fc8026080037704c450801e0801517009de480120803dab000c50800c081d5630001188046080064d843474801495f25400049efff4000e0b794000540826dd9000548803c0800599030d6080ca054e6406549dc464018c080161300cbac806c082ebeb0006fc805c031484001e080023301c4808052243d7400020800b6f005b78806a081a029000a8c8012080217d1203608090026640001a08048b90004ac806a08001670428e88014237790001e080008908000c71b389d002204df1000ce09e48c001001a004004e19c7b8003e080010149fcdc806c080963500716c8066763bf8004610dd6c000804c8340024a0ae7c003c080030108003a10077a50054081bae5000764810005b13401080800d012264f48372080a3a90005a083060825b9b0005c4802c,
  0x48d598002808020e3073a58804a05bfc40036216db8000a081d5eb0004d48020080008b022bf4809c049d2c00781a5b44001604ad90001e080749b006d5c801a0249200006080018d5fa64c80b808468370000cc801e08017270d177880aa0805803001064800aa4cc4000f208038e10028dc80580316d40138080540d00ee5c82c0192a4c01ea08004259ef56881a0080316104814880dc08000a7080016103d3b100180800f7f06f84080720801fff00dd1c800c0800cf1016314800237aec00052073c1400a408214ed0009dc80901044640016b310a80074023d2000f0082504f000140800408014bd026dd880680829b190002c880460819a1b000114802a0800029080002f1b3d990062266bcc00043105e4001a63d22800101ce7f800320800199422294823e08034e106dde88464388dc00046080281f000ad4806608001bb0f8aa8801808001f70677b880023a5f34006c,
  0xabfdd8003408190bb000d50803008637af0000f0800c08005ad0458e88062053624002808001256bfae48014083dd3f00006480460800fd9001590803e33ab340060b5306c002a080165501586080e408000590800251053e79004c029dc0005008c1c0100002080cc160dd80046036b34005a080cee300058880c03160c800e608072cb0002e480eab504a8037e0804dfb004e7480de0b89700148080122b00dfe0802c26a848001c08008db3f2eb080360800c6d1d25b4801e0809881000a088014084cb2f0001008006080011505f3d4800a080001f080008b1784a10066080338300ee2c802409f739900000c821c08018c1006bac802c0872f7700004c801c08005810041dc802a080025f023a9080140802d43060a88801008003ad006d988056b42f14001e3ba980007808000950548908064080619d010b1887380800cb90040f8809e080100f237cec804608003591bb430801408746d7000028802a08003d7005cd480120802f4b0018108054,
  0x85b495000140801e0dce4c001208007db96dea0806a080151732adec8006038b80001e1ad7a40078091e33100003c813808028c105ce8c802a04b81001d014f1d0006010e9d000964cb8e4012a0802285000f908368080018d16fe2081360804625000d14806e0846d230000388012082ddeb0003bc801e152d9800060800f1700162480a208002bd01a108809609374c001c019f44000e0800f4729e55880340803419086a0080060803341001a04803002e4c4003852417c002e1b0eb8000c1b2490005c080d14100542880221d91b40002328b10000a0806fd301845c804e080009d04e300821608008c30a505481d6080769f003058800c0807e7101663086640886dcd0000788020083fd57000038800c17b0d00058080060d56d54080120899b7100003c803208147d10007a88048964d48001c8a9d50003c08015412578f88014080b141000410803a080009702784c8002,
  0x457f4400380cab4c002e035f28002408000bf08000d31a17b1003257731c00360805bf100094080a824d25004baacb54c0012080d259005208803e9cbb4c001608008e1051f30801a080fef300024480ca0889591000108807e925494000208007e100ce18801608010870bf6648062080035900980880721e0364000408027ef001ecc803e2f3d70001208006df63e39c802408017330027d481680800295007d8480e4466574000a04e5b800bc0801b25109780806408006550124088012081600f000bdc8002080954b0072108028365c40011008167ad000d60816e08003df00cf8c81aa080af330001f080d2080cbb30001248040080052700a944804804950c0018083904f0000e48012208878000602ab4c00060800443003ab08030219a50000638c6640054080187f0020c48006080018d08002b301d431004808036cd021de080360800c7707bf5481140801cc907fcec80de080035b1028108008,
  0x838afd000144804e080029500d7a081b202827c0114080006d0e5fc48112080c4b700117082180800b6f0ad5c0822e080015d0b5c7c806a063b7000143c39680082597e340042080017509eca0800808004a90071b080960622cc0040be9d0400140801b23013da4802e08007c900f2a080185d1ad000780806b9f018900801210000118a96848030081d395000114800e1f0fa00052080210d0062f480180800dd50bb95c801a331ee80024037870001608003d100d83c801e0d01e800a2080064730cccc801208017bf0078c0805a08010a313a82c82b80800065024ccc80de08001070ab720808a02f39404d4bcf3ac0012058f80001a08005b30085dc801008001c9608c6480b008013c300977c804608000e3daebc0802c0803631000d1880600800e210a8188805a02a1ac0012050dd0002e0c3174000608006cd303d38800801ec68001802b8f8000a258a440078,
  0x80352d0013e881ce08002f53b4dcc85fad58c4801bc080033b005710802808073c1001080800e080224f000ca48016079c98000e02518c003002d07c0058080931f001a048066020dc0004e3dc5fc000c0805e8b029b5c802008ba485000034801c03d134001208052eb000e10800c08013c318d57880440801c190d8d10806c472568007c0806899001c80804e08e817700003c801e08001910324d88030080130712364880062cf2d4002c22ea7c002237f7a000120805827003c3c8062089368002e0801e8f010e54804e080002b11a84081980836bb10004b08530080035b0060b0804c093247f00001880ae08034d300627c80f2080069d0665f880540a7e7000c4080017b65da3880900de018001a08008bd00ad848054334a84001e0d2110003001b3b00064067a58003c0802ae3017e50805c080eed50011388004080033dd269908060080061f09ee50801a09fe5c0070,
  0x1fad9c0062080341b07be5080340801f91038838844417a7200458106510002e0dec24000c094b3a900000c8026080015b05bbd0801808003b3013a8080040805cd701cff880140800565209fb0800408003c74311a880b00800d8d0711f88036080082785d344801605751000060323ac00900800e7101608c81680f389400240853ae900021c80260ab340000a46cc4400024c87b8009a080a12f009edc801a08008e1014b40806603f314000608166800060e4be40030237d1c01f008003df01203c81fa33527802c20800607069ce4803c1ba0bc000208000df49d738800c52da700004080058f02c9888038508618006a08028f70007bc80680203a4003672eb4800040802fa500678080780800ce3020910803808273890000e0802801e570002408001e70108188012d39bfc006237a5a0003008005d1bc90c080360a4384007e,
  0x42223800b60803aa50223e481a8080082902aa2c846a15bd9802bc080067f0251a0806c0800dd5362598804408006178e5d008018173930004c080015100d72880080802ec3028b388082080040f72de9c8086080c005002c18803a38ccdc002021c8a400280801367000ef480ec0821e450000c4800608004cf10e3b080466fd5540018d54b6c003608016e505d2588020032fd80006316eec00760800065080010f1571d1002c2b18e800a0139c08001208051a70104dc80020344b0002a080154913bdb480b4d78cac0766150ee80032ba460c001611c9e8000c08000a708005b301a0a10044080079f554df8801c2b5ae00018080028d07e99080080806a930019a08018b3b4500058080059f003000808412b05800b0097a16d00002880c0130e68001c0803749006ae0802c1cc76800c442ea00000c0885cf900004880080cf7d8004648ed9c003c,
  0x800a67058a048078335154000e08002770ad600800619b754000601bd7802804c2c7801da080094f0020648008086e90900018480120800bcb94610080f008090b900226080a07c4ca001080806a8d01a5b080e413c1880032089670f00001c800c0248b400820803e2303b3888036080618b02634c803608033350902d080140801541015d78804c2b0230002c080690100bea8808414db90005a080336b00109480760e7e1001d60953740222082d0fb000400809608d816f00004c80161250e8014c0800e75001010801c087fd1700007882b4080095f7f2610805208ee6fd00005480380803ff100a03c81240809a9d000b1c8032080010f764e30801c0807b3b00052880140802479020b70800408001cf098e38803c4773f00006083cabd000474800208012b9056bc0805234b324001408090c1000dc48040116f64000c29dccc003e0440e000c619fc1c0016086a5bf0000d88060,
  0x82818f00014480180801f6700501c80200dc48c00360b9828000608026d506bb7c801e08001cd04a540800478dba80042d1ab94004e183f1804b80ff39800580803469006708801a50f804001e2555d8001045e2c800200a2023d000008802e052cbc002a080042d02d16880302b7d7800fe0802719002624801e08012cd038920827c08093dd00053881fe0801f91001ed4807008be2e300003c8014080310900049c802208027b90197a0801217a2c400420a4e68004808008dd025008800c080e0350058b0800808007c900b54080900802c2f097a6080040220f80048080019900f7f8800c08001cd03a1d08044393c5801845d276000d808022670135908006080037703a49480260579e800060802dc70018a4802e034710001808005770060c080440857ca3000058822c075de0012e09c07c003008007c30938d480220800427080048b00426100140c72c80016,
  0x804f9100c8e8802016dfd80012222bec003408004b102f004803c0857c4000e08d81b10000388010023178006008000970323e8803e08005a7017b8480300c862c001e082e95b000230802a0198bc003a148f98000c0392d00042096126d00000c801ea5eaf000364c3e54004e4ab57800020810e49000d6480422b71800070080007f0d9260862408006f1008418801a022a5c006008590400040801a23000bdc80604021d400380800de50028dc8054dc2fac0010319aac000c27bcc400020832b25000128804e080094f5655bc802808053b90008948006080e39f0003908042a59234005a08002090832f8808a080123102211c801408004a303f9ac82460800ae526d650800a05627400142f985400547425f40054080a603001c9c80580801ad70947dc84e25dad900012034244001603c000003208024d900152c801c,
  0x8000e5051728801684e784006608283b50002a08044080019903b588800c081fc7b0004408042081a177000b7480240800bfb045d7c801cab6dbc009e080004f080016f034d01005a080141b001c8481ae08002f504b69082820800e2f002b8c80ec0825cc700007480ba092017f000020808202c634001402801c003c20078c0006c39b5000a008000e901fd1082600c7490018c080060735cc48801c08009ef03ed6080122e953c000c080074b9a89e480020a8c200040082f4250008a0806608001a503bd6c8002080253d023e3080100800455004710800c080018508001bb03f049002a65b35c000812a78c008a08016a9091a6080ac08001af02bae8802a0800c91945d74802608007b547597882442b8ae0003208000e901688c8078b982dc01ce080a70f00b51080640807e35015ca884e20801a1708561c802a08032e900139080225f21940054132e04007a21701000460810c9f00050480300804bcb001c44801e,
  0x8019cf00173c804c08004e10254f48030080179500e30480200816c61001c34805a2b5c5000a8080009508000ad0908c1002e087e6bf0000e4805615b4b800520385ec000c0803c8502bf2c8026019bd00082080191b0e0c94800210847800423aa624006604f168003c03a5e0000608030790004dc807c60189c00e608362150002f0801e0256e4001c353d2400ae08a2c670000c08026080e1ef004d2c80c0060c7c00600807a0f00ff64802207a4300068080044307226080400b56e0027603024c0228044ff4034e0800209080033b008a49005408023b107ad6080b4080003d12190880080a01adf0000088012080017f08001e7012e6d000c080022d006b2c805a080ab4d000c688010063f78005a0800eb9008f94805c08017b9059984804e07a3300054c604e8005a080052702a9dc802408067bd0023fc802a537cf8006c660c4001ea073d6401fe08008f90508b0808c,
  0x80001f08000bf39348d4038026e04004608071590001f88012384f5400aa0219700088080015b00c9608032130d3c0006080009d018af080102e32900030037e3000563c292400940839d0d000084801a21ff28000aa065e4002c021404006402d5f4017430c264001a080224f0135388058719ef8047001af0802ee06acf4007e08022ed00bf908004c713b8005608000e5080014b05f17d0016173df00032093d4c009606c640002e3a2ccc000e08371d5000068801c029130007a080325d079c4c806408003b3068b44806c9a133400027615b8001c2b2b4000020802d1d00121480120806037003688802a08002a5080059500bbf5000c224f6c000a4978c8003c0e75a000720800d030174cc80bac5abb8002607387c009408002ab080031300ede501260800aed0021788234066f60000c08000530ba1088446,
  0x8074e1004c34803c0ef1d40064080141b00156c82e2562b6003f016c08001e2080151f0a0e74801c1000071148eb480560ea8d80040080b3450015a880742fc870001008000350800407063e71005c0802975000ff8803a080064d062124800c08003f511e3a480620803841011918800481d74000440801b650388b8803a080772d0012fc800208000d308003d70259c1002e08004ff02cae48020080876b00166c80a80803d97001474802a10ae000036082644d0002d4806465f01c0060035214006808261f700023c804c0854a030000b4800e080510b0397b8808845e8680186080122b0f41dc802c0800b4701e694828008002ef00941485640ca3bc004a048338000c7df6e0003601c4a40006054cb8001208046f901ad4480360e7718004e3e5d1400120800923612b38802e1e333c00120800683015fa8807449b4f0001e083fb690001c4800408026b300620480140802aeb01621c8010,
  0x109b60004e080c8e7001dc4803c08011a7008cdc800c08b705b000054802a0802afb0012608096084024d00006c80380806ca1000ab480720818b57000ce08064080654b00e658815288f73c006004751c000a083d463000060801808009a90ac4d0804426ebe8000c0be1b001320800a7b002584808e049890004808000f107dd0082940801d75009dc884260800511af95cc802408011590087b48044019e64000408000470474e480060800665004ed8801a14dd24008a08026c3010f608012080075702b2dc804e08003a10459e080460800527344f1c800e08e1643000038806c3c13600048083d88500011081960800aab001c4483300806f9d00f534800ea13698002409d82000120808843000efc804608003e509acb08038080062b016880803c1184a80096080229d0c6cf4804808030fd02632c803a080f1af000798804210a2bc00125bdaf0006e024b2c00484c13cc000a1c75b00026,
  0x1d3874004a027ce8001608027af00366c803808456b50001cc801e90592000160800053462bdc80ba080015d080042700f601003608005812dafbc803cd991f4001209bc58001e0a06a400a213c2a800b4081dfd7000570807a14ec34001209d688009c06b54001e4080af5700049880cea0b74c00ac08003f10c9e6481ec080078b73d7fc8278030b8c01b4080246b0309e48030041934000e36c54800163037ec00360807dad000240802a045984006c08001e71b0e64800ea641f8002e080b22d0001bc806e080065500fc4080480805b0f0063b080540588080042080beb700a38480120807f31000560807008000c1c8b680802a03102c01563cd08000bc0800ce3051ae8801608001c10599c480260800709170d10804e1aabbc00300258c4000c0800d69001c34802a084b679000358830c08a71001ce69036400b8080018d080023b063dd50072,
  0x801d5314a9d8803008000430b7ac8801e08001af08001d301b8f5002a080136d1027c8803c0384f000660bdda400da08002f9007850808a08064c700043c805a019d0800962285d402be16abc0004002acc000080800139027490803a0d488c00960800821004470802a08113ab0001d481160280f001723188dc017a08188a5001128814a087338d0000548048080035502ad1480180804a0f01c31480080801c8b0051d480160800e3509a188803c3042f000140538a800ae03c6dc00281d532c003e1dcfe000220801c330260c4805a6cb0e8005a081337900018c822409ee840060427f6401620848d0700003881028bd42c006c3ac7d4043859169400160800241080040900f4b1000c0800971555768800608008332381dc8060080028308003d1020dfd0054024f9c004808001f300c42c803608011a50aa2c8801a5a97f4003a02ba40003c2178d8001e,
  0x8001f32e597c805408001cf13816c80d204d7d0001602fb4400fe255fc806ae08000b5740ddc8114235d4400420800761003980800a08010c90808a4801208003d7003eb8803c0800061031350807a080401b01e58c8004189f540030080357d00a1dc807a0800d2b6ed380804c0800259080026b00a1b9000e0800ddb07096c805403959c000a0809ef500b9108018080092b00e5e080c0119760006e02efc4003a080518f004230804e080842300d6ec800c08119a50002c4800808006850341d4804608085a9007440808c02ea180126080016708001eb0a2995001c080314b0115a48066100001d3d4e9880060803bd100d9bc81a42881ec006e036358023207fbb400981dcdac001208367010003d080be08018f503c90c832c080bd410002248036080cbd7001070801e0348a400660806f1100a8e88052080000d118bb4802a08082df004590801a080015d02e6e481380802ccb001574801209b168000c0802e3f000790801c,
  0x406428001a01b364001206cd3000340236b8007805269800020802e970017cc80240800edb00b51c805e0547b0000215911c003a9719e800b00800e950080688018100e98003c0801ca30f4eb0816808000710b0f2082bc080181d014ce8802a082b1f500045c8014081dea50006d4802847b6ec000e1a2240001808005fb005170806608007db336f8c802804ac64002c022414000c019b7c005408006f10843f4802407286c004632c058005060ce0800160800f250174548386aebcb0001008002cf080042d00fe110026080892d001c1c8042b108c0002e01e7440134171224023e08001f701998082820cce0400122095f8012008096d100ca088030080154913e0d8803c08009d980ea40800e0802b27000a6c8016080006b08000b5083b39002608005570b0074802a1943980064080060d5bce90802c0bd428000c080521b0003208012,
  0xa76840430080146b10e02480a8286fa400120800bb7001458802a080083329f1e480146ed91c000c0800a5707283c80240449d400240812f7900247480e410286c002403556c00100802fed053a9c800e0800b6f00c368804008002cf3bb2188048095036d00001880ec0beff000fc047458003403d65000a4080195b000e488024080046900b1a0800a080157f00327c80426f8e980054080062349c3e080180802e9d0007b083980b3f0003e208007bb01608c807806914400300801aff0169a4801408066f50011bc800c0800e9b00109480160d6c80006c080017503a8a8803c0800d871033b08006044904000204c220005444549800b2080d88f00063c802608006791179e8800a060dec000c2e824c001471acc400a20c59b00010038130006e0820fb100044c800a08006f16700208030c99540014a080f2ed000f6c812c0825bd30005f482d6,
  0x8192af00083481161f82600066080052704d60c80125fa1f0002e1779fc00086c03d400282426f4001a6f28c000100935a00074080086900ee4880900be5580022084354002a08000291ab8008018080a93100c270808008004810633b0805208218e700060c8030080de4f0050f4802404452c0002080023902f080809a0802e3f099c9c842e080261503f17081200801ae301d570801002e410005c14ca08003c4caea0008a0800dbd0036ac809a08002e7011bf8807802f6880096093cbf100000c806605d9f000305510700056080652f00a8c48010044e8c003c0ac2e400ae140310001e080009508000b309b7850006083f941000198807460d1000016082312300006c801a08004fd05a220805e64086c0006088f56d0000488048080013d026688805408f9f5f000060800e0c58e690000048022067440005a09c847500000c8032c8cb5801b6,
  0x80005902dc6080c04c4be0008c0801d7b16c85880120805ced00533c8072c37000006a036cfc005017360c00280801ad7000c9c8042080d279003528800614600400121eda2800420800a97004e5481be0c7b280016080065b009f54803208992bf0000f88078036668034e3437a4018608007f7029a20800a08008f900e6ac8002224138000a734d6c00780219e400ea08000df08001b7035c1100260dd50c0010042e0400c2082367d000080804608027ef00348c801e08001af00d008805a0880c3300017480420800989006780807e080a35100bae4800e537418007806a438000a080037704dfc4802a0249f000b60803c8500e83c80120800dcd4f0d8080fc0801ea10086c8812a08002f534641c80c208007730ba9d08568080035f498de0802a08135fd001a04800e187bb0000408003fb05c298803608030bf05001c801a0ab038009608fc47f00004c802825ed2c00c0,
  0x1acfc800060801bd1005ce480900276ec00780803bcb03c8bc804c08061c900030c80ea080003b6fa6208054025de8000c080001308002d75735a1004410000291b54e880047b405000b608046b10337e48072080009504000080100806ceb00b82080a408130b70000e8804008007f70b36b880243c2d30001a019c54001217c318002e0826d8f000a4480b6081b6cb00055080b2164afc01760800a971d516081780800565157770801e08057d100144c8086b4f598013c080cb9f0005d0800c080073700340880620615dc003c0803a4b00046c8052019de800b4080189b039b70836808001f32d2c80802ad0e68c007c8d88740092330970002e08005c902ccf4802608003c72f2658800a080082700759c8032134f50004847fc20004008020ff0427e0801208002770df104801a083b9150002c8818a56076c039808016f70de974801006b84401400814a4700246480489ec6cc003a,
  0x7eca2000028bcb4c00600564a400d2080008908000ef02349901800198c8004c08029a1001020803e080009508000a72c8f6d00460800fad004998800c081b6e90011408012080115f004c2c800c0800f071551cc808a15f450002c08003470085b88024080b5bb0061d080c60804625021b8c807e080015102fe48800a9db83400320801a4d00dab080307167d000100800b5700bfd0802a08001191b77048062080035f041d28808e080028d0056f4808018846400240581fc01d2039030006e085580500006482200887e9300002480960800c95001de881d6080f521000214802e08006a300ae6080300803229012f008032080f017001094804808057a1000424802a0800c9d10b2188034080735b0003308008080121d02e340804c080137b254fe8801e08003d12b6df4805408001cd018c3c8038080e0f30021dc808e027c18030e08003fd4f6304821a080015d018588800ec4a654002e43cdd0006808108b30018e0801c08077c5007c688020,
  0xbbc2180044106460005208013f930da7c800e2e62a00088082bf1f0000f08008173b00005203c474002c08054a900030480100817a13001eb480b408005930800655005dfd00c208030bf000e4880584157880008080109301bd2880280801a510036d880660800e7d00a4dc80560c527000342b4f580044028580002409e178f00000880a62a4eb401d60807e29000640801e08005f3007364805208002dd007020802a0801a110088448180080038f23787c81d6461a20036a0c3ef4007a0800409006b68807e080062b0048bc8004080326300060c800608000d3749118802008006530023a88046080010f0f4adc801408963f50000448066080017f2d9818803008007ed2dfc688028020868000c0807b370003008008080d54900629080700390f0004a0800a390024748022080028d2d4ba884d4080a9eb000330827c081c187000828801a23fd5c0054649a0c0006856c90001c13ab38000c,
  0x80076100d0f8802441f01000725f44a400d208007cd17ba2880420844eed0000e4801208000710444c0800c080007f68ecf88036080c8dd000cfc800e6c602000a20800d79015394802862e41c05780c2a5c007608007c92f63d0805003ddf0001c085faa7000258800c0f15c0008c080e8eb000a58803a0852cc300003c800802122402fa080724300d39080180811471004180801c08001b1077058804e01f2fc000e0fcf10004010007570024f080480801147235c80800e080115900130c801c16617c00b03d03f4002a08006852ea6a8801871fac8005a08e6e25000044801e080049d003c38800a15675c002c0827a7300096480045272ec050c3a940c002e08033a10220b0800e080021d2d2944801e080141b1304f880b84db1e8001a08260170007dc802809adac001e08005812b8ee880080818049000298813e01e6a400160801ddb1384b0806c04a1780078,
  0x8003f109990c802a081f6ab0002408024144c180020074c18006408005bf09aad0800c01a6b8005a080085300caa480740847fd500006480961e37f000be51d3bc002016af0c008203aef0003267a29c00760801a931eb400805008001d3418a2082320852c690001bc802a03bdd80032080260509cddc8010d030a4001208037a9028e008122076d9c014e233d6001e604b39c0050080049d00c014801608003df0653888018080c7a50003a880389fc568001214931400c4033684005a0a4b0800440e3f00033c080153d027f8882462d136c000a346b78006e08003df080048100c26d000a01cd58000c0800dff0139e0801e12aa7c006c6e66dc002608012bf05ca808142080206511e41c809208070ed0068a88048112df80076080352d004dac803837a0a4002803faa40056080202913975080180497c00004,
  0x9cd50001405e4680004080316704638080b60800f953e08b4808e22a8c800620802f8100ee34807c080011903d4c4804208bb30100007880900a1e38000e08140350001dc805a0805449029ea8802e41d6b40050080295d004f7c816608002599fb70081a608174070000f4831208060bf002710811a283b1c000608035b70036508028080927d00d500801408022b700b7b8809a02e38c00560802b31001d78802808007091846c8802a05e4ac008a080059f27ce40801a0809527001294808208006d3002e08800808004eb008bb88174080065319ccd080c62227cc002e080055101d65880180d2a9800123eb5fc0018080008b08000c11a1a5d00060801319003b88803c08000df080019916896100180802519003e7080aa31c1b400e415e55406000803bd100adcc80460800e6b13d028803808028130184b880425f08fc008e81faf800300810d1100223880320826e4f000d0c800c120d64002e08004e14455008036,
  0x82882b000cc480060801cf9002030806627fba4001008009ad0017648036080b141005b3880804c9438006c08003554b218080060a6444001858273c0022080031d696300801a0801d7b032774809a039a68005c0809275004ea080ee0c7aac00080805fe3007e7c82bc080095f00e8bc807a7a7788030422608000e01d48c00024829e3800400528d8001808a6cdf000048802021a7380030084cb1100027880be0802e5700aecc817008005d5007454800408d2adf00005480060801349001248806805e6d8012a080496d000d2c8020a0f1fc00540801de101058c80060801b550027e080300800059080011503cbc1004c08008c301c758801e0801357001e6c8048080032b3e2bb480f21133f804f6080002b1a35d480b65a27e00058080615b000390801a0939dc000a023688001e02ca540054080017508001e7009a8d00420267c0007a01a2fc00e808003c77f25ac8066,
  0x8a69d8001a080128f0202c480180800107080066502212d003a0800dcd0379e0801e2473d4001a32b5100042082775b0003dc8058205cd40012c2b93800bc08091f9002b6080180800c313aa530801c080008b08001078d9349001218372c00140811ca5001a14815a0800871001b78813404e53000d008045610040b080200800ae52fa97081560b805400a608000b30306d8815608000c72168ac8302080023b0675c8813cb102d0009208fa38d00002c801204c0e8001c080046904ffb080300810d0f000450805008017b31499b08004838c38008a0e62440018080063d034ee480d231bde000620218b4001208002652935d8801e08005db01c3f48084021424003c080042701d96c807e128200005e08021f1012b6481c40c7784d000004819054057c04b60812641000c3080bc112c2800104959d80018080035f0280f88020080044f003ef8800a02b7dc002a080240b0009c08002,
  0x1e60c0032168f580024072f4000660801369066e2c806c03717401366793b0012e4f9a5c006c1960e4011e01b0c0010422e00800ae5be73400220800fb5007de8804e160224001e0f4740003cbe228804fa0f241c004cda06c40032043828001c0800e8700696080380825a0f0000d0807c08008cb5722088098080115f3dd3a8803659a80c0004080a2130004148056080064701bc98801e080592101692480240823b0f00008c80ae08004d5690d7880401742280020080628d01d218803408000df0800239078ea1005604d254000c044f0c005808453f70001ec80060816c43001320802c0802333061d08801603c5dc028e050940007eb86b54000c0807a9300063c81160805cbf000500800c08000a30bea9880100802d61001f9880600801931040638805608021d70179bc830604009001f8b70aa0003c080279d0037d88178,
  0x83f46f000048801e080986f00b64c807e080022300b34080e0080766f00a60080a20357440010080fa070049d480300257f40006033c900030670f50004802e74000320ec5340022053808000c155b80006c08005c9002958800608004450800455012c6d001a080013300cd28800a0800a97006dec803003f7bc004a0805e690018e080e408028670007a881c20808baf0005b480046ad7b4004208014b105eb78800c080410b001650806c02bea800121c958400c2081d7f70006508010080078b04b8d0802c080359b000a58814202d324024e0816d350006e880540805df102683080280800bf500ff6080ba080283f00cf3c8036080020901728080b00702200112161e5c0174080170900a26c80140800c25005014804e34d1d00088084dec10002408008080040f13f370801e02e19c0070705aec00da0319a00010082cf110000c080480801f67101c10802c08011392974b88076,
  0x20de4007e080145900a53080060eb3d4007a64d17000060801bef0008548024080081500461c801208005fb03a978801e08016e106eeac80160820c77000bd080140801ca500144880780800061071ca88060080557900039880129aa44c00c060e74400361a99680078154cd800b808632ff0001388020c1d5b8001c080073728c1d080181427a000920806b5f000584812c4868d4004816f01c058008254f500039c80c07a5b84002c08000f106ca6c8064080398302b20c800e0c61e80088080166f0531a8804e081a9f900009c8026080a07900046080660801d87015844802804cc74000c0800805002ba4800670c1a0000c080ce51000f4880062296a4000e0801c730049a080240803d2d019f58803405d1b001342b1fa80054d58620019803d310040e08020270ac714806099e504006a023a00000e080019100fa4c8010080007102934c8066,
  0x1a8ec00d202311800444d0830001008000bf06dad0801e08031f70789fc80508223d4001e0806ef3001f48803a02832c004e0803c970063d88080083f5350000588180a2ec18010c080102b0011d0828a02b28c008408007ed0610048010081c2a10010ec803e4ea138001c0bb6e0003c229ba8001ea9dc040072075b880024080164f002f408048080234500a5f081400800af30315b08142080232f00b37c8014080011b0d837c804c08001c10389c480840221dc00320800745049e8080660854d0900025c800c07e08c0012084a67b000058805204ef3c012610d298009c067650001a0376f4006414a834004e08030fb03eda88066080004908a354810e0804d2702c1f085ee3fc174000e0366b80006bfa05c00780813823000cdc80240834b6500004c80120801fe7073cf0805a0850b0d000094802822f644000c4462440054,
  0x80157f2d3138805a080015b7aa1d4801e08000671764488048080079d00a3088008080011509dcd8801c0bfee0001808004810041d0803c08d1c8005c02c6c0003a925aac009e080009d01dc9080cc080371b0005488222432574007808ea3250000148064086a3eb0001a4802a08010f1017d488006395b140024082ec03000ad480a8080341b0271bc81462222c8014405bb70027c40be1800b8080167507fd88806c11be30001811f880003608005b3064dc480060801f4b0148088018272d18005a1d0cac003e080425b0025a88028200000ba42e788008576248002a13f04c0064080003b0aeaec8134194ddc01c6180002513600882ba04d6d40028080002b08000972888f5001e1ec7380044087765d000070800408002e700a5a8c0500382d800580800e2f1bc3a8800e06b944021008010fd003464809c08027ef0015d480280800829288ce480020536b000fa,
  0x807ba100b778809c08016550f5190803c0816cc1001e7880ae13ffa400ba092478013408016af04738080901c0ae00024043a6800160411540020080bef300034c822c080d3c90061a480f04fb714001e0801279117cd8809c0a2600001413c078001253e3ac008a0801ea10055a0800c08003b92bc79880120802e570027ec80343861b4042c08005a71483a480aa080013708003cb02143100180801229037520806a84993c0018088b193000024801e0e38200044080199301aed8811859ae28001e08f31c005c080e7c50001648012139db0001e491c8c003044618c0022066c3000440670b800dc08012370470d08200532270008a7cd32c00e208169ff00292880d408005cfa513108004080007f08000d3021d99000608000174cc0d4804a0810c87004118801c08297b9000210819a021fdc00fca0e92c0262066d2000800802e6f000a60801c,
  0x5f1618002c0803bcb003b30800c7a3cc800065b250c00e42d37ac004c090644b00002480326042b800ba08000c1080013701705d026a100060006608086630003ac801c0801ab11f60748018080510d0313148048080047f05088c80420820363000528800e0332440010030cb4001e08009d951ac20805a08003d703b484800e059db00168022400012008008db3ebdc084d42e5f58002208112f900051c804e0802fcf009a388012069bc4005a8ac36000060800d0f006ef4801e24fac80026080279b02dd2480100e25fc004801aff400300a5d6b900000c80421e1f080030028008000208003cb0c651480281cda0c004a08fef0000408100b70002e882300a9af800523d8d74001417a2fc016c0fd98c00020800455600220801c02926800200800653022ad88004029b2000740cbb88025208030ef002ad48136,
  0x80004f174a808014a21a48001c08009a3003d20802a080688700021c808608048e501b140801e0d04a400280800eed00375c809c0800815003bc481400800dd3001b9481f80b522c00180fb6b4000408d06c003016ba5c004a0800eb9002ae080108154c0002a01f95c001e7c48b0003808000a70f1240c160038b800066093f74b00000c806208002871c45d082ec0807ea7007338805c07f4e00142a3953c003008001a5014b2c801e07a94000620808ba90001fc8018080991f003af48060080e8a90034dc8070938dfc002c08f584500001c804c2515d4000815d4bc00c406887400740800a8b0d889c80223e293801760802c810b0e9c81fe0836c350000d08052cc117c0030080032b061fec809608003a1011160800c56e1b80030080030503c3a8801e08002b300e99480c2261a58002e0a91ac005a0800b9903ab78814408006230494108114,
  0x8016190056e8803208005a719f87c801603cbb800e4080049d0181b080c808675ad000100802e082253100015c801208023590a6080800208025010d832c802e188b20003e08027c50025fc81ec080032901811c835208090fd0003188074030ac0002a0802333093f34805a080357d00a228846c0b5da00008cb90f00010080187d0ec010800c0831693000078801208004b107a8a48032030a9000820800ce502fd84800e5d2f90003a080802300047480085f453c001e407dd0007c2a88f800021ded24003a080316d00ccc0801e66a5840050bae6ec00100ca79400562af81800360805d5b000a9c811e0800d2b0024f0830c1a0d4800262dd2a4002a0c2dc800b408007bb0a5ef080402a1470003216465c002808000e902fe8c80d429174c035a08021a1001fc08052037adc001e21b6a000020802ea50033c480ca0800fd301f7288024,
  0x804e14002e080040f1f1640809804dad0005408094670071c880f02a0898004c080007f17e710801808000c7080010716e0c1000e034de400ae257438007861836800fc0800c61220360824c097af80150080acf9002408802205664c0024c2ebe400660d809000e6d97dbc00ea0829c23000110823408000df0dbb68800a080036d05d83480365336e8001208006fd04af4c800209a220003403e2f8000808038c500047880ac3dfc500006080605300102c80b408000e308001910a4935000e081260d000c4080820800af100327c802c65b45c011408001c902509c805408234610008ec80640801b9d00644480060e88c0005a0ae3b4020601b68004e00800493003ac0800a080474d0004ec800c084dbc003cac3d64006e2d65c000de07fd5c0058081def10002dc806c080079f0143ac80080b99b40046726ae0000c08007450032288030,
  0x2e1c000101c5a200014080114522fc1880580810dcb0010c880380bf9980022082da9300027c80182a3e340066131fe80018080a2a90003a8800c0512700026113dec002408011ef00151c802808001f3012bf4809e0800fd90814d0801629e9d4000e2d49d80018080040f03ab9880160803a4b02d624803608250e700006080062aaf5c00061c2438004a1d58dc004c1d48f4002a08003f1010fc880980809cf10033e880cc08c0e0500004080e8080013d018e70802008006794b3fd0808e01e6b400240808f830006548032029e7800040233a0002c08036370011c880ac0802717000870808c080fbb70001b88030080015d080024b00f9b9022002890800fc0807879002a0080a8536910045ea04d1c001c08169c0014023b2400246c8ddc00603467b4001c08003b32d59ac805408013df1cec6c80a80803ec900ce7c8014080050b005104800c,
  0x3088d8002a041edc000a05b3e0002408003730127f88020080263b0042688072578cb4002e40db98001475085000580bc4c00018b20590002608001df08002dd01f93d0076080031300b8c88032050b6c000608002f50167c8809408005e792e2c0808a03159c074c033ed4000a779d00002a0806629001914803208700b1000028802807843800320820e4b00044c8244080092b0044ac800206df58001277f434001214cd40001e2ff2ac00100803f6502946c806e0802b3f08a4e8801c08011d1067f50803c080312d02bf088032038d040010180000d5bd03480200808951000244801252cd9000480801d35025b208004081467b00229880364da57c00602d53dc00140805a7700f8a48388080cbc3005694800608018c102efc8867a080f281001f6c8010b47a7c0038c7d714005808001332054348012100003508000ad0591f100140271280054,
  0x8009c7016c248048084776500028483ee01a05802000336f801120834f43000444801e086be39000048802c084906900004080240ab59c7000008805a99e1140010080036d1624d480500ca2ec000a6da9700030089f68f0000908036b9c19c00482f80d40014082445d00019c806a2f0c8800a4082089700007080eea03a94009e051748001e080208900aba480521451e80014080058f0812b0821a0ae4d4015e60b6c000e41a88c80082080d82f00417c81d04fd1740094082693900012c800c160efc0002080061f00287080d008481000c0080044300c390801a080015b06b83c8004080078d41fc6480240b9a3c004a0243e8022e0853df7000044801e0801b41008a40801c080002516b318801404a7e000ca080002537539c807e0804c01008790822a30a954017a080119b1964c880dc5fa8700072791f040078080134900d434801a,
  0x49456000300800335032140800a080245f00102c800c047c1c001e08011a7036528804e19cd6400080ec90c0018ba85f400061d3a1000361ea1e40006080267b06d70880460800191012e7c802a08000a70ad598801e02f3dc003e08114dd00016080880800407495210800c4c43e80116080443f0006ec803c6eeb2c009a0801d8701e0608290080159102bcc084620aaa8c015c080f551003cf481860802db5011e78805434f730001008003e540f5f08036a8998400380bc7340004038fdc00060a63800036080007f06f9cc80269fbc08005e08001cf008c4c806c7824e4000c0803c1f005afc8008080036d4f31ec8010aea404001e08004d505a3f0804a08022670885c4801c08001390152ac80364a26c8005a080006136ec94801208001a34b9a2080b68c9b6c00a8413984004c08000f11dcd8480e002632401cc0365940008,
  0x800bf508ca5480b0080d77b000e0c80d6c0b7c001d00554e0013cc19068015616cac400860800e7109611081504348100324080548f000bc88036026cd400d60800283415a70800c66ef88003009f8b89000018800c0881d79000120808608019971fd35c800602c6a8002e020724001808051a700588c8056cf283000160ff90c004e080105101d44880980440380060156188003408004bd004290802a08037ab0409bc83d407e15403d20800557079db080ee08001610559d480860814b490000b8800a04b3e4003808483e500040c8006059528004025c488000c08002c50549c080120811ef30002c4800e0802f4b000d0080346c9408002402c3d00050023e1000d6082ff1b00066c804466cf340060080260500662c801608012792276d0803c03a09800680812e1b00032880fa08005bf0abfe487ee1779e8002208004e10049ec804a,
  0xcff608008ec500ac000803b53c001c2f6214002a08e23610000608030021480002608020b9017f2480460800a3d261888800208092470001f480340800043079104800c229af4002404f524000c080c575000edc80120803d1b0014a08078080026b0854d0804a20c92400240c5d8c001e1141a8008a080812f0002d481740805abb0037dc82800800cf70015cc80500804d8301393485160395b0002a08ece3f000044803a3592f800ba08026ef003bdc802a09e34000140826d250002a8801c080006708000e90c95a1002008000173447208004094993b000018800e03e4ac007c09c9fc000c0800b2301aa3c802608006fd06bd20805a080189d065ce48070080019900b064801e080038b006ed08024080217d006108801e0800107074ff4802a0814b1900256880200802d4904131880761d598c0006080263f0507c080c87e0c50006a04fd640036086467b000030806e1ae9640064,
  0x81b4f1001d8480c402befc00381925fc00302417d4003a080002f0ae60080a8080760f00057080182b998000020634dc0012080232f000a88807810701800300231b8003c080274d0018b080d6080017501563c805404b7d4000e5d55a0006c36c7e800780800f6b0016a8828201ae24026a080037100668080720801613004f54816211b8080150040dc8001049a59800202ec9b80058080346d001e788050081675d000398801e0adb9c00640854e5300003c803208002690271a0800495fc580006086a37300003c804e0800683010a10802a10451400300805a5b0132fc801e080069d0235808024067fc800140800c7300c290801c0811aaf0005b880300dfae8002a0805c7d0134948078170c34001e0816f510026b8802608012df001ff482e60fd9e002b408022250074a8837e0819df900055c803402cc7c003c1000139164f048002,
  0x87842b0000cc817a080010105d048803e082d8db000314806008012af0359d480f005a0ec002a1ccc58003a080020900bfac802c08026c90045d48046a0f620003e6be01c0010080170f024cfc801208000e312a4a0803e081c96d000cbc817e3c71b803da080089f0025fc806a0779a0003808014b1000af0801e0806bbf00a7bc802a080dc270001a0801e2f71e400060800b47205a788040080578900cf18800201efa4006a0800011155400801e088360500003c800808008271f486c804c189054009e09b86000060820d7100025c8132069bb000120558640034081262b000fe480e0080970d00b7bc80100801567001494802c0a4c4400fa08168df0006a880240804177005c70810e08868bb000084810408141c02ec53ccf4022208044650049b08054c16248000808032770011a8800a0800e4b06ccb4802c080018d00b9a4809608016d323e3a0804e0828e7100031c800a5229300032,
  0xb2eca8000c0805cd702cd60808a080014b07b8dc800808000c108002e701e105001280f7b80028253f3800920802e3901a9e4806c0801471004504808242e9b800a8080003b08001075babf94192081a7050000fc84ac08008ad00518c80c008020b1009fec814a08012b5004df8800a2e3a4c006808041110428a48010080070900bcac80300253ec002a080083304821080623180ac0046081d15b001560800e79a0740088136fd4002c02804c0006080e1000e20fc93c001a6ed54801de28bda4001a0805419006958803a08087a100312c805c06806c00ae0806265000f2082040b3b19700000880100800b6f5cc71880660807685001a34805608003a1139180805208001e70348b480800c927bd00000480100800095080010707d43d00065e29f0005417530800326741640166083bd1f0000a8827230e34400644b80940006080457704a9a0801e081ff010001ec80da69b830000a,
  0x80b08d002164801c06bab4001a01f9600048080adff00073080540800337a1ec8880360800313058ec480c40a98b4f00000c81ac2dafac00c608026270552d0814408016330f11d882ac08cec470000708006083c4df00004c804e0802e01060128801c1000011d213b080180807835000f60801e08004cf09e39480da082eec1000110800c0b9a0800dc0800a5707ed20804abb58740052080005908000ef05fb69002a24225c000c05afe4000603b5b0006e080ab110002448040519a4400ba083dccd0001e0807a080493d0013b4801e080009d08001f30306d10088080052f01c86080f20800049036614823e0809cbf000a80805a09a32cf00000c80ae033330019e08a18c01be0800e6b57cc98802408c09000c6cfc9c4010c08071db01593c802c06ce9c00400802231034014800e08000f105a9e88010d20b28001e0800ae5001d7c804a477758003c0800dab088c90807608b451500003c802c08003fd1972e4803a,
  0x862a8800240804751000900807e94311c00180800a135bb1a4801807097400d26cba00001a802bbc04f20800cf70761d8800404332000740800871062ea880128fb19c0018035d8c000a0801949003c90802a02a2dc002408000e52b45bc805a0800067080022d0af141003c0800e950616988048b629f8001e11942400420803e05001ed88038aaed380006080045d1d4e4480520c7ae8000608003f101152c802467dfc4001808106eb001ddc800617f988009603d5b400c808021fb0260448096080413b0390e0808a5d7c3c02220e0c7801500806c5500d38880ee080002f7558d4805067c7cc000a3232f800607ce858008408144850002d080e4080033532e098834e34c41c000e080efb30041b080042e4868004229634c005a551c10000e0bafec005a0823a67000100809608bf35700001c805208127010041d08032,
  0x1785c8005208005db00f4ec813408c793700002c82820800ef9000ed8842c099067b000010800a776ed4003608016bd00a170800c1fa988000e080024100b044800404827c002001caec001c2579dc0020080089f017bb480120e98e80076080337f0006cc802608024050f4700801006b520005408aa33500004880180804e4f0022c8801e693d14007a08017bf002518801006b41800663e616c009c158e8c00c202573001740801ead17c468804008006c5014e6880183dcab8002a05ac24003c022b9c006008008ad0bddbc818e10fd90011a727fcc02dc2cc474014a080008b080015d01a4110048084cebb0002e08022a697c400180801a0303d0d4805608004b10050c08046080095529153480601b6ce400a48cb3f4006a080032b02434880060c6f84000824344c0034b7dbe4008ab373c0000c088b70b0000788030,
  0x8cab97000060805002e600000a11b614036608002cf007ce0803008006110047408002080109d0039ac801608000e50107d080060804b8500d5fc800e81dec8000a09432ab00000c80326034d0004e09c4cc000c0802345005c848028083faf90000548062082a33b0008f88034080020b080033701d1c1002c0823263000278801e1c4edc001e02ac7000a6080836900d1ac80d80800eb914bd4c84e608004a900dd28800e080033b06edf480180bf8fcf000004800a056118002008012710855588004af8180000e9e42cc003034501c000a081267d0011d08020042970000694e11c00f6081d5e5001418804008000c52ce0f8802c0804a81027fe0803408123230004c8801aa8578c00180801d7d001fc4800a08001013cbd0080369556d4008c04480c001e0ffc40002a080103f09e32c803c0808f6500ab04805808d1ec00a40d1f8c00780800823113a1c816808672dd0000d48042,
  0x8007c90afa8c805e06807000740815bff002be881a41c3ea001e008004a32f44a0802208013ff33abfc804e829a40006c06c228004806ccd800560807d1d00031480421d7118012006e6c8001c08000c7080025f057f31004a080d4c50006ac802808058970072e48078478284006c139e3c0038c5a6dc00460811b13001de880660800a930039e483aabc4ba8007e0e4cc402d6169cc0010253950c000a08004eb004ae88074081c8bf000a40800a115e9c003604c8c0008412bf88004a080f2400220800fbb00b0a080180789900012289434003008022391008b480688da15400840821df30002d4800608003ad300cc8805e08058a30074c4800808005e7005b9c808227c9180008080317f04d28880ca25709400e4080006b080026909e035003e5abb9002684f6a400020080468100910080e401c65801ea03f8dc0162,
  0x89ea7300006480460624300032033284003a08ad08000e058c9c0058b6d3fc007a0801acf0085b8805806817800b608609e50000ac815619bdf0005808000df82a340828a03469c003a0802dc700241880540802a7309c99082240246b8000a0ac4dc008a080067921e7608008082297900011080b4080229d01f2c8801608003cb08003d700a7950072084370f000048800e080254f0ada4480640367d4000e0800047080015b0e471900120878acf000104805e08015c100fb58801a0b516c002208399110000c0805a0812e8700042c80720b40d8025a02015c007c0a578bd00000c805409338d9000024811c0800a81004edc807608006a33c5cd0801401d588007c471bd0008c0800dd50042f8805a1cc6fc00120814aad001fa081780803b710011708054471d3802a0080033d29d52880300803217055f6880a21c8bf400620a192000480a5384f00001080240800509076318801e,
  0x69348000c0800337023c708012191f040008083f28f00050c800a0802f5106526880143e1e600028080c7e1007110805a0ae7d4001a080095f002e28800a08000e308001f70989ad00180823075000684802009bcbc001c2c29bc0038080026500b7ec809ad05978002453f4c000c60805deb000aec8006956bc800c208a67710000d480340a1f37100000c801a0836ed10001b88028046ed800180900b19000018803008086750023b8802415eca00006dc33bc0006ab9ac80012080935500993c80c0038f0400480808e910049ec803c0807ead000abc814a2bffc80042080357101116c800c160e540078081392d00038480625a3e180498080010700d65880b808041930401b8800c08778000320809145005b7c802a08072070031e880300e17a8001e23ea9c000a603fd8004e08029e9003aec803e08013070a780080ac15670800060801843004a048020,
  0x8002d7007644803ca32e0400d40260fc001c07161c0002563d80000a08639cb00003c80128690b800b610f84c020a7d2b880222028acc040239bc80007608066eb004be4800c08006c500a194802408161b300038480b608009f5001e08804c0812347003810802a15e9c4009808000c704a21c802a0abf5800100802f7d02a288800c0826a2300012080c60800419008d54800c08003df0042248042080026b1fd3b8803278d744000a036180002408034a500b6b8802402337000360836f2b0002dc8032162320002208002511a38ec804a024bd800166d4d84004a0225280046080201d002d5480a208003e5009df880140817e7f000d70800a08000d350553c830e534be0041a081fdad000f2c81aa08a8a1f000088801e0de67c004218cff8002e0d11b400360809ce300135080541f3b480018056958005650eb940052,
  0x802c59002e3880180802e0d002988802a08001a308001b100b85d00380803161060a7c802a33505000061e778c004208000e305ef00806c0800815036fe8803408011a524e040800608020470180248008098f14000a0801a030f80d0801a5c3dbc001e3c12a0003c84c158004e02681c0006080139f1a1a0080340806ca1001e78806e12fe44003a7782a8001831ac580030080035f03d9c8801408001b14a0fb08066088800300001c80ca084c8f500009085f60811239000c4481ae03ec88007a191174000c3d49a4006c01ac74002a08116bf0011b08004595368002a0662c4003e024fe8004e0888fa5000104800ac710280030080022308007e1009829001a08056ff0003f480067880480078080300d00c418808212c564002008012af000d64806a08004a3004080803e0804561018b8c801608004a901fcc8803c08001fd007920801a034004000403ae9c0024,
  0x8007550049a4801e080180700603080080803071003f20801237d39c001607a490005c0a671b70000088016080092b2d47dc806e080041900afd081500803f5f0005f0800a083c8150001a48002080119b003cb88012081235b001964805a03aac000ac298c98002a05af84004e6d654800a20804337004ddc81bebbc2b803a03972d8025e4f75ec0008081061f002924800a080429102c5688006295e54007a01db7800480800fad000ef8800c05a7f00036661a5400340b57ac00080bf2bcf000004802808001c1080040701dbbd01bea09540002261afac00840800665040fec8008025f04005e0804f8101f2d8800808034d3003cc8803c0800d2d033220800a0693fc001e08278e10000f0802c08b0e800040803b2d06219080142b233800160800ef900542480022d4378009420d690019240073400e40800a990049d486a808004c100324c80ae,
  0x800c1101cb78800808007eb009a8880220a1c64006e780aa8005a0f9e9c00d004e81c007a08028210005b0804c67f458005a080d54001402105c005a08004eb06e0c883de41b96403060800761003fa0801008196f300078080020801105006724803406290400a814c82c017008684ad00008c80b8080f3fb00249c801a080044f089440801c0805b87002fe880061c359c00060c34b0004408032c9001318802e51b5a4000608002ab03cf00808a0863f40014045b6c00240800851001ed4807e0807a4b001b8080a80800b570bc87080101228b00044087290500006880883fea48005a08011e7013b6c801a100510004c0800209013308801206bafc007a1406e0007205afa400720806c1900d1c88106080014b0b8d1c83360802fcf03792082360a0f9c02d6328af80040080061f003078805a08007515fff0480020800251075ad08052,
  0x5d35d000120252b4003204b9e8001c2bcf500014080005908001012ee7a900120800d55029d0480d60800c252fb6c880c602448c005c085d72b0002248024081b565000554802a0805f990071988016080081500374480b6635ae000720780f4039408017cb00a05c838a01d4c000b4072a38002008058a300ba388028082bb2b000be8801e74604c000808006a1002314801208002f90184d8800401bbd0006602a50400560d61c8001c0800fd307bd2080560803e57001da48006085fb61000028803c08009230090b08072080762101a0148022080b7cb0002b8801a0844c530002ec80ba08004b1084b208186442eec001c03072c0050059374001e080017fa61500800a08f2bc02ca5ddc08028a080044920a25c80108e40ac004aafc6f0002e08010b10010148074533e2400b8310fd4001a917d68001c080d0cd001bf080384ca600007c,
  0xbc59f4002407916c00160803055007e48804408381430000a0800415cbb80018705e2800020800c9d00547480ae7c1eb8000a0801afb00483c80380804801003c8c808a080019100ee908084b6a328060c080368f04ee50823e080017f78d1ac80260cf3280046080035f0973ec800e0800bf51215a080821270d4001408283b50003bc801e08186d1000dd8802edabefc002a0b27e8000c08062410042f0807e08000c507abd4802c89a3f4001e0805aa10102a0802408078fb0097188004080103f002e5080080806c970002c080700801dc50314a08038080026b0bd1f080642541a80012080006703f324801a0803eef03f31080ae0806e170003dc81509d3d54007c0801a6907a6dc8048080008bc727d4818e080c065005cb0816c09c82802f40803ee701a37081c2081ad7700212480d4a3d89c00120800eb70e8e2080061ad30400241689ec00040800c770c7fa4805608000a3080018d01d3a90004,
  0x74edc003408057a901d8ec80568abb1800160819b7300021c80080802047017434802e08446bd0001b08036bc6cc400240314c4004a08024f702d368800a03aadc007804e6e4000e087b4150000688034080742d00ccc08026089f8bd0000d4802a2edfe0003a765bdc000cb59d1c00080339940084080055d00d834803ccded5400460803143000b288018092230b0000188066080011508004630315250054713cdc00f8080fc4100464c80a008509db0002048042080366d037fe0801e1c4dfc007e0800be90087d8809c12705000aa3af1240018080161b0a1e1c807c045b7c0216027018036606621c032c06082c00040807c8b014acc800608000bf0ad490802c4f2b68000c0800329004e2080125cd1ac0004080056543e81c807402e364003c326ddc0028531ad4002408001c90092dc801a0800071025738800c097d6eb000010802a,
  0x805beb002aa8805488521000e40808f650014b8802408002f51311c080b06a77e0028e0366d4055e082d4bd0000f8803002dd48005a08085eb00925480040448740008019b5c005819968c0048080007f08002410392050006040530001435dad800100475c80026080703300089c80100811861000234810402788c0036b364b800580802cef03a728802a6079a4001a081c62d0002f080040806d390003a88024080c86b00012080a208000a70c0c9c8096080098f12bd30802008013570829d080348ad5d800ba241b0c001e08000ef0117d8800c0850c27000180806001a4c0002a0803541003444803c080003b0ab93c800808000c54f451c802827933c00209026e4001608002a10cd188804e6c942c004e0803d91016bf080029da7ec007c080612d003b3483c8176c0c000c0812ed100010c80460804b6d031d40809008000e960a920817c0329480336,
  0x800dff22e1cc807e08004195bd67880cc08001d30083c0818608002e7005c548010060a2c001208001c122cd7080060803d3300054c8044080080f017fcc803a024888000c16a7f0001401bc6800340839abb000240801e042d44000e0804b0b0083f8801604b0b4028a084854d0001b8804008021fb00286884e00800b230047888050080241700797880160f381c007e08043c70014a0808c0803afd002a08805e77373c000e08001af063c7080180806c77004900803a0210840044322b64006408000e9054474800e08012371c076080842a5348004208001250206fc801e6b87a800162b769400241006a4006e3958580004080002f79ec0080260800f2500ace4800c01c63c001c0ebbcc001208087bb00c0c08078080071f0123f080560805e07010a8c80460841aad0000a8802c08cbc0002a08085b7002224800a086e98005a08003cb01dc048018080037738ec5c807e,
  0x43c69000b401a8b8003a080015108001670a44b50008020c74007008a1f17000054801e08e0401000018804e0b679c00140800de74bf06480480f72dc001e13c088000c085610b000100804c078e880008d77928001008123fb000a38803808001a577e6888028118a28005a08000e9080024b02cb15001e0df9f80066a61ba4000205538800245674d0050a8b009c010e08000b55143c0807002e62000306a8600005a0b1ef4002008003590701ec801608000714ca0a08096062bd40080347854001008000c1053484803c4e543c00de0497a0000e08033670016cc80045d61d400240810439004dc4802608009890d1818804805240800300800f29120128806408021dd0019b080a82b746000186c8430006c172368001e201fcc010e20acc0028a08fa8cd00002c8094080051100c864807a080064d55b97080de,
  0x809b93004190807e08051e3002b3c8018242d34002478e58400ea0801df90094288010080428301e498802a7878b4001e080004f03ce88801e1f0d4c022e08002e304026080061fe2dc00c2293c3000220802e37000bc4804808001bb1485cc80301dcea4036e0800b2901fb80805a01ac8400400801b3b00135c80906ea35401b04a462400083b5544001e214e8000640816cbb0000a8802a08007f700c33c8014080273705a2e480280800059086f4c80b605c480005a08001b1080021d009f2d002a08008db015ae880f4037cb001f808000ad08001011e1b61002608009fdb0aeb480286d2cfc00260801a3f001678802408009590021b08006020ef40076080045d004cf886aa07159c000408090230015fc80540200dc0012110a30001420000054527e8801608039af00086480300801d71026fac801e341ca000bc1f0868001e0e18bc00240859135000134805a,
  0x43545c024610dc4001223db5bc000c0801b2300731c808e13b5b8001aa6ab1c008e11590802300828981000248802e08009e30d824c802a4ca1a800308333e8000e2776ac001074f13c001e0802bf90008108042613d1c008c0804d9b011f5c804608000bf018e88804402cae00048080848b01399080b2067d94000c13b8c4005015e71400760811d250002e8825a080040901d19481000802f51000a8c802603938800840803419020bc0806c02525800b40da600006402da6802780801127005618808a78f50c00343a389c01ce1b3cf0006c08003f1524748802a0beefc000c0800e3504808480300800cfb0ba564805023c2640016029ac0000e04e39400040214ec0014081dc890019f48012080c691009b5081a4b24918019c3a34100062112a7402fa80e88800b4,
  0x800313010d00807208097b100b6b4800a08003290201d8806c08ee90000859bba000dc084d98000e080d9f1000284800c080300d001db480220801549196b90801a0802e5b00169c80a6673b3000c60587c400b607794801da08013c3029954807e2a677803ac388a1000126fec04005a2c43a8001e442a04000606a170007808025f70085e08006a4838c000e08003710146488076213eac00b0080075526849c80900801d890043c48034080260b08289c80062c116800620800c5b0aec4c80b81ea134000c08001010459e4804a08008bd234c08806408003fb0e1450800601dc9400080b6a340016080adc300019880249f83a00012019cec00020808f2d0058e88028a1515800e0095e880216022694020808064a30143dc803608006fd0455408020449500004e08000ef08002ef01c66d00109ad61c00060800a850078488036,
  0x8005d1004c7c801c0800f670028a4803823caec0078080029562ae74801e0664a000463142ec0018082910100081c8056051c580042080d87300670c8058080a6ff00a65c80b408017a5000dec81886ccf8c013608008bd44c0a080e6081ab8d0002e480660800fef2bf348802408002e7074480800a54efdc004a048c58000a080008b08001332eb7d500aa08059bd0065b080527ecd1400ea08009eb24a54882c60800eb90010248096887b40000408003b30074e8805c080025908006df00a48100b80805ad3009f308132080071f3cd5cc803002f004001409189400060a6cb8005408016d3005b30801e080955f00c8d4800a7dade0000202a14c00421e86d800fa01fb6c042611bed800e404f29000e608c392500001480b408122530001f480340800cbb67455c800625a77800920e26240058080569b0098348074081328f000c348006a085e0004e0833440042,
  0x825e53000878801ea5937c02640800647016ef480ca0814aef00099081200800d4f054e708122b8f7a4007219e608003c08000a70458508010082f2130000f0800e1cf664001880b3cc001808008e10088b48046080061f0f91988012080b1190053ac809e0fb8a801cc08000ad01af1081c80801bef02cfa080186c37b0000e47087c000c080051100bad4801e5b1c80004cc5b90800f2082a28f00064c82500800e8f00213c81b60eb908000221e9d40024080026b007724810e0800ce3001bd0803c058408000c081505f00290080160957f4b00000c8032080010108006170249d1000a0832b030001ec80c60801e6d162cf080240808909000e2880200b51f8006408001eb25e180805c3240b801660800ceb168384806c0a856401cec35f28015630801c009810000174a6b0c811e0ea5100026080013906c75480180824e3300007c801e28ca78009c08037f301c1808066,
  0x8cc7c001a21ac10016c030d980048081984f0001688174053a0003aa081072900044c80a802513c0022cee428002408005fb018390805a100010d05207480a208016e5044d18812e0801b7f1d19948030d51204001608011c300f630803208015670010648024085abab0000bc8052020b20004406d91800460811ec90001ec800e08017a500a3f08048774ee000421f6ae4005e08007db1bafe08024080020b1aecf8808a080025708002a1010135003808063c1007c048042da5ed000d6125934003808000c5047eb4825c02a30c00b4080765500647481460800a8500273880780801c45001928802808058c701ee8880842fafc0000813ee30034608133c027c080136701871480420ae67800088be2a800220846d470004a480060ec088000e08044fb000c4c800a038118001e0a0b240048085734000e17069000420809ebd0003648072,
  0x80040700715880b0a8c5a80024062200007c02fe38006208078d9019664803a080038b2661f0809e0240ac002e0801d530122b880380800a750082288198080746b00e82880ba2a843400781cc1440022046530002008183a9000190806408491800720892d710000fc8006080094900250880120806d4f00306c8020086d1bd00008c80040803871000f248042080033b017fe88018863c2800962e500c0014031b3402d60806c350002a8832404f1300096058d3c001c2beaec004409caf4004008124bd00045c802408013d50195b4801209178470000488018080052f5daed8801404de60004cbbb828000608278b3000804801e08005f3007c80801e080891b00944480123a48200062026494001c080326304c0ec81220802e0102b7e0802208018d90188f4802a0800935312168804e07e1d40014080178d005a1c80a63373f8001808103f90003788042,
  0x8149170001408058081279f0012f0803808005cf8aeea08004080150b044928802008257bd000118805a0800a1300dbec800a049e3000507b27d000e808001eb404ee08192082154700069c81d08b95140118081fc1f0007a480060805d6d002a6080186eb47000240f53b80122784dfc001803af540060c918d40006080079d3dde48807831ffd800280b281800500a74b802981dc4a800fe08146f500095c800601ae70010c58ac580002444e9c006408033d3018ce4801e6c48900032090575b00001c807c0e79cc0060080028d005754802617ebc8012008d6f8010628bc6c01b608018550289b0802608990c000406626400ba0998b45000018800608000fb0109ec80741a15e4002a08ca80005a205a54003008035ef004a2480040803821004c44803c08010f3000dec80420de0a8014c09e14290000108394,
  0x8000290800281146785005c29b844004c19755c00900823cb10002dc80e406b88c003e0800c91003428800c085615f0001608042080247f04d9cc80960800dff0324b081ec080089f0043d882080832a79000138806608101ed0020c4801e08022730681c0800e66c17c007e0e4e3800cc08027e300e2d08298080220304ab20812808027d100d97080b40808261000b48800c0ef0b0004e080028701e344807008010a309054c80303a6914003c21876c009812e42c00300812be9000cf48028080f80b0010d4805c0801421008354800a08d9f0004e0bbca4002008035c3000dfc80400e8a34003003f11401b80803a8702b0b480ba08004d52a731080720800e594e9c14809ca2a8a4030c2898ec00520800ad90018d8802a397d04001e080016782e8b88026080d0850003ac803c08010910026d4803a945db0002003331000760806b39009fb4804a0800cbb0094308058134ca00050,
  0x8422d10000cc801e080468102ed70803e08000f119038480b4080139102fe54805407d81c002238844000200801c4f0c9400805263b01c002a0e758803f208125990015c4800403306c04c408046df0059d4800a03ca8000c0080002f14a000806608b93d500006c8042080f043000ed0800cbc6ad8002a1073c4002a08020270777f0802c080a5dd008a88804c84e10000060801693011724803208001990252b080340527b8003e06ab2c000608001c10687e0803c080abd3000208802a08020e300173c8012080014b018d3080300805afd02d070809c01bb68001004e9a80078080018508001fd00f079003c080003b158f10802a080005312c414802a08115270001f8805408054110063c0800c0800f5306e028800c5b1d30006208008270a148c80e8080224f003a74815c0731f400360800e0900d938801a08012af008764817e080120d1517e8800c080040f00c8d080f00800133036db0801e0802e1f00dca48024,
  0x80016f013dd0804a080035b0067cc801c080bd9d00564c8012080c9af003c00800c080363b000cd8806e08016f70014e480460800161080037301848100500801fb5028d60804c082a259000d38806e0814b010000c4801808157c70012dc802a080375d046108809008002e70cb1f88034025da0015228679c034c080cd1f00035480f20310c00078080138101d570803a977d9c002008010c94ace8480286f5c94001e019bf0000802fb00000cb73f38003c0807beb00883080040805c6f000ee8805c6e3890001e0801f7500e59c8034030fcc010408008f5108a6480340801d7d00110483fc100006102784c800e0800f671f3258804623874c007408019b5021404803a3079e00006484df40002060a90000c08001f7009638804c6fb0a0001e0c8304002008005ad05d19c800408007cd08a9cc801a1a2868001e08001b1009664808e08061870014d08020080828500f350801804aae0000a,
  0x80010f00fbf0802e0801d750ac8548024080dcb50002ac80ce08080bd00023080362a1874005877dc6c005c08012fd04df748022080b4f700a96882480803ba705f0688010081e5830004988018080002b5ba628804e083590f00030c800208003d7404308802a0801949000cdc802e085407d0000788012be491c0050080705100110c80103ae3cc003208015b5007340801834e710002808211f7000fc0806e0dd71401fe0800265565e5884fc07677000060800cf70426e48002080030598bee080060800cbb0023bc806a16458000120800fa103f0b4800c080745d00831c80500801cb7001484805815a08c005c11caf4001c0808911013eb48048081a1770003b480120567f0000808009f7074a40801209967c007008004d502394c808c04ec8c001804ec7c000608010c10f98a8805e1fc164003608000897557c080e00801b9d0e9f00802a1f5fac014a236dc80334cb7ab00060,
  0x9a750802c6081d52700007c803a0804b430175f885ee08004a300452480300800853005de480c810000ef03fefc802a050de800722839cc00105ccc7c002a18fed0001e080ed07001854800c0800d0173983c8018080146b0a56fc800208005a7b09f78803606f724001c080048b003b64802005fb84002408009eb058ad480126a5cb8005e08018d7075d2c801e08105e3005940801e4e8d3c00440802d49002d648048080d7cb003ab4800a080735b003558801a08000c507520c802a083b4b9000410809a0804325000c54802402664c004812236400240834a6b00024c806e08072110002e080a6080100300776480a408003cb203a94823e08005f302be9081ce08084a90006fc8488247f1c00100800e271160ac80080b0bac00a61eedd80014080076d005fc080600800853119e00800a0805c4700030c803601d580003208034a5002f54801c08274d500006c803e080aa3b000da880224c55dc004a,
  0x8000972e9b9c800670a0700024080009508000b507d4d9001e085664b0000b4802608000ef02be40803c0808c47000f68802e08081b300077481080aa814005a19b558004a065b9c002a080107b058b4080060441c4001810ed7c001808007e103a6b4800408129c70012e480660800029080017b0a200100260800ec3003c4c80648fd03c00b40801d8700810c80ce0561380156067e4406720859929000028804608711b300012c8066080004908000e90a890100440b13c80022080548f000bac80260808d79000518802808044f901e1f8800c080006b08000c50ef5810012080254f00096c803e0800e27006e6080041a1f78000e7f246c006003362c003408008cb00bc34802a08137d5000240803e0e795c00400ba2dc00380801471056564803a0802f510004e0800c0801f75020e38803c08002830fe0d08054080007f08000adc50d49002a0907a40012092f2ab0000308032c39154004c12a5b4006c0801df9002d9c802a,
  0x1dbe1800180802947000c78803024db7800200811a3b00437880420ff4fc004608024d70941e8803c08067ab019fb08020080044317b1f080220804dc900f6b480e6120a60002808023f30048f08038080138b060c20803c080006b08001010b4cf9005803dd28003810904800c603e944033a0806e890003a8837e0811f2d0032f480a872090c004808001750800191012a8d001273de0800788e96f8004e08001f31f3d3480060a0830000e0cdffc000c08de84d000064801e0869515000140801801c310001095d3f0006c030fa8002008002ef82bc988054044f300058081dacb00048080263832f400a802005c004057414c001207134000140800e3b0098a8800c2e5b000028186f90005c04c648007808016ed0116388042047324000a0800be9031650802a08001b708001cf010a9500320645b80094080036d080051b008611016a09652c0790,
  0x80444b00470c8030080264b0084d48076080128f0106088066061d940060080cfcd00147c8002b20a480028119ce800983ba45800160803e2300249c8012080037704eca8806210c7b4000a0ec0400030080013708003a90385210048080be5b0002d0802a0291840002080547101c418807e6a98ac0256095c4970000308368080008b03160081900800419005be08036080621d00714c801408001fd0ac1e480c408000e508000fb0cef7d000e0648b8011e08024af002f1c80f808123cb0020cc80160f2670008a094938d00000c800e080016102dce0800608005d100d0f48018082cafd0008a4808e0835c1d000048806e054134000408028130006b4805a021870000e080aefd0002a4803a08005778c8b6080d4080014b0149a882500840cb700004880683596180100024ca8036e03688c00661b12e000823d9e6c0018080036d00b22c802c0ddc5401ec33b74400420800d850056688058,
  0x80058f6b0638834e080007f080042501ec3502ac1fda1c002a080565f003d00801c08029f3000768804215a8fc001e08074b1013398802a0803e1100bd24800e08000e5776648803a1f4cac002a08ddb1500003080da0848439000374800c08006bb110b9c80220800a49011dc0801e0800f9516e6b4820078d28c001e0810811000118800a08000df05b5548030080121d00b154801a08000c708002230160a1000403ead800061bf00c00120807b35000dc8801208000b308000d302c13d008a08008717f2450802412853800426ee9d4001824240c00e402f12400661bdfe00072080091d0023f4808408055d90093e480181af184001807cadc002c08129430006ec8024869d94001607ba98006c8da6b00020072290006433ae780086084cb7f00004c81201fcd14033c0813f3f0001f480220802d4902a06080da06235c02100806b57015d24805403a23400460801591006f4880aa,
  0x122c38000c0802fab001a5080ba01becc009608005cb0086b080580800151bee84081f4080038b05e9d8826e08004c712348c809e080061f00aac0812c159f3800360800f075acb54801c064794004e080080f0074e8804208005b361932c805435d83400200802969037b04803608032ed013450804e0800e7115704c8012080011925625080700800185562350803cb9cf28006c0800029117ba08030081112b003780800e080136d04aaf4804c53e944016a863648008201a5a4004808003f10c350482b2080036d0e730082ba022c04004608000ad0e79008026080008b0800517038c250072080025f108e3080a60800b150d82c480aa195010001607d76c002c0256e400120800d8d56dce8800a0800b8d0c8ae4800c01b48c003c08213610000fc8038080099b00701c805e081342d0012a8802608148ff0004f4808a0802b3f000de8804e08166a500020c80ac0801ec1135aec80d20800515140dc0803c080729b0004388200,
  0x9d373c003605bd7800e8080f50300025881b8080035f2d0d48808228000073bb884811a080107b002010818271815c022808003ad1bd5dc8058080642b004824800e0800cf1187910803407198800260e727400c4080442301220480060803fbf026178801402eb20002222911c0056080f93700061081186c2040001a08003c70272a4802a080030500a868802802bc380060774d0800060800b6f72ca44800808007c90108dc80ac08006d30455ac801804bc24004808013eb1a313c802c08023ad000ca483120862b850000288214082980300009081aa080c3ad00027c8066080060723b590803e11734c0016265e18002c0889a0b00013080340826680002082feb500047c804208004097eab408022080388f0236dc802a0801da7028d28804a080100f1f594c802e080132d0013f8801e62da4402a60250b00008080003d080023b1fd56100a0080120d3fc1e0802608024c501826c801e16b9880018,
  0x8004bd011e2083e008005b302cf20810204852400060c01d0004032c01001ac0816bf10000c880cc08a9c910000208054080a86d0006f88084025d50000408034910007c8803c457170003808000650800373079401000a3d5aa4003c08000e50380f4803e080c9970031e88094a221f000500801ef700a7308096dc00b4003a080096b003090800c042e2800300825961000228802401bed0005608016ed00422c808e403188007e1bfc0c0036080010701872080503d1b00056e0800257009c848012180000533c0008036080aa59000414803208737c30000b0800a08126a7000d8c80cc08004a346509c805a320070000e72101c002408042d3013e2c81068435a000500803923000640801c0800265b3fce88084080025100618081b61eaddc003259093000180822e83000b8080060912f400ae080065b00cbf8806002c288001602691c00086a7d940024,
  0x179afc00420afed8011002e688047202d744000205f890000c089cca90000f8801c08000fb04bde0806201f14400460803b5f033f90806c08111e5000198802c08003298c51608052143e8c001a08071e10006688012aabc54007e080011b00fd1880a008002ab0142c880180802333000b8880421276140006bbd118000e0801297000c34800a0a1a480056080661d000424801c08013190056ac803679135801b6080015d08003df02349d058e83f460023001ef80002e32ddec00021c8fe0001e03a8a40004052ac4000808030d701cff4801012d35c0032080006b1b44f880963174d40016080a3e5000a50800211cf8c000c5b9cfc002428b4640004080a0e5000b948038080055104e41c808a08000fb01dc00806610000430b4604800a08003ad012de0805408108c7001998801899dfc8009008088f3000498815208e72bd0000148052,
  0x8001e70098048014080038b009cec8016021840001404b758001c08002d7479e208002080006d104e24805a23e80800fc02d85002b808029e30029c081d808000250d91708002080455501a90c80161307a00062c9e554000673f670007e080051b05d1dc829a084fff90000a0816608004071001ac80320b3590006008067e5000430800408040a30008588002109e7400520c9840003c08000c531a2c88008166d1800340800a6101227080120800139ce438480201889b4001001f134003c480e1c02340801b591332fc80ba0800067080043f0ab1c901a40800355941af08108080004908004270e63a1005602c9240016080006b1303f8800809e13ed000008805a1039e40186081be99000b08816e152fb4003008002570f9d0c800a0db258010e03939c004e05c6700078080002b08001670db60100660803037000e64803e0803979006728803c0864fbd0000408042080033b016c248040,
  0x803e8700560c8042080205f005588836625c5dc01e60df1b000a008060370002d080d4086d95b000058802808001f702db88804e080064d00c3b4803e170ba000c4c8eff800aa1cb8d4000a167d90002a05a7bc00200857565000304813e08002a5c3e4208046c331ec000211b6f0005a04093c001218e9a80004871ad0000608001af03cf3c80840803ff100051c801e08190f3000120800608009ef0306e4807a080052712e9e08004081ae0300013880240800ae72d22b08018080075731c320800e8b68f400060803a87001168802e08009070059c480507fe0f400520399d8004e70bb4c0086081127f004a5080460862a3100018c80b40800b150036fc86e4088c0fb000024811408000b308001c902c46d00600800a7b27377480682ecef40006c85cd0001808008294f5640802e080d96d000a14803208222c1001400800a080010f11e64480440be4d4001008012c1368cac8018,
  0x4d814002a080023b753588803e080015d080078b00a5f5013c7df2bc005a0809b6f008d9081980800ad90557a08282080000508000538c8efd4002080147500afa8804819ab58006c08017e923fcf0801c085ea2700007880300802add0441a880020b1094003c080010f080019111056d00400529440018bc97540014080e46d0006ec8006080b04100249880126035cc003a242160003e056abc00c67c1fc800b84c7748015c07a7f00134256d1800e878aff8016a0a43ec0040080035f010884811a080009502481080e67743f400840e63440024082e6910002cc800a0800083080033501ec01008c09d31b9000008800c0800cb3183df080f40812c5300013880860801c0908635c802808016c3003864803e08003d194b29080640816579000168808a08007cf5a8a248014080056508005ab002f55004009954c0132080254b0138d880a201cd7c0018082d1fd000a74803c08012df00ea6c8080ca225c00d8,
  0x801d1b01a3ec81027e9c9801720800925017c9480e60fb6d800102bea980024749190001e08005f35c7f2480140800ceb002864805e0803bb70008d0801201ba2c000604368000380800a1f027cd081d202b23c00ea080881f0058c8819a10000bf061c0481364b1ff8015c1e3e40003808097c3000470802418e9c800c4a42e00001e08005fbbfba1c80025d70c000646eaa6800da463c64003c0803143063a24803c06a00400220814ad300099080260801b47001afc806a08066970003f080601660b000802b4b3000460804c1502bb3c8014968d4400ee080008902f3a081e834d59002640800acfbcd47881d80399a80024080634f00063080960802ce300078c80540f3924005008001e7009c748016027bd000080804e1902f7a0801244d16c001c082d4bb0000e4801a16fb1000280801d3911208082541e11a80046,
  0x7deb200030080043f004940801e01ca74001208acf910000a080781b5b7000a0060f9000543bfdd800061fa874003608199450011108134080059900551881600801a7d031a2881ac0801e950148d081600800bfb067cb0812603248400ba0840900050120a10001e0856a910000c480460800ab57c7988801272f7bc00c08145b4023a0800e7131b3f0805402f2680072093febf00000c80600800599002d6c80323727a0008408173570000c8800a08006230040ec8008c450d4000c081114700139c801219f358000c080378d0622a0800ca0c4980048a7d86800ae04c4a4002a0bbaf800840800061147700805a09781c004c0802abb0052a4807a87064001ce080149f000d6c822608002f9bb45f88008b503d8004eb8e74c004008792a300006c810208002c5016ff880c60800185012ce4801a033968001008003a10ce838806e,
  0x8008ad0567f8804c080021d080033b019bf1008408046130460c8802c044870002426bd08003a080756b0068dc800212769000dc3e2d58001808e0ca50000188018080154334e49880de0800d0f289074800c08665770001ec81160a6dd8003a0826af1000114800c09531c00120800b991898e8800608012b3242724803c1f4c7c006e17e208015c31225000d208052db0308ec80480ff82400282470a400800800dfd02e13c801c08004b100792c802a08010af0cf7e080300d908000f8788410026e1230cc03500803fcd00112c8066081a63900179880fa047f7c004874fab4006c080094f0291e4804408035d5065fb4801008261fd000a2c802c0801e250025b480040801d9f0391ec80120818235000b40803008002b35c2fe0801808006f1a1f430803c08025d90007c88002080153d0b63e4804e080e7cd000f98801c0574e0005a2395ec005c082d6290001c48010080156b003774801a,
  0x4fe6400160808c27000240802c6425d800400f262800240811ce30007e0803e995f5c01f2080001d081640802e08011e7032274807e08011ef00331880fe080061f00b43481e6148a20000a2014bc006e08006172e2c50834c0801b31001ae8805076b938004c080107902bf20803c080eac7001158802a0800137d4efec80600a2c3c00aa187f00005e029e2c00020800d1f00e6c0805e0802be700342c802a08001b70168f080625e09c400340801c8d05a7448008042a6400b40846a59000484800a08060ad00a30881460838021000074803a080340100187880b00800b1b0014088052080025101ae8c802c75b70401084ed03c04bc25c40c002a08024290e4140800a080006504758c80060800025080085d06576100240802627005c8880420800dc97f38fc804a0806fa3010840803a01ebc400320ac6880046080008308003a90cfbc5001e90daa0002048da2000fa08001370190a48332,
  0x800e270034f880660809f730006b48060080023b080078b008c1d000c0826977000564806e0804d27002fa8802a080385f0057f4804e09ac18001e0825127000064800408016332d12b480b008009e3007c4c802a62140000242d740801260b756a100000480700823ffb00066c8074d5dc84007c080ddcb0006e4802c043d9c002414e8f4003c32eb34004608044bf00088884b808059d1006a7880166c3c9c00380803577004844804608008210154508066094836700000c8012080010fbe578080e010ef4000e4209ca802fe024c6c00362ad530001a0801a0500088c803c0800fe907e274801802ad54000a0ed96000e40800b570f3c788008c2dda8002208000bf0b9874802a35db100042085df530000b48020,
]

theorem S0 : RSFrame.seg 52065063000000 52065063997624 0x410400000110500114000114110410414414414414504104514410510514414514504504504504014514510511515505154155145545514555554555515555555555155555455554555555515555555545555515454555555555505155545555555555555155555555555155555555545155555554555555155515555555555545555555555555555545555555555555555555555545555555554155555514545555545555555555555545555555555555555545555555555555155555555555555545555555555555555555555555555555555545555555555555555555555155555555555555545555555555555155555555555555155555555155555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555554555555555555555555155555515155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065062991808 0x0 D0 7537 = true := by decide +kernel

theorem F : RSFrame.finOK 52065063000000 52065064000000 52065063997624 0x410400000110500114000114110410414414414414504104514410510514414514504504504504014514510511515505154155145545514555554555515555555555155555455554555555515555555545555515454555555555505155545555555555555155555555555155555555545155555554555555155515555555555545555555555555555545555555555555555555555545555555554155555514545555545555555555555545555555555555555545555555555555155555555555555545555555555555555555555555555555555545555555555555555555555155555555555555545555555555555155555555555555155555555155555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555554555555555555555555155555515155555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065063 * 1000000 ≤ n → n < 52065064 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065063000000 52065062991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065063 <= b) (hhi : b < 52065064) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065063 52065064 RSData.cov b hb hlo hhi
